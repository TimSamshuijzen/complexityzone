import TupleTransfer.Baseline

/-!
# Averaging offsets over multiples of the primorial

For a fixed start n and modulus q, the possible perturbed starts are
n + q t with 0 ≤ q t ≤ x/b. Bound this sliding interval above and
below by fixed intervals on a mesh of width x/(b m).
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

noncomputable section

/-- The number of allowed perturbations of each free offset. -/
def choices (q b x : ℕ) := x / (b*q) + 1

def window (q b x n : ℕ) := (range (choices q b x)).image (fun t => n + q*t)

def strip (q B i j x : ℕ) (r : ZMod q) :=
  segment r ((j:ℝ)/B) x \ segment r ((i:ℝ)/B) x

variable {q b m B i j n x y : ℕ} {r : ZMod q}

theorem mem_segment (hB : 0 < B) :
    y ∈ segment r ((i:ℝ)/B) x ↔
      (y:ZMod q) = r ∧ 0 < i ∧ (y:ℝ) ≤ (i:ℝ)/B*x := by
  by_cases hi : i = 0
  · simp [hi,segment,edge]
  rw [segment,mem_filter,mem_range,edge,if_neg (by positivity),Nat.lt_succ_iff,
    Nat.le_floor_iff (by positivity)]
  simp [Nat.pos_of_ne_zero hi,and_comm]

theorem mem_window (hb : 0 < b) (hq : 0 < q) :
    y ∈ window q b x n ↔ (y:ZMod q) = (n:ZMod q) ∧ n ≤ y ∧
      (y:ℝ) ≤ n + (x:ℝ)/b := by
  rw [window,mem_image]
  have hc (t : ℕ) : t ∈ range (choices q b x) ↔
      ((n+q*t:ℕ):ℝ) ≤ n + (x:ℝ)/b := by
    rw [mem_range,choices,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity)]
    push_cast
    rw [add_le_add_iff_left,le_div_iff₀ (by positivity),show t*(b*q) = q*t*b by ring]
    norm_cast
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨by simp,Nat.le_add_right _ _,(hc t).mp ht⟩
  rintro ⟨he,hny,hy⟩
  have hm : n ≡ y [MOD q] := by rw [← ZMod.natCast_eq_natCast_iff,he]
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hny).mp hm
  have heq : n + q*t = y := by omega
  exact ⟨t,(hc t).mpr (heq.symm ▸ hy),heq⟩

theorem window_sandwich (hb : 0 < b) (hm : 0 < m) (hq : 0 < q)
    (hn : n ∈ cell q (b*m) i x r) :
    strip q (b*m) (i+1) (i+m) x r ⊆ window q b x n ∧
      window q b x n ⊆ strip q (b*m) i (i+1+m) x r := by
  have hB := Nat.mul_pos hb hm
  have he (k : ℕ) : ((k+m:ℕ):ℝ)/↑(b*m:ℕ)*x = (k:ℝ)/↑(b*m:ℕ)*x + (x:ℝ)/b := by
    push_cast
    field_simp
    ring
  obtain ⟨en,ln,un⟩ := cell_bounds hB hn
  constructor
  · intro y hy
    obtain ⟨hy,hl⟩ := mem_sdiff.mp hy
    rw [mem_segment hB,he] at hy
    rw [mem_segment hB] at hl
    have hu := lt_of_not_ge (fun h => hl ⟨hy.1,by omega,h⟩)
    rw [mem_window hb hq]
    exact ⟨hy.1.trans en.symm,Nat.cast_le.mp (un.trans hu.le),
      hy.2.2.trans (add_le_add_right ln _)⟩
  intro y hy
  rw [mem_window hb hq] at hy
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · rw [mem_segment hB,he]
    exact ⟨hy.1.trans en,by omega,hy.2.2.trans (add_le_add_right un _)⟩
  intro hl
  rw [mem_segment hB] at hl
  exact (mem_sdiff.mp hn).2 ((mem_segment hB).mpr
    ⟨en,hl.2.1,(Nat.cast_le.mpr hy.2.1).trans hl.2.2⟩)

variable [NeZero q]

theorem strip_prime (hij : i ≤ j) (B : ℕ) (r : ZMod q) (h : ℕ) :
    Tendsto (fun x : ℕ => (∑ n ∈ strip q B i j x r, primeBit h n) * Real.log x / x)
      atTop (𝓝 (((j:ℝ)-i)/B * rate (r+(h:ZMod q)))) := by
  have ht := (segment_prime (by positivity : 0 ≤ (j:ℝ)/B) r h).sub
    (segment_prime (by positivity : 0 ≤ (i:ℝ)/B) r h)
  rw [sub_div,sub_mul]
  refine ht.congr (fun x => ?_)
  have hs : segment r ((i:ℝ)/B) x ⊆ segment r ((j:ℝ)/B) x :=
    segment_mono (by positivity) (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hij) (by positivity)) _ _
  rw [strip,sum_sdiff_eq_sub hs,sub_mul,sub_div]

omit [NeZero q] in
theorem choices_limit (hb : 0 < b) (hq : 0 < q) :
    Tendsto (fun x : ℕ => (choices q b x:ℝ)/x) atTop (𝓝 (1/(b:ℝ)/q)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hm := Nat.mul_pos hb hq
  rw [← div_mul_eq_div_div]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hl : (x:ℝ) / ↑(b*q:ℕ) ≤ (choices q b x:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hn : x ≤ choices q b x * (b*q) := by
      unfold choices
      nlinarith [Nat.div_add_mod x (b*q),Nat.mod_lt x hm]
    exact_mod_cast hn
  have hu : (choices q b x:ℝ) ≤ (x:ℝ) / ↑(b*q:ℕ) + 1 := by
    rw [choices,Nat.cast_add,Nat.cast_one]
    exact add_le_add_right Nat.cast_div_le _
  rw [Real.norm_eq_abs,show 1/((b:ℝ)*q) = ((x:ℝ)/↑(b*q:ℕ))/x by
    push_cast; field_simp,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < x)]
  exact div_le_div_of_nonneg_right (by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith)
    (by positivity)

end
end TupleTransfer
