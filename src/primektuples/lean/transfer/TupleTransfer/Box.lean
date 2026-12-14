import TupleTransfer.Windows

/-!
# An anchored average with a fixed sieve cutoff

At each possible start, keep one prime condition and independently move
all the other offsets by nonnegative multiples of q up to x/b. Compare
the resulting average with two sums over fixed intervals. The limiting
bounds differ from the desired answer by factors (1 ± 1/m)^(k-1).
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

noncomputable section

def movingFactor (q b x : ℕ) (s : Finset ℕ) (h : ℕ) :=
  (∑ y ∈ s, primeBit h y) * Real.log x / choices q b x

def score (H : Finset ℕ) (a q b x n : ℕ) (s : Finset ℕ) :=
  primeBit a n * Real.log x / x * ∏ h ∈ H.erase a, movingFactor q b x s h

def box (H : Finset ℕ) (a q b x : ℕ) :=
  ∑ n ∈ range (x+1), score H a q b x n (window q b x n)

variable {a q b m : ℕ} {H : Finset ℕ}

theorem score_mono (H : Finset ℕ) (a q b x n : ℕ) {s t : Finset ℕ} (hst : s ⊆ t) :
    score H a q b x n s ≤ score H a q b x n t := by
  have hp (h y : ℕ) : 0 ≤ primeBit h y := by unfold primeBit; split <;> norm_num
  have hl : 0 ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos x with hx|hx
    · simp [hx]
    exact Real.log_nonneg (by exact_mod_cast hx)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (hp _ _) hl) (by positivity))
  apply Finset.prod_le_prod
  · intro h _
    exact div_nonneg (mul_nonneg (sum_nonneg (fun _ _ => hp _ _)) hl) (by positivity)
  intro h _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => hp _ _)) hl) (by positivity)

variable [NeZero q]

def envelope (H : Finset ℕ) (a q b m : ℕ) [NeZero q] (lo hi : ℕ → ℕ) (x : ℕ) :=
  ∑ i ∈ range (b*m), ∑ r : ZMod q, ∑ n ∈ cell q (b*m) i x r,
    score H a q b x n (strip q (b*m) (lo i) (hi i) x r)

theorem box_bounds (H : Finset ℕ) (a q : ℕ) [NeZero q] (hb : 0 < b) (hm : 0 < m) (x : ℕ) :
    envelope H a q b m (fun i => i+1) (fun i => i+m) x ≤ box H a q b x ∧
    box H a q b x ≤ envelope H a q b m id (fun i => i+1+m) x := by
  rw [box,← cells_sum q (Nat.mul_pos hb hm)]
  constructor
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ hn =>
      score_mono _ _ _ _ _ _ (window_sandwich hb hm (NeZero.pos q) hn).1
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ hn =>
    score_mono _ _ _ _ _ _ (window_sandwich hb hm (NeZero.pos q) hn).2

theorem strip_factor (hb : 0 < b) (hm : 0 < m) {i j : ℕ} (hij : i ≤ j)
    (r : ZMod q) (h : ℕ) {c : ℝ} (hc : ((j:ℝ)-i)/m = c) :
    Tendsto (fun x => movingFactor q b x (strip q (b*m) i j x r) h)
      atTop (𝓝 (c * ((q:ℝ) * rate (r+(h:ZMod q))))) := by
  have hq := NeZero.pos q
  have ht := (strip_prime hij (b*m) r h).div (choices_limit hb hq) (by positivity)
  have he (v : ℝ) : ((j:ℝ)-i)/↑(b*m:ℕ)*v / (1/(b:ℝ)/q) = c*(q*v) := by
    rw [← hc,Nat.cast_mul]
    field_simp
    ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Pi.div_apply,movingFactor,div_div_div_cancel_right₀ (by positivity : (x:ℝ) ≠ 0)]

theorem envelope_cell (ha : a ∈ H) (hb : 0 < b) (hm : 0 < m)
    (i : ℕ) (r : ZMod q) {l u : ℕ} (hlu : l ≤ u) {c : ℝ} (hc : ((u:ℝ)-l)/m = c) :
    Tendsto (fun x => ∑ n ∈ cell q (b*m) i x r,
      score H a q b x n (strip q (b*m) l u x r)) atTop
      (𝓝 (c^(H.card-1) * (1/↑(b*m:ℕ)/(q:ℝ) * ∏ h ∈ H, (q:ℝ) * rate (r+(h:ZMod q))))) := by
  have ht := (cell_prime (b*m) i r a).mul
    (tendsto_finset_prod (H.erase a) fun h _ => strip_factor hb hm hlu r h hc)
  have hq := NeZero.pos q
  rw [prod_mul_distrib,prod_const,card_erase_of_mem ha] at ht
  rw [← mul_prod_erase H (fun h : ℕ => (q:ℝ) * rate (r+(h:ZMod q))) ha]
  convert ht using 2
  · simp only [Pi.mul_apply,score,← sum_mul,← sum_div]
  · field_simp
    ring

local instance (z : ℕ) : NeZero (primorial z) := ⟨(primorial_pos z).ne'⟩

theorem envelope_limit (ha : a ∈ H) (z : ℕ) (hb : 0 < b) (hm : 0 < m)
    {lo hi : ℕ → ℕ} (hl : ∀ i, lo i ≤ hi i) {c : ℝ}
    (hc : ∀ i, ((hi i:ℝ)-lo i)/m = c) :
    Tendsto (envelope H a (primorial z) b m lo hi) atTop
      (𝓝 (c^(H.card-1) * singularPartial H z)) := by
  have ht := tendsto_finset_sum (range (b*m)) fun i _ =>
    tendsto_finset_sum (univ : Finset (ZMod (primorial z))) fun r _ =>
      envelope_cell ha hb hm i r (hl i) (hc i)
  have hs := tendsto_nhds_unique (baseline_fixed H z (Nat.mul_pos hb hm))
    (tendsto_finset_sum (range (b*m)) fun i _ =>
      tendsto_finset_sum (univ : Finset (ZMod (primorial z))) fun r _ =>
        independent_limit H (Nat.mul_pos hb hm) i r)
  rw [hs]
  simp only [mul_sum]
  exact ht

theorem box_fixed (ha : a ∈ H) (z : ℕ) (hb : 0 < b) :
    Tendsto (box H a (primorial z) b) atTop (𝓝 (singularPartial H z)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have h₁ := (((tendsto_const_nhds (x := (1:ℝ))).sub ht).pow (H.card-1)).mul_const
    (singularPartial H z)
  have h₂ := (((tendsto_const_nhds (x := (1:ℝ))).add ht).pow (H.card-1)).mul_const
    (singularPartial H z)
  simp only [sub_zero,add_zero,one_pow,one_mul] at h₁ h₂
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨m,hm,hdm⟩ := ((eventually_gt_atTop 0).and (h₁.eventually_const_lt hd)).exists
    have hc (i : ℕ) : (↑(i+m:ℕ)-(↑(i+1:ℕ):ℝ))/m = 1-1/(m:ℝ) := by
      push_cast
      field_simp
    have hl := envelope_limit ha z hb hm (lo := fun i => i+1) (hi := fun i => i+m)
      (by intro i; dsimp; omega) hc
    filter_upwards [hl.eventually_const_lt hdm] with x hx
    exact hx.trans_le (box_bounds H a (primorial z) hb hm x).1
  intro d hd
  obtain ⟨m,hm,hdm⟩ := ((eventually_gt_atTop 0).and (h₂.eventually_lt_const hd)).exists
  have hc (i : ℕ) : (↑(i+1+m:ℕ)-(i:ℝ))/m = 1+1/(m:ℝ) := by
    push_cast
    field_simp
    ring
  have hu := envelope_limit ha z hb hm (lo := id) (hi := fun i => i+1+m)
    (by intro i; dsimp; omega) hc
  filter_upwards [hu.eventually_lt_const hdm] with x hx
  exact lt_of_le_of_lt (box_bounds H a (primorial z) hb hm x).2 hx

end
end TupleTransfer
