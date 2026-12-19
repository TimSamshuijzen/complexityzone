import ExplicitCutoff.Slices

/-!
# Common error estimates for baseline cells and moving windows
-/

open Filter Topology Finset BitstringSieve Real
open scoped Classical

namespace TupleTransfer.Explicit
noncomputable section

variable {x z N q l u b i n : ℕ} {t : ℝ} [NeZero q]

structure Regular (x b : ℕ) (t : ℝ) (r : ZMod q) (S : Finset ℕ) : Prop where
  size : |(S.card:ℝ) - x / (b:ℝ) / q| ≤ 4
  primes : ∀ j : ℕ, (j:ℝ) ≤ t →
    |(∑ y ∈ S, primeBit j y)*log x - x / (b:ℝ) * rate (r+(j:ZMod q))| ≤ 6*(x/t^18)

theorem regular_slice (R : Room x z t) (h : Ready x) (hq : (q:ℝ) ≤ t)
    (hlu : l ≤ u) (hu : (u:ℝ) ≤ 3*x) (r : ZMod q)
    (hw : |((u:ℝ)-l) - x/(b:ℝ)| ≤ 2) : Regular x b t r (slice r l u) := by
  have he : 1 ≤ (x:ℝ)/t^18 := R.to_one.trans R.unit
  constructor
  · apply (abs_sub_le _ (((u:ℝ)-l)/q) _).trans
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    linarith only [slice_size r hlu,(div_le_self (abs_nonneg _) hq1).trans hw]
  intro j hj
  let v := rate (r+(j:ZMod q))
  apply (abs_sub_le _ (((u:ℝ)-l)*v) _).trans
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ v from (rate_bounds _).1)]
  have he' := (mul_le_of_le_one_right (abs_nonneg _) (show v ≤ 1 from
    (rate_bounds _).2)).trans hw
  unfold v at *
  linarith only [slice_estimate R h hq hlu hu r hj,he,he']

private theorem edge_bound (i x : ℕ) (hb : 0 < b) :
    i/(b:ℝ)*x ≤ edge (i/(b:ℝ)) x ∧
    (edge (i/(b:ℝ)) x:ℝ) ≤ i/(b:ℝ)*x+1 := by
  by_cases hi : i = 0
  · simp [hi,edge]
  rw [edge,if_neg (by positivity),Nat.cast_add,Nat.cast_one]
  have h := Nat.floor_le (show 0 ≤ i/(b:ℝ)*x by positivity)
  exact ⟨(Nat.lt_floor_add_one _).le,by linarith⟩

theorem regular_cell (R : Room x z t) (h : Ready x) (hq : (q:ℝ) ≤ t)
    (hb : 0 < b) (hi : i ∈ range b) (r : ZMod q) :
    Regular x b t r (cell q b i x r) := by
  have hx : (1:ℝ) ≤ x := R.to_one.trans R.lt_x
  have hl := edge_bound i x hb
  have hu := edge_bound (i+1) x hb
  have hm : edge (i/(b:ℝ)) x ≤ edge (((i+1:ℕ):ℝ)/b) x := by
    by_cases hz : i = 0
    · simp [hz,edge]
    rw [edge,edge,if_neg (by positivity),if_neg (by positivity)]
    gcongr
    omega
  apply regular_slice R h hq hm _ r
  · rw [abs_le]
    push_cast at hl hu ⊢
    constructor <;> linarith [hl.1,hl.2,hu.1,hu.2,
      show ((i:ℝ)+1)/b*x = i/(b:ℝ)*x+x/b by ring]
  · have hh : ((i+1:ℕ):ℝ) / b ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast mem_range.mp hi)
    linarith [hu.2,mul_le_of_le_one_left (Nat.cast_nonneg x) hh]

theorem window_slice (q b x n : ℕ) [NeZero q] :
    window q b x n = slice (n:ZMod q) n (n+x/b+1) := by
  have hq := NeZero.pos q
  apply Finset.ext
  intro y
  rw [slice,Finset.mem_sdiff,block,block,Finset.mem_filter,Finset.mem_filter]
  simp only [window,choices,← Nat.div_div_eq_div_mul,mem_image,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [Nat.le_div_iff_mul_le hq,mul_comm] at hj
    exact ⟨⟨by omega,by simp⟩,fun h => by omega⟩
  rintro ⟨⟨hy,he⟩,hn⟩
  have hny : n ≤ y := le_of_not_gt fun h => hn ⟨h,he⟩
  have hm : n ≡ y [MOD q] := by rw [← ZMod.natCast_eq_natCast_iff,he]
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hny).mp hm
  refine ⟨j,(Nat.le_div_iff_mul_le hq).mpr ?_,by omega⟩
  rw [mul_comm]
  omega

theorem regular_window (R : Room x z t) (h : Ready x) (hq : (q:ℝ) ≤ t)
    (hb : 0 < b) (hn : n ≤ x) :
    Regular x b t (n:ZMod q) (window q b x n) := by
  rw [window_slice]
  have hx : (1:ℝ) ≤ x := R.to_one.trans R.lt_x
  have hu : (↑(x/b:ℕ):ℝ) ≤ (x:ℝ)/b := Nat.cast_div_le
  have hl : (x:ℝ)/b < ↑(x/b:ℕ)+1 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast (Nat.lt_mul_div_succ x hb).trans_eq (mul_comm _ _)
  apply regular_slice R h hq (Nat.le_succ_of_le (Nat.le_add_right n (x/b)))
  · push_cast
    linarith [Nat.cast_le (α := ℝ) |>.mpr hn,Nat.cast_le (α := ℝ) |>.mpr (Nat.div_le_self x b)]
  · push_cast
    rw [abs_le]
    constructor <;> linarith

end
end TupleTransfer.Explicit
