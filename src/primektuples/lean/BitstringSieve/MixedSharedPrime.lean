import BitstringSieve.MixedAlignment

/-!
Two distinct cofactors in a row of the mixed-pair problem. The
forbidden residues of n and n+d are two translates of the same
two-element set. See SHARED_PRIME.md for the analytic estimates.
-/
open Finset Filter
open scoped Topology
namespace BitstringSieve.Mixed.SharedPrime
noncomputable section

section Residues
variable {F : Type*} [Field F] [DecidableEq F]

def forbidden (u d : F) : Finset F := {0, u, -d, u-d}

/-- The two pairs of forms have the indicated four possible roots. -/
theorem forms (n p h d : F) (hp : p ≠ 0) :
    n ∈ forbidden (-h/p) d ↔
      n = 0 ∨ p*n+h = 0 ∨ n+d = 0 ∨ p*(n+d)+h = 0 := by
  simp only [forbidden, mem_insert, mem_singleton]
  rw [eq_div_iff hp, eq_sub_iff_add_eq, eq_div_iff hp,
    eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero,
    mul_comm n p, mul_comm (n+d) p]

/-- At odd primes other than the row prime exactly one collision
is possible at either signed cross displacement. -/
theorem forbidden_card {u : F} (hu : u ≠ 0) (hne : u ≠ -u) (d : F) :
    (forbidden u d).card =
      if d = 0 then 2 else if d = u ∨ d = -u then 3 else 4 := by
  by_cases hd : d = 0
  · subst d
    simp [forbidden, hu, Ne.symm hu]
  have h₁ : u ≠ u-d := by
    intro he
    exact hd (sub_eq_self.mp he.symm)
  have h₂ : -d ≠ u-d := by
    intro he
    apply hu
    linear_combination -he
  have h₃ : (0 : F) ≠ -d := by simp [hd]
  by_cases h : d = u
  · subst d
    simp [forbidden, hu, hne, Ne.symm hu, Ne.symm hne]
  have h₄ : (0 : F) ≠ u-d := Ne.symm (sub_ne_zero.mpr (Ne.symm h))
  by_cases hh : d = -u
  · have hh' : -d = u := by rw [hh, neg_neg]
    have h₀ : (0 : F) ∉ ({u, u-d} : Finset F) := by simp [Ne.symm hu, h₄]
    rw [forbidden, hh', insert_idem, card_insert_of_not_mem h₀, card_pair h₁]
    simp [hh, hu]
  have h₅ : u ≠ -d := by
    intro he
    exact hh (by rw [he, neg_neg])
  have h₀ : (0 : F) ∉ ({u, -d, u-d} : Finset F) := by simp [Ne.symm hu, hd, h₄]
  have h₆ : u ∉ ({-d, u-d} : Finset F) := by simp [h₁, h₅]
  rw [forbidden, card_insert_of_not_mem h₀, card_insert_of_not_mem h₆, card_pair h₂]
  simp [hd, h, hh]

end Residues

/-- Ratio of joint local survival to the square of single survival. -/
def ratio (r roots : ℝ) : ℝ := r * (r-roots) / (r-2)^2

/-- Separate the contributions of divisors of d and pd ± 2. -/
theorem split_factors {r : ℝ} (hr : 4 < r) :
    ratio r 2 = ratio r 4 * (1+2/(r-4)) ∧
    ratio r 3 = ratio r 4 * (1+1/(r-4)) := by
  have ha : r-4 ≠ 0 := by linarith
  have hb : r-2 ≠ 0 := by linarith
  unfold ratio
  constructor <;> field_simp <;> ring

/-- Average over nonzero displacements at an odd prime above 3. -/
theorem units {r : ℝ} (hr : 4 < r) :
    (2 * ratio r 3 + (r-3) * ratio r 4) / (r-1) =
      1 - 2/((r-1)*(r-2)) ∧
    ratio r 2 = (1 - 2/((r-1)*(r-2))) * (1 + 2/(r-3)) := by
  have ha : r-1 ≠ 0 := by linarith
  have hb : r-2 ≠ 0 := by linarith
  have hc : r-3 ≠ 0 := by linarith
  unfold ratio
  constructor <;> field_simp <;> ring

theorem mean_one {r : ℝ} (hr : 2 < r) :
    (ratio r 2 + 2 * ratio r 3 + (r-3)*ratio r 4)/r = 1 := by
  have ha : r ≠ 0 := by linarith
  have hb : r-2 ≠ 0 := by linarith
  unfold ratio
  field_simp
  ring

/-- The factor left after extracting the square of the zeta function. -/
theorem residue_factor {r : ℝ} (hr : 4 < r) :
    (1-2/((r-1)*(r-2))) * (1+2/(r-3)) * (1-1/r)^2 *
      (1-1/(r-1)^2) = 1 := by
  have ha : r ≠ 0 := by linarith
  have hb : r-1 ≠ 0 := by linarith
  have hc : r-2 ≠ 0 := by linarith
  have hd : r-3 ≠ 0 := by linarith
  field_simp
  ring

/-- Finite triangular average on the multiples of a. When H/a
is an integer its last summand is zero. -/
theorem triangular (H a : ℝ) (hH : H ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    2 * (∑ j ∈ range n, (1 - a * (j+1 : ℝ)/H)) =
      H/a - 1 + a/H * (H/a-n) * (1-(H/a-n)) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero]
    field_simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    field_simp
    ring

/-- A congruence between reciprocal sums becomes a divisor equation. -/
theorem energy_factor (s t x y k m : ℤ)
    (h : s*x*y - t*(x+y) = k*m) :
    (s*x-t)*(s*y-t) = t^2 + s*k*m := by
  linear_combination s*h

/-- Sum of pair weights over distinct ordered indices. -/
theorem pair_square {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j) =
      (∑ i ∈ S, w i)^2 - ∑ i ∈ S, (w i)^2 := by
  rw [sq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, ← sum_erase_add _ _ hi, sq, add_sub_cancel_right]

/-- Subtracting the local prediction leaves the linear correction
using the observed count. -/
theorem centered (N W A : ℝ) (hw : 0 < W) :
    (N-W)^2 / W = N/W + (A/W-W) + ((N*(N-1)-A)/W-2*(N-W)) := by
  field_simp
  ring

/-- Center both endpoints at their individual predicted weights. -/
theorem center_pair (a b x y K : ℝ) :
    (a-x)*(b-y) - (K-1)*x*y =
    a*b - K*x*y - (a-x)*y - x*(b-y) := by ring

/-- Summing the centered products on distinct indices leaves the
full variance minus its self-pairs, with the local correction. -/
theorem center_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w z : ι → ℝ) (K : ι → ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, (z i*z j - (K i j-1)*w i*w j)) =
      (∑ i ∈ S, z i)^2 - (∑ i ∈ S, (z i)^2) -
      ((∑ i ∈ S, ∑ j ∈ S.erase i, K i j*w i*w j) -
       ((∑ i ∈ S, w i)^2 - ∑ i ∈ S, (w i)^2)) := by
  simp_rw [sub_mul, one_mul, sum_sub_distrib]
  rw [pair_square S z, pair_square S w]

/-- A sparse collection of gaps has small total local mass when
the second moment of the local ratios is bounded. -/
theorem sparse {ι : Type*} (S T : Finset ι) (h : T ⊆ S) (K : ι → ℝ) :
    (∑ d ∈ T, K d)^2 ≤ (T.card : ℝ) * ∑ d ∈ S, (K d)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg (K i))) (by positivity))
  simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) K

/-- The model and diagonal are negligible on the scale of the
mixed count. Their sum need not be negligible per row. -/
theorem variance_iff (V D B R : ℕ → ℝ) (h : ∀ i, V i = D i + B i + R i)
    (hd : Tendsto D atTop (𝓝 0)) (hb : Tendsto B atTop (𝓝 0)) :
    Tendsto V atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0) := by
  have hdb := hd.add hb
  rw [add_zero] at hdb
  constructor
  · intro hv
    have e := hv.sub hdb
    simpa [funext h] using e
  · intro hr
    simpa [funext h] using hdb.add hr

end
end BitstringSieve.Mixed.SharedPrime
