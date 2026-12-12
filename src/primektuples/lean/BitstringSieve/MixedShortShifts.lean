import BitstringSieve.MixedDeterminant

/-!
Switch the order of summation in a family of shifted tests, then
isolate the part at one gap lost by averaging within disjoint cells.
See SHORT_SHIFTS.md for the analytic hypotheses.
-/
open Finset Filter
open scoped Topology
namespace BitstringSieve.Mixed.ShortShifts
noncomputable section

/-- Average hit count at a partner b. The output map can send discarded
partners to a dummy point where the test is zero. -/
def profile (A T : Finset ℕ) (out : ℕ → ℕ → ℕ) (b : ℕ) : ℝ :=
  (T.card : ℝ)⁻¹ * ∑ l ∈ T, ∑ a ∈ A, if out l a = b then (1 : ℝ) else 0

theorem exchange (A T U : Finset ℕ) (out : ℕ → ℕ → ℕ) (G : ℕ → ℝ)
    (hu : ∀ l ∈ T, ∀ a ∈ A, out l a ∈ U) :
    (T.card : ℝ)⁻¹ * (∑ l ∈ T, ∑ a ∈ A, G (out l a)) =
      ∑ b ∈ U, profile A T out b * G b := by
  simp_rw [profile, mul_assoc, sum_mul]
  rw [← mul_sum, sum_comm (s := U)]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm (s := U)]
  refine sum_congr rfl fun a ha => ?_
  simp [ite_mul, hu l hl a ha]

/-- A single squared error controls every test, including one chosen
after observing all the hits. -/
theorem transfer (A T U : Finset ℕ) (out : ℕ → ℕ → ℕ) (G m : ℕ → ℝ)
    (hu : ∀ l ∈ T, ∀ a ∈ A, out l a ∈ U) :
    ((T.card : ℝ)⁻¹ * (∑ l ∈ T, ∑ a ∈ A, G (out l a)) -
      ∑ b ∈ U, m b * G b)^2 ≤
        (∑ b ∈ U, (profile A T out b - m b)^2) * ∑ b ∈ U, (G b)^2 := by
  rw [exchange A T U out G hu, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

def avg (s : Finset ℕ) (F : ℕ → ℝ) : ℝ := (∑ b ∈ s, F b) / s.card

theorem card_avg (s : Finset ℕ) (F : ℕ → ℝ) :
    (s.card : ℝ) * avg s F = ∑ b ∈ s, F b := by
  by_cases h : s = ∅
  · simp [h]
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  unfold avg
  field_simp

/-- Unnormalized within-cell covariance. -/
def cov (s : Finset ℕ) (F G : ℕ → ℝ) : ℝ :=
  ∑ b ∈ s, (F b - avg s F) * (G b - avg s G)

def baseline (cells : Finset (Finset ℕ)) (F G : ℕ → ℝ) : ℝ :=
  ∑ s ∈ cells, (s.card : ℝ) * avg s F * avg s G

theorem cell (s : Finset ℕ) (F G : ℕ → ℝ) :
    ∑ b ∈ s, F b * G b = cov s F G + (s.card : ℝ) * avg s F * avg s G := by
  unfold cov
  simp_rw [sub_mul, mul_sub, sum_sub_distrib]
  rw [← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, ← card_avg s F, ← card_avg s G]
  ring

theorem decompose (cells : Finset (Finset ℕ)) (F G : ℕ → ℝ)
    (hd : (cells : Set (Finset ℕ)).PairwiseDisjoint id) :
    ∑ b ∈ cells.biUnion id, F b * G b =
      (∑ s ∈ cells, cov s F G) + baseline cells F G := by
  rw [sum_biUnion hd, baseline, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => cell s F G

/-- If the empirical baseline has the predicted limit, the original
fixed-gap limit is equivalent to cancellation within cells. -/
theorem limit_iff (cells : ℕ → Finset (Finset ℕ)) (F G : ℕ → ℕ → ℝ)
    (Z : ℕ → ℝ) {c : ℝ}
    (hd : ∀ n, (cells n : Set (Finset ℕ)).PairwiseDisjoint id)
    (hb : Tendsto (fun n => baseline (cells n) (F n) (G n) / Z n) atTop (𝓝 c)) :
    Tendsto (fun n => (∑ b ∈ (cells n).biUnion id, F n b * G n b) / Z n)
        atTop (𝓝 c) ↔
      Tendsto (fun n => (∑ s ∈ cells n, cov s (F n) (G n)) / Z n)
        atTop (𝓝 0) := by
  simp_rw [fun n => decompose (cells n) (F n) (G n) (hd n), add_div]
  constructor
  · intro h
    simpa using h.sub hb
  · intro h
    simpa using h.add hb

/-- Equivalently, test pairs of partners in the same cell. The
identity also holds for empty cells. -/
theorem differences (s : Finset ℕ) (F G : ℕ → ℝ) :
    (∑ b ∈ s, ∑ t ∈ s, (F b - F t) * (G b - G t)) =
      2 * (s.card : ℝ) * cov s F G := by
  have he (b : ℕ) :
      ∑ t ∈ s, (F b - F t) * (G b - G t) =
        (s.card : ℝ) * (F b * G b) - F b * (∑ t ∈ s, G t) -
        (∑ t ∈ s, F t) * G b + ∑ t ∈ s, F t * G t := by
    simp_rw [sub_mul, mul_sub, sum_sub_distrib]
    rw [sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib]
  rw [← mul_sum, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, cell s F G,
    ← card_avg s F, ← card_avg s G]
  ring

/-- Two partitions of the same domain remove the unknown count
exactly, even when their interval boundaries differ. -/
theorem cov_sub_cov (C D : Finset (Finset ℕ)) (F G : ℕ → ℝ)
    (hc : (C : Set (Finset ℕ)).PairwiseDisjoint id)
    (hd : (D : Set (Finset ℕ)).PairwiseDisjoint id)
    (hu : C.biUnion id = D.biUnion id) :
    (∑ s ∈ D, cov s F G) - (∑ s ∈ C, cov s F G) =
      baseline C F G - baseline D F G := by
  have he := decompose C F G hc
  rw [hu, decompose D F G hd] at he
  linarith only [he]

/-- Adding a prime p multiplies the singular factor by 1 - 1/(p-1)^2
and increases the block term by the contribution u divided by p-2. -/
theorem prime_step (p a b u : ℝ) (hp : 2 < p) :
    a * b - a * (1 - 1 / (p-1)^2) * (b + u / (p-2)) =
      a / (p-1)^2 * (b - p*u) := by
  have h₁ : p-1 ≠ 0 := by linarith
  have h₂ : p-2 ≠ 0 := by linarith
  field_simp
  ring

end
end BitstringSieve.Mixed.ShortShifts
