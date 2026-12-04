import BitstringSieve.Legendre

/-!
# Two tests for an argument about the window

The paper argues that the window between `p_n²` and `p_{n+1}²` must contain candidate
tuples, because the expected number tends to infinity and the bitstring is symmetric and
uniform.  This file has two proved facts that every such argument must be checked against.

1. **The bitstring `S_{p_n}` itself has an empty stretch with a large expected number.**
   No candidate tuple of `S_{p_n}` starts in `[2, p_{n+1} - w)`, where `w` is the width of
   the pattern (`intervalCount_before_next_prime`).  The expected number of candidate tuples
   in that stretch tends to infinity (`expected_before_next_prime_tendsto`).  The stretch
   has length about `p_n`.  The window of the paper has length `4 · p_n + 4` or more (from
   `n = 2` on).  So an
   argument that uses only "the expected number tends to infinity", symmetry and uniformity
   proves a false statement about this stretch.

2. **A symmetric and periodic pattern can have an empty window and a large mean**
   (`arbitrarily_large_mean_with_empty_window`).  This is a countermodel to the inference,
   not to the conjecture.  It is taken from the earlier audit `PrimorialAudit.lean` (removed
   from the repository on 4 December 2026; it is in the git history, commit `64f4f61`).

Together with `longWindow_ratio_tendsto` this locates the window of the paper: a stretch of
length about `p_n` can be empty, stretches that are `(k + 2)^n` times as long as the window
are representative at every position, and the window of the paper is in between.

Everything in this file is proved.
-/

open scoped BigOperators Topology
open Filter

namespace BitstringSieve

/-! ### Test 1: the empty stretch before `p_{n+1}` -/

/-- In `S_{p_n}` no candidate tuple starts at `a ≥ 2` when its last member is below
`p_{n+1}`: every number from 2 to `p_{n+1} - 1` has a prime factor `≤ p_n`. -/
theorem not_candidate_before_next_prime {H : Finset ℕ} (hH : H.Nonempty) {n a : ℕ}
    (h2 : 2 ≤ a) (hlt : a + width H < prm (n + 1)) :
    ¬Candidate (primorial (prm n)) H a := by
  obtain ⟨h, hh⟩ := hH
  intro hc
  have := le_width hh
  exact not_coprime_primorial_of_lt (by omega) (by omega) (hc h hh)

/-- **The empty stretch.**  No candidate tuple of `S_{p_n}` starts in
`[2, p_{n+1} - w)`. -/
theorem intervalCount_before_next_prime {H : Finset ℕ} (hH : H.Nonempty) (n : ℕ) :
    intervalCount H n 2 (prm (n + 1) - width H - 2) = 0 := by
  rw [intervalCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha
  rw [Finset.mem_Ico] at ha
  exact not_candidate_before_next_prime hH ha.1 (by omega)

/-- **Its expected number tends to infinity.**  The length of the empty stretch times the
density of candidate tuples in `S_{p_n}` tends to infinity, for every admissible pattern. -/
theorem expected_before_next_prime_tendsto {H : Finset ℕ} (hadm : Admissible H) :
    Tendsto (fun n : ℕ => ((prm (n + 1) - width H - 2 : ℕ) : ℝ) * rho H (prm n))
      atTop atTop := by
  have h := ((tendsto_mul_rho hadm).comp prm_strictMono.tendsto_atTop).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop (2 * width H + 2)] with n hn
  show (1 / 2 : ℝ) * ((prm n : ℝ) * rho H (prm n)) ≤
    ((prm (n + 1) - width H - 2 : ℕ) : ℝ) * rho H (prm n)
  have h1 := lt_prm n
  have h2 := prm_lt_succ n
  have hnat : prm n ≤ 2 * (prm (n + 1) - width H - 2) := by omega
  have hreal : (prm n : ℝ) ≤ 2 * ((prm (n + 1) - width H - 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hρ := rho_nonneg H (prm n)
  nlinarith [mul_le_mul_of_nonneg_right hreal hρ]

/-- **The ratio of the actual to the expected number is 0 on the empty stretch, for every
`n`.**  Compare `longWindow_ratio_tendsto`, where the ratio tends to 1. -/
theorem ratio_before_next_prime {H : Finset ℕ} (hH : H.Nonempty) (n : ℕ) :
    (intervalCount H n 2 (prm (n + 1) - width H - 2) : ℝ) /
      (((prm (n + 1) - width H - 2 : ℕ) : ℝ) * rho H (prm n)) = 0 := by
  rw [intervalCount_before_next_prime hH n]
  simp

/-! ### Test 2: a symmetric pattern with an empty window -/

/-- A simple symmetric mask: the positions `L` to `3L` of a period of length `4L`. -/
def symmetricMask (L : ℕ) : Finset ℕ := Finset.Icc L (3 * L)

theorem symmetricMask_card (L : ℕ) : (symmetricMask L).card = 2 * L + 1 := by
  simp [symmetricMask, Nat.card_Icc]
  omega

/-- The mask is symmetric in the middle of its period. -/
theorem symmetricMask_reflection {L : ℕ} (hL : 0 < L) (i : ℕ) :
    i ∈ symmetricMask L ↔ 4 * L - i ∈ symmetricMask L := by
  simp only [symmetricMask, Finset.mem_Icc]
  omega

/-- The window `[0, L)` contains no position of the mask. -/
theorem symmetricMask_empty_prefix (L : ℕ) :
    Disjoint (Finset.range L) (symmetricMask L) := by
  apply Finset.disjoint_left.mpr
  intro i hi hm
  have hi' := Finset.mem_range.mp hi
  have hm' := (Finset.mem_Icc.mp hm).1
  omega

/-- **Symmetry and a large mean do not fill a window.**  For every bound `B` there is a
symmetric pattern with period `4L` and an empty window of length `L`, although the mean
number of 1s in a window of that length is more than `B`.  (The last inequality but one is
`B < L · (number of 1s) / (period)` with the denominator cleared.) -/
theorem arbitrarily_large_mean_with_empty_window (B : ℕ) :
    ∃ L : ℕ, 0 < L ∧
      symmetricMask L ⊆ Finset.range (4 * L) ∧
      Disjoint (Finset.range L) (symmetricMask L) ∧
      B * (4 * L) < L * (symmetricMask L).card ∧
      (∀ i : ℕ, i ∈ symmetricMask L ↔ 4 * L - i ∈ symmetricMask L) := by
  refine ⟨2 * B + 2, by omega, ?_, symmetricMask_empty_prefix _, ?_, ?_⟩
  · intro i hi
    have := (Finset.mem_Icc.mp hi).2
    apply Finset.mem_range.mpr
    omega
  · rw [symmetricMask_card]
    nlinarith
  · exact symmetricMask_reflection (by omega)

end BitstringSieve
