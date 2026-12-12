import BitstringSieve.MixedComplement

/-!
Test the complement of each small whole prime-power block. Only a
prime-power cofactor can contribute to the two-block part of the score.
-/
open Finset
namespace BitstringSieve.Mixed.TwoBlock
open Complement
noncomputable section

def weight (b p : ℕ) : ℝ :=
  if ordProj[p] b < ordCompl[p] b then 2 * Real.log (ordProj[p] b : ℕ) / Real.log b else 0

def test (b p : ℕ) : ℝ := if (ordCompl[p] b).primeFactors.card = 1 then 1 else 0

theorem test_iff (b p : ℕ) : test b p = 1 ↔ IsPrimePow (ordCompl[p] b) := by
  simp [test, isPrimePow_iff_card_primeFactors_eq_one]

theorem test_eq {b p : ℕ} (hp : p ∈ b.primeFactors) :
    test b p = if b.primeFactors.card = 2 then 1 else 0 := by
  have he : (ordCompl[p] b).primeFactors = b.primeFactors.erase p := by
    rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
      Nat.support_factorization]
  simp only [test, he, card_erase_of_mem hp, show b.primeFactors.card - 1 = 1 ↔
    b.primeFactors.card = 2 by omega]

theorem other_eq {b p q : ℕ} (hne : p ≠ q) (hs : b.primeFactors = {p,q}) :
    ordCompl[p] b = ordProj[q] b := by
  have hp : p ∈ b.primeFactors := by simp [hs]
  obtain ⟨hp',_,hb⟩ := Nat.mem_primeFactors.mp hp
  have h : ∏ i ∈ b.primeFactors, ordProj[i] b = b := by
    simpa only [← Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hb
  rw [hs, prod_pair hne] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp'.pos _)
    ((Nat.ordProj_mul_ordCompl_eq_self b p).trans h.symm)

theorem log_block (b p : ℕ) : Real.log (ordProj[p] b : ℕ) = blockLog b p := by
  rw [Nat.cast_pow, Real.log_pow, blockLog]

theorem ordered {b p q : ℕ} (hne : p ≠ q) (hs : b.primeFactors = {p,q})
    (hlt : ordProj[p] b < ordProj[q] b) :
    score b = ∑ i ∈ b.primeFactors, weight b i := by
  have hp : p ∈ b.primeFactors := by simp [hs]
  have hpos : 0 < (ordProj[p] b : ℕ) := pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  have hx : 0 ≤ blockLog b p := by
    rw [← log_block]
    exact Real.log_nonneg (by exact_mod_cast hpos : (1:ℝ) ≤ (ordProj[p] b : ℕ))
  have hy : blockLog b p ≤ blockLog b q := by
    rw [← log_block, ← log_block]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hlt.le)
  rw [score, hs, two hne hx hy, sum_pair hne, weight, weight, other_eq hne hs,
    other_eq hne.symm (hs.trans (pair_comm _ _)), if_pos hlt, if_neg (not_lt.mpr hlt.le), log_block]
  ring

theorem pair_score {b : ℕ} (h : b.primeFactors.card = 2) :
    score b = ∑ p ∈ b.primeFactors, weight b p := by
  obtain ⟨p,q,hne,hs⟩ := card_eq_two.mp h
  have hp : p ∈ b.primeFactors := by simp [hs]
  obtain ⟨hp',hpdiv,hb⟩ := Nat.mem_primeFactors.mp hp
  have hdiff : ordProj[p] b ≠ ordProj[q] b := by
    rw [← other_eq hne hs]
    intro he
    exact Nat.not_dvd_ordCompl hp' hb (he ▸ Nat.dvd_ordProj_of_dvd hb hp' hpdiv)
  rcases lt_or_gt_of_ne hdiff with hl|hl
  · exact ordered hne hs hl
  · exact ordered hne.symm (hs.trans (pair_comm _ _)) hl

theorem split (b : ℕ) :
    (if b.primeFactors.card = 2 then score b else 0) =
      ∑ p ∈ b.primeFactors, weight b p * test b p := by
  by_cases h : b.primeFactors.card = 2
  · rw [if_pos h, pair_score h]
    exact sum_congr rfl fun p hp => by rw [test_eq hp, if_pos h, mul_one]
  rw [if_neg h]
  exact (sum_eq_zero fun p hp => by rw [test_eq hp, if_neg h, mul_zero]).symm

def actual (N h : ℕ) (α : ℝ) :=
  ∑ a ∈ trials N h α with (partner h a).primeFactors.card = 2, score (partner h a)

def weighted (N h : ℕ) (α : ℝ) (g : ℕ → ℕ → ℝ) :=
  ∑ a ∈ trials N h α, ∑ p ∈ (partner h a).primeFactors,
    weight (partner h a) p * g (partner h a) p

def density (S : ℝ) (b p : ℕ) : ℝ :=
  S * ((p : ℝ) - 1) / (((p : ℝ) - 2) * Real.log (ordCompl[p] b : ℕ))

/-- The measured cofactor discrepancy, centered on any proposed density. -/
def residual (N h : ℕ) (α : ℝ) (g : ℕ → ℕ → ℝ) :=
  weighted N h α (fun b p => test b p - g b p)

theorem identity (N h : ℕ) (α : ℝ) (g : ℕ → ℕ → ℝ) :
    actual N h α = weighted N h α g + residual N h α g := by
  rw [actual, sum_filter, residual, weighted, weighted, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [split, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

open Filter
open scoped Topology

/-- Only the model limit is an input. In the gap-two application g is
density S, the scale is S * R, and the proposed constant is 2 * log 2. -/
theorem limit_iff {h : ℕ} {α scale : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {c : ℝ}
    (hu : Tendsto (fun N => weighted N h (α N) g / scale N) atTop (𝓝 c)) :
    Tendsto (fun N => actual N h (α N) / scale N) atTop (𝓝 c) ↔
      Tendsto (fun N => residual N h (α N) g / scale N) atTop (𝓝 0) := by
  constructor
  · intro ha
    have hr := ha.sub hu
    rw [sub_self] at hr
    refine hr.congr' (Eventually.of_forall fun N => ?_)
    dsimp
    rw [identity N h (α N) g, add_div, add_sub_cancel_left]
  · intro hr
    have ha := hu.add hr
    rw [add_zero] at ha
    refine ha.congr' (Eventually.of_forall fun N => ?_)
    dsimp
    rw [identity N h (α N) g, add_div]

end
end BitstringSieve.Mixed.TwoBlock
