import TupleTransfer.CollisionPrimes

/-!
# Explicit tests for pairs and obstructions to finiteness

For u = floor(x^(1/5)) the limiting cost is log(25/4) < 2.
In particular the required bounds may grow unboundedly in x.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

theorem pair_cost (ha : Admissible H) (hk : H.card = 2) : logCost H (1/5) < 2 := by
  have he : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  rw [logCost,he,mul_div_cancel_right₀ _ (prediction_pos ha).ne',
    show (25:ℝ)/4 = (2 * (5/4))^2 by norm_num,log_pow,log_mul
      (by norm_num : (2:ℝ) ≠ 0) (by norm_num),Nat.cast_ofNat]
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)]

theorem pair_full_count (ha : Admissible H) (hk : H.card = 2) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x in atTop, fullEnergy H fifth x ≤ (1/50) * log x ^ 2 →
      C * fullBuffer fifth x < tupleCount H x :=
  full_count (pair_start ha hk) (by linarith [pair_cost ha hk]) C hC

theorem pairs_of_full (ha : Admissible H) (hk : H.card = 2)
    (he : ∃ᶠ x in atTop, fullEnergy H fifth x ≤ (1/50) * log x ^ 2) :
    InfinitelyManyPrimeTuples H :=
  of_full (pair_start ha hk) (by linarith [pair_cost ha hk]) he

theorem pairs_of_near (ha : Admissible H) (hk : H.card = 2)
    (he : ∃ᶠ x in atTop, nearEnergy H fifth x ≤ (1/8) * log (log x) ^ 2) :
    InfinitelyManyPrimeTuples H :=
  of_near (pair_start ha hk) (by linarith [pair_cost ha hk]) he

theorem twins_of_collisions
    (he : ∃ᶠ x in atTop, nearEnergy {0,2} fifth x ≤ (1/8) * log (log x) ^ 2) :
    InfinitelyManyPrimeTuples {0,2} :=
  pairs_of_near twins_admissible (by decide) he

theorem obstruction (ha : Admissible H) (hk : H.card = 2) (hf : ¬InfinitelyManyPrimeTuples H) :
    ∀ᶠ x : ℕ in atTop, (1/50) * log x ^ 2 < fullEnergy H fifth x ∧
      (1/8) * log (log x) ^ 2 < nearEnergy H fifth x := by
  have h₁ := mt (pairs_of_full ha hk) hf
  have h₂ := mt (pairs_of_near ha hk) hf
  rw [not_frequently] at h₁ h₂
  exact (h₁.and h₂).mono fun _ hh => ⟨not_le.mp hh.1,not_le.mp hh.2⟩

theorem tuples_of_near_collisions (ha : Admissible H) (hd : 0 < H.card)
    (hc : logCost H (initialPower H) * c < (1/2)^2)
    (he : ∃ᶠ x in atTop, nearEnergy H (early H) x ≤ c * log (log x) ^ 2) :
    InfinitelyManyPrimeTuples H :=
  of_near (general_start ha hd) hc he

end
end TupleTransfer.Lower.Collision
