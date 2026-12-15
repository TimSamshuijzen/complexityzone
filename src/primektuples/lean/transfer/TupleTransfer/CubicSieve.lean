import TupleTransfer.SieveMoments

/-!
# A cubic lower bound from three intersection counts

The polynomial (1-t)(3-t)(4-t) has the right sign at every nonnegative
integer. Its consecutive roots 3 and 4 allow it to improve on stopping
ordinary inclusion-exclusion after the triples.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

def cubicSum (R F₁ F₂ F₃ : ℝ) := 12 * R - 12 * F₁ + 5 * F₂ - F₃

theorem cubic_minorant (n : ℕ) :
    cubicSum 1 (n.descFactorial 1) (n.descFactorial 2) (n.descFactorial 3) ≤
      if n = 0 then 12 else 0 := by
  match n with
  | 0 | 1 | 2 | 3 => norm_num [cubicSum,Nat.descFactorial]
  | m+4 =>
    have h : 0 ≤ (m:ℝ) * (m+1) * (m+3) := by positivity
    simp only [cubicSum,Nat.succ_descFactorial_succ,Nat.descFactorial_zero,
      Nat.cast_mul,Nat.cast_succ,Nat.cast_zero,Nat.cast_one,Nat.succ_ne_zero,ite_false]
    linarith only [h]

theorem cubic_sieve (H : Finset ℕ) (x : ℕ) (ho : u ≤ y) :
    cubicSum (roughCount H u x) (hitMoment H x u y 1)
      (hitMoment H x u y 2) (hitMoment H x u y 3) ≤ 12 * roughCount H y x := by
  have hh (n : ℕ) (hn : n ∈ sifted H u x) :
      cubicSum 1 ((obstructions H u y n).card.descFactorial 1)
        ((obstructions H u y n).card.descFactorial 2)
        ((obstructions H u y n).card.descFactorial 3) ≤
          if n ∈ sifted H y x then 12 else 0 := by
    have h := cubic_minorant (obstructions H u y n).card
    simpa only [card_eq_zero,no_obstruction hn] using h
  have he := sum_le_sum hh
  simp only [cubicSum,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one] at he
  rw [show (sifted H u x).filter (· ∈ sifted H y x) = sifted H y x by
    ext n; simp [and_iff_right_of_imp (show n ∈ sifted H y x → n ∈ sifted H u x from
      fun hn => sifted_anti H x ho hn)],mul_comm _ (12:ℝ),mul_comm _ (12:ℝ)] at he
  exact he

/-- Dual certificate. The four weights are a nonnegative measure
on 0,1,3,4 with the prescribed factorial moments. Testing any rival
cubic on just these four integers suffices in this region. -/
theorem cubic_optimal {R F₁ F₂ F₃ a₀ a₁ a₂ a₃ : ℝ}
    (h₀ : 0 ≤ cubicSum R F₁ F₂ F₃) (h₁ : 4*F₂ ≤ 6*F₁ + F₃)
    (h₃ : F₃ ≤ 2*F₂) (h₄ : F₂ ≤ F₃)
    (ha : ∀ t : ℕ, a₀ + a₁ * (t.descFactorial 1:ℝ) + a₂ * (t.descFactorial 2:ℝ) +
      a₃ * (t.descFactorial 3:ℝ) ≤ if t = 0 then 12 else 0) :
    a₀ * R + a₁ * F₁ + a₂ * F₂ + a₃ * F₃ ≤ cubicSum R F₁ F₂ F₃ := by
  have b₀ := ha 0
  have b₁ := ha 1
  have b₃ := ha 3
  have b₄ := ha 4
  norm_num [Nat.descFactorial] at b₀ b₁ b₃ b₄
  have h := mul_le_mul_of_nonneg_right b₀ h₀
  unfold cubicSum at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_right b₁ (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_right b₃ (sub_nonneg.mpr h₃),
    mul_le_mul_of_nonneg_right b₄ (sub_nonneg.mpr h₄)]

end
end TupleTransfer.Lower.Collision
