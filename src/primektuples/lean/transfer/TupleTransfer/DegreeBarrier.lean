import TupleTransfer.MomentRange

/-!
# The least degree giving a positive reference bound

Quadratics fail even if tested only at 1, 2 and 5. On the full
range of nonnegative integers the cubic attaining the positive
reference bound is optimal among all cubics. This is a statement
about moment information, not about arbitrary sieve weights.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem quadratic_obstruction {R F₁ F₂ a₀ a₁ a₂ : ℝ} (h : F₁ ≤ 2*R)
    (hl : 2*(F₁-R) ≤ F₂) (hu : F₂ ≤ 5*(F₁-R))
    (ha : ∀ t : ℕ, a₀ + a₁ * (t.descFactorial 1:ℝ) + a₂ * (t.descFactorial 2:ℝ) ≤
      if t = 0 then 12 else 0) : a₀ * R + a₁ * F₁ + a₂ * F₂ ≤ 0 := by
  have b₁ := ha 1
  have b₂ := ha 2
  have b₅ := ha 5
  norm_num [Nat.descFactorial] at b₁ b₂ b₅
  have hw : 0 ≤ 2*R-F₁ + (F₂-2*(F₁-R))/4 := by linarith
  linarith only [mul_le_mul_of_nonneg_right b₁ hw,
    mul_le_mul_of_nonneg_right b₂ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right b₅ (sub_nonneg.mpr hl)]

def degreeSeparation (F₁ F₂ F₃ : ℝ) : Prop :=
  (∀ a₀ a₁ a₂ : ℝ, (∀ t : ℕ, a₀ + a₁ * (t.descFactorial 1:ℝ) + a₂ * (t.descFactorial 2:ℝ) ≤
    if t = 0 then 12 else 0) → a₀ + a₁ * F₁ + a₂ * F₂ ≤ 0) ∧
  63/100 ≤ cubicSum 1 F₁ F₂ F₃ ∧
  ∀ a₀ a₁ a₂ a₃ : ℝ, (∀ t : ℕ, a₀ + a₁ * (t.descFactorial 1:ℝ) + a₂ * (t.descFactorial 2:ℝ) +
    a₃ * (t.descFactorial 3:ℝ) ≤ if t = 0 then 12 else 0) →
    a₀ + a₁ * F₁ + a₂ * F₂ + a₃ * F₃ ≤ cubicSum 1 F₁ F₂ F₃

theorem pair_degree_barrier (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, let D := fun r => distinctMass (freq H) r (stages (fifth x) x.sqrt)
      degreeSeparation (D 1) (D 2) (D 3) := by
  filter_upwards [pair_frequency_range ha hk,pair_reference ha hk] with x hr hc
  let J := stages (fifth x) x.sqrt
  let L := ∑ i ∈ J, freq H i
  let D := fun r => distinctMass (freq H) r J
  obtain ⟨hl,hu,hm⟩ := hr
  have hf := freq_nn H
  have h₂ : L * (L - 1/1000) ≤ D 2 := distinct_two hf hm
  have h₂' : D 2 ≤ L^2 := distinct_upper hf _ _
  have ht : D 2 ≤ D 3 ∧ D 3 ≤ 2 * D 2 := triple_range hf hl hu hm
  change 3/2 ≤ L at hl
  change L ≤ 11/6 at hu
  have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have he : D 1 = L := distinct_one _ _
  change 63/100 ≤ cubicSum 1 (D 1) (D 2) (D 3) at hc
  change degreeSeparation (D 1) (D 2) (D 3)
  refine ⟨?_,hc,?_⟩
  · intro a₀ a₁ a₂ h
    rw [← mul_one a₀]
    exact quadratic_obstruction (by linarith only [hu,he])
      (by linarith only [h₂,he,hu,sq_nonneg (L-1)]) (by linarith only [h₂',he,hp,hl]) h
  intro a₀ a₁ a₂ a₃ h
  rw [← mul_one a₀]
  exact cubic_optimal (by linarith only [hc]) (by linarith only [ht.1,h₂',hp,he,hu])
    ht.2 ht.1 h

end
end TupleTransfer.Lower.Collision
