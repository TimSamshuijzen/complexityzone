import BitstringSieve.ShortPairs

/-!
Finite comparisons for LONG_COFACTOR.md. The distribution and sieve
estimates in the note are hypotheses here.
-/

namespace BitstringSieve.LongCofactor
noncomputable section

/-- h = a*b, with b the larger prime. -/
theorem long_range {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (b*b < a*b*r ∧ a*b*r < (a*b)^2) ↔ b < a*r ∧ r < a*b := by
  rw [show a*b*r = b*(a*r) by ring, Nat.mul_lt_mul_left hb]
  rw [show b*(a*r) = a*b*r by ring, pow_two, Nat.mul_lt_mul_left (Nat.mul_pos ha hb)]

theorem quotient_large {p q : ℕ} (hp : 0 < p) (h : p^2 < p*q) : p < q := by
  rw [pow_two, Nat.mul_lt_mul_left hp] at h
  exact h

/-- Prime quotients occur in every sifted count with cutoff at most p. -/
theorem split_indicator {p q : ℕ} (h : p < q) (w : ℝ) :
    (if p < q.minFac then w else 0) =
      (if q.Prime then w else 0) + (if ¬q.Prime ∧ p < q.minFac then w else 0) := by
  by_cases hq : q.Prime
  · simp [hq, hq.minFac_eq, h]
  · simp [hq]

/-- At fixed h, take the prime-cofactor column minus the semiprime
column. Both are still evaluated on the same shifted integers. -/
def contrast (a p b : ℝ) := a*p - b

theorem separate (a p b c d : ℝ) :
    contrast a (p+c) (b+d) = contrast a p b + contrast a c d := by
  unfold contrast
  ring

theorem prime_center (a z p b : ℝ) :
    contrast a p b = (a-z^2)*p + contrast (z^2) p b := by
  unfold contrast
  ring

/-- Summing the non-centered prime terms over the three choices of h. -/
theorem triple_residual {a b c : ℝ} (hs : a+b+c = 1) :
    (2*a*b-c^2)+(2*a*c-b^2)+(2*b*c-a^2) = 1-2*(a^2+b^2+c^2) := by
  linear_combination (a+b+c+1)*hs

theorem triple_range {a b c : ℝ} (hs : a+b+c = 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2) :
    1-2*(a^2+b^2+c^2) ∈ Set.Icc (0 : ℝ) (1/3) := by
  have hh := ShortPairs.triple_bounds hs ha hab hbc hc
  rw [ShortPairs.triple_gap hs, Set.mem_Icc] at hh
  rw [Set.mem_Icc]
  constructor <;> nlinarith

/-- The extra anchor contributions have their signs from the same
two p-ranges as the prime quotient. -/
theorem calibrate {a b x y r s t m : ℝ} (hm : a-b = m)
    (hx : |x-a*t| ≤ r) (hy : |y-b*t| ≤ s) :
    |x-y-m*t| ≤ r+s := by
  rw [← hm, show x-y-(a-b)*t = (x-a*t)-(y-b*t) by ring]
  exact (abs_sub _ _).trans (add_le_add hx hy)

theorem at_h {a p b c d m u v e f : ℝ} (ha : 0 ≤ a)
    (hp : |p+c-m*u| ≤ e) (hb : |b+d-m*v| ≤ f) :
    |contrast a p b + contrast a c d - m*contrast a u v| ≤ a*e+f := by
  have heq : contrast a p b + contrast a c d - m*contrast a u v =
      a*(p+c-m*u)-(b+d-m*v) := by unfold contrast; ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ha]
  exact add_le_add (mul_le_mul_of_nonneg_left hp ha) hb

theorem common_h_sum {ι : Type*} (s : Finset ι)
    (a p b c d u v e f : ι → ℝ) (m : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hp : ∀ i ∈ s, |p i+c i-m*u i| ≤ e i)
    (hb : ∀ i ∈ s, |b i+d i-m*v i| ≤ f i) :
    (∑ i ∈ s, |contrast (a i) (p i) (b i) + contrast (a i) (c i) (d i)
                     - m*contrast (a i) (u i) (v i)|) ≤
      ∑ i ∈ s, (a i*e i+f i) := by
  exact Finset.sum_le_sum fun i hi => at_h (ha i hi) (hp i hi) (hb i hi)

theorem sieve_error {r t : ℝ} (ht : 0 ≤ t)
    (hr' : r ≤ 2.56 / 39916800) (ht' : t ≤ 5/6) :
    r*t ≤ 0.000000054 := by
  nlinarith [mul_le_mul hr' ht' ht (by norm_num : (0 : ℝ) ≤ 2.56 / 39916800)]

theorem comparison {z other rest comp model e : ℝ}
    (hz : z = other + rest) (hs : |other + comp - model| ≤ e) :
    |z - (rest + model - comp)| ≤ e := by
  rw [hz, show other+rest-(rest+model-comp) = other+comp-model by ring]
  exact hs

theorem test {base h k s z rest comp model e : ℝ}
    (hc : |z-(rest+model-comp)| ≤ 0.000000054+e)
    (hm : model ≤ 0.001663009)
    (ht : base-2*h-16*k-s+16*(rest-comp) ≤ 1.33452899+e) :
    base-2*h-16*k-s+16*z ≤ 1.361138+17*e := by
  rw [abs_le] at hc
  linarith

end
end BitstringSieve.LongCofactor
