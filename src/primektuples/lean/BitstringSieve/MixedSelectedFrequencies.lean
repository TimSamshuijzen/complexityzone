import BitstringSieve.MixedLocalDensities

/-!
Selected inverse frequencies. See SELECTED_FREQUENCIES.md for the
analytic estimates and the interpretation of the exponent variables.
-/
open Finset
open scoped ComplexConjugate Classical
namespace BitstringSieve.Mixed.SelectedFrequencies

/-- Two chosen modular inverses give an explicit integral correction. -/
theorem inverse_lifts (q r x y s t : ℤ)
    (hx : r*x = 1+q*s) (hy : q*y = 1+r*t) :
    r*x+q*y = 1+q*r*(x*y-s*t) := by
  linear_combination (1-q*y)*hx - q*s*hy

/-- The real Poisson phase cancels the real part from reciprocity.
The integer z in the application comes from inverse_lifts. -/
theorem phase (M m u h k r x y z : ℚ)
    (hM : M ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0)
    (hz : r*x+M*m*y = 1+M*m*r*z) :
    k*(m*u+h)*x/(M*m) - k*h/(M*m*r) =
      k*u*x/M - k*h*y/r + k*h*z := by
  field_simp
  linear_combination (k*h*m*M^2*r)*hz

/-- A single inverse of q modulo y*d*e works for both denominators. -/
theorem restrict_inverse (q y d e v : ℤ) (hv : y*d*e ∣ q*v-1) :
    y*d ∣ q*v-1 ∧ y*e ∣ q*v-1 := by
  constructor
  · exact (dvd_mul_right (y*d) e).trans hv
  · rw [mul_right_comm] at hv
    exact (dvd_mul_right (y*e) d).trans hv

/-- The off-diagonal phase uses just one copy of the selected factor. -/
theorem difference (h v y d e k l : ℚ) (hy : y ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    -h*k*v/(y*d) - (-h*l*v/(y*e)) = -h*(k*e-l*d)*v/(y*d*e) := by
  field_simp
  ring

theorem cross_bound (k l d e K A : ℝ)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h1 : k ≤ 2*K) (h2 : l ≤ 2*K) (h3 : d ≤ 2*A) (h4 : e ≤ 2*A) :
    |k*e-l*d| ≤ 4*K*A := by
  have H := mul_le_mul h1 h4 he (hk.trans h1)
  have G := mul_le_mul h2 h3 hd (hl.trans h2)
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hk he, mul_nonneg hl hd]

/-- At fixed product every diagonal k*e=l*d has d among the divisors. -/
theorem factor_count (D : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    (D.filter fun d => ∃ k : ℕ, n = k*d).card ≤ n.divisors.card := by
  apply card_le_card
  intro d hd
  obtain ⟨k,hk⟩ := (mem_filter.mp hd).2
  exact Nat.mem_divisors.mpr ⟨⟨k, hk.trans (mul_comm k d)⟩, hn.ne'⟩

/-- The square expands before bounding the sums over moduli.
The entries may include arbitrary unit restrictions via zeros. -/
theorem expand {ι μ : Type*} (P : Finset ι) (I : Finset μ) (f : μ → ι → ℂ) :
    (∑ m ∈ I, (∑ i ∈ P, f m i) * conj (∑ i ∈ P, f m i)) =
      ∑ i ∈ P, ∑ j ∈ P, ∑ m ∈ I, f m i * conj (f m j) := by
  simp only [map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Finite diagonal and off-diagonal estimate after summing in m. -/
theorem pair_bound {ι : Type*} (P : Finset ι) (N : ι → ι → ℤ)
    (C : ι → ι → ℂ) (H W : ℝ)
    (hb : ∀ i ∈ P, ∀ j ∈ P,
      ‖C i j‖ ≤ (if N i j = 0 then H else 0) + W) :
    ‖∑ i ∈ P, ∑ j ∈ P, C i j‖ ≤
      (∑ i ∈ P, ((P.filter fun j => N i j = 0).card : ℝ))*H + P.card^2*W := by
  calc
    _ ≤ ∑ i ∈ P, ∑ j ∈ P, ((if N i j = 0 then H else 0) + W) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum (hb i hi))
    _ = _ := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← sum_mul]
      ring

/-- The complete-period and incomplete-period terms have distinct scales. -/
theorem normalize (H A B K V : ℝ) (hh : H ≠ 0) (ha : A ≠ 0) (hb : B ≠ 0) :
    (H*A*K+(A*K)^2*(H*(K*A)/(B*A^2)+A*V))/(H*A^2) =
      K/A + K^3/(A*B) + K^2*A*V/H := by
  field_simp
  ring

theorem old_transition :
    (1:ℝ)-3 = -2 ∧ (3:ℝ)-7 = -4 ∧ 2+((7:ℝ)+3)/2-8 = -1 ∧
    8-(7:ℝ)+2-3 = 0 := by norm_num

/-- In the logarithmic coordinates k is the largest unsmoothed
frequency exponent h+r-1. Bound all smaller frequencies by monotonicity. -/
theorem selected (h r k a : ℝ) (hr : 1/2 ≤ r) (hk : k < 1/10)
    (ha : r/5 ≤ a) (hc : a < 2*h-r-4*k) :
    k-a < 0 ∧ 3*k-r < 0 ∧ 2*k+(r+a)/2-h < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem centered_fourth (h r k a : ℝ) (hh : 1/2 ≤ h)
    (ht : h+r = 1+k) (hk : k < 1/10) (ha : a ≤ r/2)
    (hc : h-r+2*k < a) :
    h-r+2*k-a < 0 ∧ 4*k-r < 0 ∧ 2*k+a-r < 0 ∧
    2*k+3*a-r-h < 0 ∧ 4*k+2*a-r-h < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem overlap (h r k a : ℝ) (hh : 6*k < h) :
    a < 2*h-r-4*k ∨ h-r+2*k < a := by
  by_cases H : a < 2*h-r-4*k
  · exact Or.inl H
  · right; linarith

theorem fifth_cut (h r k : ℝ) (hh : 1/2 ≤ h) (hr : 1/2 ≤ r)
    (ht : h+r = 1+k) (hk : k < 1/10) :
    2*k-h < 0 ∧ k+h/2-4*r/5 < 0 ∧ 4*r/5 < h := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem third_cut (h r k : ℝ) (hh : 1/2 ≤ h) (ht : h+r = 1+k)
    (hk : k < 1/10) (hc : 3*h+6*k < 4*r) :
    2*k-h < 0 ∧ k+h/2-2*r/3 < 0 ∧ h-r+2*k < r/3 ∧ 2*r/3 < h := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem uniform (h r k : ℝ) (ht : h+r = 1+k) (hk : k < 1/11) :
    6*k < h ∨ 3*h+6*k < 4*r := by
  by_cases H : 6*k < h
  · exact Or.inl H
  · right; linarith

theorem remaining_interval (h r k : ℝ) (ht : h+r = 1+k) :
    (h ≤ 6*k ∧ 4*r ≤ 3*h+6*k) ↔ ((4-2*k)/7 ≤ h ∧ h ≤ 6*k) := by
  constructor <;> intro H <;> constructor <;> linarith

/-- When separate phases accompany the small factors c, first split
by the imbalance h-r. On the lower side the old fourth moment suffices
for both orientations in the middle range. -/
theorem separate_low (h r k : ℝ) (ht : h+r = 1+k) (hk : k < 3/47)
    (hc : h-r ≤ 2*k/3) :
    8*k < r ∧ 3*h+6*k < 4*r ∧ 4*k < r/2 ∧ h-r+2*k < r/3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem separate_high (h r k : ℝ) (hr : 1/2 ≤ r) (ht : h+r = 1+k)
    (hk : k < 3/47) (hc : 2*k/3 ≤ h-r) :
    2*r/3 < 2*h-r-4*k ∧ k+h/2 < 2*h-r-4*k ∧ k+h/2 < 3*r/4 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem cutoff (l u : ℝ) (hl : l < u) : l < (l+u)/2 ∧ (l+u)/2 < u := by
  constructor <;> linarith

theorem regroup (a b c r u : ℝ) (hu : u ≤ r/3)
    (ha : a ≤ u) (hb : b ≤ u) (hc : c ≤ u) (ht : r-u < c+a+b) :
    u < c+a ∧ c+a ≤ r-u := by
  constructor <;> linarith

theorem boundary :
    (6:ℝ)+6 = 11+1 ∧ 2+(6+2)/2-(6:ℝ) = 0 ∧
    (6:ℝ)-6+2-2 = 0 ∧ 1+6/2-2*(6:ℝ)/3 = 0 := by norm_num

end BitstringSieve.Mixed.SelectedFrequencies
