import BitstringSieve.PrincipalMultiples
import BitstringSieve.DivisorObstruction

/-!
Finite arguments for THREE_PAIRINGS.md. The distribution theorems, sieve
and integrals over prime intervals are used in the mathematical note.
-/

open Finset
namespace BitstringSieve.ThreePairings
noncomputable section

/-- All three pairings have the same term of degree four. -/
theorem matchings (p q j f : ℝ) :
    (p*q)*(j*f) = (p*j)*(q*f) ∧ (p*q)*(j*f) = (p*f)*(q*j) := by
  constructor <;> ring

/-- Subtracting two centered products removes that term identically. -/
theorem centered_difference {x y u v : ℝ} (a b c d : ℝ) (h : x*y = u*v) :
    (x-a)*(y-b) - (u-c)*(v-d) =
      a*b-c*d - a*y-b*x+c*v+d*u := by
  linarith

/-- The extra sieve level is split at .048. This checks both
inequalities of the convolution estimate for any omitted position. -/
theorem free_prime {n m k : ℝ} (hn : 205/1000 ≤ n) (hm : n ≤ m)
    (hk : k < 625/1000 - 202/1000 - m) :
    204/1000 < n ∧
    2*n + 1/4 + 2*(k-48/1000) < 1 ∧
    2*n + 5*(1/4) + 2*(k-48/1000) < 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem levels :
    (2:ℝ)/(217/1000) < 922/100 ∧ 2/(183/1000:ℝ) < 1093/100 ∧
    2/(163/1000:ℝ) < 1228/100 ∧ 2/(108/1000:ℝ) < 1852/100 := by
  norm_num

/-- Uniformity for every subset bounds the total excess on
exceptional fibres, even for subsets chosen from the data. -/
theorem exceptional_mass {α : Type*} (S : Finset α) (H P : α → ℝ)
    (K err : ℝ) (ht : ∀ U ⊆ S, ∑ i ∈ U, H i ≤ K * ∑ i ∈ U, P i + err) :
    ∑ i ∈ S, max (H i - K*P i) 0 ≤ err := by
  let U := S.filter fun i => K*P i < H i
  calc
    _ = ∑ i ∈ U, (H i - K*P i) := by
      unfold U
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact max_eq_left (sub_nonneg.mpr h.le)
      · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
    _ ≤ err := by
      rw [sum_sub_distrib, ← mul_sum]
      linarith [ht U (filter_subset _ _)]

/-- A tuple can be paid for by a fractional cover on its four
three-position projections. Each charge is nonnegative. -/
theorem fractional_cover {α ι : Type*} [Fintype ι] (S : Finset α)
    (H W : α → ℝ) (g : ι → α → ℝ) (K : ι → ℝ)
    (hH : ∀ t ∈ S, 0 ≤ H t) (hw : ∀ t ∈ S, W t ≤ ∑ i, g i t)
    (hg : ∀ i, ∑ t ∈ S, H t * g i t ≤ K i) :
    ∑ t ∈ S, H t * W t ≤ ∑ i, K i := by
  calc
    _ ≤ ∑ t ∈ S, H t * ∑ i, g i t :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hw t ht) (hH t ht)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun i _ => hg i

def cross (x y u v : ℝ) := (x*u+x*v+y*u+y*v)/4

/-- Two successful matching tests force four overlapping edge tests.
The latter each involve only three positions. -/
theorem overlap {x y u v : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (x*y)*(u*v) ≤ cross x y u v := by
  have h (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
      a*b ≤ (a+b)/2 := by
    linarith [mul_le_mul_of_nonneg_left hb.2 ha.1, mul_le_mul_of_nonneg_right ha.2 hb.1]
  calc
    _ ≤ (x+y)/2 * ((u+v)/2) :=
      mul_le_mul (h x y hx hy) (h u v hu hv) (mul_nonneg hu.1 hv.1)
        (div_nonneg (add_nonneg hx.1 hy.1) (by norm_num))
    _ = _ := by unfold cross; ring

/-- With binary successes, one or more successful pairs of
matchings witness a majority. -/
theorem majority {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : 2 ≤ a+b+c) : 1 ≤ a*b+a*c+b*c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *

/-- The two thresholds use the sum over the twelve adjacent
pairs, three for each omitted position. -/
theorem three_costs {p q j f ρ : ℝ} (h : 0 ≤ ρ)
    (hp : p ≤ 3*(922/100)*ρ) (hq : q ≤ 3*(1093/100)*ρ)
    (hj : j ≤ 3*(1228/100)*ρ) (hf : f ≤ 3*(1852/100)*ρ) :
    (p+q+j+f)/4 ≤ 3822/100*ρ := by linarith

theorem constants :
    (3:ℝ)/4*(922/100+1093/100+1228/100+1852/100) < 3822/100 ∧
    (3822:ℝ)/100 / 21^2 < 87/1000 ∧
    3822/100/(12:ℝ)^2 - 2199/10000 < 94/1000 ∧
    (2199:ℝ)/10000 > 94/1000 := by norm_num

/-- The two unfixed coordinates can exchange their shifts.
This is the real-valued version of DivisorObstruction.hidden_labels. -/
theorem hidden_pair {α : Type*} [Fintype α] [DecidableEq α] {a b : α}
    (hne : a ≠ b) (F : Equiv.Perm α → ℝ)
    (hf : ∀ σ, F (σ * Equiv.swap a b) = F σ) :
    ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) * F σ = 0 := by
  let w (σ : Equiv.Perm α) := ((Equiv.Perm.sign σ : ℤ) : ℝ) * F σ
  have hw (σ : Equiv.Perm α) : w (σ * Equiv.swap a b) = -w σ := by
    simp [w, hf, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
  have hs : (∑ σ, w σ) = -∑ σ, w σ := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun σ => ?_
    change w σ = -w (σ * Equiv.swap a b)
    rw [hw, neg_neg]
  change ∑ σ, w σ = 0
  linarith

/-- All offset and endpoint data here are in units of 1/10000. -/
def slot (z : ℕ) := z = 0 ∨ z = 200 ∨ z = 310 ∨ z = 420

theorem separation {u v : ℕ} (hu : slot u) (hv : slot v) (hne : u ≠ v) :
    u+102 < v ∨ v+102 < u := by
  unfold slot at *
  omega

/-- Which pairs of offsets allow a prime in the q position of one
representation to occur at j in another? -/
theorem crossing {u v : ℕ} (hu : slot u) (hv : slot v)
    (h₁ : u+208 ≤ v) (h₂ : v ≤ u+412) :
    (u = 0 ∧ v = 310) ∨ (u = 200 ∧ v = 420) := by
  unfold slot at *
  omega

/-- Two such crossings agree or occupy all four slots. Since
the p position already uses a common slot, they must agree. -/
theorem double_crossing {p u v r s : ℕ} (hp : slot p)
    (hu : slot u) (hv : slot v) (hr : slot r) (hs : slot s)
    (hpu : p ≠ u) (hpv : p ≠ v) (hpr : p ≠ r) (hps : p ≠ s)
    (h₁ : u+208 ≤ v) (h₂ : v ≤ u+412)
    (h₃ : r+208 ≤ s) (h₄ : s ≤ r+412) : u = r ∧ v = s := by
  have hx := crossing hu hv h₁ h₂
  have hy := crossing hr hs h₃ h₄
  unfold slot at hp
  omega

/-- The outer two labels are recoverable by size. -/
theorem outer_positions {p q j f a b c d : ℝ}
    (hp : p ≤ 2061) (hq : 2299 ≤ q) (hq' : q ≤ 2401)
    (hj : 2499 ≤ j) (hj' : j ≤ 2601) (hf : 2939 ≤ f)
    (ha : 0 ≤ a) (hb : b ∈ Set.Icc (0:ℝ) 420)
    (hc : c ∈ Set.Icc (0:ℝ) 420) (hd : d ≤ 420) :
    p-a < q+200-b ∧ p-a < j+310-c ∧ q+200-b < f+420-d ∧ j+310-c < f+420-d := by
  obtain ⟨hb₁,hb₂⟩ := hb
  obtain ⟨hc₁,hc₂⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem three_too_large {x y : ℝ} (ht : 9990 ≤ x+y) (hy : y ≤ 3571) :
    6400 < x := by linarith

/-- Moving exponents away from the first positions bounds the
sum of the four density ratios, by partial summation. -/
theorem ratio_sum {p q j f a b c d : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hqj : q ≤ j) (hjf : j ≤ f)
    (ha : a ≤ p) (hb : a+b ≤ p+q) (hc : a+b+c ≤ p+q+j)
    (hd : a+b+c+d = p+q+j+f) :
    a/p + b/q + c/j + d/f ≤ 4 := by
  have hq := hp.trans_le hpq
  have hj := hq.trans_le hqj
  have hf := hj.trans_le hjf
  have h₁ := mul_nonneg (sub_nonneg.mpr ha)
    (sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq))
  have h₂ := mul_nonneg (sub_nonneg.mpr hb)
    (sub_nonneg.mpr (one_div_le_one_div_of_le hq hqj))
  have h₃ := mul_nonneg (sub_nonneg.mpr hc)
    (sub_nonneg.mpr (one_div_le_one_div_of_le hj hjf))
  have he : 4 - (a/p + b/q + c/j + d/f) =
      (p-a)*(1/p-1/q) + (p+q-(a+b))*(1/q-1/j) +
      (p+q+j-(a+b+c))*(1/j-1/f) := by
    rw [show d = p+q+j+f-(a+b+c) by linarith]
    field_simp
    ring
  linarith

theorem ratio_product {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a+b+c+d ≤ 4) :
    a*b*c*d ≤ 1 := by
  have havg (x y : ℝ) : x*y ≤ ((x+y)/2)^2 := by nlinarith [sq_nonneg (x-y)]
  have hs : (a+b)/2*((c+d)/2) ≤ 1 := by
    apply (havg _ _).trans
    have hh : (a+b)/2 + (c+d)/2 ≤ 2 := by linarith
    have hl : 0 ≤ (a+b)/2 + (c+d)/2 := by positivity
    nlinarith
  calc
    _ = a*b*(c*d) := by ring
    _ ≤ ((a+b)/2)^2*((c+d)/2)^2 :=
      mul_le_mul (havg a b) (havg c d) (by positivity) (sq_nonneg _)
    _ = ((a+b)/2*((c+d)/2))^2 := by ring
    _ ≤ 1 := by nlinarith [show 0 ≤ (a+b)/2*((c+d)/2) by positivity]

theorem model_weights {g w : ℝ} (hg : 0 ≤ g) (hw : |w| ≤ 1) :
    0 ≤ g*(1+w) ∧ 0 ≤ g*(1-w) ∧ g*(1+w) + g*(1-w) = 2*g := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  exact ⟨mul_nonneg hg (by linarith), mul_nonneg hg (by linarith), by ring⟩

/-- A perturbation which is invisible to every observed linear
functional leaves the two models indistinguishable by those tests. -/
theorem equal_tests {α : Type*} (S : Finset α) (g w test : α → ℝ)
    (h : ∑ t ∈ S, g t * w t * test t = 0) :
    ∑ t ∈ S, g t * (1+w t) * test t =
      ∑ t ∈ S, g t * (1-w t) * test t := by
  simp only [mul_add, mul_sub, mul_one, add_mul, sub_mul, sum_add_distrib,
    sum_sub_distrib, h, add_zero, sub_zero]

theorem on_target {α : Type*} (S : Finset α) (g w : α → ℝ)
    (h : ∀ t ∈ S, w t = 1) :
    (∑ t ∈ S, g t * (1+w t)) = 2 * ∑ t ∈ S, g t ∧
    (∑ t ∈ S, g t * (1-w t)) = 0 := by
  rw [mul_sum]
  constructor
  · exact sum_congr rfl fun t ht => by rw [h t ht]; ring
  · exact sum_eq_zero fun t ht => by rw [h t ht]; ring

/-- A common congruence for the complementary products forces two
square equalities on the free-p projection. Use the field modulo r. -/
theorem common_prime {K : Type*} [Field K] {p q j f : K}
    (hj : j ≠ 0) (hf : f ≠ 0)
    (h₁ : p*q = j*f) (h₂ : p*j = q*f) (h₃ : p*f = q*j) :
    (j = q ∨ j = -q) ∧ (f = q ∨ f = -q) := by
  have hqj : j^2 = q^2 := by
    apply mul_right_cancel₀ hf
    calc
      j^2*f = j*(j*f) := by ring
      _ = q*(p*j) := by rw [← h₁]; ring
      _ = q^2*f := by rw [h₂]; ring
  have hqf : f^2 = q^2 := by
    apply mul_right_cancel₀ hj
    calc
      f^2*j = f*(j*f) := by ring
      _ = q*(p*f) := by rw [← h₁]; ring
      _ = q^2*j := by rw [h₃]; ring
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hqj, sq_eq_sq_iff_eq_or_eq_neg.mp hqf⟩

theorem collision_bound {h π s : ℝ} (hs : s ≤ 2436/1000000)
    (ht : π ≤ 4*s) (hu : h ≤ 922/100*π) : h < 90/1000 := by
  linarith

end
end BitstringSieve.ThreePairings
