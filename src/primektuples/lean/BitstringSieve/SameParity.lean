import BitstringSieve.OverlappingProducts

/-!
Finite parts of SAME_PARITY.md. The distribution and sieve
estimates and the estimates involving zeros are outside Lean.
-/

open Finset
open scoped ComplexConjugate
namespace BitstringSieve.SameParity
noncomputable section

/-- Count a prime with the unexpected sign once, even if several occur. -/
theorem wrong_sign {ι : Type*} (T : Finset ι) (x : ι → ℤ)
    (hx : ∀ i ∈ T, x i = 1 ∨ x i = -1)
    (h : (∏ i ∈ T, x i) ≠ (-1)^T.card) : ∃ i ∈ T, x i = 1 := by
  by_contra! hbad
  apply h
  calc
    _ = ∏ _i ∈ T, (-1 : ℤ) := prod_congr rfl fun i hi => (hx i hi).resolve_left (hbad i hi)
    _ = _ := by simp

/-- Any marked prime has a complementary factor, so neither
prime of a two-factor product can exceed the .85 threshold. -/
theorem complement_bound {a b : ℝ} (hb : 3/20 < b) (h : a+b ≤ 1) :
    a < 17/20 := by linarith

theorem lengths {k : ℕ} {t : ℝ} (h : k* (3/20:ℝ) < t) (ht : t ≤ 1) : k ≤ 6 := by
  by_contra! hc
  have hh : (7:ℝ) ≤ k := by exact_mod_cast (show 7 ≤ k by omega)
  linarith

theorem no_all_marked {j k : ℕ} {s : ℝ}
    (hj : j ≤ k) (hs : 4/5 < s)
    (hall : j = k → s ≤ k*(1/5:ℝ)) (hlt : k ≤ 4) : j < k := by
  by_contra! h
  have h' : (k:ℝ) ≤ 4 := by exact_mod_cast hlt
  linarith [hall (le_antisymm hj h)]

theorem odd_length {k : ℕ} (h : 2 ≤ k) (hu : k ≤ 6)
    (hs : (-1:ℤ)^k = -1) : k = 3 ∨ k = 5 := by
  interval_cases k <;> norm_num at *

theorem even_length {k : ℕ} (h : 1 ≤ k) (hu : k ≤ 6)
    (hs : (-1:ℤ)^k = 1) : k = 2 ∨ k = 4 ∨ k = 6 := by
  interval_cases k <;> norm_num at *

/-- The arithmetic condition used to exclude the two-prime case
when the shifted sign is negative. -/
theorem negative_mark {ι : Type*} (T : Finset ι) (x : ι → ℤ)
    (hx : ∀ i ∈ T, x i = 1 ∨ x i = -1)
    (h : 2 ≤ T.card) (hu : T.card ≤ 6) (hs : (∏ i ∈ T, x i) = -1) :
    T.card = 3 ∨ T.card = 5 ∨
      ((T.card = 2 ∨ T.card = 4 ∨ T.card = 6) ∧ ∃ i ∈ T, x i = 1) := by
  by_cases ha : (∏ i ∈ T, x i) = (-1)^T.card
  · rcases odd_length h hu (ha.symm.trans hs) with v|v
    · exact Or.inl v
    · exact Or.inr (Or.inl v)
  have he := wrong_sign T x hx ha
  have hn : (-1:ℤ)^T.card ≠ -1 := fun e => ha (hs.trans e.symm)
  have hp : (-1:ℤ)^T.card = 1 := by
    generalize T.card = k at h hu hn ⊢
    interval_cases k <;> norm_num at *
  exact Or.inr (Or.inr ⟨even_length (by omega) hu hp, he⟩)

theorem positive_start {ι : Type*} (T : Finset ι) (x : ι → ℤ)
    (hx : ∀ i ∈ T, x i = 1 ∨ x i = -1)
    (h : 1 ≤ T.card) (hu : T.card ≤ 6) (hs : (∏ i ∈ T, x i) = 1) :
    T.card = 2 ∨ T.card = 4 ∨ T.card = 6 ∨ T.card = 1 ∨
      ((T.card = 3 ∨ T.card = 5) ∧ ∃ i ∈ T, x i = 1) := by
  by_cases ha : (∏ i ∈ T, x i) = (-1)^T.card
  · rcases even_length h hu (ha.symm.trans hs) with v|v|v <;> omega
  have he := wrong_sign T x hx ha
  have hn : (-1:ℤ)^T.card ≠ 1 := fun e => ha (hs.trans e.symm)
  by_cases h₁ : T.card = 1
  · omega
  have hp : (-1:ℤ)^T.card = -1 := by
    generalize T.card = k at h hu hn ⊢
    interval_cases k <;> norm_num at *
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨odd_length (by omega) hu hp, he⟩)))

/-- The two sign restrictions split a real character on the units. -/
theorem two_signs {x : ℝ} (hx : x = 1 ∨ x = -1) :
    (if x = 1 then (1:ℝ) else 0) = (1+x)/2 ∧
    (if x = -1 then (1:ℝ) else 0) = (1-x)/2 := by
  rcases hx with rfl|rfl <;> norm_num

/-- Parseval on a character orbit of frequencies of one magnitude.
At the frequency 2, the orbit has at least half the unit group. -/
theorem orbit_bound {q u k t : ℝ} (hu : 0 < u) (hk : u ≤ 2*k)
    (he : k*t^2 ≤ q*u) : t^2 ≤ 2*q := by
  apply le_of_mul_le_mul_right _ hu
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg t)]

theorem jacobi_bound {g h a q : ℝ} (hq : 0 < q)
    (hg : g^2 ≤ q) (hh : h^2 ≤ 2*q) (ha : q*a^2 = g^2*h^2) :
    a^2 ≤ 2*q := by
  apply le_of_mul_le_mul_left _ hq
  rw [ha]
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg h),
    mul_le_mul_of_nonneg_left hh hq.le]

/-- Orthogonality in the common modulus is applied before the
large sieve over the varying conductor. -/
theorem common_energy {ι α β : Type*} [DecidableEq ι]
    (I : Finset ι) (A : Finset α) (B : Finset β)
    (x : β → ι → ℂ) (f : ι → α → ℂ) (w : ℝ)
    (ho : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ A, f i a * conj (f j a)) =
      if i = j then (w : ℂ) else 0) :
    (∑ b ∈ B, ∑ a ∈ A, ‖∑ i ∈ I, x b i * f i a‖^2) =
      w * ∑ i ∈ I, ∑ b ∈ B, ‖x b i‖^2 := by
  simp_rw [GaussPair.energy I A _ f w ho]
  rw [← mul_sum, sum_comm]

theorem common_scale {m q r u : ℝ} (hq : 0 < q) (hu : u ≤ q) (hm : 0 ≤ m) :
    u*(m/q+r^2) ≤ m+q*r^2 := by
  have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ m/q+r^2 by positivity)
  rw [mul_add q, mul_div_cancel₀ _ hq.ne'] at h
  exact h

theorem conductor_expansion (m n q r : ℝ) :
    m*n*(m+q*r^2)*(n+q*r^2) =
      (m*n)^2 + m*n*(m+n)*q*r^2 + m*n*q^2*r^4 := by ring

/-- The residual sieve parameter after a prescribed divisor. -/
theorem mark_range {a : ℝ} (hl : 3/20 ≤ a) (hu : a ≤ 1/5) :
    2*(3/20) ≤ 1/2-a ∧ 1/2-a ≤ 4*(3/20) ∧
    1 ≤ (1/2-a)/(3/20)-1 ∧ (1/2-a)/(3/20)-1 ≤ 4/3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem residual_even {v x y : ℝ} (hv : 3/20 ≤ v)
    (h₁ : v ≤ 9/20 → x = 0 ∧ y = 0)
    (h₂ : v ≤ 3/5 → x ≤ 15/100 ∧ y = 0)
    (h₃ : x ≤ 60/100) (h₅ : y ≤ 1/1000) :
    4*(1+4*x+6*y) ≤ 80/3*v := by
  by_cases hs : v ≤ 9/20
  · obtain ⟨hx, hy⟩ := h₁ hs
    linarith
  by_cases ht : v ≤ 3/5
  · obtain ⟨hx, hy⟩ := h₂ ht
    linarith
  linarith

theorem residual_odd {v x y : ℝ} (hv : 3/10 ≤ v)
    (h₂ : x ≤ 1541/1000) (h₄ : y ≤ 1/20) :
    4*(x+y) ≤ 22*v := by linarith

/-- A nonnegative divisor convolution at a prime and its local density. -/
theorem prime_majorant {x : ℝ} (hx : x = 1 ∨ x = -1) :
    (if x = 1 then (1:ℝ) else 0) ≤ (1+x)/2 := (two_signs hx).1.le

theorem prime_power_sum (x : ℝ) (k : ℕ) :
    (1+x)*(∑ i ∈ range (k+1), x^i) -
      x*(∑ i ∈ range k, x^i) = ∑ i ∈ range (k+2), x^i := by
  rw [sum_range_succ _ (k+1), sum_range_succ _ k, pow_succ]
  ring

theorem local_survival (t x : ℝ) :
    1 - ((1+x)*t-x*t^2) - t*(1-x*t) = (1-2*t)*(1-x*t) := by ring

theorem local_density {t x : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3)
    (hx : -1 ≤ x) (hx' : x ≤ 1) :
    0 < (1-2*t)*(1-x*t) ∧ (1-2*t)*(1-x*t) ≤ 1 ∧
    1-3*t ≤ (1-2*t)*(1-x*t) := by
  have h : 0 ≤ 1-2*t := by linarith
  have h₁ : -t ≤ x*t := by nlinarith
  have h₂ : x*t ≤ t := by nlinarith
  exact ⟨mul_pos (by linarith) (by linarith), by nlinarith, by nlinarith⟩

theorem triples_bound {c d u v e : ℝ} (hl : 9296/10^5 ≤ u)
    (hu : u ≤ 2*c+v+e) (hv : v ≤ 3546/1000*(1389/10^5))
    (he : e ≤ 80/3*d) : 437/10000 < 2*c+80/3*d := by linarith

theorem semiprimes_bound {c d p u v e : ℝ} (hl : 272728/10^5 ≤ u)
    (hu : u ≤ c+v+e+p) (hv : v ≤ 3546/1000*(13691/10^5))
    (he : e ≤ 22*d) : 22417/10000 < c+22*d+p := by linarith

theorem small_split_mass {c d : ℝ} (h : 437/10000 ≤ 2*c+80/3*d)
    (hd : d ≤ 1/1000) : 85/10000 < c := by linarith

theorem conditional_sum {s t : ℝ}
    (hs : 22417/10000 ≤ s) (ht : 437/10000 ≤ 2*t) :
    22635/10000 < s+t := by linarith

theorem mixed_upper {x y : ℝ}
    (hx : x ≤ 6838/10000*(3824102/10^6-615/10^5-551/10^5))
    (hy : y ≤ 8669/10000*(351162/10^5)) : x+y < 56512/10000 := by linarith

theorem necessary {s x : ℝ} (h : 59252/10000 ≤ s+x)
    (hu : x ≤ 56512/10000) : 274/1000 ≤ s := by linarith

theorem oriented {a b c d : ℝ} (hd : 0 ≤ d)
    (hf : 172/100 ≤ a+c) (hr : 1197/1000 ≤ a+b) (he : a+d ≤ 1/100) :
    171/100 ≤ c ∧ 1187/1000 ≤ b := by constructor <;> linarith

theorem shifted_pressure {a b c d : ℝ} (h : 41375/10000 ≤ a+b+c+d)
    (hs : a+d ≤ 1/100) : 41275/10000 ≤ b+c := by linarith

end
end BitstringSieve.SameParity
