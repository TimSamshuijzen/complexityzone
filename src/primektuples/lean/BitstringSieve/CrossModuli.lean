import BitstringSieve.RelativePhase

/-!
Finite steps of the mixed-conductor estimates in CROSS_MODULI.md.
The smooth weights in the continuous estimates are treated in the note.
-/
open Finset
open scoped ComplexConjugate

namespace BitstringSieve.CrossModuli

/-- On one side project to the constant character. The opposite
sum still has its exact shift multiplier. -/
theorem principal_left {α : Type*} (A : Finset α) (F T P : α → ℂ) (c : ℂ) :
    (∑ a ∈ A, P a * (c * ∑ b ∈ A, F b) * conj (T a)) =
      (c * ∑ b ∈ A, F b) * conj (∑ a ∈ A, conj (P a) * T a) := by
  simp only [map_sum, map_mul, starRingEnd_self_apply, mul_sum, sum_mul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  ring

theorem principal_right {α : Type*} (A : Finset α) (F T P : α → ℂ) (c : ℂ) :
    (∑ a ∈ A, P a * F a * conj (c * ∑ b ∈ A, T b)) =
      (∑ a ∈ A, P a * F a) * conj (c * ∑ b ∈ A, T b) := by
  rw [sum_mul]

/-- Shorter frequency grid from a common divisor of denominators.
The nonzero cross product is a multiple of k. -/
theorem spacing {a b k i j : ℤ} (hab : b * i < a * j) (hk : 0 < k) :
    k ≤ a * (k*j) - b * (k*i) := by
  have h : 1 ≤ a*j-b*i := by omega
  calc
    _ ≤ k * (a*j-b*i) := by simpa using mul_le_mul_of_nonneg_left h hk.le
    _ = _ := by ring

/-- Cauchy over the characters turns the local fourth moment
of one factor into a second moment. -/
theorem fourth_to_second {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ I, x i ^ 2)^2 ≤ (I.card : ℝ) * ∑ i ∈ I, x i ^ 4 := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => x i ^ 2)
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul,
    show 2*2 = (4:ℕ) by rfl] using h

/-- Spacing saves 1/k in the long-factor moment. V = Q/D
and w is its square root. -/
theorem paired_lengths {D w P R k v g : ℝ}
    (hw : 0 < w) (hp : 0 < P) (hr : 0 < R)
    (hk : 0 < k) (hv : 0 < v) (hx : P*R = D^2*w^4) :
    1/v * (D*w/(v*P)) * (1 + D^2*w^2*g/(v^2*k*R)) =
      D*w/(v^2*P) + D*g/(v^4*k*w) := by
  field_simp
  linear_combination -(D*v^6*k*g*P)*hx

theorem common_divisor_loss {D g v k w : ℝ}
    (hd : 0 < D) (hv : 0 < v) (hk : 0 < k) (hw : 0 < w) (hg : g ≤ v) :
    D*g/(v^4*k*w) ≤ D/(v^3*k*w) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = D*v^3*k*w*g := by ring
    _ ≤ D*v^3*k*w*v := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

theorem lift_count {D k : ℝ} (hd : 0 < D) (hk : 0 < k) :
    k/D^2 * (D/k) = 1/D := by field_simp; ring

theorem small_input_lengths {u κ : ℝ} (hu : 465/1000 ≤ u)
    (hk : κ ≤ 72/1000) :
    2*κ+(1/2-u) < 1929/10000 ∧ 2*κ+(1/2-u) < 205/1000 := by
  constructor <;> linarith

theorem large_input_lengths {u p v : ℝ} (hu : 465/1000 ≤ u)
    (hp : 203/1000 ≤ p) (hp' : p ≤ 206/1000) (hv : v ≤ 37/1000) :
    2*p < 1/2-v ∧ (1/2-u)/2-p ≤ -(185/1000) ∧ v < 11/150 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- Expanding the Ramanujan sum into divisibility conditions,
with the comparison mean subtracted first. -/
theorem divisor_center {ι : Type*} (I : Finset ι)
    (c S M : ι → ℂ) :
    (∑ i ∈ I, c i * S i) =
      (∑ i ∈ I, c i * (S i - M i)) + ∑ i ∈ I, c i * M i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Both sides of the dispersion comparison are real before
partial summation. -/
theorem dispersion {ι : Type*} (I : Finset ι) (w B M : ι → ℝ) :
    (∑ i ∈ I, w i * (B i - M i)^2) =
      (∑ i ∈ I, w i * B i^2) - 2*(∑ i ∈ I, w i * B i * M i) +
        ∑ i ∈ I, w i * M i^2 := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem centering {ι : Type*} (I : Finset ι) (B : ι → ℝ) (M : ℝ)
    (h : ∑ i ∈ I, B i = I.card * M) :
    (∑ i ∈ I, (B i - M)^2) = (∑ i ∈ I, B i^2) - I.card * M^2 := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, nsmul_eq_mul]
  rw [h]
  ring

/-- ℓ is the progression modulus. z,w witness the two modular
inverses u,v. The congruence required by reciprocity is exact. -/
theorem switch_inverse {n t l h u v z w : ℤ}
    (ht : t = n + h*l) (hu : n*u = 1+l*z) (hv : t*v = 1+n*w) :
    z+h*v = n*(u*(z+h*v)-z*(u+w-v)) := by
  have he : l*(z+h*v) = n*(u+w-v) := by
    rw [ht] at hv
    linear_combination hv - hu
  linear_combination -z*he - (z+h*v)*hu

theorem switch_phase {n l h u v z b : ℝ}
    (hn : 0 < n) (hl : 0 < l)
    (hu : n*u = 1+l*z) (hz : z+h*v = n*b) :
    u/l = -h*v/n + 1/(n*l) + b := by
  field_simp
  linear_combination (n*l)*hu + (n*l^2)*hz

/-- The diagonal in the long variables is cheaper by about D/N. -/
theorem diagonal_scale {M N D : ℝ} (hm : 0 < M) (hn : 0 < N) :
    M*N / (M*N^2/D) = D/N := by field_simp; ring

/-- The lengths of the difference parameter and Poisson frequency
multiply to N/M, independently of the modulus scale D. -/
theorem frequency_product {M N D : ℝ} (hm : 0 < M) (hd : 0 < D) :
    N/D * (D/M) = N/M := by field_simp

/-- Exponents after the bilinear Kloosterman fraction estimate.
The first line controls the off-diagonal, the second the cross term. -/
theorem dispersion_margin {δ : ℝ} (hd : δ ≤ 21/1000) :
    2*δ - (1/2+δ)/12 ≤ -(17/12000) ∧
    3*δ/2 - (1/2+δ)/12 ≤ -(143/12000) := by
  constructor <;> linarith

theorem frequency_size {δ : ℝ} (hd : δ ≤ 21/1000) :
    2*δ < 11/150 ∧ 2*δ < 4/3*(1/2+δ) := by
  constructor <;> linarith

/-- Either orientation of the right-hand grouping has the
required length range. -/
theorem right_split {q j : ℝ}
    (hq : 23/100 ≤ q) (hq' : q ≤ 24/100)
    (hj : 25/100 ≤ j) (hj' : j ≤ 26/100) :
    48/100 ≤ q+j ∧ q+j ≤ 1/2 ∧ 1-(q+j) ≤ 52/100 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem endpoint_cells {q j t : ℝ}
    (hq : q ≤ 24/100) (hj : j ≤ 26/100)
    (h : 1/2-t ≤ q+j) : 24/100-t ≤ q ∧ 26/100-t ≤ j := by
  constructor <;> linarith

/-- On the additional left subrange a choice of two different
groupings keeps a fixed distance from the balanced endpoint. -/
theorem left_split {a b e s : ℝ}
    (ha : 201/1000 ≤ a) (ha' : a ≤ 202/1000)
    (hb : 203/1000 ≤ b) (hb' : b ≤ 204/1000)
    (he : 1929/10000 ≤ e) (he' : e ≤ 1/5)
    (hs : 75/1000 ≤ s) (hs' : s ≤ 119/1000) :
    (479/1000 ≤ a+b+s ∧ a+b+s ≤ 499/1000) ∨
    (501/1000 ≤ a+b+s ∧ a+b+s ≤ 521/1000) ∨
    (479/1000 ≤ a+e+s ∧ a+e+s ≤ 499/1000) ∨
    (501/1000 ≤ a+e+s ∧ a+e+s ≤ 521/1000) := by
  by_cases h : s ≤ 9/100
  · exact Or.inl ⟨by linarith, by linarith⟩
  by_cases h1 : a+e+s ≤ 499/1000
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h1⟩))
  by_cases h2 : 501/1000 ≤ a+e+s
  · exact Or.inr (Or.inr (Or.inr ⟨h2, by linarith⟩))
  exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

/-- The zero frequency in the progression variable is a full
variance over the units because inversion and multiplication by
the fixed shift permute them. -/
theorem variance_permutation {α : Type*} [Fintype α] (σ : Equiv.Perm α)
    (B : α → ℝ) (M : ℝ) :
    (∑ a, (B (σ a)-M)^2) = ∑ a, (B a-M)^2 :=
  Equiv.sum_comp σ (fun a => (B a-M)^2)

/-- A pair of rough variables in the same progression is coprime
when the difference multiplier is coprime to the first variable. -/
theorem switch_coprime {n t l h : ℕ} (ht : t = n + h*l)
    (hl : n.Coprime l) (hh : n.Coprime h) : n.Coprime t := by
  rw [ht, Nat.coprime_self_add_right]
  exact hh.mul_right hl

/-- Symmetric differences of the two product lengths can approach
the diagonal only in the short interval at the upper endpoints. -/
theorem boundary_saving {Q M : ℝ} (hq : 0 < Q) (hm : 0 < M) (h : M ≤ Q) :
    1 ≤ 2*Q^2 / (M*(2*Q)) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h hq.le]

theorem final_split {Δ large smallLeft smallRight good residual err : ℝ}
    (h : Δ = large + smallLeft + smallRight + err)
    (hr : smallRight = good + residual) :
    Δ - (large + residual) = smallLeft + good + err := by linarith

end BitstringSieve.CrossModuli
