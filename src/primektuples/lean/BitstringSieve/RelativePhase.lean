import BitstringSieve.JointSpectrum

/-!
Phase cancellation at a fixed shift. See RELATIVE_PHASE.md for
the application to prime products, including the conductor tests.
-/

open Finset
open scoped ComplexConjugate

namespace BitstringSieve.RelativePhase

/-- Pair opposite orderings of the two divisors of a nonzero difference. -/
theorem divisor_swap {α : Type*} [Fintype α] (swap : Equiv.Perm α)
    (w : α → ℂ) : ∑ k, (w k - w (swap k)) = 0 := by
  rw [sum_sub_distrib, Equiv.sum_comp swap, sub_self]

/-- Twisting the numerator by a unit is a permutation. On a
fixed pair of restriction spaces the same twist acts by a scalar. -/
theorem translate {α : Type*} [Fintype α] (σ : Equiv.Perm α)
    (P F T : α → ℂ) (z : ℂ)
    (hz : ∀ a, F (σ a) * conj (T (σ a)) = z * (F a * conj (T a))) :
    (∑ a, P a * (F a * conj (T a))) =
      ∑ a, (z * P (σ a)) * (F a * conj (T a)) := by
  calc
    _ = ∑ a, P (σ a) * (F (σ a) * conj (T (σ a))) :=
      (Equiv.sum_comp σ (fun a => P a * (F a * conj (T a)))).symm
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      rw [hz]
      ring

/-- Keep the phase through the whole sum over a coset of units. -/
theorem orbit_sum {α ι : Type*} [Fintype α] (H : Finset ι)
    (σ : ι → Equiv.Perm α) (P F T : α → ℂ) (z : ι → ℂ)
    (hz : ∀ t ∈ H, ∀ a, F (σ t a) * conj (T (σ t a)) =
        z t * (F a * conj (T a))) :
    (H.card : ℂ) * (∑ a, P a * (F a * conj (T a))) =
      ∑ a, (∑ t ∈ H, z t * P (σ t a)) * (F a * conj (T a)) := by
  simp only [sum_mul]
  rw [sum_comm (s := univ) (t := H)]
  calc
    _ = ∑ _t ∈ H, ∑ a, P a * (F a * conj (T a)) := by
      rw [sum_const, nsmul_eq_mul]
    _ = _ := sum_congr rfl fun t ht => translate (σ t) P F T (z t) (hz t ht)

/-- A sum of characters with a common restriction is an eigenvector
for every translation by the subgroup. -/
theorem common_restriction {α ι : Type*} (I : Finset ι)
    (σ : Equiv.Perm α) (x : ι → ℂ) (f : ι → α → ℂ) (z : ℂ)
    (hf : ∀ i ∈ I, ∀ a, f i (σ a) = z * f i a) (a : α) :
    (∑ i ∈ I, x i * f i (σ a)) = z * ∑ i ∈ I, x i * f i a := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [hf i hi]
  ring

theorem relative_eigenvalue {a b x y : ℂ} :
    (a*x) * conj (b*y) = (a*conj b) * (x*conj y) := by
  rw [map_mul]
  ring

/-- A uniform orbit bound replaces the unit multiplier in the
operator norm estimate. This includes any complex phases of the inputs. -/
theorem multiplier {α : Type*} [Fintype α] (P F T : α → ℂ)
    (B : ℝ) (hp : ∀ a, ‖P a‖ ≤ B) :
    ‖∑ a, P a * (F a * conj (T a))‖^2 ≤
      (B^2 * ∑ a, ‖F a‖^2) * ∑ a, ‖T a‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ
    (fun a => P a * (F a * conj (T a)))) 2
  simp only [norm_mul, RCLike.norm_conj, ← mul_assoc] at h
  simp only [← mul_assoc]
  refine le_trans h (ForcedPrime.pair_square univ (fun a => ‖P a‖ * ‖F a‖)
    (fun a => ‖T a‖) ?_ le_rfl)
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp a) 2)
    (sq_nonneg _)

theorem orbit_bound {α ι : Type*} [Fintype α] (H : Finset ι)
    (σ : ι → Equiv.Perm α) (P F T : α → ℂ) (z : ι → ℂ) (B : ℝ)
    (hz : ∀ t ∈ H, ∀ a, F (σ t a) * conj (T (σ t a)) =
        z t * (F a * conj (T a)))
    (hp : ∀ a, ‖∑ t ∈ H, z t * P (σ t a)‖ ≤ B) :
    (H.card : ℝ)^2 * ‖∑ a, P a * (F a * conj (T a))‖^2 ≤
      (B^2 * ∑ a, ‖F a‖^2) * ∑ a, ‖T a‖^2 := by
  have h := multiplier (fun a => ∑ t ∈ H, z t * P (σ t a)) F T B hp
  rw [← orbit_sum H σ P F T z hz, norm_mul, Complex.norm_natCast, mul_pow] at h
  exact h

/-- Squared Fourier energy on the shorter, additive grid of size L.
The summands have unit magnitude on their support. -/
theorem shorter_grid {ι α : Type*} [DecidableEq ι] (H : Finset ι) (D : Finset α)
    (w : ι → ℂ) (e : ι → α → ℂ) (L : ℝ)
    (hw : ∀ i ∈ H, ‖w i‖ = 1)
    (he : ∀ i ∈ H, ∀ j ∈ H, (∑ a ∈ D, e i a * conj (e j a)) =
      if i = j then (L : ℂ) else 0) :
    (∑ a ∈ D, ‖∑ i ∈ H, w i * e i a‖^2) = L * H.card := by
  rw [GaussPair.energy H D w e L he]
  suffices (∑ i ∈ H, ‖w i‖^2) = (H.card : ℝ) by rw [this]
  calc
    _ = ∑ _i ∈ H, (1 : ℝ) := sum_congr rfl fun i hi => by rw [hw i hi, one_pow]
    _ = _ := by simp

/-- At least H/(2G) distinct additive frequencies have the same
magnitude. The factor 2 allows for the prescribed shift. -/
theorem orbit_plancherel {α : Type*} (D U : Finset α) (Z : α → ℂ)
    (a : α) {L H G : ℝ} (hH : 0 < H) (hG : 0 ≤ G)
    (hU : U ⊆ D) (hc : H ≤ (2*G)*U.card)
    (hz : ∀ u ∈ U, ‖Z u‖ = ‖Z a‖)
    (he : ∑ u ∈ D, ‖Z u‖^2 = L * H) :
    ‖Z a‖^2 ≤ 2*G*L := by
  have h : (U.card : ℝ)*‖Z a‖^2 ≤ L * H := by
    calc
      _ = ∑ _u ∈ U, ‖Z a‖^2 := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ u ∈ U, ‖Z u‖^2 := sum_congr rfl fun i hi => by rw [hz i hi]
      _ ≤ ∑ u ∈ D, ‖Z u‖^2 := sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => sq_nonneg _
      _ = _ := he
  apply le_of_mul_le_mul_left _ hH
  calc
    _ ≤ (2*G*U.card)*‖Z a‖^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = 2*G*((U.card : ℝ)*‖Z a‖^2) := mul_assoc ..
    _ ≤ 2*G*(L*H) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Combine a family of orthogonal blocks. A and B bound the sums
of the squared input norms with the multiplicities of the edges. -/
theorem combine {ι : Type*} (E : Finset ι) (c : ι → ℂ)
    (x y : ι → ℝ) {R A B : ℝ}
    (hc : ∀ i ∈ E, ‖c i‖ ≤ R * (x i * y i))
    (hx : ∑ i ∈ E, x i ^ 2 ≤ A) (hy : ∑ i ∈ E, y i ^ 2 ≤ B) :
    ‖∑ i ∈ E, c i‖^2 ≤ R^2 * (A*B) := by
  have h : ‖∑ i ∈ E, c i‖ ≤ R * ∑ i ∈ E, x i * y i := by
    rw [mul_sum]
    exact (norm_sum_le E _).trans (sum_le_sum hc)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (ForcedPrime.pair_square E x y hx hy) (sq_nonneg _)

/-- A further character restriction obtained by averaging diagonal
unitary changes of the two inputs preserves a uniform bound. -/
theorem average_bound {ι : Type*} (H : Finset ι) (c : ι → ℂ)
    (B : ℝ) (hc : ∀ i ∈ H, ‖c i‖ ≤ B) :
    ‖∑ i ∈ H, c i‖ ≤ H.card * B := by
  calc
    _ ≤ ∑ i ∈ H, ‖c i‖ := norm_sum_le H _
    _ ≤ ∑ _i ∈ H, B := sum_le_sum hc
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- A nontrivial character sum vanishes. Translation by a member
on which the character is nontrivial gives the permutation. -/
theorem mask_zero {α : Type*} [Fintype α] (f : α → ℂ)
    (σ : Equiv.Perm α) (c : ℂ) (hc : c ≠ 1)
    (hf : ∀ a, f (σ a) = c * f a) : ∑ a, f a = 0 := by
  have h : c * (∑ a, f a) = ∑ a, f a := by
    rw [mul_sum]
    exact (sum_congr rfl fun a _ => (hf a).symm).trans (Equiv.sum_comp σ f)
  have he : (c-1) * (∑ a, f a) = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hc)

/-- Restricting the two character indices jointly is an average
of separate diagonal multipliers on the left and on the right. -/
theorem mask_expansion {α ι κ : Type*} (H : Finset α)
    (I : Finset ι) (J : Finset κ)
    (Z : ι → κ → ℂ) (u : ι → α → ℂ) (v : κ → α → ℂ) (w : α → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, Z i j * ∑ a ∈ H, w a * u i a * v j a) =
      ∑ a ∈ H, ∑ i ∈ I, ∑ j ∈ J, w a * (u i a * v j a * Z i j) := by
  simp only [mul_sum]
  rw [sum_comm (s := H) (t := I)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := H) (t := J)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  ring

/-- Two long free positions with enough length for their squares
leave no loss on a third position. -/
theorem two_squares {S x y z : ℝ} (h1 : S ≤ 2*x) (h2 : S ≤ 2*y)
    (h3 : x+y+z ≤ S) (hz : 0 ≤ z) : z = 0 := by linarith

theorem only_two_long {S x y : ℝ} (h1 : S ≤ x) (h2 : S ≤ 2*y)
    (h3 : x+y ≤ S) (hp : 0 ≤ S) : S = 0 := by linarith

/-- Rule out short denominators at the balanced cutoff. -/
theorem short_left {u m x : ℝ} (hu : 0 < u) (hu' : u ≤ 488/1000)
    (hx : x ≤ max 0 (u-312/1000)) (hm : m ≤ 2*x+94/1000)
    (hm' : m ≤ 5*x) : m < u := by
  rw [max_def] at hx
  split_ifs at hx <;> linarith

theorem short_block {z m n S T h k f u : ℝ} (hu : u ≤ 465/1000)
    (hs : z+m = S+h) (ht : z+n = T+k) (hh : 0 ≤ h)
    (hm : m ≤ 2/5*S+94/1000) (hm' : m < u)
    (hn : n ≤ 2*f) (hk : 0 ≤ k) (hT : 0 ≤ T)
    (hc : 93/1000*(T+f) ≤ 513/1000*max 0 (u-382/1000-2*k)) :
    m+n < u := by
  have hp := JointSpectrum.common hs ht hh hm hn
  rw [max_def] at hc
  split_ifs at hc <;> linarith

theorem right_loss {z m n S T h k f u : ℝ} (hu : u ≤ 1/2)
    (hs : z+m = S+h) (ht : z+n = T+k) (hh : 0 ≤ h)
    (hm : m ≤ 2/5*S+11/100) (hn : n ≤ 2*f)
    (hk : 2/100 ≤ k) (hT : 0 ≤ T) (hf : 0 ≤ f)
    (hc : 93/1000*(T+f) ≤ 513/1000*max 0 (u-382/1000-2*k))
    (hp : u ≤ m+n) (hn' : 0 ≤ n) : n = 0 ∧ T = 0 := by
  have hw := JointSpectrum.common hs ht hh hm hn
  rw [max_def] at hc
  split_ifs at hc <;> constructor <;> linarith

theorem small_right {z m S h k u : ℝ}
    (hs : z+m = S+h) (hk : z = k) (hh : 0 ≤ h)
    (h1 : 5*m ≤ S+3/2) (hm : u ≤ m) :
    u-k ≤ 3*(1/2-u) := by linarith

theorem left_unmarked {u x h : ℝ} (hu : 465/1000 ≤ u) (hu' : u ≤ 1/2)
    (hh : 57/1000 ≤ h) (hh' : h ≤ 31/100)
    (hx : x ≤ max 0 (u-312/1000-2*h)) :
    5*x+h+65/1000 < u := by
  rw [max_def] at hx
  split_ifs at hx <;> linarith

theorem left_marked {u x h S : ℝ} (hu : 465/1000 ≤ u) (hu' : u ≤ 1/2)
    (hh : 73/1000 ≤ h) (hh' : h ≤ 31/100)
    (hx : 5*x ≤ S+281/10000)
    (h4 : S ≤ 4*x+max 0 (u-312/1000-2*h))
    (h3 : S ≤ 3*x+max 0 (391/1000-2*h)) :
    S+h+65/1000 < u := by
  by_cases hcut : h ≤ 2/10
  · rw [max_def] at h4
    split_ifs at h4 <;> linarith
  · rw [max_eq_left (by linarith : 391/1000-2*h ≤ 0)] at h3
    linarith

theorem small_left {u h n : ℝ} (hn : 3*n ≤ 1+h) (hp : u ≤ n) :
    u-h ≤ 2*(1/2-u) := by linarith

theorem remaining_left {z S h m n u : ℝ}
    (hs : z+m = S+h) (hn : n ≤ z+65/1000) (hp : u ≤ m+n) :
    u ≤ S+h+65/1000 := by linarith

end BitstringSieve.RelativePhase
