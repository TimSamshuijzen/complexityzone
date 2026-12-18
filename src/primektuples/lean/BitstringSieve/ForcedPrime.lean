import BitstringSieve.SingleHit

/-!
The large prime in the remaining single-hit correlation.
See FORCED_PRIME.md for the analytic estimates. The finite sum
bounds allow arbitrary complex coefficients and a fixed shift.
-/

open Finset
namespace BitstringSieve.ForcedPrime

theorem forced {A B E U R W : ℝ} (ha : 201/1000 ≤ A) (ha' : A ≤ 202/1000)
    (hb : 203/1000 ≤ B) (hb' : B ≤ 204/1000)
    (he : 1929/10000 ≤ E) (he' : E ≤ 1/5)
    (hu : U = 0 ∨ (22/300 ≤ U ∧ U ≤ 1929/10000))
    (hw : 999/1000 ≤ W) (hw' : W ≤ 1) (hm : A+B+E+U+R = W) :
    1/5 < R ∧ R ≤ 4031/10000 ∧ (U = 0 → 393/1000 ≤ R) ∧
    404/1000 ≤ A+B ∧ A+B ≤ 406/1000 := by
  rcases hu with h | ⟨h,h'⟩ <;>
    refine ⟨?_,?_,fun hz => ?_,?_,?_⟩ <;> linarith

theorem other_product {Q J : ℝ} (hq : 23/100 ≤ Q) (hq' : Q ≤ 24/100)
    (hj : 25/100 ≤ J) (hj' : J ≤ 26/100) :
    48/100 ≤ Q+J ∧ Q+J ≤ 1/2 := by
  constructor <;> linarith

/-- Two possible choices of a prime above the band must coincide. -/
theorem unique_prime {c l s r l' s' r' Z : ℕ}
    (h : c = l*s*r) (h' : c = l'*s'*r')
    (hl : 0 < l') (hs : 0 < s') (hu : l' ≤ Z) (hv : s' ≤ Z)
    (hr : Z < r) (hp : r.Prime) (hp' : r'.Prime) : r = r' := by
  have hd : r ∣ l'*s'*r' := by rw [← h', h]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp hd with d | d
  · rcases hp.dvd_mul.mp d with d | d
    · have := Nat.le_of_dvd hl d; omega
    · have := Nat.le_of_dvd hs d; omega
  · exact (Nat.prime_dvd_prime_iff_eq hp hp').mp d

/-- Each side has two factors of complementary exponents. The
positive parts are the losses in the two hybrid mean squares. -/
theorem two_losses {v u m δ : ℝ}
    (hu' : u ≤ v) (hv : 3*v + δ ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hm : 2/5 ≤ m) (hm' : m ≤ 3/5) :
    max 0 (u+v-m) + max 0 (u+v-(1-m)) ≤ max 0 (u-δ) := by
  have h₀ := le_max_left (0:ℝ) (u-δ)
  have h₁ := le_max_right (0:ℝ) (u-δ)
  rw [max_def 0 (u+v-m), max_def 0 (u+v-(1-m))]
  split_ifs <;> linarith

/-- After summing the reduced numerators the Gauss saving dominates
the combined losses by half the smaller of u and δ. -/
theorem gain {u v m n δ : ℝ}
    (hu' : u ≤ v) (hv : 3*v + δ ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hm : 2/5 ≤ m) (hm' : m ≤ 3/5) (hn : 2/5 ≤ n) (hn' : n ≤ 3/5) :
    -u/2 + (max 0 (u+v-m) + max 0 (u+v-(1-m)) +
            max 0 (u+v-n) + max 0 (u+v-(1-n)))/4 ≤ -min u δ/2 := by
  have a := two_losses hu' hv hd hd' hm hm'
  have b := two_losses hu' hv hd hd' hn hn'
  rcases le_total u δ with h | h
  · rw [min_eq_left h]
    rw [max_eq_left (sub_nonpos.mpr h)] at a b
    linarith
  · rw [min_eq_right h]
    rw [max_eq_right (sub_nonneg.mpr h)] at a b
    linarith

/-- If the original factors have sizes M,N and g divides the
modulus budget, the reduced lengths pay no extra loss. -/
theorem reduced_length {D T Q M h k b : ℝ} (hd : 0 ≤ D)
    (ht : 0 ≤ T) (hm : 0 < M) (hh : 1 ≤ h)
    (hb : k ≤ h) (hq : D*h ≤ Q) (hT : Q*T ≤ b) :
    D*T ≤ b/h ∧ D^2*T/(M/k) ≤ Q*b/M := by
  have hh' : 0 < h := by linarith
  have hq' := le_trans (mul_nonneg hd hh'.le) hq
  have hx : D*T*h ≤ b := by
    calc D*T*h = D*h*T := by ring
         _ ≤ Q*T := mul_le_mul_of_nonneg_right hq ht
         _ ≤ b := hT
  have hy : D*T ≤ b := le_trans (le_mul_of_one_le_right (mul_nonneg hd ht) hh) hx
  have hz : D*k ≤ Q := le_trans (mul_le_mul_of_nonneg_left hb hd) hq
  refine ⟨(le_div_iff₀ hh').mpr hx, ?_⟩
  rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hm]
  calc D^2*T*k = (D*k)*(D*T) := by ring
       _ ≤ Q*b := mul_le_mul hz hy (mul_nonneg hd ht) hq'

/-- The extra conductor in the final character sum is at most
the whole denominator. This bookkeeping includes nonunit products. -/
theorem conductor_factor {h d v q : ℝ}
    (hd : 0 < d) (hv : 0 < v) (he : q = h*d*v) :
    (1/(d*v))^2*d*q = h/v := by
  rw [he]
  field_simp
  ring

/-- Collapse the two character expansions before taking absolute
values. The phase at the fixed shift is in K. -/
theorem expansion {ι κ α : Type*} (I : Finset ι) (J : Finset κ)
    (A : Finset α) (x : ι → ℂ) (y : κ → ℂ)
    (f : ι → α → ℂ) (g : κ → α → ℂ) (K : α → ℂ) :
    (∑ a ∈ A, K a * (∑ i ∈ I, x i * f i a) * (∑ j ∈ J, y j * g j a)) =
    ∑ i ∈ I, ∑ j ∈ J, x i * y j * ∑ a ∈ A, K a * f i a * g j a := by
  simp only [mul_sum]
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  ring

theorem shift_bound {ι κ α : Type*} (I : Finset ι) (J : Finset κ)
    (A : Finset α) (x : ι → ℂ) (y : κ → ℂ)
    (f : ι → α → ℂ) (g : κ → α → ℂ) (K : α → ℂ) (B : ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ J, ‖∑ a ∈ A, K a * f i a * g j a‖ ≤ B) :
    ‖∑ a ∈ A, K a * (∑ i ∈ I, x i * f i a) * (∑ j ∈ J, y j * g j a)‖ ≤
      (∑ i ∈ I, ‖x i‖) * (∑ j ∈ J, ‖y j‖) * B := by
  rw [expansion, sum_mul, sum_mul]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun i hi => ?_)
  rw [mul_sum, sum_mul]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun j hj => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (h i hi j hj) (by positivity)

/-- The diagonal of the full additive transform picks out the
prescribed shift. The input is orthogonality for a finite grid. -/
theorem extract {ι κ α : Type*} (I : Finset ι) (J : Finset κ)
    (A : Finset α) (x : ι → ℂ) (y : κ → ℂ)
    (f : ι → α → ℂ) (g : κ → α → ℂ) (K : α → ℂ)
    (R : ι → κ → Prop) [∀ i j, Decidable (R i j)]
    (ho : ∀ i ∈ I, ∀ j ∈ J,
      (∑ a ∈ A, K a * f i a * g j a) = if R i j then (1:ℂ) else 0) :
    (∑ a ∈ A, K a * (∑ i ∈ I, x i * f i a) * (∑ j ∈ J, y j * g j a)) =
    ∑ i ∈ I, ∑ j ∈ J, if R i j then x i * y j else 0 := by
  rw [expansion]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [ho i hi j hj]
  split <;> simp

/-- Cross terms across denominators need only two mean squares. -/
theorem pair_square {ι : Type*} (I : Finset ι) (x y : ι → ℝ)
    {A B : ℝ} (hx : ∑ i ∈ I, x i ^ 2 ≤ A) (hy : ∑ i ∈ I, y i ^ 2 ≤ B) :
    (∑ i ∈ I, x i * y i) ^ 2 ≤ A * B := by
  refine le_trans (sum_mul_sq_le_sq_mul_sq I x y) ?_
  have ha := le_trans (sum_nonneg (fun i (_ : i ∈ I) => sq_nonneg (x i))) hx
  exact mul_le_mul hx hy (sum_nonneg fun i _ => sq_nonneg _) ha

theorem minor_exponent {u v : ℝ} (hu : v ≤ u) (hu' : u ≤ 1-v)
    (hv : v ≤ 1/3) (m : ℝ) (hm : 2/5 ≤ m) (hm' : m ≤ 3/5) :
    -u ≤ -v ∧ -m ≤ -v ∧ -(1-m) ≤ -v ∧ u-1 ≤ -v := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem exceptional_count {ι : Type*} (I : Finset ι) (e : ι → ℂ)
    {δ Y : ℝ} (hd : 0 ≤ δ) (he : ∑ i ∈ I, ‖e i‖ ^ 2 ≤ Y) :
    ((I.filter fun i => δ ≤ ‖e i‖).card : ℝ) * δ^2 ≤ Y := by
  let T := I.filter fun i => δ ≤ ‖e i‖
  calc (T.card : ℝ) * δ^2 = ∑ _i ∈ T, δ^2 := by rw [sum_const, nsmul_eq_mul]
       _ ≤ ∑ i ∈ T, ‖e i‖ ^ 2 := sum_le_sum fun i hi =>
         pow_le_pow_left₀ hd (mem_filter.mp hi).2 2
       _ ≤ ∑ i ∈ I, ‖e i‖ ^ 2 :=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg _
       _ ≤ Y := he

/-- The factor 91.7 uses centering before applying the comparison.
This certificate is for s prime of exponent at most .074. -/
theorem short_constant :
    (917:ℚ)/10 * (3615/100000) * (74/1000-22/300) /
      ((22/300)*(394/1000-22/300)) < 94/1000 := by norm_num

theorem short_kernel {u D : ℝ} (hd : 394/1000 ≤ D)
    (hu : 22/300 ≤ u) (hu' : u ≤ 74/1000) :
    (22/300)*(394/1000-22/300) ≤ u*(D-u) := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ u) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 394/1000-u-22/300)]

/-- Subtracting the same comparison mean as in the main term
leaves the complementary frequencies and an approximation error. -/
theorem center {H M A B : ℝ} (h : H = A + B) :
    H - M = B + (A - M) := by linarith

theorem transfer {Z S H M : ℝ} (hm : M ≤ 2201/10000)
    (hs : S ≤ H + 4442/1000) (hz : 855/1000 ≤ Z + H) :
    (H - M ≤ 94/1000 → S ≤ 47561/10000 ∧ 5409/10000 ≤ Z) ∧
    (H - M ≤ 979/10000 → S ≤ 476/100) ∧
    (H - M ≤ 634/1000 → 9/10000 ≤ Z) := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => ?_,fun h => ?_⟩ <;> linarith

end BitstringSieve.ForcedPrime
