import Mathlib
import BitstringSieve.DepthTransfer

/-!
A sieve for the values cd(cd+2) on a finite set of points. At each prime the
surviving fraction in the plane is the product of the singleton and twin
factors. The only required input is a bound for unsifted divisibility counts.
-/
open Finset Real
namespace BitstringSieve.Quad
open Depth
noncomputable section

def frac (H : Finset ℕ) (i : ℕ) := (nu H (prm (i+1)) : ℝ) / prm (i+1)

def bad (i : ℕ) : ℝ := 1 - (1 - frac {0} i) * (1 - frac {0, 2} i)

def density (n : ℕ) := rho {0} (prm n) * rho {0,2} (prm n)

def A := exponent {0} + exponent {0, 2}

theorem A_pos : 0 < A := Nat.add_pos_left (exponent_pos _) _

theorem bad_nonneg (i : ℕ) : 0 ≤ bad i := by
  have h (H : Finset ℕ) : 0 ≤ frac H i := by unfold frac; positivity
  exact sub_nonneg.mpr (mul_le_one₀ (sub_le_self _ (h _))
    (factor_nonneg (prm_pos _) _) (sub_le_self _ (h _)))

theorem density_pos (n : ℕ) : 0 < density n :=
  mul_pos (rho_pos single_admissible _) (rho_pos twins_admissible _)

theorem density_next (n : ℕ) : density (n+1) = density n * (1 - bad n) := by
  unfold density bad frac
  rw [rho_prm_succ, rho_prm_succ]
  ring

def W (n : ℕ) : ℝ := density n * scale n ^ A

theorem W_nonneg (n : ℕ) : 0 ≤ W n :=
  mul_nonneg (density_pos _).le (pow_nonneg (scale_pos _).le _)

theorem W_next (n : ℕ) : W n * (1 + 2 * bad n) ≤ W (n+1) := by
  have hw (i : ℕ) : W i = weight {0} i * weight {0,2} i := by
    rw [W, A, density, weight, weight, pow_add]; ring
  have h (H : Finset ℕ) : 0 ≤ frac H n := by unfold frac; positivity
  have h1 : 1 + 2 * bad n ≤ (1 + 2 * frac {0} n) * (1 + 2 * frac {0,2} n) := by
    unfold bad
    nlinarith [mul_nonneg (h {0}) (h {0,2})]
  refine (mul_le_mul_of_nonneg_left h1 (W_nonneg n)).trans ?_
  rw [hw, hw, mul_mul_mul_comm]
  exact mul_le_mul (weight_step single_admissible n) (weight_step twins_admissible n)
    (mul_nonneg (weight_nonneg _ _) (by have := h {0,2}; positivity)) (weight_nonneg _ _)

theorem W_large (n : ℕ) {t : ℝ} (ht : 1 ≤ t)
    (hs : log t ≤ 2 * (A : ℝ) * log (prm (n+1))) :
    density n ≤ rate A t * W n := by
  have ha := A_pos
  have hl := log_nonneg ht
  have h1 := log_le_log (Nat.cast_pos.mpr (prm_pos (n+1)) : (0 : ℝ) < prm (n+1))
    (show (prm (n+1) : ℝ) ≤ 2 * prm n by exact_mod_cast next_le_twice n)
  rw [log_mul (by norm_num) (Nat.cast_ne_zero.mpr (prm_pos _).ne')] at h1
  have h2 : 1 ≤ 6 * (A : ℝ) / (A + log t) * scale n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [scale_lower n, log_two_lt_d9, log_prm_nonneg n,
      mul_le_mul_of_nonneg_left (show log (prm (n+1)) ≤ scale n by
        linarith [scale_lower n, log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) A)]
  rw [W, mul_left_comm, rate, ← mul_pow]
  exact le_mul_of_one_le_right (density_pos _).le (one_le_pow₀ h2)

variable {ι : Type*} (S : Finset ι) (f : ι → ℕ)

/-- Require divisibility at the indices in s and exclude all primes through p_n. -/
def sift (n : ℕ) (s : Finset ℕ) : Finset ι :=
  S.filter fun x => (∀ i ∈ s, prm (i+1) ∣ f x) ∧ Nat.Coprime (f x) (primorial (prm n))

theorem sift_next (n : ℕ) (s : Finset ℕ) :
    (sift S f (n+1) s).card + (sift S f n (insert n s)).card = (sift S f n s).card := by
  let D := fun x => prm (n+1) ∣ f x
  have h₁ : sift S f (n+1) s = (sift S f n s).filter fun x => ¬D x := by
    ext x
    simp only [sift, mem_filter, primorial_prm_succ, Nat.coprime_mul_iff_right,
      (prm_succ_prime n).coprime_iff_not_dvd.symm, D]
    rw [Nat.coprime_comm (n := f x) (m := prm (n+1)), (prm_succ_prime n).coprime_iff_not_dvd]
    tauto
  have h₂ : sift S f n (insert n s) = (sift S f n s).filter D := by
    ext x
    simp only [sift, mem_filter, forall_mem_insert, D]
    tauto
  rw [h₁, h₂, add_comm, filter_card_add_filter_neg_card_eq_card]

def modulus (s : Finset ℕ) : ℝ := ∏ i ∈ s, (prm (i+1) : ℝ)

def mass (X : ℝ) (s : Finset ℕ) : ℝ := X * ∏ i ∈ s, bad i

theorem modulus_pos (s : Finset ℕ) : 0 < modulus s :=
  prod_pos fun _ _ => Nat.cast_pos.mpr (prm_pos _)

theorem mass_nonneg {X : ℝ} (hX : 0 ≤ X) (s : Finset ℕ) : 0 ≤ mass X s :=
  mul_nonneg hX (prod_nonneg fun _ _ => bad_nonneg _)

/-- The unsifted count at squarefree modulus d has relative error at most d/R. -/
def Level (X R : ℝ) : Prop :=
  ∀ s, modulus s ≤ R →
    |((sift S f 0 s).card : ℝ) - mass X s| ≤ mass X s / (R / modulus s)

variable {S f}

set_option maxHeartbeats 850000 in
theorem sift_error {X R : ℝ} (hX : 0 ≤ X) (h : Level S f X R) (n : ℕ) :
    ∀ s : Finset ℕ, (∀ i ∈ s, n ≤ i) → modulus s ≤ R →
    |((sift S f n s).card : ℝ) - mass X s * density n| ≤
      mass X s * (rate A (R / modulus s) * W n) := by
  induction n with
  | zero =>
    intro s _ hs
    have h₀ : density 0 = 1 := by rw [density, rho_prm_zero, rho_prm_zero, mul_one]
    have hw : W 0 = 1 := by simp [W, h₀, scale]
    rw [h₀, hw, mul_one, mul_one]
    refine (h s hs).trans ?_
    have ht := (one_le_div (modulus_pos s)).mpr hs
    have ht₀ := lt_of_lt_of_le zero_lt_one ht
    rw [div_le_iff₀ ht₀, mul_assoc, mul_comm _ (R / modulus s)]
    apply le_mul_of_one_le_right (mass_nonneg hX _)
    refine le_trans ?_ (rate_mono A_pos le_rfl ht)
    rw [one_mul, rate, log_one, add_zero, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr A_pos.ne')]
    exact one_le_pow₀ (by norm_num)
  | succ n ih =>
    intro s hi hs
    let t := R / modulus s
    let p : ℝ := prm (n+1)
    let M := mass X s
    let E := M * (rate A t * W n)
    have ht : 1 ≤ t := (one_le_div (modulus_pos s)).mpr hs
    have hp : 1 ≤ p := by unfold p; exact_mod_cast (show 1 ≤ prm (n+1) from prm_pos _)
    have hp₀ : 0 < p := zero_lt_one.trans_le hp
    have hM : 0 ≤ M := mass_nonneg hX s
    have hE : E * (1 + 2 * bad n) ≤ M * (rate A t * W (n+1)) := by
      unfold E
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (W_next n)
        (rate_pos A_pos ht).le) hM
    have hprev : |((sift S f n s).card : ℝ) - M * density n| ≤ E :=
      ih s (fun i h => (hi i h).trans' (Nat.le_succ n)) hs
    have hsplit : ((sift S f (n+1) s).card : ℝ) + (sift S f n (insert n s)).card =
        (sift S f n s).card := by exact_mod_cast sift_next S f n s
    rw [density_next]
    refine le_trans ?_ hE
    by_cases hsmall : 2 * (A : ℝ) * log p ≤ log t
    · have hpt : p ≤ t := by
        have ha : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A from A_pos)
        rw [← log_le_log_iff hp₀ (zero_lt_one.trans_le ht)]
        nlinarith [log_nonneg hp]
      have hns : n ∉ s := fun h => (Nat.lt_irrefl n) (hi n h)
      have hd : modulus (insert n s) = modulus s * p := by
        rw [modulus, prod_insert hns, mul_comm]; rfl
      have hmd : modulus (insert n s) ≤ R := by
        rw [hd, mul_comm]
        exact (le_div_iff₀ (modulus_pos s)).mp hpt
      have hm : mass X (insert n s) = M * bad n := by
        rw [mass, prod_insert hns, mul_comm (bad n), ← mul_assoc]; rfl
      have hnew := ih (insert n s) (by
        intro i hi'
        rcases mem_insert.mp hi' with rfl | hi'
        · exact le_rfl
        · exact le_of_lt (hi i hi')) hmd
      rw [hm, hd, ← div_div] at hnew
      have hnew' : |((sift S f n (insert n s)).card : ℝ) - M * bad n * density n| ≤
          E * (2 * bad n) := by
        refine hnew.trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (small_step A_pos hp hpt hsmall) (W_nonneg n))
          (mul_nonneg hM (bad_nonneg n))).trans_eq ?_)
        unfold E
        ring
      rw [show ((sift S f (n+1) s).card : ℝ) - M * (density n * (1 - bad n)) =
        (((sift S f n s).card : ℝ) - M * density n) -
        (((sift S f n (insert n s)).card : ℝ) - M * bad n * density n) by rw [← hsplit]; ring]
      exact (abs_sub _ _).trans ((add_le_add hprev hnew').trans (by linarith))
    · have hb : M * density n ≤ E :=
        mul_le_mul_of_nonneg_left (W_large n ht (le_of_not_ge hsmall)) hM
      have h₁ := mul_le_mul_of_nonneg_right hb (bad_nonneg n)
      have h₂ := mul_nonneg (mul_nonneg hM (density_pos n).le) (bad_nonneg n)
      have h₃ := Nat.cast_nonneg (α := ℝ) (sift S f (n+1) s).card
      have h₄ := Nat.cast_nonneg (α := ℝ) (sift S f n (insert n s)).card
      change |((sift S f (n+1) s).card : ℝ) - M * (density n * (1 - bad n))| ≤ _
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hprev).2]

def sieveCost : ℝ := 1 + (18 * (A : ℝ)) ^ A

theorem sift_upper {X : ℝ} (hX : 0 ≤ X) {m : ℕ} (h : Level S f X (prm m)) :
    ((sift S f m ∅).card : ℝ) ≤ sieveCost * X * density m := by
  have he := sift_error hX h m ∅ (by simp) (by
    simp only [modulus, prod_empty]
    exact_mod_cast (show 1 ≤ prm m from prm_pos _))
  simp only [modulus, mass, prod_empty, mul_one, div_one] at he
  have h₁ := mul_le_mul_of_nonneg_left (scale_rate A_pos m le_rfl)
    (mul_nonneg hX (density_pos m).le)
  unfold W at he
  unfold sieveCost
  linarith only [(abs_le.mp he).2, h₁]

end
end BitstringSieve.Quad
