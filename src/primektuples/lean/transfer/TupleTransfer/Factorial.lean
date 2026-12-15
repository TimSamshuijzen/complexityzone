import BitstringSieve.Density
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# A bounded error for the weighted logarithm of the sieve product

Legendre's factorial valuations place the weighted sum between two
expressions involving log(n!). Only an upper estimate for the prime
count is needed in the error term.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Mertens

noncomputable section

def weight (p : ℕ) := -log (1 - 1 / (p:ℝ))
def remainder (p : ℕ) := log p / ((p:ℝ) * (p-1))
def mass (n : ℕ) := ∑ p ∈ (n+1).primesBelow, weight p
def weighted (n : ℕ) := ∑ p ∈ (n+1).primesBelow, log p * weight p

theorem cast_prime {p : ℕ} (hp : p.Prime) : (1:ℝ) < p := by exact_mod_cast hp.one_lt

theorem weight_bounds {p : ℕ} (hp : p.Prime) :
    1 / (p:ℝ) ≤ weight p ∧ weight p ≤ 1 / ((p:ℝ)-1) := by
  have h := cast_prime hp
  have h' : (0:ℝ) < p := by linarith
  have hx : (0:ℝ) < 1 - 1 / (p:ℝ) := sub_pos.mpr ((div_lt_one h').mpr h)
  unfold weight
  constructor
  · linarith [log_le_sub_one_of_pos hx]
  have he : (1 - 1 / (p:ℝ))⁻¹ = 1 + 1 / ((p:ℝ)-1) := by
    have := sub_pos.mpr h
    rw [show 1 - 1 / (p:ℝ) = ((p:ℝ)-1)/p by field_simp]
    field_simp
  linarith [one_sub_inv_le_log_of_pos hx]

theorem mass_eq (n : ℕ) : mass n = -log (rho {0} n) := by
  rw [rho_eq_prod]
  simp only [nu_singleton,Nat.cast_one]
  rw [Real.log_prod]
  · simp [mass,weight,Nat.primesBelow]
  intro p hp
  have h := cast_prime (mem_filter.mp hp).2
  exact (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr h)).ne'

theorem remainder_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ remainder p :=
  div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (cast_prime hp).le))

def allowance : ℝ := ∑' n : ℕ, 4 * (1 / (n:ℝ)^((2:ℝ)-1/2))

theorem allowance_nonneg : 0 ≤ allowance := tsum_nonneg fun _ => by positivity

theorem remainder_sum (n : ℕ) : ∑ p ∈ (n+1).primesBelow, remainder p ≤ allowance := by
  refine le_trans (b := ∑ p ∈ (n+1).primesBelow, 4 * (1 / (p:ℝ)^((2:ℝ)-1/2))) ?_
    (((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2-1/2)).mul_left 4).sum_le_tsum _
      (fun _ _ => by positivity))
  apply sum_le_sum
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith
  rw [remainder,Real.rpow_sub hp0,Real.rpow_two,one_div_div]
  refine le_trans (div_le_div_of_nonneg_right
    (Real.log_le_rpow_div hp0.le (by norm_num : (0:ℝ) < 1/2)) (by positivity)) ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right h (show 0 ≤ (p:ℝ) * (p:ℝ)^((1:ℝ)/2) by positivity)
  linarith only [he]

theorem log_factorial_eq (n : ℕ) :
    log n.factorial = ∑ p ∈ (n+1).primesBelow, (padicValNat p n.factorial:ℝ) * log p := by
  have he : n.factorial.primeFactors = (n+1).primesBelow := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesBelow]
    by_cases hp : p.Prime
    · simp [hp,hp.dvd_factorial,Nat.factorial_ne_zero,Nat.lt_succ_iff]
    simp [hp]
  have ht := Nat.factorization_prod_pow_eq_self n.factorial_ne_zero
  rw [Nat.prod_factorization_eq_prod_primeFactors,he] at ht
  have hx := congrArg (fun m : ℕ => log (m:ℝ)) ht.symm
  simp only [Nat.cast_prod,Nat.cast_pow] at hx
  rw [Real.log_prod] at hx
  · refine hx.trans (sum_congr rfl fun p hp => ?_)
    rw [Real.log_pow,Nat.factorization_def _ (Nat.mem_primesBelow.mp hp).2]
  intro p hp
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero)

theorem log_factorial_bounds {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * log n - n ≤ log n.factorial ∧ log n.factorial ≤ (n:ℝ) * log n := by
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  constructor
  · have h := log_le_log (by positivity) (pow_div_factorial_le_exp (n:ℝ) (by positivity) n)
    rw [log_exp,log_div (by positivity) hf.ne',log_pow] at h
    linarith
  · rw [← log_pow]
    exact log_le_log hf (by exact_mod_cast Nat.factorial_le_pow n)

theorem valuation_bounds {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n:ℝ)/p - 1 ≤ padicValNat p n.factorial ∧
      (padicValNat p n.factorial:ℝ) ≤ (n:ℝ)/((p:ℝ)-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    have hv : n/p ≤ padicValNat p n.factorial := by
      rw [← padicValNat_mul_div_factorial,padicValNat_factorial_mul]
      omega
    exact_mod_cast (Nat.lt_mul_div_succ n hp0).le.trans
      ((Nat.mul_le_mul_left p (Nat.succ_le_succ hv)).trans_eq (mul_comm _ _))
  rw [le_div_iff₀ (sub_pos.mpr (cast_prime hp)),mul_comm,← Nat.cast_one (R := ℝ),
    ← Nat.cast_sub hp0]
  exact_mod_cast (sub_one_mul_padicValNat_factorial (p := p) n).le.trans (Nat.sub_le _ _)

theorem weighted_bounds {n : ℕ} (hn : 0 < n) :
    log n - 1 - allowance ≤ weighted n ∧
    weighted n ≤ log n + ((n+1).primesBelow.card:ℝ) * log n / n + allowance := by
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨hl,hu⟩ := log_factorial_bounds hn
  rw [log_factorial_eq] at hl hu
  let P := (n+1).primesBelow
  have step (p : ℕ) (hp : p ∈ P) :
      (padicValNat p n.factorial:ℝ) * log p ≤ n * (log p * weight p + remainder p) ∧
      n * (log p * weight p - remainder p) ≤ (padicValNat p n.factorial:ℝ) * log p + log n := by
    obtain ⟨hle,hpr⟩ := Nat.mem_primesBelow.mp hp
    have hlog := log_natCast_nonneg p
    have hpos := cast_prime hpr
    have hp0 : (0:ℝ) < p := by linarith
    have hp1 := sub_pos.mpr hpos
    have he : log p * (1/((p:ℝ)-1)) = log p * (1/(p:ℝ)) + remainder p := by
      rw [remainder]; field_simp; ring
    obtain ⟨hv,hw⟩ := valuation_bounds hpr n
    obtain ⟨hl',hu'⟩ := weight_bounds hpr
    constructor
    · refine (mul_le_mul_of_nonneg_right hw hlog).trans ?_
      rw [show (n:ℝ)/((p:ℝ)-1) * log p = n * (log p * (1/((p:ℝ)-1))) by ring,he]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hl' hlog) _) hn'.le
    have hb := mul_le_mul_of_nonneg_left hu' hlog
    rw [he] at hb
    refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hb) hn'.le).trans ?_
    rw [show (n:ℝ) * (log p * (1/(p:ℝ))) = (n:ℝ) / p * log p by ring]
    linarith only [mul_le_mul_of_nonneg_right hv hlog,
      log_le_log hp0 (Nat.cast_le.mpr (Nat.le_of_lt_succ hle))]
  have h₁ := sum_le_sum (s := P) (fun p hp => (step p hp).1)
  have h₂ := sum_le_sum (s := P) (fun p hp => (step p hp).2)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at h₁ h₂
  have hr := mul_le_mul_of_nonneg_left (remainder_sum n) hn'.le
  unfold P at h₁ h₂
  unfold weighted
  constructor
  · apply le_of_mul_le_mul_left _ hn'
    linarith
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hn']
  linarith

end
end TupleTransfer.Mertens
