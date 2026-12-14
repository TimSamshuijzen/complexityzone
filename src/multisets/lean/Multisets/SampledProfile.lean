import Multisets.PrimeFourier
import Multisets.ProfileRegularity

/-!
# Sampling a bounded profile on the product scale

The polynomial has one coefficient per integer from 0 to floor(x²).
Its norm and its response to a single prime shift are explicit.
-/

open Filter Topology Finset AddCircle
open scoped InnerProductSpace ComplexConjugate

namespace Multisets.PrimeFourier

variable {x : ℝ} {M : ℝ → ℝ} {C : ℝ}

noncomputable def sampled (x : ℝ) (M : ℝ → ℝ) : Signal :=
  ∑ n ∈ range (⌊x^2⌋₊+1), tone (M (n / x^2)) n

theorem sampled_profile_energy (x : ℝ) (M : ℝ → ℝ) :
    ‖asL2 (sampled x M)‖^2 = ∑ n ∈ range (⌊x^2⌋₊+1), M (n/x^2)^2 := by
  let v (n : ℕ) := asL2 (fourier (n:ℤ))
  let a (n : ℕ) : ℂ := ↑(M (n/x^2))
  have ho : Orthonormal ℂ v :=
    orthonormal_fourier.comp (fun n : ℕ => (n:ℤ)) Nat.cast_injective
  have he : asL2 (sampled x M) = ∑ n ∈ range (⌊x^2⌋₊+1), a n • v n := by
    simp only [sampled,tone,map_sum,map_smul,v,a]
  have hi := ho.inner_sum a a (range (⌊x^2⌋₊+1))
  rw [← he,inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  refine hi.trans ?_
  apply sum_congr rfl
  intro i _
  unfold a
  rw [Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem sampled_norm (hx : 1 < x) (hC : 0 ≤ C)
    (hm : ∀ y ∈ Set.Icc (0:ℝ) 1, ‖M y‖ ≤ C) :
    ‖asL2 (sampled x M)‖ ≤ 2*C*x := by
  have hx0 : 0 < x := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sampled_profile_energy]
  refine (sum_le_card_nsmul _ _ (C^2) ?_).trans ?_
  · intro n hn
    have hu := (Nat.le_floor_iff (sq_nonneg x)).mp (Nat.le_of_lt_succ (mem_range.mp hn))
    have h := hm (n/x^2) ⟨by positivity,(div_le_one (by positivity)).mpr hu⟩
    rw [Real.norm_eq_abs] at h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  have ht : (⌊x^2⌋₊:ℝ) + 1 ≤ 4*x^2 := by nlinarith [Nat.floor_le (sq_nonneg x)]
  exact (mul_le_mul_of_nonneg_right ht (sq_nonneg C)).trans (le_of_eq (by ring))

theorem sampled_shift (x : ℝ) (M : ℝ → ℝ) {a m : ℕ}
    (hl : 2*a ≤ m) (hu : m ≤ ⌊x^2⌋₊) :
    coeff (tone (Real.log a) (2*a) * sampled x M) m =
      ↑(Real.log a * M (((m-2*a:ℕ):ℝ) / x^2)) := by
  rw [sampled,mul_sum,coeff_sum,sum_eq_single_of_mem (m-2*a) (mem_range.mpr (by omega))]
  · rw [tone_mul,coeff_tone,if_pos (by omega)]
  · intro n _ hn
    rw [tone_mul,coeff_tone,if_neg (by omega)]

/-- A Lipschitz profile changes by at most 2C/x under a shift 2a ≤ 2x. -/
theorem sample_difference (hx : 0 < x) (hC : 0 ≤ C)
    (hm : ∀ y z : ℝ, ‖M y - M z‖ ≤ C * ‖y-z‖)
    {m a : ℕ} (hl : 2*a ≤ m) (ha : (a:ℝ) ≤ x) :
    ‖M (((m-2*a:ℕ):ℝ)/x^2) - M (m/x^2)‖ ≤ 2*C/x := by
  refine (hm _ _).trans ?_
  rw [Nat.cast_sub hl,Nat.cast_mul,Nat.cast_ofNat,← sub_div,sub_right_comm,
    sub_self,zero_sub,norm_div,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ 2*(a:ℝ)),
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ C * (2*x / x^2) := by gcongr
    _ = _ := by field_simp; ring

end Multisets.PrimeFourier
