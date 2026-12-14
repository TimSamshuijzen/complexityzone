import Multisets.RationalCutoff

/-!
# Unconditional concentration of the Ramanujan model

Each squarefree level is periodic apart from the common smooth
profile. The cutoff and the period-difference estimate bound the
part of each level outside the rational arcs independently of x.
-/

open Filter Topology Finset AddCircle
open scoped Classical

namespace Multisets.PrimeFourier

variable {x η C : ℝ} {S : Finset ℕ} {Q : ℕ} {M : ℝ → ℝ}

private noncomputable def levelWeight (S : Finset ℕ) (n : ℕ) : ℝ :=
  if 2 ∣ n then 0 else 2 * block S n 0

private theorem levelWeight_bound (hs : OddModuli S) (n : ℕ) :
    |levelWeight S n| ≤ 2 := by
  rw [levelWeight]
  split
  · norm_num
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by norm_num) (block_bound hs _ _)

private theorem levelWeight_periodic (S : Finset ℕ) (n : ℕ) (hn : 2*modulus S ≤ n) :
    levelWeight S n = levelWeight S (n-2*modulus S) := by
  have he : n ≡ n-2*modulus S [MOD 2*modulus S] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (Nat.sub_le _ _),Nat.sub_sub_self hn]
  have h2 := he.dvd_iff (dvd_mul_right _ _)
  have hb : block S n 0 = block S (n-2*modulus S) 0 := by
    apply prod_congr rfl
    intro p hp
    have hd : p ∣ 2*modulus S :=
      dvd_trans (dvd_prod_of_mem (fun t => t) hp) (dvd_mul_left _ _)
    simp only [factor,mul_zero,Nat.modEq_zero_iff_dvd,he.dvd_iff hd]
  simp only [levelWeight,h2,hb]

private noncomputable def levelSignal (S : Finset ℕ) (x : ℝ) (M : ℝ → ℝ) :=
  packet (fun n => levelWeight S n * M (n/x^2)) (⌊x^2⌋₊+1)

private theorem model_levels (x : ℝ) (Q : ℕ) (M : ℝ → ℝ) :
    ramanujanModel x Q M = ∑ S ∈ levels Q, levelSignal S x M := by
  unfold ramanujanModel levelSignal packet
  rw [sum_comm (s := levels Q)]
  apply sum_congr rfl
  intro n _
  have he : densityWeight Q n = ∑ S ∈ levels Q, levelWeight S n := by
    by_cases h : 2 ∣ n
    · simp [densityWeight,levelWeight,h]
    simp only [densityWeight,levelWeight,h,if_false,mul_sum]
  ext1 t
  simp only [he,tone,sum_mul,Complex.ofReal_sum,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul]

private theorem mask_level (hx : 1 < x) (hQ : (Q:ℝ) ≤ x)
    (hC : 0 ≤ C) (hM : ∀ y z : ℝ, ‖M y - M z‖ ≤ C * ‖y-z‖)
    (h0 : M 0 = 0) (he : ∀ y, 1 ≤ y → M y = 0)
    (hs : S ∈ levels Q) :
    ‖asL2 (minorMask x Q * levelSignal S x M)‖ ≤ 8*C := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hS,hd⟩ := mem_levels.mp hs
  have hp := modulus_pos hS
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr (hp.trans_le hd)
  have hd' : ((2*modulus S:ℕ):ℝ) ≤ 2*Q := by exact_mod_cast Nat.mul_le_mul_left 2 hd
  refine (mask_l2 hx0.le (mem_Icc.mpr ⟨hp,hd⟩) _).trans ?_
  have h := periodic_difference hx (hd'.trans (by linarith)) hC hM h0 he
    (levelWeight S) (levelWeight_bound hS) (levelWeight_periodic S)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x / Q)).trans ?_
  calc
    _ ≤ x / Q * (4*C*(2*Q)/x) := by gcongr
    _ = _ := by field_simp; ring

/-- All the minor-arc leakage of the explicit model costs O_η(Q)
in L². No theorem about primes in progressions is needed. -/
theorem ramanujan_leakage (hη : 0 < η) (hη' : η < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 < x → ∀ Q : ℕ, (Q:ℝ) ≤ x →
      ‖asL2 (minorMask x Q * ramanujanModel x Q (productProfile hη hη'))‖ ≤ K * Q := by
  obtain ⟨C,hC,hM⟩ := productProfile_lipschitz hη hη'
  obtain ⟨h0,he⟩ := productProfile_endpoints hη hη'
  refine ⟨8*C+1,by positivity,?_⟩
  intro x hx Q hQ
  rw [model_levels,mul_sum,map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (8*C) ?_).trans ?_)
  · intro S hs
    exact mask_level hx hQ hC hM h0 he hs
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul (by linarith) (Nat.cast_le.mpr (card_levels Q)) (by positivity) (by positivity)

/-- This part of the L² budget holds for the entire range Q² ≤ x. -/
theorem leakage_small (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ Q : ℕ, (Q:ℝ)^2 ≤ x →
      ‖asL2 (minorMask x Q * ramanujanModel x Q (productProfile hη hη'))‖ ≤
        x / Real.log x ^ 3 / 2 := by
  obtain ⟨K,hK,he⟩ := ramanujan_leakage hη hη'
  filter_upwards [eventually_gt_atTop 1,
    (logPower_limit 6 (by norm_num : (0:ℝ) < 1)).eventually_lt_const
      (by positivity : 0 < 1 / (4*K^2))] with x hx hl
  intro Q hQ
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have hq : (Q:ℝ) ≤ x := by nlinarith [sq_nonneg ((Q:ℝ)-1)]
  refine (he x hx Q hq).trans ?_
  rw [Real.rpow_one,div_lt_div_iff₀ hx0 (by positivity)] at hl
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ hx0.le
  have hle := mul_le_mul hQ hl.le (by positivity) hx0.le
  linarith

end Multisets.PrimeFourier
