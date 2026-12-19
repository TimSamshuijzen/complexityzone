import TupleTransfer.GapFactors

/-!
# One initial sieve depth and one length threshold for all even gaps

Use the constants for gap two, multiplying the depth normalization
by the full local correction. At each finite depth the correction lies
between one and this full factor.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
open Lower
noncomputable section

variable {h n : ℕ} {S δ C : ℝ}

theorem dens_compare (hh : 0 < h) (he : Even h) (hn : 1 ≤ n) :
    dens {0,2} n ≤ dens {0,h} n ∧ dens {0,h} n ≤ dens {0,2} n * factor h := by
  have hp := (prm_prime hn).two_le
  unfold Lower.dens
  rw [pair_rho he hp]
  exact ⟨le_mul_of_one_le_right (rho_nonneg _ _) (correction_ge _ _),
    mul_le_mul_of_nonneg_left (correction_le hh _) (rho_nonneg _ _)⟩

/-- Crucially N and B are chosen before h. -/
theorem uniform_setup (hS : 1 < S) (hδ : 0 < δ) (hC : mainTerm {0,2} 1 < C) :
    ∃ (N : ℕ) (B : ℝ), ∀ h : ℕ, 0 < h → Even h →
      ∃ P : Setup {0,h} S δ (C * factor h), P.N = N ∧ P.B = B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((setup_primes hS hC).and (eventually_ge_atTop 1))
  have hc := (at_one_pos twins_admissible).trans hC
  let r := dens {0,2} N
  let A := (3:ℝ)^N
  have hr : 0 < r := rho_pos twins_admissible _
  have hl : Tendsto (fun t : ℝ => log t ^ (2 * 4 : ℕ) / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (2*4) one_ne_zero
  have ht := (((hl.const_mul ((r/C)^4)).add
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_div_atTop 1))).const_mul (A/r)
  simp only [mul_zero,add_zero] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.eventually_le_const hδ)
  let B := max 0 (log T)
  refine ⟨N,B,?_⟩
  intro h hh he
  have ha := pair_admissible he
  have hk := pair_card hh
  have hf := zero_lt_one.trans_le (factor_ge h)
  have hc' := mul_pos hc hf
  have hn := (hN N le_rfl).2
  refine ⟨⟨N,B,ha,by omega,hc',hS,hδ,?_,?_,?_⟩,rfl,rfl⟩
  · intro i hi
    have hu := (hN i hi).1.1
    rw [pair_card (by decide : 0 < 2)] at hu
    rw [hk]
    refine (mul_le_mul_of_nonneg_right (dens_compare hh he (hn.trans hi)).2
      (sq_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hu hf.le
  · intro i hi
    have hu := (hN i hi).1.2
    have hlo := correction_mono h (prm_lt_succ i).le
    have hp := (prm_prime (hn.trans hi)).two_le
    unfold Lower.dens at hu ⊢
    rw [pair_rho he hp,pair_rho he (hp.trans (prm_lt_succ i).le),← mul_assoc]
    exact mul_le_mul hu hlo (zero_le_one.trans (correction_ge _ _))
      (mul_nonneg (zero_lt_one.trans hS).le (rho_nonneg _ _))
  intro Q hQ hcop c x htx hb
  let t := (x:ℝ)/Q
  change B < log t at hb
  have hTt : T ≤ t := by
    by_cases h : 0 < T
    · exact (log_le_log_iff h htx).mp ((le_max_right _ _).trans hb.le)
    exact (le_of_not_gt h).trans htx.le
  have h0 := hT t hTt
  simp only [Pi.mul_apply,Pi.add_apply,id_eq,div_one] at h0
  obtain ⟨hlo,hhi⟩ := dens_compare hh he hn
  have hr' : 0 < dens {0,h} N := hr.trans_le hlo
  have h1 : |rel {0,h} N Q c x| ≤ A / (t * r) := by
    rw [rel,abs_div,abs_of_pos (mul_pos htx hr')]
    have he' : (legendreTerms {0,h} N : ℝ) ≤ A := by
      have hh' := legendreTerms_le {0,h} N
      rw [hk] at hh'
      unfold A
      norm_num at hh'
      exact_mod_cast hh'
    refine (div_le_div_of_nonneg_right ((classCount_bound _ N Q hQ hcop c x).trans he')
      (mul_pos htx hr').le).trans ?_
    exact div_le_div_of_nonneg_left (by unfold A; positivity) (mul_pos htx hr)
      (mul_le_mul_of_nonneg_left hlo htx.le)
  have h2 : sizeAt {0,h} (C*factor h) B N t ≤ r/C * log t ^ 2 := by
    rw [sizeAt,hk,← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (mul_le_mul hhi
      (pow_le_pow_left₀ (sub_nonneg.mpr hb.le) (sub_le_self _ (le_max_left _ _)) 2)
      (sq_nonneg _) (mul_pos hr hf).le) hc'.le).trans_eq ?_
    change r * factor h * log t ^ 2 / (C * factor h) = _
    field_simp
    ring
  have h3 : 0 ≤ sizeAt {0,h} (C*factor h) B N t :=
    mul_nonneg hr'.le (div_nonneg (pow_nonneg (sub_nonneg.mpr hb.le) _) hc'.le)
  refine (mul_le_mul h1 (add_le_add_left (pow_le_pow_left₀ h3 h2 4) 1) (by positivity)
    (div_nonneg (by unfold A; positivity) (mul_pos htx hr).le)).trans (le_trans (le_of_eq ?_) h0)
  rw [mul_pow,← pow_mul]
  change 0 < t at htx
  field_simp
  ring

end
end TupleTransfer.ShortGaps
