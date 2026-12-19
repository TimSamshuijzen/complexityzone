import MeanSquare.Arcs

/-! Uniform Fourier approximation for the true prime weights. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {N : ℕ} {α : ℝ}

lemma powers_error (hn : 0 < N) (α : ℝ) :
    ‖ft weight N α - ft (fun i => Λ i) N α‖ ≤ 2*√(N:ℝ)*log N := by
  have hh : ∑ i ∈ Icc 1 N, (if ¬i.Prime then Λ i else 0) ≤ 2*√(N:ℝ)*log N := by
    have h := Chebyshev.psi_sub_theta_le (x:=N) (by exact_mod_cast hn)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter] at h
    exact h
  rw [sum_one] at hh
  rw [← ft_sub]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hh)
  intro i _
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  by_cases hp : (i+1).Prime
  · simp [weight,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp [weight,hp,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private lemma size_bounds {L : ℝ} (hg : log N ≤ L) {q : ℕ} (hn : 0 < N) (hl : 1 ≤ L)
    (hN : L^48 ≤ N) (hq : L^16 ≤ q) (hr : (q:ℝ) ≤ N/L^48) :
    80 * ((N:ℝ) / √(q:ℝ) + (N:ℝ)^(4/5:ℝ) + √((N:ℝ)*q)) *
      (log N + 1)^4 ≤ 3840 * (N/L^4) := by
  have h0 := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have h : 0 < L := by linarith
  have h1 : (N:ℝ) / √(q:ℝ) ≤ N/L^8 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((le_sqrt (by positivity) (by positivity)).mpr (by rw [← pow_mul]; exact hq))
  have h2 : (N:ℝ)^(4/5:ℝ) ≤ N/L^8 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),show (4/5:ℝ)*(↑(5:ℕ)) = ↑(4:ℕ) by norm_num,
      Real.rpow_natCast,← pow_mul]
    exact (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hl (show 8*5 ≤ 48 by decide)).trans hN) (by positivity)).trans_eq (by ring)
  have h3 : √((N:ℝ)*q) ≤ N/L^8 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ (N:ℝ)*(N/L^16) := mul_le_mul_of_nonneg_left
        (hr.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hl (by decide)))) (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ 80 * ((N:ℝ)/L^8 + N/L^8 + N/L^8) * (2*L)^4 := by
      gcongr
      linarith
    _ = _ := by field_simp; ring

lemma minor_bound_at {L : ℝ} (hg : log N ≤ L) (hn : 0 < N) (hl : 1 ≤ L) (hN : L^48 ≤ N)
    (hs : 2*L^5 ≤ √(N:ℝ)) (hm : ¬ MajorAt N L α) :
    ‖ft (residual L) N α‖ ≤ 3842*(N/L^4) := by
  obtain ⟨r,ha,hq,hr⟩ := minor_rat_at hn hl hN hm
  have hc : Int.gcd r.num r.den = 1 := by
    simpa [Int.gcd] using r.reduced
  rw [Rat.cast_def] at ha
  have hv := norm_sum_vonMangoldt_fourierChar_le hn r.den_pos hc ha
  have he : ‖ft (fun i => Λ i) N α‖ ≤ 3840*(N/L^4) := by
    rw [ft,← sum_one (fun i => (Λ i : ℂ)*phase α i) N]
    rw [← Icc_succ_left_eq_Ioc] at hv
    exact hv.trans (size_bounds hg hn hl hN hq hr)
  have hh : 0 < L := by linarith
  have hp : 2*√(N:ℝ)*log N ≤ N/L^4 := by
    refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*√(N:ℝ))).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (N:ℝ)),Real.sq_sqrt
      (Nat.cast_nonneg N)]
  unfold residual
  rw [ft_sub]
  refine (norm_sub_le _ _).trans ?_
  have hw := norm_le_norm_sub_add (ft weight N α) (ft (fun i => Λ i) N α)
  linarith only [he,hw,(powers_error hn α).trans hp,minor_model_at hn hl hm]

lemma minor_bound (hn : 0 < N) (hl : 1 ≤ log N) (hN : (log N)^48 ≤ N)
    (hs : 2*(log N)^5 ≤ √(N:ℝ)) (hm : ¬ Major N α) :
    ‖ft (err N) N α‖ ≤ 3842*(N/(log N)^4) :=
  minor_bound_at le_rfl hn hl hN hs hm

/-- A fixed log power can be chosen before taking the limit in N.
The constant is uniform in α. The threshold may depend on k. -/
theorem uniform_fourier_power (k : ℕ) (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, ∀ α : ℝ,
      ‖ft (residual ((log N)^k)) N α‖ ≤ 4000*(N/((log N)^k)^4) := by
  filter_upwards [accurate_power k,log_large 1,log_small (k*132) 1 zero_lt_one,
    log_small (k*5) 2 (by norm_num),eventually_ge_atTop 1] with N ht hl hh hs hn
  rw [pow_mul] at hh hs
  have hg := le_self_pow₀ hl hk.ne'
  have hu := hl.trans hg
  have hN : ((log N)^k)^132 ≤ N := by
    rw [one_mul] at hh
    have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
    exact hh.trans ((Real.sqrt_le_left (by positivity)).mpr (by nlinarith))
  intro α
  have hp : 0 ≤ (N:ℝ)/((log N)^k)^4 := by positivity
  by_cases hm : MajorAt N ((log N)^k) α
  · exact (major_bound_at hn hu hN ht hm).trans (by linarith only [hp])
  exact (minor_bound_at hg hn hu ((pow_le_pow_right₀ hu (by decide)).trans hN) hs hm).trans
    (by linarith only [hp])

theorem uniform_fourier : ∀ᶠ N : ℕ in atTop, ∀ α : ℝ,
    ‖ft (err N) N α‖ ≤ 4000*(N/(log N)^4) := by
  have hu := uniform_fourier_power 1 one_pos
  simp only [pow_one] at hu
  exact hu

end TupleTransfer.MeanSquare
