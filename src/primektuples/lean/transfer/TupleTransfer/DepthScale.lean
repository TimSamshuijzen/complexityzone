import TupleTransfer.ClassError

/-!
# A depth variable for the class recursion

For t = x/Q, measure sieve depth by w = ρ (log t - B)^k / C.
Its k-th root is asymptotic to log t / log p as C approaches the
Mertens constant of the pattern. Each deletion reduces this root by
at most one. A fixed B absorbs the initial finite inclusion-exclusion.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {S δ C : ℝ}

structure Setup (H : Finset ℕ) (S δ C : ℝ) where
  N : ℕ
  B : ℝ
  adm : Admissible H
  dim : 0 < H.card
  cp : 0 < C
  sp : 1 < S
  dp : 0 < δ
  next : ∀ i ≥ N, dens H i * log (prm (i+1)) ^ H.card ≤ C
  jump : ∀ i ≥ N, dens H i ≤ S * dens H (i+1)
  initial : ∀ {Q : ℕ}, 0 < Q → Nat.Coprime Q (primorial (prm N)) →
    ∀ (c : ZMod Q) (x : ℕ), 0 < (x:ℝ)/Q → B < log ((x:ℝ)/Q) →
    |rel H N Q c x| * (1 + sizeAt H C B N ((x:ℝ)/Q) ^ 4) ≤ δ

theorem at_one (H : Finset ℕ) :
    Tendsto (fun n : ℕ => rho H n * log n ^ H.card) atTop (𝓝 (mainTerm H 1)) := by
  apply depth_density H _ (by norm_num : (0:ℝ) < 1)
  unfold LogDepth
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact (div_self (log_pos (by exact_mod_cast hx : (1:ℝ) < x)).ne').symm

theorem at_one_pos (ha : Admissible H) : 0 < mainTerm H 1 :=
  mul_pos (singularSeries_pos ha) (by positivity)

theorem setup_primes (hS : 1 < S) (hC : mainTerm H 1 < C) :
    ∀ᶠ n in atTop, dens H n * log (prm (n+1))^H.card ≤ C ∧
      dens H n ≤ S * dens H (n+1) := by
  have ht := ((at_one H).comp prm_strictMono.tendsto_atTop).mul (prime_log_ratio.pow H.card)
  rw [one_pow,mul_one] at ht
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (prm_strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have he := ((hp.const_div_atTop (H.card:ℝ)).const_sub 1).const_mul S
  rw [sub_zero,mul_one] at he
  filter_upwards [ht.eventually_le_const hC,he.eventually_const_le hS,eventually_ge_atTop 1]
    with n hn hs hn'
  simp only [Function.comp_apply,Pi.mul_apply,div_pow] at hn hs
  have hl := log_pos (by exact_mod_cast (prm_prime hn').one_lt : (1:ℝ) < prm n)
  rw [mul_assoc,mul_div_cancel₀ _ (pow_pos hl _).ne'] at hn
  refine ⟨hn,?_⟩
  have h := div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (nu_le_card H (prm (n+1)))) (Nat.cast_nonneg (prm (n+1)))
  have hb := hs.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (by linarith : 0 ≤ S))
  rw [dens,dens,rho_prm_succ,mul_left_comm S]
  exact le_mul_of_one_le_right (rho_nonneg _ _) hb

theorem setup_exists (ha : Admissible H) (hd : 0 < H.card)
    (hS : 1 < S) (hδ : 0 < δ) (hC : mainTerm H 1 < C) : Nonempty (Setup H S δ C) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (setup_primes hS hC)
  have hc := (at_one_pos ha).trans hC
  let r := dens H N
  let A := (legendreTerms H N : ℝ)
  have hr : 0 < r := rho_pos ha _
  have hl : Tendsto (fun t : ℝ => log t ^ (H.card * 4) / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (H.card * 4) one_ne_zero
  have ht := (((hl.const_mul ((r/C)^4)).add
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_div_atTop 1))).const_mul (A/r)
  simp only [mul_zero,add_zero] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.eventually_le_const hδ)
  let B := max 0 (log T)
  refine ⟨⟨N,B,ha,hd,hc,hS,hδ,fun i hi => (hN i hi).1,fun i hi => (hN i hi).2,?_⟩⟩
  intro Q hQ hcop c x htx hb
  let t := (x:ℝ)/Q
  change B < log t at hb
  have hTt : T ≤ t := by
    by_cases h : 0 < T
    · exact (log_le_log_iff h htx).mp ((le_max_right _ _).trans hb.le)
    exact (le_of_not_gt h).trans htx.le
  have h0 := hT t hTt
  simp only [Pi.mul_apply,Pi.add_apply,id_eq,div_one] at h0
  have h1 : |rel H N Q c x| ≤ A / (t * r) := by
    rw [rel,abs_div,abs_of_pos (mul_pos htx hr)]
    exact div_le_div_of_nonneg_right (classCount_bound H N Q hQ hcop c x) (mul_pos htx hr).le
  have h2 : sizeAt H C B N t ≤ r/C * log t ^ H.card := by
    rw [sizeAt,← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hb.le) (sub_le_self _ (le_max_left _ _)) _) hr.le) hc.le
  have h3 : 0 ≤ sizeAt H C B N t :=
    mul_nonneg hr.le (div_nonneg (pow_nonneg (sub_nonneg.mpr hb.le) _) hc.le)
  refine (mul_le_mul h1 (add_le_add_left (pow_le_pow_left₀ h3 h2 4) 1) (by positivity)
    (div_nonneg (Nat.cast_nonneg _) (mul_pos htx hr).le)).trans (le_trans (le_of_eq ?_) h0)
  rw [mul_pow,← pow_mul]
  change 0 < t at htx
  field_simp
  ring

end
end TupleTransfer.Lower
