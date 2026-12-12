import BitstringSieve.SieveScale

/-!
A quantitative estimate for the existing 'classCount' recurrence. We use both
signs of the error while the new prime is small relative to x/Q, and positivity
and monotonicity when it is large. The constants are intentionally generous.
-/

open Finset Real
namespace BitstringSieve.Depth
noncomputable section

def exponent (H : Finset ℕ) : ℕ := 27 * H.card * (H.card + 1) + 1

theorem exponent_pos (H : Finset ℕ) : 0 < exponent H := Nat.succ_pos _

def weight (H : Finset ℕ) (n : ℕ) : ℝ := rho H (prm n) * scale n ^ exponent H

theorem weight_nonneg (H : Finset ℕ) (n : ℕ) : 0 ≤ weight H n :=
  mul_nonneg (rho_nonneg _ _) (pow_nonneg (scale_pos _).le _)

/-- The weighted density grows enough to pay for the errors of all the removed classes. -/
theorem weight_step {H : Finset ℕ} (ha : Admissible H) (n : ℕ) :
    weight H n * (1 + 2 * ((nu H (prm (n+1)) : ℝ) / prm (n+1))) ≤ weight H (n+1) := by
  let p : ℝ := prm (n+1)
  let v : ℝ := nu H (prm (n+1))
  have hp : 0 < p := Nat.cast_pos.mpr (prm_pos _)
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hvk : v ≤ H.card := Nat.cast_le.mpr (nu_le_card H _)
  have hvp : v + 1 ≤ p := by
    unfold v p
    exact_mod_cast (show nu H (prm (n+1)) + 1 ≤ prm (n+1) from ha _ (prm_succ_prime n))
  have lo : 1 ≤ ((H.card : ℝ) + 1) * (1 - v / p) := by
    rw [show 1 - v/p = (p-v)/p by rw [sub_div, div_self hp.ne'], ← mul_div_assoc, le_div_iff₀ hp]
    nlinarith
  have hscale : scale n ^ exponent H * (1 + (exponent H : ℝ) * (1 / (9*p))) ≤
      scale (n+1) ^ exponent H := by
    refine le_trans (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by
      have : 0 < 1 / (9*p) := by positivity
      linarith) _) (pow_nonneg (scale_pos _).le _)) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (scale_pos _).le (by positivity)) (scale_step n) _
  have hfac : 1 + 2 * (v/p) ≤ (1 - v/p) * (1 + (exponent H : ℝ) * (1 / (9*p))) := by
    have hl := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) H.card)
    have h : 0 ≤ 1 - v/p := by rw [sub_nonneg, div_le_one hp]; linarith
    unfold exponent
    push_cast
    rw [mul_add (1 - v/p), mul_one, ← mul_assoc, mul_one_div]
    have hn : 3 * v / p ≤ (1 - v/p) * (27 * (H.card : ℝ) * (H.card + 1) + 1) / (9*p) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (by linarith) hp.le
    rw [mul_div_assoc] at hn
    linarith
  unfold weight
  rw [rho_prm_succ]
  calc
    _ ≤ rho H (prm n) * scale n ^ exponent H *
        ((1 - v/p) * (1 + (exponent H : ℝ) * (1 / (9*p)))) :=
      mul_le_mul_of_nonneg_left hfac (weight_nonneg _ _)
    _ = rho H (prm n) * (1 - v/p) *
        (scale n ^ exponent H * (1 + (exponent H : ℝ) * (1 / (9*p)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale
      (mul_nonneg (rho_nonneg _ _) (factor_pos (prm_succ_prime n) ha).le)

theorem weight_mono {H : Finset ℕ} (ha : Admissible H) : Monotone (weight H) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (le_mul_of_one_le_right (weight_nonneg H n) (le_add_of_nonneg_right
    (by positivity))).trans (weight_step ha n)

def rate (a : ℕ) (t : ℝ) : ℝ := (6 * a / (a + log t)) ^ a

theorem rate_pos {a : ℕ} (ha : 0 < a) {t : ℝ} (ht : 1 ≤ t) : 0 < rate a t := by
  have := log_nonneg ht
  unfold rate
  positivity

theorem rate_mono {a : ℕ} (ha : 0 < a) {t u : ℝ} (ht : 1 ≤ t) (hu : t ≤ u) :
    t * rate a t ≤ u * rate a u := by
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := by linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have lt0 := log_nonneg ht
  have lu0 := log_nonneg (ht.trans hu)
  have ht1 : 0 < (a : ℝ) + log t := by positivity
  have hu1 : 0 < (a : ℝ) + log u := by positivity
  have hq := log_le_sub_one_of_pos (div_pos hu1 ht1)
  rw [log_div hu1.ne' ht1.ne'] at hq
  have h : (a : ℝ) * (log (a + log u) - log (a + log t)) ≤ log u - log t := by
    refine (mul_le_mul_of_nonneg_left hq ha0.le).trans ?_
    rw [mul_sub, ← mul_div_assoc, mul_one, sub_le_iff_le_add, div_le_iff₀ ht1]
    nlinarith [log_le_log ht0 hu]
  rw [← Real.log_le_log_iff (mul_pos ht0 (rate_pos ha ht)) (mul_pos hu0 (rate_pos ha (ht.trans hu)))]
  unfold rate
  rw [log_mul ht0.ne' (by positivity), log_mul hu0.ne' (by positivity), log_pow, log_pow,
    log_div (by positivity) ht1.ne', log_div (by positivity) hu1.ne']
  linarith

theorem small_step {a : ℕ} (ha : 0 < a) {t p : ℝ} (hp : 1 ≤ p) (ht : p ≤ t)
    (hs : 2 * (a : ℝ) * log p ≤ log t) : rate a (t/p) ≤ 2 * rate a t := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have hp1 := log_nonneg hp
  have ht1 := log_nonneg (hp.trans ht)
  have h1 : 0 < (a : ℝ) + log t := by positivity
  have h2 : 0 < (a : ℝ) + log (t/p) := by
    have := log_nonneg ((one_le_div hp0).mpr ht)
    positivity
  have h3 : (1:ℝ) ≤ 2 * (((a : ℝ) + log (t/p)) / (a + log t)) ^ a := by
    rw [log_div ht0.ne' hp0.ne', show ((a : ℝ) + (log t - log p)) / (a + log t) =
      1 + -(log p / (a + log t)) by field_simp; ring]
    have h4 : log p / (a + log t) ≤ 1 := (div_le_one h1).mpr (by linarith [log_le_log hp0 ht])
    have h5 : 2 * (a : ℝ) * (log p / (a + log t)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one h1]
      linarith
    linarith [one_add_mul_le_pow (by linarith : -2 ≤ -(log p / (a + log t))) a]
  have h4 := mul_le_mul_of_nonneg_left h3 (rate_pos ha ((one_le_div hp0).mpr ht)).le
  rw [mul_one, mul_left_comm, rate, ← mul_pow, div_mul_div_cancel₀ h2.ne'] at h4
  exact h4

theorem next_le_twice (n : ℕ) : prm (n+1) ≤ 2 * prm n := by
  obtain ⟨r, hr, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (prm n) (prm_pos _).ne'
  exact (prm_succ_le_of_prime hr hlt).trans hle

theorem large_step {H : Finset ℕ} (n : ℕ) {t : ℝ} (ht : 1 ≤ t)
    (hs : log t ≤ 2 * (exponent H : ℝ) * log (prm (n+1))) :
    rho H (prm n) ≤ rate (exponent H) t * weight H n := by
  have ha := exponent_pos H
  have hl := log_nonneg ht
  have h1 := log_le_log (Nat.cast_pos.mpr (prm_pos (n+1)) : (0 : ℝ) < prm (n+1))
    (show (prm (n+1) : ℝ) ≤ 2 * prm n by exact_mod_cast next_le_twice n)
  rw [log_mul (by norm_num) (Nat.cast_ne_zero.mpr (prm_pos _).ne')] at h1
  have h2 : 1 ≤ 6 * (exponent H : ℝ) / (exponent H + log t) * scale n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [scale_lower n, log_two_lt_d9, log_prm_nonneg n,
      mul_le_mul_of_nonneg_left (show log (prm (n+1)) ≤ scale n by
        linarith [scale_lower n, log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) (exponent H))]
  rw [weight, mul_left_comm, rate, ← mul_pow]
  exact le_mul_of_one_le_right (rho_nonneg _ _) (one_le_pow₀ h2)

def error (H : Finset ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  t * rate (exponent H) t * weight H n

theorem error_step {H : Finset ℕ} (ha : Admissible H) (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    error H n t * (1 + 2 * ((nu H (prm (n+1)) : ℝ) / prm (n+1))) ≤ error H (n+1) t := by
  rw [error, error, mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_step ha n)
    (mul_nonneg (by linarith) (rate_pos (exponent_pos _) ht).le)

set_option maxHeartbeats 900000 in
/-- Uniform in the residue and modulus, with t = x/Q ≥ 1. -/
theorem class_estimate {H : Finset ℕ} (ha : Admissible H) (n : ℕ) :
    ∀ Q : ℕ, 0 < Q → Nat.Coprime Q (primorial (prm n)) → ∀ (c : ZMod Q) (x : ℕ),
      1 ≤ (x : ℝ) / Q →
      |(classCount H n Q c x : ℝ) - (x : ℝ) / Q * rho H (prm n)| ≤
        error H n ((x : ℝ) / Q) := by
  induction n with
  | zero =>
    intro Q hQ hc c x ht
    refine (classCount_bound H 0 Q hQ hc c x).trans ?_
    have ha' := exponent_pos H
    have h0 : weight H 0 = 1 := by rw [weight, rho_prm_zero]; simp [scale]
    rw [legendreTerms_zero, Nat.cast_one, error, h0, mul_one]
    refine le_trans ?_ (rate_mono ha' le_rfl ht)
    rw [one_mul, rate, log_one, add_zero, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ha'.ne')]
    exact one_le_pow₀ (by norm_num)
  | succ n ih =>
    intro Q hQ hcop c x ht
    rw [primorial_prm_succ] at hcop
    obtain ⟨hc, hcq⟩ := Nat.coprime_mul_iff_right.mp hcop
    let t := (x : ℝ) / Q
    let p : ℝ := prm (n+1)
    let v : ℝ := nu H (prm (n+1))
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hp1 : 1 ≤ p := by unfold p; exact_mod_cast (show 1 ≤ prm (n+1) from prm_pos _)
    have hp0 : 0 < p := by linarith
    have hv : 0 ≤ v := Nat.cast_nonneg _
    have hα : 0 ≤ v / p := div_nonneg hv hp0.le
    let F := H.image (fun h : ℕ => -(h : ZMod (prm (n+1))))
    let B := fun s => (classCount H n (Q * prm (n+1))
      ((ZMod.chineseRemainder hcq).symm (c, s)) x : ℝ)
    have hf : (F.card : ℝ) = v := by
      exact congrArg (Nat.cast : ℕ → ℝ) (forbidden_card (prm_pos (n+1)) H)
    have hsplit : (classCount H (n+1) Q c x : ℝ) + ∑ s ∈ F, B s = classCount H n Q c x := by
      simpa only [Nat.cast_add, Nat.cast_sum] using
        congrArg Nat.cast (classCount_succ H n hcq c x) (α := ℕ) (β := ℝ)
    have hprev := ih Q hQ hc c x ht
    change |(classCount H n Q c x : ℝ) - t * rho H (prm n)| ≤ error H n t at hprev
    have he : error H n t * (1 + 2 * (v/p)) ≤ error H (n+1) t := error_step ha n ht
    rw [rho_prm_succ]
    change |(classCount H (n+1) Q c x : ℝ) - t * (rho H (prm n) * (1 - v/p))| ≤ error H (n+1) t
    by_cases hs : 2 * (exponent H : ℝ) * log p ≤ log t
    · have hpt : p ≤ t := by
        have h1 : (1 : ℝ) ≤ exponent H := by exact_mod_cast (show 1 ≤ exponent H from exponent_pos _)
        rw [← log_le_log_iff hp0 ht0]
        nlinarith [log_nonneg hp1]
      have hB (s : ZMod (prm (n+1))) :
          |B s - t/p * rho H (prm n)| ≤ error H n (t/p) := by
        have heq : t/p = (x : ℝ) / ((Q * prm (n+1) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, ← div_div]
        rw [heq]
        exact ih _ (Nat.mul_pos hQ (prm_pos _))
          (Nat.coprime_mul_iff_left.mpr ⟨hc, coprime_prm_succ_primorial n⟩)
          _ x (heq ▸ (one_le_div hp0).mpr hpt)
      have hd : |(∑ s ∈ F, B s) - v * (t/p * rho H (prm n))| ≤ v * error H n (t/p) := by
        have h := (abs_sum_le_sum_abs (fun s => B s - t/p * rho H (prm n)) F).trans
          (sum_le_sum (s := F) (fun s _ => hB s))
        rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hf] at h
        exact h
      have hh : v * error H n (t/p) ≤ error H n t * (2 * (v/p)) := by
        unfold error
        calc
          _ ≤ v * (t/p * (2 * rate (exponent H) t) * weight H n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (small_step (exponent_pos H) hp1 hpt hs)
                (div_nonneg ht0.le hp0.le)) (weight_nonneg _ _)) hv
          _ = _ := by ring
      rw [show (classCount H (n+1) Q c x : ℝ) - t * (rho H (prm n) * (1 - v/p)) =
        ((classCount H n Q c x : ℝ) - t * rho H (prm n)) -
          ((∑ s ∈ F, B s) - v * (t/p * rho H (prm n))) by rw [← hsplit]; ring]
      exact (abs_sub _ _).trans ((add_le_add hprev (hd.trans hh)).trans (by linarith))
    · have hr : t * rho H (prm n) ≤ error H n t := by
        rw [error, mul_assoc]
        exact mul_le_mul_of_nonneg_left (large_step n ht (le_of_not_ge hs)) ht0.le
      have hle : (classCount H (n+1) Q c x : ℝ) ≤ classCount H n Q c x := by
        rw [← hsplit]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have hnon := mul_nonneg ht0.le (rho_nonneg H (prm n))
      have had := mul_le_mul_of_nonneg_right hr hα
      have hpos := mul_nonneg hnon hα
      have h0 := Nat.cast_nonneg (α := ℝ) (classCount H (n+1) Q c x)
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hprev).2]

theorem scale_rate {a : ℕ} (ha : 0 < a) (n : ℕ) {t : ℝ} (ht : (prm n : ℝ) ≤ t) :
    rate a t * scale n ^ a ≤ (18 * (a : ℝ)) ^ a := by
  have hp : (0 : ℝ) < prm n := Nat.cast_pos.mpr (prm_pos n)
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from ha)
  have hl := log_nonneg (show 1 ≤ t from le_trans (by exact_mod_cast
    (show 1 ≤ prm n from prm_pos n)) ht)
  rw [rate, ← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) (scale_pos _).le)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have he : scale n ≤ 3 * ((a : ℝ) + log t) := by
    linarith [scale_upper n, log_le_log hp ht]
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) a)]

/-- A class longer than the sieve cutoff has at most a constant times its mean. -/
theorem class_upper {H : Finset ℕ} (ha : Admissible H) {Q : ℕ} (hQ : 0 < Q) (n : ℕ)
    (hc : Nat.Coprime Q (primorial (prm n))) (c : ZMod Q) (x : ℕ)
    (ht : (prm n : ℝ) ≤ (x : ℝ) / Q) :
    (classCount H n Q c x : ℝ) ≤
      (1 + (18 * (exponent H : ℝ)) ^ exponent H) * ((x : ℝ) / Q * rho H (prm n)) := by
  have ht1 : 1 ≤ (x : ℝ) / Q := le_trans (by exact_mod_cast (show 1 ≤ prm n from prm_pos n)) ht
  have he := (abs_le.mp (class_estimate ha n Q hQ hc c x ht1)).2
  rw [error, weight] at he
  have h := mul_le_mul_of_nonneg_right (scale_rate (exponent_pos H) n ht)
    (mul_nonneg (by linarith : 0 ≤ (x : ℝ) / Q) (rho_nonneg H (prm n)))
  linarith

theorem density_compare {H : Finset ℕ} (ha : Admissible H) {m n : ℕ} (hmn : m ≤ n) :
    (prm m : ℝ) * rho H (prm m) ≤ (18 * (exponent H : ℝ)) ^ exponent H * ((prm n : ℝ) * rho H (prm n)) := by
  have hm : (1 : ℝ) ≤ prm m := by exact_mod_cast (show 1 ≤ prm m from prm_pos m)
  have hlog := log_prm_nonneg m
  have h1 : 1 ≤ 6 * (exponent H : ℝ) / (exponent H + log (prm m)) * scale m := by
    have h2 : (1 : ℝ) ≤ exponent H := by exact_mod_cast (show 1 ≤ exponent H from exponent_pos _)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [scale_lower m]
  have h3 : rho H (prm m) ≤ rate (exponent H) (prm m) * weight H m := by
    rw [weight, mul_left_comm, rate, ← mul_pow]
    exact le_mul_of_one_le_right (rho_nonneg _ _) (one_le_pow₀ h1)
  have h4 := rate_mono (exponent_pos H) hm (Nat.cast_le.mpr (prm_strictMono.monotone hmn))
  calc
    _ ≤ (prm m : ℝ) * rate (exponent H) (prm m) * weight H m := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ ≤ (prm n : ℝ) * rate (exponent H) (prm n) * weight H n :=
      mul_le_mul h4 (weight_mono ha hmn) (weight_nonneg _ _)
        (mul_nonneg (Nat.cast_nonneg _) (rate_pos (exponent_pos _) (hm.trans
          (Nat.cast_le.mpr (prm_strictMono.monotone hmn)))).le)
    _ ≤ _ := by
      unfold weight
      have h := mul_le_mul_of_nonneg_right (scale_rate (exponent_pos H) n le_rfl)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) (prm n)) (rho_nonneg H (prm n)))
      linarith

end
end BitstringSieve.Depth
