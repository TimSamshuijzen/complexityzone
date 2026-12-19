import MeanSquare.Local
import ChenTheorem.Lemma9.BombieriVinogradov.FinalEstimate
import ChenTheorem.Lemma9.BombieriVinogradov.PrimeWeights

/-!
Chen's verified Bombieri–Vinogradov estimate supplies the small moduli.
All prefixes, including the ones below √N, are needed for summation by parts.
-/

open Chen.BombieriVinogradov
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def weight (n : ℕ) : ℝ := if n.Prime then log n else 0
def cutoff (N : ℕ) := ⌊(log N)^16⌋₊

lemma log_large (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ log n :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop c

lemma log_small (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, c * (log n)^k ≤ √(n:ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop k
    (show (0:ℝ) < 1/2 by norm_num)).def (inv_pos.mpr hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.rpow_natCast] at hn
  exact (le_inv_mul_iff₀ hc).mp ((le_abs_self _).trans hn)

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  split_ifs with h
  · exact log_nonneg (by exact_mod_cast h.one_le)
  exact le_rfl

lemma weight_le {n N : ℕ} (h : n ≤ N) (hN : 1 ≤ N) : weight n ≤ log N := by
  unfold weight
  split_ifs with hp
  · exact log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
  exact log_nonneg (by exact_mod_cast hN)

lemma sum_one {α : Type} [AddCommMonoid α] (f : ℕ → α) (t : ℕ) :
    ∑ i ∈ Icc 1 t, f i = ∑ i ∈ range t, f (i+1) := by
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [add_comm 1]

lemma theta_eq (t q a : ℕ) :
    progressionTheta t q a = ∑ i ∈ range t,
      if i+1 ≡ a [MOD q] then weight (i+1) else 0 := by
  rw [progressionTheta,sum_one]
  refine sum_congr rfl fun i _ => ?_
  unfold weight
  split_ifs <;> simp_all

lemma theta_test {q : ℕ} (hq : 0 < q) {f : ℕ → ℝ} (hf : Per q f) (t : ℕ) :
    ∑ i ∈ range t, weight (i+1)*f (i+1) =
      ∑ a ∈ range q, f a * progressionTheta t q a := by
  simp_rw [theta_eq,mul_sum]
  rw [sum_comm (s:=range q)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem ((i+1)%q) (mem_range.mpr (Nat.mod_lt _ hq))]
  · rw [if_pos (Nat.mod_modEq _ _).symm, hf (Nat.mod_modEq _ _),mul_comm]
  intro a ha hn
  have h : ¬ i+1 ≡ a [MOD q] := by
    intro he
    exact hn ((Nat.mod_eq_of_lt (mem_range.mp ha)).symm.trans he.symm)
  rw [if_neg h,mul_zero]

private lemma level (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (2 * log n)^16 ≤ √(n:ℝ) / (log n)^B := by
  have ht := (isLittleO_log_rpow_rpow_atTop (B+16)
    (show (0:ℝ) < 1/2 by norm_num)).def (by norm_num : (0:ℝ) < (2^16)⁻¹)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,log_large 1] with n hn hl
  have h : 0 < log n := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.rpow_add h,
    show (16:ℝ) = ((16:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hn
  rw [le_div_iff₀ (by positivity),mul_pow]
  linarith only [(le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2^16)).mp ((le_abs_self _).trans hn)]

private lemma large_prefix :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (2 * log n)^16 →
      ∀ a : ℕ, a.Coprime q →
        |progressionTheta n q a - n / (q.totient:ℝ)| ≤ n / (2 * log n)^100 := by
  obtain ⟨B,C,_,hc,h⟩ :=
    thetaStatement_of_statement bombieriVinogradov ((101:ℕ):ℝ) (by norm_num)
  filter_upwards [level B,h,log_large (2^100*C),log_large 1] with n hn hv ht hl
  intro q hq hu a ha
  let f := fun j : ℕ => if j = q then a else 1
  have hf (j : ℕ) (_ : j ∈ Icc 1 q) : (f j).Coprime j := by
    unfold f
    split
    · subst j; exact ha
    exact Nat.coprime_one_left _
  have hs := hv q (hu.trans hn) f hf
  have he := (single_le_sum (f := fun j => |progressionTheta n j (f j) -
    (n:ℝ) / j.totient|) (fun _ _ => abs_nonneg _) (mem_Icc.mpr ⟨hq,le_rfl⟩)).trans hs
  rw [show f q = a by simp [f],Real.rpow_natCast] at he
  have hl' : 0 < log n := by linarith
  refine he.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (n:ℝ)*(log n)^100 by positivity)]

lemma theta_bound :
    ∀ᶠ N : ℕ in atTop, ∀ t ≤ N, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (log N)^16 →
      ∀ a : ℕ, |progressionTheta t q a - t * rate q a| ≤ N / (log N)^100 := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 large_prefix
  filter_upwards [log_small 101 2 (by norm_num),log_small 16 1 (by norm_num),
    log_large 1,eventually_ge_atTop (K^2),eventually_ge_atTop 1] with N hn hr hl hk hN
  intro t ht q hq hqr a
  have hl' : 0 < log N := by linarith
  have hu : (q:ℝ) ≤ √(N:ℝ) := hqr.trans (by linarith only [hr])
  have hb : √(N:ℝ)*log N + √(N:ℝ) ≤ N/(log N)^100 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ √(N:ℝ)*(2*(log N)^101) := by
        have h1 := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (N:ℝ))
        linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (log N)^100 by positivity)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt
        (Nat.cast_nonneg _))
  have small (h : (t:ℝ) ≤ √(N:ℝ) ∨ ¬ a.Coprime q) :
      progressionTheta t q a ≤ √(N:ℝ)*log N := by
    let s := (Icc 1 t).filter fun n => n.Prime ∧ n ≡ a [MOD q]
    have hs : s ⊆ Icc 1 ⌊√(N:ℝ)⌋₊ := by
      intro i hi
      obtain ⟨hi,hp,he⟩ := mem_filter.mp hi
      refine mem_Icc.mpr ⟨(mem_Icc.mp hi).1,Nat.le_floor ?_⟩
      rcases h with h | h
      · exact (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans h
      have hd : i ∣ q := (not_not.mp ∘ (not_congr hp.coprime_iff_not_dvd).mp) (by
        rwa [Nat.coprime_iff_gcd_eq_one,he.gcd_eq,← Nat.coprime_iff_gcd_eq_one])
      exact (Nat.cast_le.mpr (Nat.le_of_dvd hq hd)).trans hu
    have hc : (#s:ℝ) ≤ √(N:ℝ) :=
      (Nat.cast_le.mpr (show #s ≤ ⌊√(N:ℝ)⌋₊ by simpa using card_le_card hs)).trans
        (Nat.floor_le (Real.sqrt_nonneg _))
    rw [progressionTheta,← sum_filter]
    refine (sum_le_sum (s:=s) (g:=fun _ => log N) ?_).trans ?_
    · intro i hi
      have hi' := mem_Icc.mp (mem_filter.mp hi).1
      exact log_le_log (by exact_mod_cast hi'.1 : (0:ℝ) < i)
        (by exact_mod_cast hi'.2.trans ht)
    rw [sum_const,nsmul_eq_mul]
    gcongr
  rw [rate_eq hq]
  split_ifs with ha
  · rw [← mul_div_assoc,mul_one]
    rcases le_or_gt (t:ℝ) √(N:ℝ) with h | h
    · have h1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
      have h2 := (div_le_self (Nat.cast_nonneg t) h1).trans h
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (progressionTheta_nonneg _ _ _),abs_of_nonneg (by positivity)]
        exact (add_le_add (small (.inl h)) h2).trans hb)
    have hkt : K ≤ t := by
      have hlt : (K:ℝ) ≤ √(N:ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr
        (by exact_mod_cast hk)
      exact_mod_cast (hlt.trans h.le)
    have hg : log N ≤ 2*log t := by
      have hg := log_le_log (Real.sqrt_pos.mpr
        (by exact_mod_cast hN : (0:ℝ) < N)) h.le
      rw [log_sqrt (by positivity)] at hg
      linarith
    refine (hK t hkt q hq (hqr.trans (by gcongr)) a ha).trans ?_
    gcongr
  rw [mul_zero,sub_zero,abs_of_nonneg (progressionTheta_nonneg _ _ _)]
  exact (small (.inr ha)).trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hb)

lemma cut_le (N : ℕ) : (cutoff N:ℝ) ≤ (log N)^16 := Nat.floor_le (by positivity)

def Accurate (N : ℕ) := ∀ t ≤ N, ∀ q : ℕ, 0 < q → q ≤ cutoff N →
    ∀ f : ℕ → ℝ, Per q f → (∀ i, |f i| ≤ 1) →
    |∑ i ∈ range t, weight (i+1)*f (i+1) - (t:ℝ)*expected q f| ≤ N/(log N)^84

lemma accurate : ∀ᶠ N in atTop, Accurate N := by
  filter_upwards [theta_bound,log_large 1] with N hn hl
  intro t ht q hq hu f hf hb
  have hqr := (Nat.cast_le.mpr hu).trans (cut_le N)
  have hl' : 0 < log N := by linarith
  rw [theta_test hq hf,expected,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (N:ℝ)/(log N)^100) ?_).trans ?_
  · intro a _
    rw [mul_left_comm (t:ℝ),← mul_sub,abs_mul]
    exact (mul_le_mul (hb a) (hn t ht q hq hqr a) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [sum_const,card_range,nsmul_eq_mul]
  calc
    _ ≤ (log N)^16 * (N/(log N)^100) := by gcongr
    _ = _ := by field_simp

lemma approx_test {N x : ℕ} (ht : Accurate N) (hx : x ≤ N) (h : ℕ) :
    |∑ i ∈ range x, weight (i+1)*model (cutoff N) (i+1+h) -
      (x:ℝ)*approx (cutoff N) h| ≤ N/(log N)^68 := by
  simp_rw [model,mul_sum]
  rw [sum_comm,approx,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (N:ℝ)/(log N)^84) ?_).trans ?_
  · intro s hs
    obtain ⟨hg,hd⟩ := mem_family.mp hs
    rw [← expected_shift hg]
    exact ht x hx (D s) hg.pos hd _ (fun _ _ he => term_per s (he.add_right h)) (fun _ => hg.bound _)
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (log N)^16 * (N/(log N)^84) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_family _)).trans (cut_le _))
        (by positivity)
    _ = _ := by
      by_cases hl : log N = 0
      · simp [hl]
      field_simp

end TupleTransfer.MeanSquare
