import MeanSquare.Uniform

/-! A scale selected from finite one-prime progression discrepancies.
The definition uses no pair counts and no unknown asymptotic thresholds. -/

open Chen.BombieriVinogradov
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

open scoped Classical

def Checks (N k : ℕ) : Prop :=
  k^132 ≤ N ∧ ∀ t ≤ N, ∀ q : ℕ, 0 < q → q ≤ k^16 → ∀ a ∈ range q,
    |progressionTheta t q a - t * rate q a| ≤ N/(k:ℝ)^100

def levelAt (N : ℕ) := Nat.findGreatest (Checks N) N

variable {N k : ℕ}

lemma level_spec (N : ℕ) : Checks N (levelAt N) := by
  apply Nat.findGreatest_spec (P:=Checks N) (Nat.zero_le N)
  simp [Checks]; intros; omega

lemma Checks.level_le (h : Checks N k) : k ≤ levelAt N :=
  Nat.le_findGreatest (P:=Checks N) ((Nat.le_self_pow (by decide : 132 ≠ 0) k).trans h.1) h

lemma Checks.accurate (h : Checks N k) (hk : 0 < k) : AccurateAt N k := by
  intro t ht q hq hu f hf hb
  have hqr : (q:ℝ) ≤ (k:ℝ)^16 := (Nat.cast_le.mpr hu).trans (radius_le k)
  have he : q ≤ k^16 := by exact_mod_cast hqr
  rw [theta_test hq hf,expected,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (N:ℝ)/(k:ℝ)^100) ?_).trans ?_
  · intro a ha
    rw [mul_left_comm (t:ℝ),← mul_sub,abs_mul]
    exact (mul_le_mul (hb a) (h.2 t ht q hq he a ha) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [sum_const,card_range,nsmul_eq_mul]
  calc
    _ ≤ (k:ℝ)^16 * (N/(k:ℝ)^100) := by gcongr
    _ = _ := by field_simp

lemma Checks.uniform (h : Checks N k) (hn : 0 < N) (hk : 2 ≤ (k:ℝ)) (hg : log N ≤ k)
    (α : ℝ) : ‖ft (residual k) N α‖ ≤ 4000*((N:ℝ)/(k:ℝ)^4) := by
  have hl : 1 ≤ (k:ℝ) := by linarith
  have hp : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have hN : (k:ℝ)^132 ≤ N := by exact_mod_cast h.1
  have hs : 2*(k:ℝ)^5 ≤ √(N:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (k:ℝ)^5)).trans ?_
    rw [← pow_succ',le_sqrt (by positivity) (by positivity),← pow_mul]
    exact (pow_le_pow_right₀ hl (by decide)).trans hN
  have hu : 0 ≤ (N:ℝ)/(k:ℝ)^4 := by positivity
  by_cases hm : MajorAt N k α
  · exact (major_bound_at hn hl hN (h.accurate hp) hm).trans (by linarith only [hu])
  exact (minor_bound_at hg hn hl ((pow_le_pow_right₀ hl (by decide)).trans hN) hs hm).trans
    (by linarith only [hu])

/-- Every fixed logarithmic power is eventually exceeded by the same level. -/
theorem level_grows (b : ℕ) : ∀ᶠ N : ℕ in atTop, (log N)^b ≤ levelAt N := by
  let c := b+1
  filter_upwards [theta_power (c*16) (c*100),log_small (c*132) 1 zero_lt_one,
    log_large 2,eventually_ge_atTop 1] with N ht hu hl hn
  have hp : 1 ≤ log N := by linarith
  have hN : (log N)^(c*132) ≤ (N:ℝ) := by
    rw [one_mul] at hu
    have hh : (1:ℝ) ≤ N := by exact_mod_cast hn
    exact hu.trans ((Real.sqrt_le_left (by positivity)).mpr (by nlinarith))
  let m := ⌈(log N)^b⌉₊
  have hm : (m:ℝ) ≤ (log N)^c := by
    have hs := Nat.ceil_lt_add_one (show 0 ≤ (log N)^b by positivity)
    unfold c m
    rw [pow_succ]
    linarith only [hs,one_le_pow₀ (n:=b) hp,mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (log N)^b by positivity)]
  have he : (log N)^b ≤ (m:ℝ) := Nat.le_ceil _
  have hm' := (one_le_pow₀ hp).trans he
  refine he.trans (Nat.cast_le.mpr (Checks.level_le ?_))
  constructor
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 132
    rw [← pow_mul] at hh
    exact_mod_cast hh.trans hN
  intro t h q hq hd a _
  have hq' : (q:ℝ) ≤ (log N)^(c*16) := by
    rw [pow_mul]
    exact (show (q:ℝ) ≤ (m:ℝ)^16 by exact_mod_cast hd).trans
      (pow_le_pow_left₀ (by positivity) hm _)
  refine (ht t h q hq hq' a).trans ?_
  rw [pow_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hm _)

end TupleTransfer.MeanSquare
