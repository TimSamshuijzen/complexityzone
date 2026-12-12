import BitstringSieve.Elimination

/-!
Cumulative loss after stopping the sieve at p_n/d. The sum up to N is over
n < N, with upper endpoint p_N², including the initial window n = 0.
-/
open Finset Real Filter
open scoped Topology
namespace BitstringSieve
noncomputable section

def lateCount (H : Finset ℕ) (d N : ℕ) : ℕ :=
  ∑ n ∈ range N, (losses H n (prm n / d)).card

def lateRatio (H : Finset ℕ) (d N : ℕ) : ℝ :=
  (lateCount H d N : ℝ) / ∑ n ∈ range N, expectedCount H n

namespace Depth

theorem window_disjoint (H : Finset ℕ) {n m a : ℕ} (h : n < m)
    (hn : InWindow H n a) (hm : InWindow H m a) : False :=
  (not_lt_of_ge (le_trans (Nat.pow_le_pow_left (prm_strictMono.monotone
    (show n+1 ≤ m from h)) 2) hm.1)) hn.2

theorem loss_union (H : Finset ℕ) (d N : ℕ) :
    lateCount H d N = ((range N).biUnion fun n => losses H n (prm n / d)).card := by
  rw [card_biUnion]
  · rfl
  · intro n _ m _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a hn hm
    have h1 := (mem_stageStarts.mp (mem_sdiff.mp hn).1).2.1
    have h2 := (mem_stageStarts.mp (mem_sdiff.mp hm).1).2.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact window_disjoint H h h1 h2
    · exact window_disjoint H h h2 h1

theorem late_bound {H : Finset ℕ} (ha : Admissible H) {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    (lateCount H d N : ℝ) ≤ N * (H.card * (cost H d * ((prm N : ℝ) * rho H (prm N)))) := by
  have hsub : ((range N).biUnion fun n => losses H n (prm n / d)) ⊆
      ((range N).biUnion fun i => H.biUnion (fiber H d (prm (i+1)))) := by
    intro a ha'
    obtain ⟨n, hn, hl⟩ := mem_biUnion.mp ha'
    obtain ⟨i, hi, h, hh, hf⟩ := mem_fiber hd hl
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (hi.trans (mem_range.mp hn)),
      mem_biUnion.mpr ⟨h, hh, hf⟩⟩
  rw [loss_union]
  have hb := (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_biUnion_le))
  refine (Nat.cast_le.mpr hb).trans ?_
  simp only [Nat.cast_sum]
  have ht := sum_le_sum (s := range N) (fun i hi =>
    sum_le_sum (s := H) fun h _ => fiber_bound ha hd (mem_range.mp hi) h)
  simpa only [sum_const, nsmul_eq_mul, card_range] using ht

theorem expected_lower (H : Finset ℕ) (N : ℕ) :
    ((prm N : ℝ)^2 - 1) * rho H (prm N) ≤ ∑ n ∈ range N, expectedCount H n := by
  have ht : (prm N : ℝ)^2 - 1 =
      ∑ n ∈ range N, ((prm (n+1) : ℝ)^2 - (prm n : ℝ)^2) := by
    have hu := (sum_range_sub (fun n => (prm n : ℝ)^2) N).symm
    rw [prm_zero, Nat.cast_one, show (1 : ℝ)^2 = 1 by norm_num] at hu
    exact hu
  rw [ht, sum_mul]
  refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
    (rho_antitone H (prm_strictMono.monotone (mem_range.mp hn).le)) ?_
  have h := Nat.pow_le_pow_left (prm_lt_succ n).le 2
  exact sub_nonneg.mpr (by exact_mod_cast h)

theorem log_primorial_sum (n : ℕ) :
    ∑ i ∈ range n, log (prm (i+1)) = log (primorial (prm n)) := by
  induction n with
  | zero => simp [primorial_one]
  | succ n ih =>
    rw [sum_range_succ, ih, primorial_prm_succ, Nat.cast_mul,
      log_mul (Nat.cast_ne_zero.mpr (primorial_pos _).ne')
        (Nat.cast_ne_zero.mpr (prm_pos _).ne')]

/-- Chebyshev's upper bound in the form needed here. -/
theorem prime_log_bound (n : ℕ) : (n : ℝ) * log (prm n) ≤ 5 * prm n := by
  have h (i : ℕ) :
      log (prm n) ≤ 2 * log (prm (i+1)) +
        (prm n : ℝ) * (1 / ((i : ℝ)+1) - 1 / ((i : ℝ)+1+1)) := by
    have h1 : (i : ℝ)+1+1 ≤ prm (i+1) := by
      exact_mod_cast (show i + 1 + 1 ≤ prm (i+1) from lt_prm _)
    have hp : (0 : ℝ) < prm (i+1) := Nat.cast_pos.mpr (prm_pos _)
    have hn : (0 : ℝ) < prm n := Nat.cast_pos.mpr (prm_pos _)
    have h2 := log_le_sub_one_of_pos (div_pos hn (pow_pos hp 2))
    rw [log_div hn.ne' (pow_pos hp 2).ne', log_pow, Nat.cast_ofNat] at h2
    have h3 : (prm n : ℝ) / (prm (i+1) : ℝ)^2 ≤
        (prm n : ℝ) / (((i : ℝ)+1)*((i : ℝ)+1+1)) :=
      div_le_div_of_nonneg_left hn.le (by positivity) (by nlinarith)
    rw [show (prm n : ℝ) * (1 / ((i : ℝ)+1) - 1 / ((i : ℝ)+1+1)) =
      (prm n : ℝ) / (((i : ℝ)+1)*((i : ℝ)+1+1)) by field_simp]
    linarith
  have hsum := sum_le_sum (s := range n) fun i _ => h i
  have htel := sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ)+1)) n
  push_cast at htel
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
    log_primorial_sum, ← mul_sum, htel] at hsum
  have hp := log_le_log (Nat.cast_pos.mpr (primorial_pos (prm n)) : (0 : ℝ) < primorial (prm n))
    (Nat.cast_le.mpr (primorial_le_4_pow _))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, show (4 : ℝ) = 2^2 by norm_num, log_pow,
    Nat.cast_ofNat] at hp
  have hr : 0 ≤ (prm n : ℝ) * (1 / ((n : ℝ)+1)) := by positivity
  rw [one_div] at hr
  norm_num at hsum
  nlinarith [log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (prm n)]

end Depth
open Depth

/-- Uniform in d ≥ 2. The constant grows as d³. -/
theorem lateRatio_log_bound {H : Finset ℕ} (ha : Admissible H) {d N : ℕ}
    (hd : 2 ≤ d) (hN : 1 ≤ N) :
    lateRatio H d N * log (prm N) ≤ 10 * H.card * cost H d := by
  have hp : (2 : ℝ) ≤ prm N := by exact_mod_cast (prm_prime hN).two_le
  have hρ := rho_pos ha (prm N)
  have he := expected_lower H N
  have hE : 0 < ∑ n ∈ range N, expectedCount H n :=
    lt_of_lt_of_le (mul_pos (by nlinarith) hρ) he
  have hc := cost_nonneg H d
  have h1 := mul_le_mul_of_nonneg_right (late_bound ha hd N) (log_prm_nonneg N)
  have h2 := mul_le_mul_of_nonneg_right (prime_log_bound N)
    (show 0 ≤ (H.card : ℝ) * (cost H d * ((prm N : ℝ) * rho H (prm N))) by positivity)
  have h3 : (prm N : ℝ)^2 * rho H (prm N) ≤ 2 * ∑ n ∈ range N, expectedCount H n := by
    nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (prm N : ℝ)^2 by nlinarith) hρ.le]
  rw [lateRatio, div_mul_eq_mul_div, div_le_iff₀ hE]
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h3
    (show 0 ≤ 5 * (H.card : ℝ) * cost H d by positivity)]

/-- Late eliminations are negligible relative to the cumulative full-depth mean. -/
theorem lateRatio_tendsto_zero {H : Finset ℕ} (ha : Admissible H) {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (lateRatio H d) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp prm_strictMono.tendsto_atTop)
  have hle : Tendsto (fun N => 10 * (H.card : ℝ) * cost H d / log (prm N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle ?_ ?_
  · exact Eventually.of_forall fun N => div_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun n _ => expectedCount_nonneg H n)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (le_div_iff₀ (log_pos (by exact_mod_cast (prm_prime hN).one_lt :
      (1 : ℝ) < prm N))).mpr (lateRatio_log_bound ha hd hN)

/-- The denominator always uses full-depth density, even when b stops early. -/
def stageRatio (H : Finset ℕ) (b : ℕ → ℕ) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, ((stageStarts H n (b n)).card : ℝ)) /
    ∑ n ∈ range N, expectedCount H n

theorem stageRatio_split (H : Finset ℕ) (d : ℕ) (N : ℕ) :
    stageRatio H (fun n => prm n / d) N = lateRatio H d N + stageRatio H prm N := by
  unfold stageRatio lateRatio lateCount
  rw [← add_div, Nat.cast_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [stage_final, ← Nat.cast_add, losses_card_add (Nat.div_le_self _ _)]

/-- Equation (16) is unchanged by stopping at any fixed fraction 1/d. -/
theorem stageRatio_iff_averageWindowRatio {H : Finset ℕ} (ha : Admissible H)
    {d : ℕ} (hd : 2 ≤ d) (c : ℝ) :
    Tendsto (stageRatio H (fun n => prm n / d)) atTop (𝓝 c) ↔ AverageWindowRatio H c := by
  change _ ↔ Tendsto (stageRatio H prm) atTop (𝓝 c)
  have he := lateRatio_tendsto_zero ha hd
  constructor
  · intro h
    have hh := h.sub he
    rw [sub_zero] at hh
    exact hh.congr fun N => by simp only [stageRatio_split H d, add_sub_cancel_left]
  · intro h
    have hh := he.add h
    rw [zero_add] at hh
    exact hh.congr fun N => (stageRatio_split H d N).symm

/-- No positive limit is needed. A count exceeding every constant times
    (sum of expectations) / log p_N along a subsequence suffices. -/
theorem infinitelyMany_of_stageRatio {H : Finset ℕ} (ha : Admissible H) {d : ℕ}
    (hd : 2 ≤ d)
    (h : ∀ C : ℝ, ∃ᶠ N in atTop,
      C < stageRatio H (fun n => prm n / d) N * log (prm N)) :
    InfinitelyManyPrimeTuples H := by
  apply infinitelyMany_of_windowSupply
  by_contra hn
  unfold WindowSupply at hn
  push_neg at hn
  obtain ⟨M, hM⟩ := hn
  let B := ∑ n ∈ range M, ((windowStarts H n).card : ℝ)
  have hB : 0 ≤ B := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ht := (tendsto_mul_rho ha).comp prm_strictMono.tendsto_atTop
  obtain ⟨N, hN, h1, hm, hr⟩ := ((h (10 * H.card * cost H d + B)).and_eventually
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop M).and
      (ht.eventually_ge_atTop 2)))).exists
  change 2 ≤ (prm N : ℝ) * rho H (prm N) at hr
  have hp : (2 : ℝ) ≤ prm N := by exact_mod_cast (prm_prime h1).two_le
  have hsum : ∑ n ∈ range N, ((windowStarts H n).card : ℝ) = B := by
    unfold B
    rw [← sum_range_add_sum_Ico _ hm, add_eq_left]
    exact sum_eq_zero fun n hn' => by
      have hh : (windowStarts H n).card = 0 := by
        by_contra hc
        exact hM n (mem_Ico.mp hn').1 (card_pos.mp (Nat.pos_of_ne_zero hc))
      rw [hh, Nat.cast_zero]
  have hlow : (prm N : ℝ) ≤ ∑ n ∈ range N, expectedCount H n := by
    apply le_trans _ (expected_lower H N)
    have h2 := mul_le_mul_of_nonneg_right
      (show (prm N : ℝ)^2 ≤ 2 * ((prm N : ℝ)^2 - 1) by nlinarith) (rho_nonneg H (prm N))
    nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (prm N))]
  have hh : stageRatio H prm N * log (prm N) ≤ B := by
    rw [stageRatio, show (∑ n ∈ range N, ((stageStarts H n (prm n)).card : ℝ)) = B from hsum,
      div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by linarith : 0 < (prm N : ℝ)) hlow)]
    exact mul_le_mul_of_nonneg_left (le_trans (log_le_sub_one_of_pos (by linarith))
      (by linarith)) hB
  rw [stageRatio_split H d, add_mul] at hN
  exact (not_lt_of_ge (add_le_add (lateRatio_log_bound ha hd h1) hh)) hN

end
end BitstringSieve
