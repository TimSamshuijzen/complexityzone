import BitstringSieve.MixedLinear
import BitstringSieve.MixedDivisors

/-!
Prime powers have vanishing weight on the linear scale, even along
varying exponents with (1 - α) log² P tending to infinity. The short
divisor main term then leaves just the signed proper-divisor tail.
-/
open Finset Real Filter
open scoped Topology
namespace BitstringSieve.Mixed
open Depth Quad
noncomputable section

def powers (N : ℕ) :=
  ((range N) ×ˢ (Icc 1 ⌊4 * log (prm N)⌋₊)).image fun x => prm (x.1+1)^x.2

theorem powers_bound (N : ℕ) : ((powers N).card : ℝ) ≤ 20 * prm N := by
  have hc : (powers N).card ≤ N * ⌊4 * log (prm N)⌋₊ := by
    refine card_image_le.trans ?_
    rw [card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  have hl := log_prm_nonneg N
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)).trans ?_
  linarith only [prime_log_bound N]

theorem mem_powers {b N : ℕ} (h : IsPrimePow b) (hb : ¬b.Prime) (hu : b < prm N ^ 2) :
    b ∈ powers N := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  have hk₂ : 2 ≤ k := by
    by_contra! h'
    rw [show k = 1 by omega, pow_one] at hb
    exact hb hp
  have hlt : p < prm N := lt_of_not_ge fun h =>
    (not_lt_of_ge ((Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right hp.pos hk₂))) hu
  have he : (k : ℝ) ≤ 4 * log (prm N) := by
    have h₁ := log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos : 0 < (p:ℝ)) k)
      (by exact_mod_cast hu.le : (p:ℝ)^k ≤ (prm N : ℝ)^2)
    rw [log_pow, log_pow, Nat.cast_ofNat] at h₁
    have h₂ := log_le_log (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    nlinarith [log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨i,rfl⟩ := exists_prm_eq hp
  exact mem_image.mpr ⟨(i,k),mem_product.mpr ⟨mem_range.mpr
    (le_of_lt (prm_strictMono.lt_iff_lt.mp hlt)),mem_Icc.mpr ⟨hk,Nat.le_floor he⟩⟩,rfl⟩

theorem powerSum_bounds (N h : ℕ) (α : ℝ) :
    0 ≤ powerSum N h α ∧ powerSum N h α ≤ 20 * prm N := by
  have hpos (a : ℕ) (ha : a ∈ trials N h α) : 0 < log (partner h a) := by
    have h₂ := (mem_trials.mp ha).1
    have hu : 1 < partner h a := by unfold partner; omega
    exact log_pos (by exact_mod_cast hu)
  constructor
  · refine sum_nonneg fun a ha => ?_
    rw [correction]
    split_ifs
    · exact le_rfl
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (hpos a ha).le
  let T := (trials N h α).filter fun a => correction (partner h a) ≠ 0
  have hc : T.card ≤ (powers N).card := by
    apply card_le_card_of_injOn (partner h)
    · intro a ha
      obtain ⟨ht,hn⟩ := mem_filter.mp ha
      obtain ⟨_,_,n,hN,hw,_⟩ := mem_trials.mp ht
      have hh := (member_range (show 2-h ≤ 2 by omega) (mem_Ico.mp hN).1 hw).2
      refine mem_powers (Classical.byContradiction fun hp => hn (correction_zero hp))
        (fun hp => hn (if_pos hp)) ?_
      exact hh.trans_le (Nat.pow_le_pow_left (prm_strictMono.monotone (mem_Ico.mp hN).2) 2)
    · intro a _ b _ he
      exact Nat.add_right_cancel he
  have he : (∑ a ∈ T, correction (partner h a)) = powerSum N h α :=
    sum_filter_of_ne fun _ _ ht => ht
  rw [← he]
  refine le_trans (b := ∑ _a ∈ T, (1:ℝ)) (sum_le_sum fun a ha => ?_) ?_
  · rw [correction]
    split_ifs
    · exact zero_le_one
    · exact (div_le_one (hpos a (mem_filter.mp ha).1)).mpr ArithmeticFunction.vonMangoldt_le_log
  · rw [sum_const, nsmul_eq_mul, mul_one]
    exact (Nat.cast_le.mpr hc).trans (powers_bound _)

def area (N : ℕ) (α : ℝ) := (1-α) * mean N

theorem power_negligible {α : ℕ → ℝ} (h : ℕ)
    (hwide : Tendsto (fun N => (1-α N) * log (prm N)^2) atTop atTop) :
    Tendsto (fun N => powerSum N h (α N) / area N (α N)) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp prm_strictMono.tendsto_atTop)
  have hc : Tendsto (fun N => 40 * initialCost / ((1-α N) * log (prm N)^2))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hwide
  have he : ∀ᶠ N in atTop, 0 ≤ powerSum N h (α N) / area N (α N) ∧
      powerSum N h (α N) / area N (α N) ≤ 40 * initialCost / ((1-α N) * log (prm N)^2) := by
    filter_upwards [hlog.eventually_ge_atTop 20, hwide.eventually_gt_atTop 0] with N hN h₁
    have hn : 20 ≤ log (prm N) := hN
    have ha := pos_of_mul_pos_left h₁ (sq_nonneg _)
    obtain ⟨hm,h₂⟩ := scale_mean hn
    obtain ⟨hl,hu⟩ := powerSum_bounds N h (α N)
    have h₃ := (initial_bound N).trans (mul_le_mul_of_nonneg_left h₂ initial_nonneg)
    have hb : 0 < area N (α N) := mul_pos ha hm
    refine ⟨div_nonneg hl hb.le, (div_le_div_iff₀ hb h₁).mpr ?_⟩
    have h₄ := mul_le_mul_of_nonneg_right hu (sq_nonneg (log (prm N)))
    have h₅ : powerSum N h (α N) * log (prm N)^2 ≤ 40 * initialCost * mean N := by
      linarith only [h₃,h₄]
    unfold area
    linarith only [mul_le_mul_of_nonneg_left h₅ ha.le]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

/-- The short asymptotic is supplied on paper in MIXED.md. The tail
cancellation is the remaining fixed-gap question. -/
theorem slope_iff_tail {α : ℕ → ℝ} {D : ℕ → ℕ} {h : ℕ} {c : ℝ}
    (hwide : Tendsto (fun N => (1-α N) * log (prm N)^2) atTop atTop)
    (hs : Tendsto (fun N => shortSum N h (α N) (D N) / area N (α N)) atTop (𝓝 c)) :
    Tendsto (fun N => ((pairs N h (α N)).card : ℝ) / area N (α N)) atTop (𝓝 c) ↔
    Tendsto (fun N => tailSum N h (α N) (D N) / area N (α N)) atTop (𝓝 0) :=
  limit_iff_tail hs (power_negligible h hwide)

end
end BitstringSieve.Mixed
