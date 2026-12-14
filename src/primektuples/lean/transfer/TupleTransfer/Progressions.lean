import Multisets.PrimeProgressions

/-!
# Shifted prime counts on the residue classes of the bitstring sieve

The only prime-distribution input is Multisets.progression_count.
A fixed translation changes an initial-segment count by at most
the size of the translation. A nonunit class contributes only
primes dividing the modulus.
-/

open Filter Topology Finset
open scoped Classical

namespace TupleTransfer

variable {q : ℕ} [NeZero q] {u : ℝ}

noncomputable def edge (u : ℝ) (x : ℕ) :=
  if u = 0 then 0 else ⌊u*x⌋₊+1

noncomputable def segment (r : ZMod q) (u : ℝ) (x : ℕ) :=
  (range (edge u x)).filter fun n : ℕ => (n : ZMod q) = r

noncomputable def primeBit (h n : ℕ) : ℝ := if (n+h).Prime then 1 else 0

noncomputable def rate (a : ZMod q) : ℝ :=
  if IsUnit a then (q.totient:ℝ)⁻¹ else 0

theorem log_div_limit :
    Tendsto (fun x : ℕ => Real.log x / (x:ℝ)) atTop (𝓝 0) := by
  simpa only [Real.rpow_one,pow_one,Function.comp_apply] using
    (Multisets.logPower_limit 1 (by norm_num : (0:ℝ) < 1)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem class_rate (a : ZMod q) :
    Tendsto (fun y : ℝ => ((Multisets.classPrimes a y).card:ℝ) * Real.log y / y)
      atTop (𝓝 (rate a)) := by
  unfold rate
  split
  · exact Multisets.progression_count ‹_›
  rename_i ha
  have hb (y : ℝ) (hy : 0 < y) : Multisets.classPrimes a y ⊆ range (q+1) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have pp := ((Multisets.mem_primesTo hy.le).mp hp).1
    have hd : p ∣ q := by
      by_contra hn
      apply ha
      rw [← he,ZMod.isUnit_iff_coprime]
      exact pp.coprime_iff_not_dvd.mpr hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos q) hd))
  have hl : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,pow_one] using
      Multisets.logPower_limit 1 (by norm_num : (0:ℝ) < 1)
  have ht := hl.const_mul (↑(q+1:ℕ) : ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 1] with y hy
    have := Real.log_pos hy
    positivity
  filter_upwards [eventually_gt_atTop 1] with y hy
  have hy0 : 0 < y := by linarith
  have h := card_le_card (hb y hy0)
  rw [card_range] at h
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_nonneg (Real.log_pos hy).le hy0.le)

private theorem scaled_rate (hu : 0 < u) (a : ZMod q) :
    Tendsto (fun x : ℕ => ((Multisets.classPrimes a (u*x)).card:ℝ) *
      Real.log x / x) atTop (𝓝 (u * rate a)) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := (class_rate a).comp (ht.const_mul_atTop hu)
  have hd := (tendsto_const_nhds (x := (1:ℝ))).add
    ((Real.tendsto_log_atTop.comp ht).const_div_atTop (Real.log u))
  rw [add_zero] at hd
  have h := (hp.div hd one_ne_zero).const_mul u
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    (ht.const_mul_atTop hu).eventually (eventually_gt_atTop 1)] with x hx hux
  have hx0 : 0 < (x:ℝ) := by linarith
  have hl := Real.log_pos hx
  have he : 1 + Real.log u / Real.log x = Real.log (u*x) / Real.log x := by
    rw [Real.log_mul hu.ne' hx0.ne',add_div,div_self hl.ne',add_comm]
  have hl' := Real.log_pos hux
  simp only [Pi.div_apply,Function.comp_apply,he]
  field_simp
  ring

private noncomputable def hit (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n:ZMod q) = a then 1 else 0

omit [NeZero q] in
private theorem hit_shift (a : ZMod q) (N h : ℕ) :
    |(∑ n ∈ range N, hit a (n+h)) - ∑ n ∈ range N, hit a n| ≤ h := by
  have he := sum_range_add (hit a) N h
  rw [Nat.add_comm N h,sum_range_add] at he
  simp_rw [Nat.add_comm h] at he
  have hb (k : ℕ) : (0:ℝ) ≤ ∑ j ∈ range h, hit a (k+j) ∧
      (∑ j ∈ range h, hit a (k+j)) ≤ h := by
    constructor
    · exact sum_nonneg fun j _ => by unfold hit; split <;> norm_num
    refine (sum_le_card_nsmul _ _ 1 (fun j _ => ?_)).trans (by simp)
    unfold hit
    split <;> norm_num
  have h₀ := hb 0
  simp only [zero_add] at h₀
  rw [abs_le]
  constructor <;> linarith [(hb N).1,(hb N).2]

theorem segment_prime (hu : 0 ≤ u) (r : ZMod q) (h : ℕ) :
    Tendsto (fun x : ℕ => (∑ n ∈ segment r u x, primeBit h n) * Real.log x / x)
      atTop (𝓝 (u * rate (r+(h:ZMod q)))) := by
  rcases hu.eq_or_lt with he|hu
  · subst u; simp [segment,edge]
  have hz : Tendsto (fun x : ℕ => ((∑ n ∈ segment r u x, primeBit h n) -
      ((Multisets.classPrimes (r+(h:ZMod q)) (u*x)).card:ℝ)) * (Real.log x / x)) atTop (𝓝 0) := by
    have ht := log_div_limit.const_mul (h:ℝ)
    rw [mul_zero] at ht
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hl := Real.log_pos (by exact_mod_cast hx : (1:ℝ) < x)
    have h₁ : (∑ n ∈ segment r u x, primeBit h n) =
        ∑ n ∈ range (edge u x), hit (r+(h:ZMod q)) (n+h) := by
      rw [segment,sum_filter]
      apply sum_congr rfl
      intro n _
      simp only [hit,primeBit,Nat.cast_add,add_left_inj]
      by_cases he : (n : ZMod q) = r <;> simp [he]
    have h₂ : ((Multisets.classPrimes (r+(h:ZMod q)) (u*x)).card:ℝ) =
        ∑ n ∈ range (edge u x), hit (r+(h:ZMod q)) n := by
      rw [Multisets.classPrimes,Multisets.primesTo,filter_filter,edge,if_neg hu.ne']
      simp [hit,← sum_filter]
    rw [h₁,h₂,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.log x / (x:ℝ))]
    exact mul_le_mul_of_nonneg_right (hit_shift _ _ _) (by positivity)
  have ht := (scaled_rate hu (r+(h:ZMod q))).add hz
  rw [add_zero] at ht
  refine ht.congr (fun x => ?_)
  ring

end TupleTransfer
