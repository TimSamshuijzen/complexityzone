import ExplicitCutoff.Scale
import ExplicitCutoff.BV

/-!
# Unweighting prime sums at a common outer scale

For n above x/log² x replace log n by log x at small relative cost.
The integers below that boundary fit in the absolute error budget.
-/

open Filter Topology Finset BitstringSieve Real Chen.BombieriVinogradov
open scoped Classical

namespace TupleTransfer.Explicit
noncomputable section

def mark {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n:ZMod q) = a then 1 else 0

def count {q : ℕ} (a : ZMod q) (N : ℕ) := ∑ n ∈ Icc 1 N, mark a n

variable {x z N n q : ℕ} {t : ℝ}

theorem rate_bounds [NeZero q] (a : ZMod q) : 0 ≤ rate a ∧ rate a ≤ 1 := by
  have hp : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  unfold rate
  split
  · exact ⟨by positivity,inv_le_one_of_one_le₀ hp⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem Room.four (R : Room x z t) : 4*t ≤ log x := by
  have h : t^2 ≤ t^20 := pow_le_pow_right₀ R.to_one (by decide)
  nlinarith only [R.big,h,R.logs]

theorem Room.long (R : Room x z t) : log x ≤ x / (log x)^2 := by
  have hl := R.lp
  rw [le_div_iff₀ (by positivity)]
  linarith only [R.xlarge]

theorem Room.lx (R : Room x z t) : log x ≤ (x:ℝ) / log x := by
  rw [le_div_iff₀ (by linarith [R.lp])]
  simpa only [sq] using (pow_le_pow_right₀ R.lp.le (by decide : 2 ≤ 3)).trans R.xlarge

theorem Room.gap (R : Room x z t) (hn : (n:ℝ) ≤ 4*x)
    (hu : x / (log x)^2 < (n:ℝ)) :
    log x ≤ 2*log n ∧ |log x - log n| ≤ 2*t := by
  have hL : 0 < log x := by linarith [R.lp]
  have hx := R.xp
  have hp : 0 < (n:ℝ) := hL.trans (R.long.trans_lt hu)
  have hlo := log_le_log (by positivity) hu.le
  rw [log_div hx.ne' (by positivity),log_pow] at hlo
  push_cast at hlo
  have hhi := log_le_log hp hn
  rw [log_mul (by norm_num) hx.ne'] at hhi
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  rw [abs_le]
  constructor
  · linarith [R.small,R.four]
  constructor <;> linarith [R.small,R.big]

private theorem weighted [NeZero q] (a : ZMod q) (N : ℕ) :
    progressionTheta N q a.val = ∑ n ∈ Icc 1 N, mark a n * log n := by
  apply sum_congr rfl
  intro n _
  unfold mark
  simp only [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  split <;> simp

private theorem early (x N : ℕ) (hl : 0 < log x) :
    (∑ n ∈ Icc 1 N, if (n:ℝ) ≤ x / (log x)^2 then log x else 0) ≤ x / log x := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hs : (Icc 1 N).filter (fun n : ℕ => (n:ℝ) ≤ x / (log x)^2) ⊆
      Icc 1 ⌊(x:ℝ)/(log x)^2⌋₊ := by
    intro n hn
    obtain ⟨hn,hu⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor hu⟩
  have hh := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  have he := (Nat.cast_le (α := ℝ) |>.mpr hh).trans (Nat.floor_le (by positivity))
  apply (mul_le_mul_of_nonneg_right he hl.le).trans_eq
  field_simp

theorem unweight [NeZero q] (R : Room x z t) (hN : (N:ℝ) ≤ 4*x) (a : ZMod q) :
    |count a N * log x - progressionTheta N q a.val| ≤
      x/log x + (4*t/log x)*progressionTheta N q a.val := by
  have hl : 0 < log x := by linarith [R.lp]
  have ht := R.tp
  rw [weighted,count,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (add_le_add_left (early x N hl) _)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  have hnon := log_nonneg (by exact_mod_cast h1 : (1:ℝ) ≤ n)
  unfold mark
  split_ifs with h h'
  · rw [one_mul,one_mul]
    have hn' : (n:ℝ) ≤ x := h'.trans
      (div_le_self (by positivity) (one_le_pow₀ R.lp.le))
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (by positivity) hn'))]
    exact (sub_le_self _ hnon).trans (le_add_of_nonneg_right (by positivity))
  · rw [one_mul,one_mul,zero_add]
    obtain ⟨ha,hb⟩ := R.gap ((Nat.cast_le.mpr h2).trans hN) (not_le.mp h')
    apply hb.trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left ha ht.le]
  all_goals simp only [zero_mul,sub_zero,abs_zero,mul_zero,add_zero]
  all_goals positivity

end
end TupleTransfer.Explicit
