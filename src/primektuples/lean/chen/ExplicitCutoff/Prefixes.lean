import ExplicitCutoff.Weights

/-!
# Uniform unweighted prefixes including nonunit classes
-/

open Filter Topology Finset BitstringSieve Real Chen.BombieriVinogradov
open scoped Classical

namespace TupleTransfer.Explicit
noncomputable section

variable {x z N q : ℕ} {t : ℝ}

theorem mark_nonneg (a : ZMod q) (n : ℕ) : 0 ≤ mark a n := by
  unfold mark
  split <;> norm_num

private theorem short_count (a : ZMod q) {u : ℝ} (hu : 0 ≤ u)
    (hs : ∀ n ∈ Icc 1 N, n.Prime → (n:ZMod q) = a → (n:ℝ) ≤ u) :
    count a N ≤ u := by
  unfold count mark
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hs' : (Icc 1 N).filter (fun n : ℕ => n.Prime ∧ (n:ZMod q) = a) ⊆ Icc 1 ⌊u⌋₊ := by
    intro n hn
    obtain ⟨hn,hp,he⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor (hs n hn hp he)⟩
  have hc := card_le_card hs'
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hu)

/-- All theta estimates needed at x. The threshold is chosen before the cutoff. -/
def Ready (x : ℕ) : Prop :=
  ∀ N : ℕ, log x ≤ N → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ 2 * log N →
    ∀ a : ℕ, a.Coprime q →
      |progressionTheta N q a - N / (q.totient:ℝ)| ≤ N / log N

theorem ready : ∀ᶠ x in atTop, Ready x := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp theta_uniform
  filter_upwards [log_grows.eventually_ge_atTop (M:ℝ)] with x hx N hn
  exact hM N (Nat.cast_le.mp (hx.trans hn))

theorem Room.power (R : Room x z t) {i j : ℕ} (h : i ≤ j) : t^i ≤ t^j :=
  pow_le_pow_right₀ R.to_one h

theorem Room.cost (R : Room x z t) : (1:ℝ) ≤ x / log x := R.lp.le.trans R.lx

variable [NeZero q]

private theorem count_error (R : Room x z t) (h : Ready x) (hq : (q:ℝ) ≤ t)
    (hu : (N:ℝ) ≤ 4*x) (a : ZMod q) :
    |count a N * log x - N * rate a| ≤ 32*t*(x/log x) := by
  have ht := R.tp
  have hl : 0 < log x := by linarith [R.lp]
  have hx := R.xp
  have hm : x/log x ≤ 32*t*(x/log x) :=
    le_mul_of_one_le_left (by positivity) (by linarith [R.big])
  by_cases hs : (N:ℝ) ≤ x/(log x)^2 ∨ ¬ IsUnit a
  · have hc : count a N ≤ x/(log x)^2 := by
      apply short_count a (by positivity)
      intro n hn hp he
      rcases hs with hs|hs
      · exact (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hs
      have hd : n ∣ q := by
        by_contra hd
        apply hs
        rw [← he,ZMod.isUnit_iff_coprime]
        exact hp.coprime_iff_not_dvd.mpr hd
      exact (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) hd)).trans
        (hq.trans (R.t_le_log.trans R.long))
    have hc' : count a N * log x ≤ x / log x := by
      apply (mul_le_mul_of_nonneg_right hc hl.le).trans_eq
      field_simp
    have hr : N * rate a ≤ x/log x := by
      rcases hs with hs|hs
      · exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (rate_bounds a).2).trans
          (hs.trans (div_le_div_of_nonneg_left hx.le hl
            (le_self_pow₀ R.lp.le (by decide))))
      rw [rate,if_neg hs,mul_zero]
      positivity
    have hc0 : 0 ≤ count a N := sum_nonneg fun n _ => mark_nonneg a n
    exact (abs_sub_le_iff.mpr ⟨(sub_le_self _
      (mul_nonneg (Nat.cast_nonneg _) (rate_bounds a).1)).trans hc',
        (sub_le_self _ (mul_nonneg hc0 hl.le)).trans hr⟩).trans hm
  obtain ⟨hs,ha⟩ := not_or.mp hs
  have hn := (R.gap hu (not_le.mp hs)).1
  have hh : IsUnit a := of_not_not ha
  have hcop : a.val.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hh)
  have he := h N (R.long.trans (not_le.mp hs).le) q (NeZero.pos _)
    (hq.trans (R.t_le_log.trans hn)) _ hcop
  have he' : |progressionTheta N q a.val - N * rate a| ≤ 8*(x/log x) := by
    rw [rate,if_pos hh,← div_eq_mul_inv]
    apply he.trans
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) hl]
    linarith only [mul_le_mul_of_nonneg_right hu hl.le,mul_le_mul_of_nonneg_left hn hx.le]
  have htheta : progressionTheta N q a.val ≤ 5*x := by
    have h1 := mul_le_of_le_one_right (Nat.cast_nonneg N) (rate_bounds a).2
    have h2 : 8*(x/log x) ≤ x := by
      rw [← mul_div_assoc,div_le_iff₀ hl]
      exact mul_comm (8:ℝ) _ ▸ mul_le_mul_of_nonneg_left (by linarith [R.big,R.t_le_log]
        : 8 ≤ log x) hx.le
    linarith only [h1,h2,hu,(abs_le.mp he').2]
  refine (abs_sub_le _ (progressionTheta N q a.val) _).trans
    ((add_le_add (unweight R hu a) he').trans ?_)
  have hf := mul_le_mul_of_nonneg_left htheta (show 0 ≤ 4*t/log x by positivity)
  have hh' := mul_le_mul_of_nonneg_right R.big (show 0 ≤ x/log x by positivity)
  simp only [div_eq_mul_inv] at hf hh' ⊢
  linarith only [hf,hh',show 0 ≤ t*((x:ℝ)*(log x)⁻¹) by positivity]

theorem prefix_bound (R : Room x z t) (h : Ready x) (hq : (q:ℝ) ≤ t)
    (hu : (N:ℝ) ≤ 4*x) (a : ZMod q) :
    |(∑ n ∈ range N, mark a n)*log x - N * rate a| ≤ x/t^18 := by
  have ht := R.tp
  have hl : 0 < log x := by linarith [R.lp]
  have hm : 32*t*(x/log x) + 1 ≤ x/t^18 := by
    apply (add_le_add le_rfl R.cost).trans
    rw [R.logs,← mul_div_assoc,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hi : 32*t+1 ≤ t^2 := by nlinarith [R.big]
    linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ (x:ℝ)*t^18 by positivity)]
  cases N with
  | zero => simp; positivity
  | succ N =>
    have he : count a N = ∑ n ∈ range (N+1), mark a n := by
      have hs : Icc 1 N = (range (N+1)).erase 0 := by
        ext n
        simp only [mem_Icc,mem_erase,mem_range]
        omega
      rw [count,hs,← add_sum_erase _ (mark a) (show 0 ∈ range (N+1) by simp),
        show mark a 0 = 0 by simp [mark,Nat.not_prime_zero],zero_add]
    rw [← he,Nat.cast_succ,add_mul,one_mul,← sub_sub]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (rate_bounds a).1]
    exact (add_le_add (count_error R h hq ((Nat.cast_le.mpr (Nat.le_succ N)).trans hu) a)
      (rate_bounds a).2).trans hm

end
end TupleTransfer.Explicit
