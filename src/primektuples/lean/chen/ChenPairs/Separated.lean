import ChenPairs.Edge
import ChenTheorem.Main

/-! # A gap-two consequence stated at the actual upper member

The factor bounds are integer inequalities, independent of the sieve scale.
-/

open Chen Chen.LinearSieve Finset Filter
open scoped Classical

namespace ChenPairs.Sieve

noncomputable section

def Separated (n : ℕ) : Prop :=
  n.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ n = q * r ∧
    n < q ^ 10 ∧ q ^ 100 ≤ n ^ 49

def separatedStarts (x : ℕ) :=
  (range (x + 1)).filter fun p => p.Prime ∧ p + 2 ≤ x ∧ Separated (p + 2)

private theorem factor_bounds {p x q : ℕ} (hp : p ∈ regular 2 x) (hq : q.Prime)
    (hd : q ∣ p + 2) (hb : (q : ℝ) ≤ (x : ℝ) ^ (0.48995 : ℝ))
    (hl : 0.9999 * Real.log x ≤ Real.log ((p + 2 : ℕ) : ℝ)) :
    p + 2 < q ^ 10 ∧ q ^ 100 ≤ (p + 2) ^ 49 := by
  obtain ⟨_, hn, _, hx, _⟩ := regular_data hp
  have ha := shiftedKeySieved_primeFactor_gt_threshold even_two hn (mem_sdiff.mp hp).1 hq hd
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hn' : 0 < ((p + 2 : ℕ) : ℝ) := by positivity
  have hlo := Real.log_lt_log (by positivity) ha
  have hhi := Real.log_le_log hq' hb
  rw [Real.log_rpow hx'] at hlo hhi
  have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega) : (1 : ℝ) ≤ x)
  constructor
  · apply hx.trans_lt
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow, ← Real.log_lt_log_iff hx' (by positivity), Real.log_pow]
    norm_num
    linarith only [hlo]
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow, Nat.cast_pow, ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num at hl ⊢
    linarith only [hhi, hl, hlog]

/-- Every counted regular p is either small, in the discarded outer
progressions, or satisfies the scale-independent inequalities. -/
private theorem retain {x : ℕ} (hlog : 0.9999 * Real.log x ≤ Real.log (countCutoff x)) :
    (unmarked 2 x).card + (light 2 x).card ≤
      (separatedStarts x).card + ⌈countCutoff x⌉₊ + covered x (outer x 0.48995) := by
  have hd : Disjoint (unmarked 2 x) (light 2 x) := by
    refine disjoint_left.mpr fun p hu hh => ?_
    have h := (mem_filter.mp hh).2.1
    rw [(mem_filter.mp hu).2, card_empty] at h
    contradiction
  rw [← card_union_of_disjoint hd]
  let Q := outer x 0.48995
  let R := Q.biUnion (progression 2 x)
  have hR : R.card ≤ covered x Q := card_biUnion_le
  have hc : ((separatedStarts x ∪ range ⌈countCutoff x⌉₊) ∪ R).card ≤
      (separatedStarts x).card + ⌈countCutoff x⌉₊ + covered x Q := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ hR)
    simpa only [card_range] using card_union_le (separatedStarts x) (range ⌈countCutoff x⌉₊)
  refine (card_le_card ?_).trans hc
  intro p hp
  by_cases hs : (p : ℝ) < countCutoff x
  · exact mem_union_left _ (mem_union_right _ (mem_range.mpr (Nat.lt_ceil.mpr hs)))
  by_cases he : p ∈ R
  · exact mem_union_right _ he
  refine mem_union_left _ (mem_union_left _ ?_)
  have hr : p ∈ regular 2 x := by
    rcases mem_union.mp hp with hu | hl
    · exact (mem_filter.mp hu).1
    · exact (mem_filter.mp hl).1
  obtain ⟨hpp, _, _, hx, _⟩ := regular_data hr
  have ht : 0.9999 * Real.log x ≤ Real.log ((p + 2 : ℕ) : ℝ) := by
    have hc' : 0 < countCutoff x := by
      have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
      have := Real.log_pos hx'
      unfold countCutoff
      positivity
    exact hlog.trans (Real.log_le_log hc' ((le_of_not_gt hs).trans
      (Nat.cast_le.mpr (by omega))))
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), hpp, hx, ?_⟩
  rcases mem_union.mp hp with hu | hl
  · by_cases htwin : (p + 2).Prime
    · exact Or.inl htwin
    have hz := card_eq_zero.mpr (mem_filter.mp hu).2
    have hb : p ∈ balanced 2 x :=
      mem_filter.mpr ⟨hr, hz, (unmarked_band_iff even_two hr hz).mpr htwin⟩
    obtain ⟨q, r, hq, hr', hqr, hn, hqlo⟩ := (balanced_iff (by decide) even_two hr).mp hb
    have hqhi : (q : ℝ) ≤ (x : ℝ) ^ (0.48995 : ℝ) := by
      by_contra! h
      have hsq : q ^ 2 ≤ p + 2 := by rw [hn, sq]; exact Nat.mul_le_mul_left q hqr.le
      have hqx : q ≤ x := (Nat.le_of_dvd (by omega : 0 < p + 2) ⟨r, hn⟩).trans hx
      have hqm : q ∈ moduli x :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), hq, hqlo, hsq.trans hx⟩
      exact he (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hqm, h⟩,
        mem_filter.mpr ⟨hu, hsq, r, hn⟩⟩)
    exact Or.inr ⟨q, r, hq, hr', hqr, hn, factor_bounds hr hq ⟨r, hn⟩ hqhi ht⟩
  · obtain ⟨q, r, hq, hr', hqr, hn, hm⟩ := (light_iff even_two hr).mp hl
    have hqhi := (mem_filter.mp hm).2.2.2.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega) :
        (1 : ℝ) ≤ x) (by norm_num : (1 : ℝ) / 3 ≤ 0.48995))
    exact Or.inr ⟨q, r, hq, hr', hqr, hn, factor_bounds hr hq ⟨r, hn⟩ hqhi ht⟩

private theorem small_loss :
    ∀ᶠ x : ℕ in atTop, (⌈countCutoff x⌉₊ : ℝ) ≤ 0.0006 * mainTerm 2 x := by
  have hc : 0 < 0.0006 * chenConst 2 := mul_pos (by norm_num) gap_constant_pos
  filter_upwards [ceil_countCutoff_normalized_tendsto.eventually (gt_mem_nhds hc),
    eventually_ge_atTop (2 : ℕ)] with x he hx
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hl := Real.log_pos hx'
  change (⌈countCutoff x⌉₊ : ℝ) * Real.log x ^ 2 / x < 0.0006 * chenConst 2 at he
  unfold mainTerm
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact ((div_lt_iff₀ (by linarith : (0 : ℝ) < x)).mp he).le.trans_eq (by ring)

/-- A positive lower bound with both prime factors constrained in terms
of p+2 itself. Half the light count and the correction surplus survive. -/
theorem separated_count :
    ∀ᶠ x : ℕ in atTop, 0.003 * mainTerm 2 x +
      ((surplus 2 x : ℝ) + (light 2 x).card) / 2 ≤ ((separatedStarts x).card : ℝ) := by
  filter_upwards [separated_lower, small_loss,
    eventually_log_countCutoff 0.0001 (by norm_num) (by norm_num)] with x hb hs hl
  have hr := retain (x := x) (by convert hl.2 using 1; norm_num)
  rw [unmarked_split even_two, covered_split x 0.48995] at hr
  have hr' := Nat.cast_le (α := ℝ) |>.mpr hr
  simp only [Nat.cast_add] at hr'
  linarith only [hr', hb, hs]

theorem separated_infinite (B : ℕ) :
    ∃ p ≥ B, p.Prime ∧ ((p + 2).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧
      p + 2 = q * r ∧ p + 2 < q ^ 10 ∧ q ^ 100 ≤ (p + 2) ^ 49) := by
  have ht := Tendsto.const_mul_atTop (show (0 : ℝ) < 0.003 / 0.67 by norm_num)
    (tendsto_chenShiftMain_atTop 2)
  obtain ⟨x, hx, hc⟩ := ((ht.eventually (eventually_gt_atTop (B : ℝ))).and separated_count).exists
  have hh : (range B).card < (separatedStarts x).card := by
    rw [card_range, ← Nat.cast_lt (α := ℝ)]
    have he : (B : ℝ) < 0.003 * mainTerm 2 x := by
      exact lt_of_lt_of_eq hx (by unfold mainTerm; ring)
    exact he.trans_le ((le_add_of_nonneg_right (by positivity)).trans hc)
  obtain ⟨p, hp, hn⟩ := not_subset.mp (mt card_le_card hh.not_ge)
  exact ⟨p, le_of_not_gt (mt mem_range.mpr hn), (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.2⟩

end
end ChenPairs.Sieve
