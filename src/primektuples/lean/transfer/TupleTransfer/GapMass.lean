import TupleTransfer.GapMoment

/-!
# From shift pairs to distinct gaps

In each row of the triangular average, at most H/2 indices contribute and
each positive distance occurs at most twice. Separate the gaps meeting a
given threshold before applying the second moment bound.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
noncomputable section

def score (x d : ℕ) := pairs x d * scale 2 x

/-- Distinct positive even gaps below H attaining the specified prime-pair count. -/
def rich (x H : ℕ) (c : ℝ) : Finset ℕ :=
  (Ico 1 H).filter fun d => Even d ∧ c * x / (log x)^2 ≤ (tupleCount {0,d} x:ℝ)

variable {x H i d : ℕ} {c : ℝ}

theorem score_nonneg (x d : ℕ) : 0 ≤ score x d := by
  apply mul_nonneg _ (scale_nonneg 2 x)
  unfold pairs
  split_ifs <;> positivity

def momentBound := (17*twinScale)^2 * exp 2

theorem moment_pos : 0 < momentBound := by
  have := twin_pos
  unfold momentBound
  positivity

theorem score_second :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, ∑ d ∈ Icc 1 H, score x d ^ 2 ≤ H * momentBound := by
  filter_upwards [uniform_scaled] with x hx
  intro H
  have hu (d : ℕ) : score x d ≤ 17*twinScale*factor d := by
    unfold score pairs
    split_ifs with h
    · have h' := hx d h.1 h.2
      rw [pair_series h.1 h.2,← mul_assoc] at h'
      exact h'
    · have := twin_pos
      have := zero_lt_one.trans_le (factor_ge d)
      rw [zero_mul]
      positivity
  calc
    _ ≤ ∑ d ∈ Icc 1 H, (17*twinScale*factor d)^2 :=
      sum_le_sum fun d _ => pow_le_pow_left₀ (score_nonneg x d) (hu d) 2
    _ = (17*twinScale)^2 * ∑ d ∈ Icc 1 H, factor d ^ 2 := by simp_rw [mul_pow, mul_sum]
    _ ≤ (17*twinScale)^2 * (H * exp 2) :=
      mul_le_mul_of_nonneg_left (factor_second H) (sq_nonneg _)
    _ = H * momentBound := by unfold momentBound; ring

def allowed (i H : ℕ) :=
  (range H).filter fun j => 0 < gap i j ∧ Even (gap i j)

theorem allowed_card (hi : i ∈ range H) : 2*(allowed i H).card ≤ H := by
  have ht (j : ℕ) (hj : j ∈ insert i (allowed i H)) : j < H ∧ j%2 = i%2 := by
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨mem_range.mp hi,rfl⟩
    obtain ⟨hj,_,u,hu⟩ := mem_filter.mp hj
    refine ⟨mem_range.mp hj,?_⟩
    unfold gap at hu
    omega
  have h : (insert i (allowed i H)).card ≤ (range ((H+1)/2)).card := by
    refine card_le_card_of_injOn (fun j => j/2) ?_ ?_
    · intro j hj
      have := (ht j hj).1
      exact mem_range.mpr (show j/2 < (H+1)/2 by omega)
    · intro j hj k hk he
      change j/2 = k/2 at he
      have hj' := (ht j hj).2
      have hk' := (ht k hk).2
      omega
  rw [card_insert_of_not_mem (by simp [allowed,gap]),card_range] at h
  omega

private theorem small_score (hx : 1 < x) (hd : 0 < d ∧ Even d)
    (hlt : d < H) (hn : d ∉ rich x H c) : score x d ≤ c := by
  have hs : (tupleCount {0,d} x:ℝ) ≤ c * x / (log x)^2 :=
    le_of_not_ge fun ht => hn (mem_filter.mpr ⟨mem_Ico.mpr ⟨hd.1,hlt⟩,hd.2,ht⟩)
  rw [score,pairs,if_pos hd,scale,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (le_div_iff₀ (sq_pos_of_pos (log_pos (by exact_mod_cast hx)))).mp hs

private theorem side (J : Finset ℕ) (hin : ∀ j ∈ J, gap i j ∈ rich x H c)
    (hinj : Set.InjOn (gap i) J) :
    ∑ j ∈ J, score x (gap i j) ≤ ∑ d ∈ rich x H c, score x d := by
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hin)
    (fun d _ _ => score_nonneg x d)

private theorem row (hx : 1 < x) (hc : 0 ≤ c) (hi : i ∈ range H) :
    ∑ j ∈ range H, score x (gap i j) ≤
      H/2*c + 2 * ∑ d ∈ rich x H c, score x d := by
  let L := (range H).filter fun j => j < i ∧ gap i j ∈ rich x H c
  let R := (range H).filter fun j => i ≤ j ∧ gap i j ∈ rich x H c
  have hl := side (i := i) (x := x) (H := H) (c := c) L
    (fun j hj => (mem_filter.mp hj).2.2) (by
      intro j hj k hk he
      have hj' := (mem_filter.mp hj).2.1
      have hk' := (mem_filter.mp hk).2.1
      unfold gap at he
      omega)
  have hr := side (i := i) (x := x) (H := H) (c := c) R
    (fun j hj => (mem_filter.mp hj).2.2) (by
      intro j hj k hk he
      have hj' := (mem_filter.mp hj).2.1
      have hk' := (mem_filter.mp hk).2.1
      unfold gap at he
      omega)
  have hcard : (2:ℝ)*(allowed i H).card ≤ H := by exact_mod_cast allowed_card hi
  calc
    _ ≤ (∑ _j ∈ allowed i H, c) +
        (∑ j ∈ L, score x (gap i j)) + ∑ j ∈ R, score x (gap i j) := by
      unfold allowed L R
      rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      by_cases hg : 0 < gap i j ∧ Even (gap i j)
      · rw [if_pos hg]
        by_cases hd : gap i j ∈ rich x H c
        · rcases lt_or_ge j i with hj' | hj'
          · simp [hd,hj',not_le.mpr hj',hc]
          · simp [hd,hj',not_lt.mpr hj',hc]
        · have hh : gap i j < H := by
            have := mem_range.mp hi
            have := mem_range.mp hj
            unfold gap
            omega
          simpa [hd] using small_score hx hg hh hd
      · simp [score,pairs,hg]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [hl,hr,mul_le_mul_of_nonneg_right hcard hc]

theorem mass_upper (hx : 1 < x) (hc : 0 ≤ c) (H : ℕ) :
    sumPairs x H * scale 2 x ≤
      H * (H/2*c + 2 * ∑ d ∈ rich x H c, score x d) := by
  have h := sum_le_sum (s := range H) (fun i hi => row hx hc hi)
  rw [sum_const,card_range,nsmul_eq_mul] at h
  unfold sumPairs
  simp_rw [sum_mul]
  exact h

end
end TupleTransfer.ShortGaps
