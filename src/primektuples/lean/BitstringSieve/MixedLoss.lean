import BitstringSieve.MixedSlope

/-!
The actual losses between p_n^α and p_n consist of the two mixed
orientations and the doubly composite remainder. The latter is bounded
by the count from Quadratic, which includes the initial windows.
-/
open Finset Real
namespace BitstringSieve.Mixed
open Depth Quad
noncomputable section

def lost (N : ℕ) (α : ℝ) :=
  (Ico 3 N).biUnion fun n => losses {0,2} n (powerCut α n)

theorem pairs_subset_lost {N h : ℕ} {α : ℝ} (hh : h = 0 ∨ h = 2) (ha : α ≤ 1) :
    pairs N h α ⊆ lost N α := by
  intro a hm
  obtain ⟨ht,hp⟩ := mem_pairs.mp hm
  obtain ⟨h₂,hc,n,hn,hw,hq⟩ := mem_trials.mp ht
  have hz : (powerCut α n : ℝ) ≤ (prm n : ℝ)^α := Nat.floor_le (by positivity)
  have he : powerCut α n ≤ prm n := by
    have hu : (1:ℝ) ≤ prm n := by exact_mod_cast (show 1 ≤ prm n from prm_pos n)
    exact Nat.cast_le.mp (hz.trans ((rpow_le_rpow_of_exponent_le hu ha).trans_eq (rpow_one _)))
  refine mem_biUnion.mpr ⟨n,hn,mem_sdiff.mpr ⟨mem_stageStarts.mpr ⟨h₂,hw,?_⟩,?_⟩⟩
  · intro i hi
    by_cases e : i = h
    · subst i
      have hlt : powerCut α n < (a+h).minFac := Nat.cast_lt.mp (hz.trans_lt hq)
      exact coprime_primorial_iff.mpr fun r hr hr' hd =>
        (not_lt_of_ge ((Nat.minFac_le_of_dvd hr.two_le hd).trans hr')) hlt
    · have h' : i = 2-h := by simp at hi; omega
      subst i
      have hb := (member_range (show 2-h ≤ 2 by omega) (mem_Ico.mp hn).1 hw).1
      unfold partner at hp
      rw [Nat.Prime.coprime_iff_not_dvd hp, prime_dvd_primorial_iff hp]
      exact not_le_of_gt (he.trans_lt hb)
  · exact fun hwin => hc (prime_of_windowStart hwin h (by simp; omega))

theorem pairs_disjoint (N : ℕ) (α : ℝ) : Disjoint (pairs N 0 α) (pairs N 2 α) := by
  rw [disjoint_left]
  intro a hl hr
  exact (mem_trials.mp (mem_pairs.mp hl).1).2.1 (mem_pairs.mp hr).2

theorem lost_cover (N : ℕ) (α : ℝ) :
    lost N α ⊆ (pairs N 0 α ∪ pairs N 2 α) ∪
      moving N (prm N) (powerCut α) (powerCut α) := by
  intro a h
  obtain ⟨n,hn,hm⟩ := mem_biUnion.mp h
  obtain ⟨hs,hf⟩ := mem_sdiff.mp hm
  obtain ⟨h₂,hw,hc⟩ := mem_stageStarts.mp hs
  have ht (i : ℕ) (hi : i ∈ ({0,2} : Finset ℕ)) (hp : ¬(a+i).Prime) :
      a ∈ trials N i α := by
    have hlt : powerCut α n < (a+i).minFac := lt_of_not_ge fun hle =>
      coprime_primorial_iff.mp (hc i hi) _ (Nat.minFac_prime (by omega)) hle (Nat.minFac_dvd _)
    exact mem_biUnion.mpr ⟨n,hn,mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_add_right _ _).trans_lt hw.2),h₂,hw,hp,hlt⟩⟩
  rw [mem_union, mem_union]
  by_cases hl : a.Prime
  · by_cases hr : (a+2).Prime
    · exfalso
      apply hf
      refine mem_windowStarts.mpr ⟨h₂,hw,candidate_of_prime_tuple ?_ hw.1 ?_⟩
      · have hb := prm_strictMono.monotone (mem_Ico.mp hn).1
        rw [prm_three] at hb
        rw [show width {0,2} = 2 by decide]
        omega
      · intro i hi
        simp at hi
        rcases hi with rfl | rfl
        · exact hl
        · exact hr
    · exact Or.inl (Or.inr (mem_pairs.mpr ⟨ht 2 (by simp) hr,hl⟩))
  by_cases hr : (a+2).Prime
  · exact Or.inl (Or.inl (mem_pairs.mpr ⟨ht 0 (by simp) hl,hr⟩))
  have hu := (member_range (h := 2) le_rfl (mem_Ico.mp hn).1 hw).2.trans_le
    (Nat.pow_le_pow_left (prm_strictMono.monotone (mem_Ico.mp hn).2) 2)
  exact Or.inr (mem_biUnion.mpr ⟨n,mem_range.mpr (mem_Ico.mp hn).2,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),h₂,hu,hl,hr,hc 0 (by simp),hc 2 (by simp)⟩,hw⟩⟩)

/-- The finite partition inequalities require no distribution hypothesis. -/
theorem lost_bounds (N : ℕ) {α : ℝ} (ha : α ≤ 1) :
    (pairs N 0 α).card + (pairs N 2 α).card ≤ (lost N α).card ∧
    (lost N α).card ≤ (pairs N 0 α).card + (pairs N 2 α).card + doubleCount N α α := by
  rw [← card_union_of_disjoint (pairs_disjoint N α)]
  exact ⟨card_le_card (union_subset (pairs_subset_lost (Or.inl rfl) ha)
    (pairs_subset_lost (Or.inr rfl) ha)), (card_le_card (lost_cover N α)).trans
    (card_union_le _ _)⟩

/-- Only the upper bound for the remainder uses the quadratic input. -/
theorem lost_remainder {N m : ℕ} {α : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hm : m ≤ N) (hl : log (prm N) ≤ 100 * log (prm m))
    (h : Distribution (prm N) (bands N α) (bands N α) m) :
    (((lost N α).card : ℝ) - ((pairs N 0 α).card + (pairs N 2 α).card)) / mean N ≤
      32 * totalCost * ((1-α) + 1 / log (prm N)) ^ 2 := by
  have he : 0 ≤ mean N := by
    refine le_trans ?_ (expected_lower _ _)
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast
      (show 1 ≤ prm N from prm_pos N)))) (rho_nonneg _ _)
  have hu : ((lost N α).card : ℝ) ≤ (pairs N 0 α).card + (pairs N 2 α).card +
      (doubleCount N α α : ℝ) := by exact_mod_cast (lost_bounds N ha').2
  rw [sq, ← mul_assoc]
  exact (div_le_div_of_nonneg_right (by linarith only [hu] :
    ((lost N α).card : ℝ) - ((pairs N 0 α).card + (pairs N 2 α).card) ≤
    (doubleCount N α α : ℝ)) he).trans (quadratic_bound hN ha ha' ha ha' hm hl h)

end
end BitstringSieve.Mixed
