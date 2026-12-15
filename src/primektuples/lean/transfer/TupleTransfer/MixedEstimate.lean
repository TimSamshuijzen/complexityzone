import TupleTransfer.MixedCredit

/-!
# A remaining signed test with no large same-member credits

The comparison is uniform for any selection of ordered pairs,
including a moving product cutoff. The flag deciding whether a cell
is fully resolved still uses the original starts.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

variable {ε c : ℝ}

def mixedGap (H : Finset ℕ) (x u y : ℕ) (P : ℕ → Finset ℕ) :=
  momentError H x u y 1 + ∑ i ∈ stages u y, ∑ j ∈ P i, mixedCellError H x u y i j

def shortRows (β : ℝ) (x u y i : ℕ) :=
  ((stages u y).erase i).filter (fun j => ¬ beyond β x (trial i) (trial j))

theorem mixed_only (ht : largeProduct H x u i j)
    (hn : n ∈ (cell H x u y i j).filter fun n => ¬ omitTogether H x u i j n) :
    ∃ h ∈ H, ∃ g ∈ H, h ≠ g ∧ trial i ∣ n+h ∧ trial j ∣ n+g := by
  obtain ⟨hc,he⟩ := mem_filter.mp hn
  obtain ⟨hi,hj⟩ := (mem_filter.mp hc).2
  obtain ⟨h,hh,hd⟩ := (mem_filter.mp hi).2
  obtain ⟨g,hg,hf⟩ := (mem_filter.mp hj).2
  exact ⟨h,hh,g,hg,fun h' => he ⟨ht,h,hh,hd,h'.symm ▸ hf⟩,hd,hf⟩

theorem mixed_uniform (ha : Admissible H) (hk : H.card = 2) (he : 0 < ε) :
    ∀ᶠ x in atTop, let u := fifth x
      let y := x.sqrt
      ∀ P : ℕ → Finset ℕ, (∀ i, P i ⊆ (stages u y).erase i) →
        |mixedGap H x u y P -
          (momentError H x u y 1 + ∑ i ∈ stages u y, ∑ j ∈ P i, signedCell H x u y i j)| ≤
            ε * roughCount H u x := by
  have hz := fifth_depth.grows (by norm_num)
  filter_upwards [same_negligible ha hk (half_pos he),
    hz.eventually (eventually_ge_atTop (width H)),hz.eventually (eventually_ge_atTop 2)]
    with x hh hw hu
  intro u y P hp
  have hb : 2 * sameMass H x u y ≤ ε * roughCount H u x := by
    unfold u y
    linarith only [hh]
  refine le_trans ?_ hb
  rw [mixedGap,add_sub_add_left_eq_sub,← sum_sub_distrib,sameMass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib,sameRow,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (hp i) ?_)
  · exact sum_le_sum fun j hj => mixed_change hk hu hw (fifth_product x) (hp i hj)
  · intro j _ _
    unfold sameCount
    positivity

theorem mixed_full (ha : Admissible H) (hk : H.card = 2) (he : 0 < ε) :
    ∀ᶠ x in atTop, let u := fifth x
      let y := x.sqrt
      |mixedGap H x u y (fun i => (stages u y).erase i) - resolvedGap H x u y| ≤
        ε * roughCount H u x := by
  filter_upwards [mixed_uniform ha hk he] with x hx
  intro u y
  rw [resolved_gap]
  exact hx _ (fun _ => Subset.rfl)

theorem mixed_short (ha : Admissible H) (hk : H.card = 2) (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ β : ℝ, let u := fifth x
      let y := x.sqrt
      |mixedGap H x u y (shortRows β x u y) - shortGap H x u y β| ≤
        ε * roughCount H u x := by
  filter_upwards [mixed_uniform ha hk he] with x hx
  intro β u y
  exact hx (shortRows β x u y) (fun _ => filter_subset _ _)

theorem resolved_of_mixed (ha : Admissible H) (hk : H.card = 2)
    (hc : c < 17/1250)
    (h : ∃ᶠ x in atTop, let u := fifth x
      mixedGap H x u x.sqrt (shortRows (9/10) x u x.sqrt) ≤ c * roughCount H u x) :
    ∃ᶠ x in atTop, resolvedGap H x (fifth x) x.sqrt ≤ roughCount H (fifth x) x / 25 := by
  refine resolved_of_short_90 ha hk ?_
  refine (h.and_eventually (mixed_short ha hk (sub_pos.mpr hc))).mono fun x hx => ?_
  have hb := (abs_le.mp (hx.2 (9/10))).1
  have hh := hx.1
  dsimp only at hh
  linarith only [hb,hh]

theorem twins_of_mixed (hc : c < 17/1250)
    (h : ∃ᶠ x in atTop, let u := fifth x
      mixedGap {0,2} x u x.sqrt (shortRows (9/10) x u x.sqrt) ≤ c * roughCount {0,2} u x) :
    InfinitelyManyPrimeTuples {0,2} :=
  (pairs_of_resolved twins_admissible (by decide)
    (resolved_of_mixed twins_admissible (by decide) hc h)).infinite

end
end TupleTransfer.Lower.Collision
