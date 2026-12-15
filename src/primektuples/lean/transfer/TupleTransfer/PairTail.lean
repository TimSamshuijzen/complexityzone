import TupleTransfer.RowSurvival
import TupleTransfer.PartnerTail

/-!
# Where charged classes can first occur for an admissible pair
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem pair_tail_ceiling (ha : Admissible H) (hk : H.card = 2) (hδ : 0 < δ) :
    ∀ᶠ x in atTop, ∀ T : ℝ, 0 < T →
      nearExceptions H x T ≤ max 0 ((36/5) * expectedStarts H x (fifth x) / T -
        (1-δ) * nearBuffer H fifth x - roughCount H (nearRoot x) x) := by
  have s := pair_start ha hk
  filter_upwards [s.segments,fifth_rows ha hk,precision_eventually s hδ] with x seg hr acc
  intro T ht
  rw [sub_mul,one_mul]
  exact tail_with_rows seg hr acc ht

theorem Accurate.restrict (acc : Accurate H x u y B E) {v : ℕ} (hv : v ≤ y) :
    Accurate H x u v B E := by
  have hh : stages u v ⊆ stages u y := Ico_subset_Ico le_rfl (cutoff_mono hv)
  exact ⟨acc.nn,fun i hi => acc.small i (hh hi),fun i hi => acc.same i (hh hi),
    fun i hi => acc.mixed i (hh hi)⟩

theorem extended_margin (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, (141/50) * expectedStarts H x (fifth x) ≤
      1000 * roughCount H (extended x) x := by
  have hz : LogDepth extended (41/200) := atExponent_depth (by norm_num)
  have he : mainTerm H (41/200) = (40/41)^2 * mainTerm H (1/5) := by
    rw [mainTerm,mainTerm,hk]
    ring
  have hl : 141/50 * mainTerm H (1/5) < 3 * mainTerm H (41/200) := by
    rw [he]
    linarith [main_pos ha (by norm_num : (0:ℝ) < 1/5)]
  have hu := ((depth_density H fifth_depth (by norm_num)).const_mul (141/50)).eventually_lt
    ((depth_density H hz (by norm_num)).const_mul 3) hl
  filter_upwards [hu,pair_extended ha hk,Mertens.log_grows.eventually_gt_atTop 0]
    with x h hs hp
  rw [← mul_assoc,← mul_assoc] at h
  have hm := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_mul_lt_mul_right h
    (pow_pos hp H.card).le)) (by positivity : 0 ≤ (x:ℝ)+1)
  unfold expectedStarts at *
  linarith only [hm,hs]

theorem initial_clear (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ T : ℝ, 1000 ≤ T →
      exceptions H x (fifth x) (extended x) (nearBuffer H fifth x) T = 0 := by
  have s := pair_start ha hk
  have hz : LogDepth extended (41/200) := atExponent_depth (by norm_num)
  filter_upwards [s.segments,initial_rows ha hk,precision_eventually s zero_lt_one,
    extended_margin ha hk,before_near hz (by norm_num) (by norm_num),
    atExponent_order (by norm_num : (1:ℝ)/5 ≤ 41/200)] with x seg hr acc he hy hu
  intro T ht
  change fifth x ≤ extended x at hu
  have hp : 0 < T := by linarith
  have hh := tail_with_rows (seg.restrict hu hy).1 hr (acc.restrict hy) hp
  have hv := (div_le_iff₀ hp).mpr (he.trans (by
    rw [mul_comm (roughCount H (extended x) x)]
    exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  rw [one_mul,sub_self,sub_zero,max_eq_left (sub_nonpos.mpr hv)] at hh
  exact le_antisymm hh (sum_nonneg fun _ _ => charged_nn _ _ _ _ _)

theorem later_only (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ T : ℝ, 1000 ≤ T →
      nearExceptions H x T =
        exceptions H x (extended x) (nearRoot x) (nearBuffer H fifth x) T := by
  have hz : LogDepth extended (41/200) := atExponent_depth (by norm_num)
  filter_upwards [initial_clear ha hk,before_near hz (by norm_num) (by norm_num),
    atExponent_order (by norm_num : (1:ℝ)/5 ≤ 41/200)] with x hh hy hu
  intro T ht
  change fifth x ≤ extended x at hu
  have he := sum_Ico_consecutive (fun i => charged H x i (nearBuffer H fifth x) T)
    (cutoff_mono hu) (cutoff_mono hy)
  change exceptions H x (fifth x) (extended x) (nearBuffer H fifth x) T + _ = _ at he
  rw [hh T ht,zero_add] at he
  exact he.symm

end
end TupleTransfer.Lower.Collision
