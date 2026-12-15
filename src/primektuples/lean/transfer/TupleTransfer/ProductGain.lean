import TupleTransfer.IntervalGain
import TupleTransfer.PowerGain

/-!
# Unconditional bounds for the original adaptive gain

The lower bound uses the products on individual members and a
single least-factor step on their cofactors. No conditional count
of third hits occurs in the formula. The fifth-root application
still requires an estimate of the signed cubic error.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def productLocal (H : Finset ℕ) (x u y i j : ℕ) :=
  let C := cell H x u y i j
  let L := hitTotal C (found H u y i j)
  advantage C.card (safeTotal C.card L (pending H x u y i j))

def productGain (H : Finset ℕ) (x u y : ℕ) :=
  ∑ i ∈ stages u y, ∑ j ∈ (stages u y).erase i, productLocal H x u y i j

def productLoss (H : Finset ℕ) (x u y : ℕ) :=
  ∑ i ∈ stages u y, ∑ j ∈ (stages u y).erase i, pending H x u y i j / 12

theorem product_local_bounds (hu : 2 ≤ u) (hj : j ∈ (stages u y).erase i) (H : Finset ℕ) (x : ℕ) :
    0 ≤ productLocal H x u y i j ∧
    productLocal H x u y i j ≤ localGain H x u y i j ∧
    localGain H x u y i j ≤ productLocal H x u y i j + pending H x u y i j / 12 := by
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  unfold localGain lineGain credit productLocal
  rw [baseIndex,if_pos hj']
  by_cases hh : cell H x u y i j = ∅
  · simp [hh,pending,hitTotal,safeTotal,advantage,bestLine,lineValue]
  have hp : (0:ℝ) < (cell H x u y i j).card :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hh))
  obtain ⟨hl,hm,hb⟩ := factor_interval hu hne H x y
  exact interval_gain hp hl hm hb

theorem exact_local (hu : 2 ≤ u) (hj : j ∈ (stages u y).erase i)
    (ht : ∀ n ∈ cell H x u y i j, ∀ h ∈ H,
      n+h < picked (trial i) (trial j) (n+h) * (u+1)^3) :
    productLocal H x u y i j = localGain H x u y i j := by
  have he : pending H x u y i j = 0 := by
    refine sum_eq_zero fun n hn => ?_
    rw [capacity_zero hu (mem_erase.mp hj).1 (mem_filter.mp hn).1 (ht n hn),Nat.cast_zero]
  obtain ⟨_,hl,hr⟩ := product_local_bounds hu hj H x
  rw [he,zero_div,add_zero] at hr
  exact le_antisymm hl hr

theorem product_gain_bounds (hu : 2 ≤ u) (H : Finset ℕ) (x y : ℕ) :
    0 ≤ productGain H x u y ∧
    productGain H x u y ≤ combinedGain H x u y ∧
    combinedGain H x u y ≤ productGain H x u y + productLoss H x u y := by
  refine ⟨sum_nonneg fun _ _ => sum_nonneg fun _ hj => (product_local_bounds hu hj H x).1,
    gain_sum le_rfl _ (fun _ _ _ hj => (product_local_bounds hu hj H x).2.1),?_⟩
  rw [productGain,productLoss,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hj => (product_local_bounds hu hj H x).2.2

theorem pairs_of_products (ha : Admissible H) (hk : H.card = 2)
    (hw : ∃ᶠ x : ℕ in atTop, cubicGap H x (fifth x) x.sqrt ≤
      roughCount H (fifth x) x / 25 + productGain H x (fifth x) x.sqrt) :
    PositiveLimsup H := by
  refine pairs_of_adaptive ha hk ((hw.and_eventually
    ((fifth_depth.grows (by norm_num)).eventually (eventually_ge_atTop 2))).mono ?_)
  exact fun x h => h.1.trans (add_le_add_left (product_gain_bounds h.2 H x x.sqrt).2.1 _)

theorem twins_of_products
    (hw : ∃ᶠ x : ℕ in atTop, cubicGap {0,2} x (fifth x) x.sqrt ≤
      roughCount {0,2} (fifth x) x / 25 + productGain {0,2} x (fifth x) x.sqrt) :
    InfinitelyManyPrimeTuples {0,2} :=
  (pairs_of_products twins_admissible (by decide) hw).infinite

end
end TupleTransfer.Lower.Collision
