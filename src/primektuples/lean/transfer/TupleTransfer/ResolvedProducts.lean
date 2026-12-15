import TupleTransfer.ProductGain
import TupleTransfer.TriangleCost

/-!
# The signed test with exactly resolved large products

Use the adaptive improvement only for cells with pq(u+1)>x+width
and zero remaining capacity. For those cells the improvement is
exact. Each other cell uses line 3.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def resolved (H : Finset ℕ) (x u y i j : ℕ) :=
  largeProduct H x u i j ∧ pending H x u y i j = 0

instance (H : Finset ℕ) (x u y i j : ℕ) : Decidable (resolved H x u y i j) := by
  unfold resolved
  infer_instance

def resolvedLocal (H : Finset ℕ) (x u y i j : ℕ) :=
  if resolved H x u y i j then localGain H x u y i j else 0

def resolvedGain (H : Finset ℕ) (x u y : ℕ) :=
  ∑ i ∈ stages u y, ∑ j ∈ (stages u y).erase i, resolvedLocal H x u y i j

def cubicCredit (H : Finset ℕ) (x u y i j : ℕ) :=
  let C := cell H x u y i j
  lineValue 3 C.card (hitTotal C (obstructions H u y))

def pairModel (H : Finset ℕ) (u y i j : ℕ) :=
  freq H i * freq H j * benchmark (stages u y) (freq H) i j

def signedCell (H : Finset ℕ) (x u y i j : ℕ) :=
  roughCount H u x * pairModel H u y i j -
    cubicCredit H x u y i j - resolvedLocal H x u y i j

def resolvedGap (H : Finset ℕ) (x u y : ℕ) :=
  cubicGap H x u y - resolvedGain H x u y

theorem resolved_le (H : Finset ℕ) (x y : ℕ) (hu : 2 ≤ u) :
    resolvedGain H x u y ≤ productGain H x u y := by
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  obtain ⟨hl,_,hr⟩ := product_local_bounds hu hj H x
  rw [resolvedLocal]
  split
  next h => simpa only [h.2,zero_div,add_zero] using hr
  exact hl

theorem resolved_gap (H : Finset ℕ) (x u y : ℕ) :
    resolvedGap H x u y = momentError H x u y 1 +
      ∑ i ∈ stages u y, ∑ j ∈ (stages u y).erase i, signedCell H x u y i j := by
  rw [resolvedGap,← sub_add_cancel (cubicGap H x u y) (combinedGain H x u y),
    ← full_gap,conditionedGap,combinedGain,resolvedGain]
  rw [add_assoc,add_sub_assoc,← sum_add_distrib,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  simp only [signedCell,pairModel,cubicCredit,cell,lineGain,baseIndex,
    if_pos (mem_of_mem_erase hj),pairError,pairCredit,roughCount]
  ring

theorem large_total (hu : 2 ≤ u) (hk : H.card = 2) (hw : width H ≤ u)
    (hx : x ≤ (u+1)^5) (ht : largeProduct H x u i j) (hne : j ≠ i) (y : ℕ) :
    hitTotal (cell H x u y i j) (obstructions H u y) ≤
      7 * (cell H x u y i j).card := by
  have hh (n : ℕ) (hn : n ∈ cell H x u y i j) :
      ((obstructions H u y n).card:ℝ) ≤ 7 := by
    obtain ⟨hs,hi,hj⟩ := mem_filter.mp hn
    exact_mod_cast seven_hits hu hk hw hx ht hne hs hi hj
  simpa only [sum_const,nsmul_eq_mul,mul_comm (7:ℝ)] using sum_le_sum hh

theorem large_credit (hu : 2 ≤ u) (hk : H.card = 2) (hw : width H ≤ u)
    (hx : x ≤ (u+1)^5) (ht : largeProduct H x u i j) (hne : j ≠ i) (y : ℕ) :
    0 ≤ cubicCredit H x u y i j := by
  have hh := large_total hu hk hw hx ht hne y
  unfold cubicCredit lineValue
  norm_num
  linarith only [hh]

theorem signed_cell_upper (hu : 2 ≤ u) (hk : H.card = 2) (hw : width H ≤ u)
    (hx : x ≤ (u+1)^5) (ht : largeProduct H x u i j) (hne : j ≠ i) (y : ℕ) :
    signedCell H x u y i j ≤ roughCount H u x * pairModel H u y i j := by
  have hh : 0 ≤ resolvedLocal H x u y i j := by
    rw [resolvedLocal]
    split
    · exact gain_nn _ _ _ _ _ _
    · exact le_rfl
  exact (sub_le_self _ hh).trans (sub_le_self _ (large_credit hu hk hw hx ht hne y))

theorem pairs_of_resolved (ha : Admissible H) (hk : H.card = 2)
    (hw : ∃ᶠ x in atTop, resolvedGap H x (fifth x) x.sqrt ≤ roughCount H (fifth x) x / 25) :
    PositiveLimsup H := by
  refine pairs_of_products ha hk ((hw.and_eventually
    ((fifth_depth.grows (by norm_num)).eventually (eventually_ge_atTop 2))).mono ?_)
  intro x h
  have hh := h.1
  rw [resolvedGap] at hh
  linarith only [hh,resolved_le H x x.sqrt h.2]

end
end TupleTransfer.Lower.Collision
