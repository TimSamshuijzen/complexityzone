import TupleTransfer.ProductResidues

/-!
# Two explicit improvements on the cubic line

In a cell with A starts and M total hits, switching to line 2 earns
(3A-M)/12 and switching to line 4 earns (M-4A)/30. The choice can
be made separately for every ordered pair of distinct trials.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def localGain (H : Finset ℕ) (x u y i j : ℕ) :=
  lineGain (cell H x u y i j) (stages u y) (obstructions H u y) j

theorem gain_lines (H : Finset ℕ) (x i : ℕ) (hj : j ∈ stages u y) :
    let C := cell H x u y i j
    let M := hitTotal C (obstructions H u y)
    max 0 (max ((3*C.card-M)/12) ((M-4*C.card)/30)) ≤ localGain H x u y i j := by
  intro C M
  have hh : ∀ n ∈ C, 0 < (obstructions H u y n).card := twoHits_pos
  have h₂ := credit_ge hh (by decide : 0 < 2)
  have h₄ := credit_ge hh (by decide : 0 < 4)
  refine max_le (gain_nn _ _ _ _ _ _) ?_
  change max _ _ ≤ credit C _ - lineValue (baseIndex _ j) C.card M
  rw [baseIndex,if_pos hj]
  dsimp only [M]
  norm_num [lineValue] at h₂ h₄ ⊢
  constructor <;> linarith only [h₂,h₄]

theorem gain_sum (hv : v ≤ y) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i ∈ stages u v, ∀ j ∈ (stages u v).erase i,
      f i j ≤ localGain H x u y i j) :
    (∑ i ∈ stages u v, ∑ j ∈ (stages u v).erase i, f i j) ≤ combinedGain H x u y := by
  have hs : stages u v ⊆ stages u y := Ico_subset_Ico le_rfl (cutoff_mono hv)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i =>
    ∑ j ∈ (stages u y).erase i, localGain H x u y i j) hs
    (fun _ _ _ => sum_nonneg fun _ _ => gain_nn _ _ _ _ _ _))
  exact sum_le_sum fun i hi => (sum_le_sum (hf i hi)).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hs) fun _ _ _ => gain_nn _ _ _ _ _ _)

theorem gain_from_thirds (hw : w ≤ y) (hi : i ∈ stages u y) (hj : j ∈ stages u y)
    (hne : j ≠ i) (ha : ((cell H x u y i j).card:ℝ) ≤ (1+1/1000)*a) (hn : 0 ≤ a)
    (hl : 113/50 ≤ ∑ k ∈ ((stages u w).erase i).erase j, freq H k)
    (ht : ∀ k ∈ ((stages u w).erase i).erase j, (1-3/50)*a*freq H k ≤
      (((cell H x u y i j).filter fun n => k ∈ obstructions H u y n).card:ℝ)) :
    a/250 ≤ localGain H x u y i j := by
  let C := cell H x u y i j
  let U := obstructions H u y
  have hs : stages u w ⊆ stages u y := Ico_subset_Ico le_rfl (cutoff_mono hw)
  have hb : (1-3/50)*a*(113/50) ≤
      ∑ k ∈ ((stages u y).erase i).erase j, ((C.filter fun n => k ∈ U n).card:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1-(3:ℝ)/50)*a)) ?_
    rw [mul_sum]
    exact (sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg
      (erase_subset_erase _ (erase_subset_erase _ hs)) (fun _ _ _ => Nat.cast_nonneg _))
  have he := conditional_thirds (U := obstructions H u y) (fun n => filter_subset _ (stages u y))
    (obs_inter H u (le_refl y)) (sifted H u x) i j hi hne
  dsimp only at he
  rw [if_pos hj] at he
  have hh := gain_lines H x i hj
  dsimp only at hh
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hh))
  unfold C U at hb
  unfold cell at ha hb ⊢
  linarith only [hn,ha,hb,he]

end
end TupleTransfer.Lower.Collision
