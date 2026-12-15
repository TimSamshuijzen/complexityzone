import TupleTransfer.ProductMass
import TupleTransfer.GainLines

/-!
# An unconditional positive proportion of adaptive gain

The short products are counted at the initial depth x^(2/25).
All trials up to the square root participate in the credit.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

theorem small_product (hi : i ∈ stages u (smallEnd x)) (hj : j ∈ stages u (smallEnd x)) :
    (↑(trial i * trial j : ℕ):ℝ) ≤ (x:ℝ)^((1:ℝ)/5) := by
  have hp (k : ℕ) (h : k ∈ stages u (smallEnd x)) :
      (trial k:ℝ) ≤ (x:ℝ)^((1:ℝ)/10) :=
    (Nat.cast_le.mpr (stage_trial h)).trans (Nat.floor_le (by positivity))
  rw [Nat.cast_mul]
  refine (mul_le_mul (hp i hi) (hp j hj) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
  norm_num

theorem gain_small_pair (h₂ : productBounds H x u (1/5) (1/1000))
    (h₃ : productBounds H x u (9/20) (3/50))
    (ho : smallEnd x ≤ thirdEnd x) (hw : thirdEnd x ≤ y)
    (hm : ∀ i ∈ stages u (smallEnd x), freq H i ≤ 1/200)
    (hl : 227/100 ≤ ∑ k ∈ stages u (thirdEnd x), freq H k)
    (hi : i ∈ stages u (smallEnd x)) (hj : j ∈ (stages u (smallEnd x)).erase i) :
    expectedStarts H x u * freq H i * freq H j / 250 ≤ localGain H x u y i j := by
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  have hs : stages u (smallEnd x) ⊆ stages u (thirdEnd x) :=
    Ico_subset_Ico le_rfl (cutoff_mono ho)
  have ht : stages u (thirdEnd x) ⊆ stages u y := Ico_subset_Ico le_rfl (cutoff_mono hw)
  have hp := small_product hi hj'
  have hg := Nat.coprime_mul_iff_left.mpr ⟨stage_coprime hi,stage_coprime hj'⟩
  have hq := Nat.mul_pos (prm_succ_prime i).pos (prm_succ_prime j).pos
  have hd := double_upper (h₂ _ hq hg hp) (ht (hs hi)) (ht (hs hj')) hne
  refine gain_from_thirds hw (ht (hs hi)) (ht (hs hj')) hne (hd.trans_eq (by ring))
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (rho_nonneg _ _))
      (freq_nn _ _)) (freq_nn _ _)) ?_ ?_
  · rw [← sum_erase_add _ _ (hs hi),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨hne,hs hj'⟩)] at hl
    linarith only [hl,hm i hi,hm j hj']
  intro k hk
  obtain ⟨hkj,hk⟩ := mem_erase.mp hk
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  have hr : (trial k:ℝ) ≤ (x:ℝ)^((1:ℝ)/4) :=
    (Nat.cast_le.mpr (stage_trial hk)).trans (Nat.floor_le (by positivity))
  have hb : (↑(trial i * trial j * trial k : ℕ):ℝ) ≤ (x:ℝ)^((9:ℝ)/20) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul hp hr (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
    norm_num
  have hc := h₃ _ (Nat.mul_pos hq (prm_succ_prime k).pos)
    (Nat.coprime_mul_iff_left.mpr ⟨hg,stage_coprime hk⟩) hb
  exact le_trans (le_of_eq (by ring)) (triple_lower hc (ht (hs hi)) (ht (hs hj')) hne hki hkj (ht hk))

theorem sum_gain_small (hv : v ≤ y) (hm : ∀ i ∈ stages u v, freq H i ≤ 1/200)
    (hl : 11/25 ≤ ∑ k ∈ stages u v, freq H k)
    (hg : ∀ i ∈ stages u v, ∀ j ∈ (stages u v).erase i,
      expectedStarts H x u * freq H i * freq H j / 250 ≤ localGain H x u y i j) :
    3/4000 * expectedStarts H x u ≤ combinedGain H x u y := by
  have hf := distinct_two (freq_nn H) hm
  have he : 3/16 ≤ distinctMass (freq H) 2 (stages u v) := by
    refine le_trans ?_ hf
    exact le_trans (by norm_num : (3:ℝ)/16 ≤ 11/25 * (11/25 - 1/200))
      (mul_le_mul hl (sub_le_sub_right hl _) (by norm_num) (by linarith only [hl]))
  have hX : 0 ≤ expectedStarts H x u := mul_nonneg (by positivity) (rho_nonneg _ _)
  have hb := mul_le_mul_of_nonneg_left he (div_nonneg hX (by norm_num : (0:ℝ) ≤ 250))
  refine le_trans ?_ (gain_sum hv _ hg)
  refine le_trans (le_of_eq (by ring)) (hb.trans_eq ?_)
  rw [distinctMass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [distinct_one,← mul_assoc,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem power_population (hx : 0 < x) (hb : productBounds H x u (1/5) (1/1000)) :
    roughCount H u x ≤ (1+1/1000)*expectedStarts H x u := by
  have hp : (1:ℝ) ≤ (x:ℝ)^((1:ℝ)/5) :=
    Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have he := (hb 1 (by decide) (Nat.coprime_one_left _) (by simpa only [Nat.cast_one] using hp) 0).2
  rw [classCount_one,cutoff_primorial,Nat.cast_one,div_one] at he
  exact he

theorem power_gain (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, let u := startPower x
      3/4000 * expectedStarts H x u ≤ combinedGain H x u x.sqrt ∧
      roughCount H u x / 1400 ≤ combinedGain H x u x.sqrt := by
  filter_upwards [two_products ha hk,three_products ha hk,powers_available ha hk,
    eventually_gt_atTop 0] with x h₂ h₃ hs hx
  obtain ⟨ho,hw,hm,hl,ht⟩ := hs
  have hg := sum_gain_small (ho.trans hw) hm hl
    (fun _ hi _ hj => gain_small_pair h₂ h₃ ho hw hm ht hi hj)
  have hn := combinedGain_nn H x (startPower x) x.sqrt
  exact ⟨hg,by linarith only [hg,hn,power_population hx h₂]⟩

end
end TupleTransfer.Lower.Collision
