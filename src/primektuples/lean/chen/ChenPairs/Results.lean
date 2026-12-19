import ChenPairs.Loss
import ChenPairs.Normalization
import ChenTheorem.Main

/-!
# Chen's theorem for fixed admissible pairs

The quantitative bound below is for prime–squarefree P₂ starts.
The upper member can still be composite.
-/

open Filter BitstringSieve Finset

namespace ChenPairs

/-- Direct translation of the qualitative shifted theorem, before
removing the exceptional prime squares. -/
theorem shifted {a b : ℕ} (hab : a < b) (ha : Admissible {a, b}) :
    ∀ B : ℕ, ∃ n ≥ B, (n + a).Prime ∧ 1 < n + b ∧ (n + b).primeFactorsList.length ≤ 2 := by
  intro B
  have hi := Chen.chen_twin (b - a) ((admissible_iff_even hab).mp ha) (Nat.sub_pos_of_lt hab)
  obtain ⟨p, ⟨hp, h₂⟩, hB⟩ := hi.exists_gt (B + a)
  refine ⟨p - a, by omega, ?_⟩
  rw [show p - a + a = p by omega, show p - a + b = p + (b - a) by omega]
  exact ⟨hp, isP2_iff.mp h₂⟩

/-- Any coefficient strictly below 0.335 in the full Hardy–Littlewood
normalization survives translation and removal of squares. -/
theorem count_lower {a b : ℕ} (hab : a < b) (ha : Admissible {a, b})
    {c : ℝ} (hc : c < 0.335) :
    ∀ᶠ x : ℕ in atTop, c * singularSeries {a, b} * x / (Real.log x) ^ 2 ≤
      ((starts a b x).card : ℝ) := by
  apply transfer_lower hab (mul_lt_mul_of_pos_right hc (singularSeries_pos ha))
  have h := Chen.chenCountShift_lower (b - a)
    ((admissible_iff_even hab).mp ha) (Nat.sub_pos_of_lt hab)
  filter_upwards [h] with x hx
  rw [singularSeries_eq hab ha]
  convert hx using 1
  ring

theorem count_tendsto {a b : ℕ} (hab : a < b) (ha : Admissible {a, b}) :
    Tendsto (fun x => ((starts a b x).card : ℝ)) atTop atTop := by
  have ht := Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    (Chen.tendsto_chenShiftMain_atTop (b - a))
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [count_lower hab ha (show (0.1675 : ℝ) < 0.335 by norm_num)] with x hx
  rw [singularSeries_eq hab ha] at hx
  apply le_trans _ hx
  exact le_of_eq (by ring)

/-- Every admissible two-offset pattern has arbitrarily large starts
with a prime at the smaller offset and at most two prime factors at
each offset. Both members are squarefree. -/
theorem infinitelyMany {H : Finset ℕ} (ha : Admissible H) (hk : H.card = 2) :
    ∀ B : ℕ, ∃ n ≥ B, ∃ a ∈ H, (n + a).Prime ∧
      ∀ h ∈ H, a ≤ h ∧ 1 < n + h ∧ Squarefree (n + h) ∧ (n + h).primeFactorsList.length ≤ 2 := by
  obtain ⟨a, b, hab, rfl⟩ := ordered_pair hk
  intro B
  obtain ⟨x, hx⟩ := ((count_tendsto hab ha).eventually (eventually_gt_atTop (B : ℝ))).exists
  have hcard : (range B).card < (starts a b x).card := by
    rw [card_range]
    exact_mod_cast hx
  obtain ⟨n, hn, hnB⟩ := not_subset.mp (mt card_le_card hcard.not_ge)
  obtain ⟨_, hp, h₂⟩ := mem_filter.mp hn
  refine ⟨n, le_of_not_gt (mt mem_range.mpr hnB), a, by simp, hp, ?_⟩
  intro h hh
  rcases mem_insert.mp hh with rfl | hh
  · exact ⟨le_rfl, hp.one_lt, hp.prime.squarefree, by simp [Nat.primeFactorsList_prime hp]⟩
  · exact (mem_singleton.mp hh).symm ▸ And.intro hab.le h₂

/-- Gap two in terms of the twin prime constant, including the factor of two. -/
theorem gap_two {c : ℝ} (hc : c < 0.67) :
    ∀ᶠ x : ℕ in atTop, c * twinConstant * x / (Real.log x) ^ 2 ≤
      ((starts 0 2 x).card : ℝ) := by
  have h := count_lower (by decide : 0 < 2) twins_admissible
    (show c / 2 < 0.335 by linarith)
  filter_upwards [h] with x hx
  rw [singularSeries_twin] at hx
  convert hx using 1
  ring

end ChenPairs
