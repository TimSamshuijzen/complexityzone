import TupleTransfer.CriticalThreshold

/-!
# Removing both ends of the interval of trial primes

At the bottom a proven survivor fraction rules out every large
threshold. At the top the density ratio bounds the cost of discarding
a band of primes, even if every one of them is exceptional.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y j : ℕ} {A K d : ℝ}
variable {α : ℝ} {z : ℕ → ℕ}

variable {v : ℕ} {β : ℝ} {w : ℕ → ℕ}

theorem split_mass (h : u ≤ v) (h' : v ≤ y) :
    exceptionalMass H x u y A = exceptionalMass H x u v A + exceptionalMass H x v y A :=
  (sum_Ico_consecutive _ (cutoff_mono h) (cutoff_mono h')).symm

theorem mass_nn (H : Finset ℕ) (x u y : ℕ) (A : ℝ) :
    0 ≤ exceptionalMass H x u y A := sum_nonneg fun i _ => charge_nn H x A i

theorem Segment.restrict (s : Segment H x u y K) (h : u ≤ v) (h' : v ≤ y) :
    Segment H x u v K ∧ Segment H x v y K :=
  ⟨⟨s.adm,s.dim,s.kp,s.start,h,h'.trans s.stop,s.classes⟩,
    ⟨s.adm,s.dim,s.kp,s.start.trans_le h,h',s.stop,
      fun i hi => s.classes i ((cutoff_mono h).trans hi)⟩⟩

theorem Start.empty_initial (s : Start H z α K d)
    (hw : LogDepth w β) (hβ : 0 < β) (hβ' : β < 1/2) (hz : ∀ᶠ x in atTop, z x ≤ w x)
    {r a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ᶠ x in atTop, r * expectedStarts H x (w x) ≤ roughCount H (w x) x)
    (he : K * mainTerm H α < a * (r * mainTerm H β)) :
    ∀ᶠ x in atTop, ∀ A ≥ a, exceptionalMass H x (z x) (w x) A = 0 := by
  obtain ⟨b,hb,hb'⟩ := exists_between he
  have ht := ((plus_one_density H s.depth s.ap).const_mul K).eventually_le_const hb
  have hu := (((plus_one_density H hw hβ).const_mul r).const_mul a).eventually_const_le hb'
  filter_upwards [s.segments,hz,before_near hw hβ hβ',hs,ht,hu,eventually_gt_atTop 1]
    with x seg h₁ h₂ h₃ h₄ h₅ hx
  intro A hA
  have hp := log_pos (by exact_mod_cast hx : (1:ℝ) < x)
  have hl : 0 < scale H.card x := div_pos (pow_pos hp _) (by positivity)
  apply (seg.restrict h₁ h₂).1.no_exceptions (ha.trans hA)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ ha)
  apply le_of_mul_le_mul_right _ hl
  rw [expectedStarts,expectedStarts,mul_assoc K,mul_assoc a,mul_assoc r]
  exact h₄.trans h₅

def inset (x : ℕ) := powerCut (fun _ => 10/49) x

theorem inset_depth : LogDepth inset (10/49) := powerCut_depth tendsto_const_nhds (by norm_num)

theorem pair_inset (ha : Admissible H) (hk : H.card = 2) :
    Start H inset (10/49) 45 (9/1000) :=
  ⟨ha,by omega,by norm_num,by norm_num,by norm_num,by norm_num,inset_depth,
    pair_late_classes ha hk,pair_lower ha hk inset_depth (by norm_num) (by norm_num)⟩

theorem pair_initial_empty (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ A ≥ (5300:ℝ), exceptionalMass H x (fifth x) (inset x) A = 0 := by
  have hz : ∀ᶠ x in atTop, fifth x ≤ inset x := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hx : (1:ℝ) ≤ x) (by norm_num : (1:ℝ)/5 ≤ 10/49))
  refine (pair_start ha hk).empty_initial inset_depth (by norm_num)
    (by norm_num) hz (by norm_num) (pair_inset ha hk).supply ?_
  have he : mainTerm H (10/49) = (49/50)^2 * mainTerm H (1/5) := by
    rw [mainTerm,mainTerm,hk]
    ring
  rw [he]
  linarith [main_pos ha (by norm_num : (0:ℝ) < 1/5)]

def reserve (j : ℕ) : ℝ := 1 / (4 * j * log ((j:ℝ)-1))

def lastPower (k j : ℕ) := 1 / (2 * exp (reserve j / k))

def inside (k j : ℕ) := powerCut (fun _ => lastPower k j)

theorem reserve_pos (hj : 3 ≤ j) : 0 < reserve j := by
  have h : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hl := log_pos (show 1 < (j:ℝ)-1 by linarith)
  unfold reserve
  positivity

theorem lastPower_lt (hd : 0 < H.card) (hj : 3 ≤ j) :
    lastPower H.card j < 1/2 := by
  have h := Real.one_lt_exp_iff.mpr (div_pos (reserve_pos hj) (Nat.cast_pos.mpr hd))
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem lastPower_limit (k : ℕ) : Tendsto (lastPower k) atTop (𝓝 (1/2)) := by
  have hg : Tendsto (fun j : ℕ => 4 * (j:ℝ) * log ((j:ℝ)-1)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ log_prev_grows
    filter_upwards [eventually_ge_atTop 1,log_prev_grows.eventually_ge_atTop 0] with j hj hl
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    exact le_mul_of_one_le_left hl (by linarith)
  have h : Tendsto reserve atTop (𝓝 0) := hg.const_div_atTop 1
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div
    (((h.div_const (k:ℝ)).rexp).const_mul 2) (by simp)
  rw [zero_div,exp_zero,mul_one] at ht
  exact ht

theorem reserve_eq (ha : Admissible H) (hd : 0 < H.card) (j : ℕ) :
    log (mainTerm H (lastPower H.card j) / prediction H) = reserve j := by
  have he : mainTerm H (lastPower H.card j) =
      prediction H * exp (reserve j / H.card) ^ H.card := by
    rw [← half_main,mainTerm,mainTerm,mul_assoc,← mul_pow,lastPower]
    simp only [one_div,div_inv_eq_mul,mul_assoc]
  rw [he,mul_div_cancel_left₀ _ (prediction_pos ha).ne',Real.log_pow,Real.log_exp,
    mul_div_cancel₀ _ (by positivity : (H.card:ℝ) ≠ 0)]

end
end TupleTransfer.Lower
