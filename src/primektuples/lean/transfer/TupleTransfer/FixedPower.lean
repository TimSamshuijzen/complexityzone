import TupleTransfer.Supply

/-!
# A criterion using only fixed powers strictly below one half

Each individual sieve can stop at a fixed power of x. The order of
quantifiers allows the threshold in x to depend on that power. A
separate upper bound applies unconditionally to the true tuple count.
-/

open Filter Topology Finset BitstringSieve

namespace TupleTransfer

noncomputable section

variable {H : Finset ℕ} {α ε : ℝ}

theorem rough_upper (hadm : Admissible H) {z x : ℕ} (hz : z ≤ x) :
    roughCount H z x ≤ Depth.upperFactor H * ((x+1:ℝ) * rho H z) := by
  let i := Depth.cutoff z
  have hi : prm i ≤ x + 1 := by
    rcases Depth.cutoff_le z with h|h
    · exact h.trans (hz.trans (Nat.le_succ x))
    simp [i,h]
  have ht : (prm i:ℝ) ≤ (↑(x+1:ℕ):ℝ)/↑(1:ℕ) := by
    rw [Nat.cast_one,div_one]; exact_mod_cast hi
  have hb := Depth.class_upper hadm (by decide : 0 < 1) i (Nat.coprime_one_left _)
    (0:ZMod 1) (x+1) ht
  have he (n : ℕ) : (n:ZMod 1) = 0 := Subsingleton.elim _ _
  simpa only [i,classCount,he,true_and,cutoff_primorial,Nat.cast_one,div_one,Nat.cast_add,
    Depth.upperFactor,rho,roughCount,sifted] using hb

theorem normalized_upper (hadm : Admissible H) (hε : 0 < ε) :
    ∀ᶠ x in atTop, normalized H x < Depth.upperFactor H * prediction H + ε := by
  have ht := ((plus_one_density H sqrt_depth (by norm_num)).const_mul
    (Depth.upperFactor H)).add (startBound_limit H.card)
  rw [half_main,add_zero] at ht
  filter_upwards [ht.eventually_lt_const (lt_add_of_pos_right _ hε)] with x hx
  have hb := mul_le_mul_of_nonneg_right ((small_starts H x.sqrt x).trans
    (add_le_add_right (rough_upper hadm (Nat.sqrt_le_self x)) _)) (scale_nonneg H.card x)
  rw [normalized_eq]
  unfold startBound at hx
  linarith only [hx,hb]

def atPower (H : Finset ℕ) (α : ℝ) :=
  scaledRough H (powerCut (fun _ => α))

theorem fixed_power_error (hadm : Admissible H) (hα : 0 < α) (hα' : α < 1/2)
    (hε : 0 < ε) (hc : lossCost H α < ε) :
    ∀ᶠ x in atTop, |atPower H α x - normalized H x| < ε := by
  have hz := powerCut_depth (a := fun _ => α) tendsto_const_nhds hα
  have hu := powerCut_le_sqrt (a := fun _ => α) (Eventually.of_forall fun _ => hα'.le)
  filter_upwards [hu,(lossBound_limit H hz hα).eventually_lt_const hc,
    (startBound_limit H.card).eventually_lt_const hε] with x hx hb hl
  obtain ⟨hl',hu'⟩ := rough_comparison hadm hx
  exact abs_lt.mpr ⟨(neg_lt_neg hl).trans_le hl',hu'.trans_lt hb⟩

/-- Only powers strictly below 1/2 occur. No limit in x at any one fixed
power is required. -/
theorem hardyLittlewood_iff_fixed_powers (hadm : Admissible H) :
    HardyLittlewood H ↔ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ α : ℝ in 𝓝[<] (1/2), ∀ᶠ x in atTop, |atPower H α x - singularSeries H| < ε := by
  have hb (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ α : ℝ in 𝓝[<] (1/2), ∀ᶠ x in atTop, |atPower H α x - normalized H x| < ε := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      ((lossCost_zero H).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1/2:ℝ)))).eventually_lt_const he]
      with α hu hl hc
    exact fixed_power_error hadm hl hu he hc
  rw [hardyLittlewood_iff_normalized hadm,Metric.tendsto_nhds]
  constructor
  · intro hn ε hε
    filter_upwards [hb _ (half_pos hε)] with α ha
    filter_upwards [ha,hn _ (half_pos hε)] with x hx h
    rw [Real.dist_eq] at h
    exact (abs_sub_le _ (normalized H x) _).trans_lt
      ((add_lt_add hx h).trans_eq (add_halves ε))
  intro h ε hε
  obtain ⟨α,hα,hb'⟩ := ((h _ (half_pos hε)).and (hb _ (half_pos hε))).exists
  filter_upwards [hα,hb'] with x hx hb''
  rw [Real.dist_eq]
  exact (abs_sub_le _ (atPower H α x) _).trans_lt
    ((add_lt_add (by rwa [abs_sub_comm] : |normalized H x - atPower H α x| < ε/2) hx).trans_eq
      (add_halves ε))

end
end TupleTransfer
