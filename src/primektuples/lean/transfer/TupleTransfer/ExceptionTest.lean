import TupleTransfer.Exceptional

/-!
# A sufficient test involving only exceptional primes

Choose the permitted deletion factor so that good steps retain at
least F/√log x of the initial survivors. The total reciprocal mass
of the other primes is the only uncontrolled term.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {d : ℝ} {x : ℕ}

variable {F K α : ℝ} {z : ℕ → ℕ}

def allowanceAt (H : Finset ℕ) (u y : ℕ) (L F : ℝ) :=
  log (L/F) / (log (rho H u) - log (rho H y))

def rareLosses (H : Finset ℕ) (z : ℕ → ℕ) (F : ℝ) (x : ℕ) :=
  exceptionalMass H x (z x) (nearRoot x)
    (allowanceAt H (z x) (nearRoot x) (rootLog x) F) ≤ 1 / rootLog x

theorem retention (ha : Admissible H) {u y : ℕ} (huy : u ≤ y)
    {L : ℝ} (hF : 0 < F) (hL : F ≤ L) :
    0 ≤ allowanceAt H u y L F ∧
    F/L ≤ keep (allowanceAt H u y L F) (rho H u) (rho H y) := by
  have hp := hF.trans_le hL
  have ht := log_le_log (rho_pos ha _) (rho_antitone H huy)
  have he := log_nonneg ((one_le_div hF).mpr hL)
  refine ⟨div_nonneg he (sub_nonneg.mpr ht),?_⟩
  rw [keep,allowanceAt,← neg_sub (log (rho H u)),mul_neg]
  by_cases hh : log (rho H u) - log (rho H y) = 0
  · rw [hh,mul_zero,neg_zero,exp_zero]
    exact (div_le_one hp).mpr hL
  rw [div_mul_cancel₀ _ hh,exp_neg,exp_log (div_pos hp hF),inv_div]

theorem near_lower (ha : Admissible H) (hF : 0 < F) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hx : F ≤ rootLog x) (hz : z x ≤ nearRoot x) (hy : nearRoot x ≤ x.sqrt)
    (hu : ∀ i ≥ Depth.cutoff (z x), ClassUpperAt H K i)
    (hs : d * ((x+1:ℝ) * rho H (z x)) ≤ roughCount H (z x) x)
    (hr : rareLosses H z F x) :
    (F*d - K*H.card) * ((x+1:ℝ) * rho H (z x)) ≤ roughCount H (nearRoot x) x * rootLog x := by
  have hp := hF.trans_le hx
  obtain ⟨hA,hg⟩ := retention ha hz hF hx
  have hh := survivor_lower ha hA hK hz hy hu
  have hn := rho_nonneg H (z x)
  have hl := mul_le_mul hg hs (by positivity)
    (show 0 ≤ keep (allowanceAt H (z x) (nearRoot x) (rootLog x) F) (rho H (z x))
      (rho H (nearRoot x)) from (exp_pos _).le)
  have hb := mul_le_mul_of_nonneg_left (show exceptionalMass H x (z x) (nearRoot x)
    (allowanceAt H (z x) (nearRoot x) (rootLog x) F) ≤ 1 / rootLog x from hr)
    (show 0 ≤ K * (x+1:ℝ) * rho H (z x) * H.card by positivity)
  rw [← div_le_iff₀ hp]
  refine le_trans ?_ ((sub_le_sub hl hb).trans hh)
  exact le_of_eq (by ring)

theorem before_near (hz : LogDepth z α) (hα : 0 < α) (hα' : α < 1/2) :
    ∀ᶠ x in atTop, z x ≤ nearRoot x := by
  have hu := hz.grows hα
  obtain ⟨b,hb,hb'⟩ := exists_between hα'
  have Hn := nearRoot_depth
  unfold LogDepth at hz Hn
  filter_upwards [hu.eventually (eventually_gt_atTop 0),
    (nearRoot_depth.grows (by norm_num)).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1,hz.eventually_lt_const hb, Hn.eventually_const_lt hb']
    with x hx hy hx' h₁ h₂
  have hw := h₁.trans h₂
  have hl := log_pos (by exact_mod_cast hx' : (1:ℝ) < x)
  have he := (div_lt_div_iff_of_pos_right hl).mp hw
  exact Nat.cast_le (α := ℝ) |>.mp ((log_le_log_iff (by positivity) (by positivity)).mp he.le)

theorem infinitelyMany_of_rare (ha : Admissible H)
    (hz : LogDepth z α) (hα : 0 < α) (hα' : α < 1/2)
    (hF : 0 < F) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hu : ∀ᶠ i in atTop, ClassUpperAt H K i)
    (hs : ∀ᶠ x : ℕ in atTop, d * ((x+1:ℝ) * rho H (z x)) ≤ roughCount H (z x) x)
    (hc : 2 * (K * H.card * prediction H) < (F*d - K*H.card)*mainTerm H α)
    (hr : ∃ᶠ x in atTop, rareLosses H z F x) : InfinitelyManyPrimeTuples H := by
  obtain ⟨c,hc₁,hc₂⟩ := exists_between hc
  rw [← half_main] at hc₁
  refine infinitelyMany_of_nearRoot_with hK hu hc₁ ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  have ht := ((plus_one_density H hz hα).const_mul (F*d-K*H.card)).eventually_const_le hc₂
  have hh : ∀ᶠ x in atTop, rareLosses H z F x → c ≤ scaledRough H nearRoot x * rootLog x := by
    filter_upwards [rootLog_grows.eventually_ge_atTop F, before_near hz hα hα', nearRoot_le,
      (cut_grows hz hα).eventually (eventually_ge_atTop N),hs,ht] with x hx h1 h2 h3 h4 h5
    intro hr'
    have h := near_lower ha hF hK hd hx h1 h2 (fun i hi => hN i (h3.trans hi)) h4 hr'
    rw [scaledRough,mul_right_comm]
    exact h5.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (scale_nonneg _ _))
  exact (hr.and_eventually hh).mono fun _ h => h.2 h.1

end
end TupleTransfer.Lower
