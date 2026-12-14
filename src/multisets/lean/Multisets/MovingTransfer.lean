import Multisets.MovingCounts
import Multisets.PrimeProfile

/-!
# From bounds on the moving arcs to PrimeMoments

The required analytic estimates below are stated for Fourier polynomials,
a major-arc cutoff and the part of the major arcs retained in §§4–5.
The norm bounds and the evaluation of that retained part remain hypotheses.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets.PrimeFourier

variable {x η H δ κ C : ℝ} {w : ℝ → ℝ} {I : ℕ → Set ℕ} {χ V : Signal}

noncomputable def contribution (A : ℕ → Signal) (B : Signal) (H : ℝ) (st : PrimePair) :=
  (coeff (A st.1 * B) (st.1*st.2)).re / H

private theorem contribution_bound (A : ℕ → Signal) (B : Signal) :
    (∑ st ∈ primeBox x η, contribution A B H st ^ 2)
      ≤ (∑ st ∈ primeBox x η, ‖coeff (A st.1 * B) (st.1*st.2)‖^2) / H^2 := by
  rw [sum_div]
  refine sum_le_sum fun st _ => ?_
  rw [contribution,div_pow,← sq_abs]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _) (sq_nonneg _)

noncomputable def binCount (x η : ℝ) (I : ℕ → Set ℕ) :=
  ((primeBand x η).image (movingShifts x I)).card

/-- Endpoints of the translated bins are kH - τ. For an anchor s in a
bin with right endpoint b, take the interval (b+H,b+2H]. -/
noncomputable def translatedWindow (H τ : ℝ) (s : ℕ) : Set ℕ :=
  let b := (⌈((s:ℝ)+τ)/H⌉₊:ℝ)*H - τ
  {a : ℕ | b+H < a ∧ (a:ℝ) ≤ b+2*H}

theorem translated_inWindow (hh : 0 < H) {τ : ℝ} (ht : 0 ≤ τ) :
    InWindow (translatedWindow H τ) H := by
  intro s a ha
  have hlo := (div_le_iff₀ hh).mp (Nat.le_ceil (((s:ℝ)+τ)/H))
  have hhi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ ((s:ℝ)+τ)/H)) hh
  rw [add_mul,div_mul_cancel₀ _ hh.ne'] at hhi
  simp only [translatedWindow,Set.mem_setOf_eq] at ha
  constructor <;> linarith

/-- Count bins for every translation, including possible endpoints. -/
theorem translated_binCount (hx : 1 < x) (hd : 0 < δ) {τ : ℝ}
    (ht : τ ∈ Set.Icc 0 (x^(1-δ))) :
    (binCount x η (translatedWindow (x^(1-δ)) τ):ℝ) ≤ 4*x^δ := by
  have hx0 : 0 < x := by linarith
  let H := x^(1-δ)
  have hh : 0 < H := by unfold H; positivity
  have he : x/H = x^δ := by
    unfold H
    rw [Real.rpow_sub hx0,Real.rpow_one,div_div_cancel₀ hx0.ne']
  let Q := ⌈(x+τ)/H⌉₊
  let window (k : ℕ) : Set ℕ := {a : ℕ | (k:ℝ)*H-τ+H < a ∧ (a:ℝ) ≤ k*H-τ+2*H}
  let signal (k : ℕ) := movingShifts x (fun _ => window k) 0
  have hsub : (primeBand x η).image (movingShifts x (translatedWindow H τ)) ⊆
      (range (Q+1)).image signal := by
    intro A hA
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hA
    have hu := ((mem_primesTo hx0.le).mp (mem_filter.mp hs).1).2
    refine mem_image.mpr ⟨⌈((s:ℝ)+τ)/H⌉₊,mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (by gcongr) hh.le)
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_range] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  have ht0 := ht.1
  have ht1 := (div_le_one hh).mpr (show τ ≤ H from ht.2)
  have hq := Nat.ceil_lt_add_one (by positivity : 0 ≤ (x+τ)/H)
  rw [add_div,he] at hq
  unfold Q
  rw [add_div,he]
  linarith [Real.one_le_rpow hx.le hd.le]

/-- After normalization by H the moving minor arcs cost
x² (log x)¹³ / x^(κ-3δ). This includes summing over every bin. -/
theorem moving_minor_bound (hx : 1 < x) (hC : 0 < C) (hL : 4*C^3 ≤ Real.log x)
    (hw : ∀ t, |w t| ≤ 1) (hb : (binCount x η I:ℝ) ≤ C*x^δ)
    (ha : ∀ s ∈ primeBand x η, ‖movingShifts x I s - χ * movingShifts x I s‖ ≤
      C * x^(1-κ/2) * Real.log x ^ 4) :
    (∑ st ∈ primeBox x η, contribution (fun s => movingShifts x I s - χ * movingShifts x I s)
      (products w x) (x^(1-δ)) st ^ 2) ≤ x^2 * (Real.log x ^ 13 / x^(κ-3*δ)) := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hu := bins_energy (η := η) hx w hw (movingShifts x I)
    (fun A => A - χ * A) (C * x^(1-κ/2) * Real.log x ^ 4) (by
      intro A hA
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hA
      exact ha s hs)
  refine (contribution_bound (x := x) (η := η) (H := x^(1-δ))
    (fun s => movingShifts x I s - χ * movingShifts x I s) (products w x)).trans
      ((div_le_div_of_nonneg_right hu (sq_nonneg _)).trans ?_)
  rw [div_le_iff₀ (by positivity)]
  have he : x^δ * (x^(1-κ/2))^2 * x^(κ-3*δ) = (x^(1-δ))^2 := by
    rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0,← Real.rpow_add hx0,
      ← Real.rpow_mul_natCast hx0.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ C*x^δ * (4 * (C * x^(1-κ/2) * Real.log x ^ 4)^2 * x^2 * Real.log x ^ 4) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = 4*C^3 * (x^2 * (Real.log x ^ 12 / x^(κ-3*δ)) * (x^(1-δ))^2) := by
      rw [← he]
      field_simp
      ring
    _ ≤ Real.log x * (x^2 * (Real.log x ^ 12 / x^(κ-3*δ)) * (x^(1-δ))^2) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by ring

/-- For the major arcs the remaining coefficient error u is measured
in absolute sum, and the discarded signal is measured in L². -/
theorem moving_major_bound (hx : 1 < x) (hL : 33 ≤ Real.log x)
    (hl : 2 < η*x) (hc : x^2 < (η*x)^3) (hh : 1 ≤ H) (hi : InWindow I H)
    (D : ℕ) (u : PrimePair → ℝ) (E : Signal)
    (hu : (∑ st ∈ primeBox x η, |u st|) ≤ x^2 / Real.log x ^ (D+1))
    (he : ‖asL2 E‖^2 ≤ x^2 / Real.log x ^ (D+3)) :
    (∑ st ∈ primeBox x η, (|u st| + contribution (movingShifts x I) E H st ^ 2))
      ≤ x^2 / Real.log x ^ D := by
  have h0 : 0 < H := by linarith
  have hlog := Real.log_pos hx
  rw [sum_add_distrib]
  refine (add_le_add hu ((contribution_bound (H := H) (x := x) (η := η) (movingShifts x I) E).trans
    (div_le_div_of_nonneg_right (moving_error_energy hx hl hc hh hi E) (sq_nonneg H)))).trans ?_
  calc
    _ ≤ x^2 / Real.log x ^ (D+1) +
        32*H^2 * Real.log x^2 * (x^2 / Real.log x^(D+3)) / H^2 := by gcongr
    _ = 33 * (x^2 / Real.log x ^ (D+1)) := by
      rw [pow_add _ D 3,pow_succ]
      field_simp
      ring
    _ ≤ Real.log x * (x^2 / Real.log x ^ (D+1)) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by rw [pow_succ (Real.log x) D]; field_simp; ring

noncomputable def modelError (hη : 0 < η) (hη' : η < 1/2) (x H : ℝ)
    (I : ℕ → Set ℕ) (V : Signal) (st : PrimePair) :=
  contribution (movingShifts x I) V H st -
    singularConstant * productProfile hη hη' (st.1 * (st.2:ℝ) / x^2)

/-- The estimates still required from §§2–5. Here χ is the major-arc
cutoff and V is the reconstruction kept on those arcs. The last line
evaluates V in absolute mean, with the positive profile fixed in advance. -/
def MovingArcBounds : Prop :=
  ∀ (η δ κ : ℝ) (hη : 0 < η) (hη' : η < 1/2),
    0 < δ → 3*δ < κ → κ < 1/11 →
    ∀ D : ℕ, ∃ C : ℝ, 4 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      ∃ (τ : ℝ) (χ V : Signal),
        let I := translatedWindow (x^(1-δ)) τ
        τ ∈ Set.Icc 0 (x^(1-δ)) ∧
        (∀ s ∈ primeBand x η, ‖movingShifts x I s - χ * movingShifts x I s‖ ≤
          C * x^(1-κ/2) * Real.log x ^ 4) ∧
        ‖asL2 (χ * products (primeBump hη hη') x - V)‖^2 ≤ x^2 / Real.log x ^ (D+3) ∧
        (∑ st ∈ primeBox x η, |modelError hη hη' x (x^(1-δ)) I V st|)
          ≤ x^2 / Real.log x ^ (D+1)

private theorem decomposition (hx : 0 < x) (hη : 0 < η) (hη' : η < 1/2)
    (I : ℕ → Set ℕ) (χ V : Signal) (H : ℝ) (st : PrimePair) :
    let A := movingShifts x I
    let B := products (primeBump hη hη') x
    weightedCount (primeBump hη hη') x (η/4) I st / H =
      singularConstant * productProfile hη hη' (st.1 * (st.2:ℝ) / x^2) +
      modelError hη hη' x H I V st + contribution A (χ*B-V) H st +
      contribution (fun s => A s - χ * A s) B H st := by
  intro A B
  have he : A st.1 * B = A st.1 * V + A st.1 * (χ*B-V) + (A st.1 - χ * A st.1)*B := by ring
  have hm : coeff (A st.1 * B) (st.1*st.2) =
      (weightedCount (primeBump hη hη') x (η/4) I st : ℂ) :=
    movingMass_eq hx (primeBump_support hη hη') _ _
  rw [he] at hm
  have hr := congrArg Complex.re hm
  simp only [coeff,map_add,inner_add_right,Complex.add_re,Complex.ofReal_re] at hr
  rw [← hr]
  simp only [modelError,contribution,coeff,add_div]
  unfold A
  ring

theorem circle_of_arcs (h : MovingArcBounds) : CircleEstimates := by
  intro η δ κ hη hη' hd hk hk'
  let w : ℝ → ℝ := primeBump hη hη'
  have hw (t) : 0 ≤ w t ∧ w t ≤ 1 :=
    ⟨(primeBump hη hη').nonneg,(primeBump hη hη').le_one⟩
  refine ⟨η/4,η/2,w,fun y => singularConstant * productProfile hη hη' y,
    by positivity,by linarith,by positivity,hw,?_,?_⟩
  · intro y hy
    have hl := productProfile_lower hη hη' hy
    exact hl.trans (le_mul_of_one_le_left (le_trans (by positivity) hl) singular_lower)
  intro D
  obtain ⟨C,hC,he⟩ := h η δ κ hη hη' hd hk hk' D
  filter_upwards [he,eventually_gt_atTop 1,
    eventually_gt_atTop (1/η^3),eventually_gt_atTop (2/η),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*C^3)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 33)] with x he hx h3 h2 hl hl'
  obtain ⟨τ,χ,V,hτ,ha,hv,hu⟩ := he
  let H := x^(1-δ)
  let I := translatedWindow H τ
  let A := movingShifts x I
  let B := products w x
  have hx0 : 0 < x := by linarith
  have h2' : 2 < η*x := by rw [mul_comm]; exact (div_lt_iff₀ hη).mp h2
  have h3' : x^2 < (η*x)^3 := by
    have ht := (div_lt_iff₀ (by positivity : 0 < η^3)).mp h3
    calc
      _ = 1*x^2 := by ring
      _ < x*η^3*x^2 := mul_lt_mul_of_pos_right ht (by positivity)
      _ = _ := by ring
  have hh : 1 ≤ H := Real.one_le_rpow hx.le (by linarith)
  have hi : InWindow I H := translated_inWindow (by linarith) hτ.1
  have hb : (binCount x η I:ℝ) ≤ C*x^δ :=
    (translated_binCount hx hd hτ).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  refine ⟨I,modelError hη hη' x H I V,contribution A (χ*B-V) H,
    contribution (fun s => A s - χ * A s) B H,hi,fun st _ =>
      decomposition hx0 hη hη' I χ V H st,?_,?_⟩
  · exact moving_major_bound hx hl' h2' h3' hh hi D _ _ hu hv
  · exact moving_minor_bound hx (by linarith : 0 < C) hl (w := w)
      (fun t => by rw [abs_of_nonneg (hw t).1]; exact (hw t).2) hb ha

end Multisets.PrimeFourier
