import Multisets.LowEnergyTests

/-!
# Local correction of the product coefficients

Each test supported on I sees only the product frequencies m - 2a
with m in I and a an active prime. Replace B by the sampled model at
these frequencies and leave every other coefficient untouched.
-/

open Filter Topology Finset AddCircle
open scoped InnerProductSpace ComplexConjugate Classical

namespace Multisets.PrimeFourier

variable {x η C : ℝ} {M : ℝ → ℝ} {I T : Finset ℕ}

/-- The product frequencies touched by the test. -/
noncomputable def touched (x η : ℝ) (I : Finset ℕ) :=
  (I ×ˢ active x η).image (fun p => p.1 - 2*p.2)

private noncomputable def correction (T : Finset ℕ) (d : ℕ → ℂ) : Signal :=
  ∑ n ∈ T, d n • fourier (n:ℤ)

private theorem correction_energy (T : Finset ℕ) (d : ℕ → ℂ) :
    ‖asL2 (correction T d)‖^2 = ∑ n ∈ T, ‖d n‖^2 := by
  let v (n : ℕ) := asL2 (fourier (n:ℤ))
  have ho : Orthonormal ℂ v :=
    orthonormal_fourier.comp (fun n : ℕ => (n:ℤ)) Nat.cast_injective
  have he : asL2 (correction T d) = ∑ n ∈ T, d n • v n := by
    simp only [correction,map_sum,map_smul,v]
  have hi := ho.inner_sum d d T
  rw [← he,inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  refine hi.trans ?_
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_pow,Complex.conj_mul']

private theorem correction_shift (a m : ℕ) (hl : 2*a ≤ m)
    (ht : m-2*a ∈ T) (d : ℕ → ℂ) :
    coeff (tone (Real.log a) (2*a) * correction T d) m =
      (Real.log a : ℂ) * d (m-2*a) := by
  have he (n : ℕ) :
      coeff (tone (Real.log a) (2*a) * (d n • (fourier (n:ℤ) : Signal))) m =
        if m = 2*a+n then (Real.log a : ℂ) * d n else 0 := by
    have htone : (fourier (n:ℤ) : Signal) = tone 1 n := by simp [tone]
    rw [htone,mul_smul_comm,tone_mul,mul_one,coeff,map_smul,inner_smul_right]
    change d n * coeff (tone (Real.log a) (2*a+n)) m = _
    rw [coeff_tone]
    split <;> simp [mul_comm]
  rw [correction,mul_sum,coeff_sum,sum_eq_single_of_mem (m-2*a) ht]
  · rw [he,if_pos (by omega)]
  · intro n _ hn
    rw [he,if_neg (by omega)]

private noncomputable def changeAt (x η : ℝ) (B : Signal) (M : ℝ → ℝ) (n : ℕ) : ℂ :=
  coeff B n - ↑(x / shiftMass x η * M (n/x^2))

private theorem corrected_coeff (hx : 0 < x) (hg : 2 ≤ η^2*x)
    (B : ℝ → ℝ) (M : ℝ → ℝ) {m : ℕ} (hm : m ∈ roughInterior x η) (hi : m ∈ I) :
    coeff (shifts x η * (products B x -
      correction (touched x η I) (changeAt x η (products B x) M))) m =
      coeff (shifts x η * smoothModel x η M) m := by
  have hu := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1)
  rw [shifts_active,sum_mul,sum_mul,coeff_sum,coeff_sum]
  apply sum_congr rfl
  intro a ha
  have hl := rough_gap hx hg hm ((mem_primesTo hx.le).mp (mem_filter.mp ha).1).2
  have ht : m-2*a ∈ touched x η I := mem_image.mpr ⟨(m,a),mem_product.mpr ⟨hi,ha⟩,rfl⟩
  have hsub (F G : Signal) : coeff (F-G) m = coeff F m - coeff G m := by
    rw [coeff,coeff,coeff,map_sub,inner_sub_right]
  have hsmul (F : Signal) (z : ℂ) : coeff (z • F) m = z * coeff F m := by
    rw [coeff,coeff,map_smul,inner_smul_right]
  rw [mul_sub,hsub,coeff_shift,if_pos hl,correction_shift a m hl ht,changeAt,
    smoothModel,mul_smul_comm,hsmul,sampled_shift x M hl hu,Complex.ofReal_mul,
    Complex.ofReal_mul]
  ring

private theorem change_bound (hη : 0 < η) (hη' : η < 1/2)
    (hx : 1 < x) (hs : η/8*x < shiftMass x η)
    (hb : ∀ y ∈ Set.Icc (0:ℝ) 1, ‖M y‖ ≤ C)
    (hl : 8/η*C ≤ Real.log x ^ 2)
    (hi : I ⊆ roughInterior x η) (n : ℕ) (hn : n ∈ touched x η I) :
    ‖changeAt x η (products (primeBump hη hη') x) M n‖ ≤ 3 * Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < shiftMass x η := lt_trans (by positivity) hs
  obtain ⟨⟨m,a⟩,h,rfl⟩ := mem_image.mp hn
  have hm := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hi (mem_product.mp h).1)).1)
  have hn : ((m-2*a:ℕ):ℝ) ≤ x^2 :=
    (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hm)).trans (Nat.floor_le (sq_nonneg _))
  have hw (v) : |primeBump hη hη' v| ≤ 1 := by
    rw [abs_of_nonneg (primeBump hη hη').nonneg]
    exact (primeBump hη hη').le_one
  have hc : x / shiftMass x η ≤ 8 / η := by
    rw [div_le_div_iff₀ hs0 hη]
    linarith
  unfold changeAt
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ x / shiftMass x η)]
  have he := mul_le_mul hc (hb _ ⟨by positivity,(div_le_one (by positivity)).mpr hn⟩)
    (norm_nonneg _) (by positivity)
  exact (add_le_add (products_coeff_bound hx hw _) (he.trans hl)).trans (le_of_eq (by ring))

/-- With cutoff 1, all three arc bounds hold simultaneously on I.
The coefficient tolerance here is half the original allowance.
No separation or sign condition is used. -/
theorem local_model (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ I ⊆ roughInterior x η,
      9 * Real.log x ^ 10 * (touched x η I).card ≤ x^2 →
      ∃ V : Signal, ‖asL2 (products (primeBump hη hη') x - V)‖ ≤ x / Real.log x ^ 3 ∧
        ∀ m ∈ I, ‖coeff (shifts x η * V) m - prediction hη hη' x m‖ ≤
          1/2 * (x / Real.log x ^ 3) := by
  obtain ⟨C,hC,hb,_⟩ := mainTerm_regular hη hη'
  obtain ⟨D,hD,he⟩ := smoothModel_estimates hη hη'
  filter_upwards [shiftMass_lower hη hη',he,small_constant_eventually D hD,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8/η*C+1)),
    eventually_gt_atTop 1,eventually_ge_atTop (2/η^2)] with x hs hd hd' hl hx hg
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have hg' : 2 ≤ η^2*x := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hg
  have hc : 8/η*C ≤ Real.log x ^ 2 := by nlinarith [sq_nonneg (Real.log x - 1)]
  intro I hi ht
  let B := products (primeBump hη hη') x
  let d := changeAt x η B (mainTerm hη hη')
  refine ⟨B - correction (touched x η I) d,?_,?_⟩
  · rw [show products (primeBump hη hη') x = B from rfl,sub_sub_cancel]
    apply le_of_sq_le_sq _ (by positivity)
    rw [correction_energy]
    refine (sum_le_card_nsmul _ _ ((3 * Real.log x ^ 2)^2) ?_).trans ?_
    · intro n hn
      exact pow_le_pow_left₀ (norm_nonneg _) (change_bound hη hη' hx hs hb hc hi n hn) 2
    rw [nsmul_eq_mul,div_pow,le_div_iff₀ (by positivity)]
    convert ht using 1
    ring
  · intro m hm
    rw [corrected_coeff hx0 hg' _ _ (hi hm) hm]
    exact (hd.2 m (hi hm)).trans (by linarith)

end Multisets.PrimeFourier
