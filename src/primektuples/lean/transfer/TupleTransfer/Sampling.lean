import TupleTransfer.Boundary

/-!
# Interpolation between prime squares

Every x ≥ 1 lies between consecutive prime squares, counting 1 as
the first endpoint. Monotonicity of the numerator and the consecutive
prime ratio let us recover the limit along all integers.
-/

open Filter Topology Finset BitstringSieve

namespace TupleTransfer

noncomputable section

def index (x : ℕ) := Nat.findGreatest (fun n => square n ≤ x) x

theorem index_bounds {x : ℕ} (hx : 1 ≤ x) :
    square (index x) ≤ x ∧ x < square (index x + 1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun n => square n ≤ x) (Nat.zero_le x)
      (show square 0 ≤ x by simpa [square] using hx)
  apply lt_of_not_ge
  intro h
  have hi : index x + 1 ≤ x := (square_strict.id_le _).trans h
  exact Nat.findGreatest_is_greatest (P := fun n => square n ≤ x)
    (Nat.lt_succ_self (index x)) hi h

theorem index_grows : Tendsto index atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (square n)] with x hx
  by_contra! h
  exact Nat.findGreatest_is_greatest (P := fun n => square n ≤ x)
    h ((square_strict.id_le _).trans hx) hx

theorem tupleCount_mono (H : Finset ℕ) : Monotone (tupleCount H) :=
  fun _ _ h => card_le_card (filter_subset_filter _ (range_mono (Nat.succ_le_succ h)))

theorem normalized_compare (H : Finset ℕ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    normalized H x * x ≤ normalized H y * y := by
  have hy := hx.trans_le hxy
  rw [normalized,normalized,div_mul_cancel₀ _ (by positivity : (x:ℝ) ≠ 0),
    div_mul_cancel₀ _ (by positivity : (y:ℝ) ≠ 0)]
  exact mul_le_mul (Nat.cast_le.mpr (tupleCount_mono H hxy))
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _)
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr hxy)) _)
    (pow_nonneg (Real.log_natCast_nonneg _) _) (by positivity)

theorem normalized_nonneg (H : Finset ℕ) (x : ℕ) : 0 ≤ normalized H x :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_natCast_nonneg _) _))
    (Nat.cast_nonneg _)

theorem sample_bounds (H : Finset ℕ) {x n : ℕ} (hl : square n ≤ x)
    (hu : x ≤ square (n+1)) :
    normalized H (square n) / ((square (n+1):ℝ)/square n) ≤ normalized H x ∧
    normalized H x ≤ normalized H (square (n+1)) * ((square (n+1):ℝ)/square n) := by
  have hp : 0 < square n := pow_pos (prm_pos _) _
  have hx := hp.trans_le hl
  have hy := hx.trans_le hu
  rw [div_div_eq_mul_div,div_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact ⟨(normalized_compare H hp hl).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hu) (normalized_nonneg H x)),
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (normalized_nonneg H x)).trans
      (normalized_compare H hx hu)⟩

theorem sample_iff (H : Finset ℕ) (c : ℝ) :
    Tendsto (normalized H) atTop (𝓝 c) ↔
      Tendsto (fun n => normalized H (square n)) atTop (𝓝 c) := by
  refine ⟨fun h => h.comp square_grows,fun h => ?_⟩
  have hl := (h.div square_ratio one_ne_zero).comp index_grows
  have hu := ((h.comp (tendsto_add_atTop_nat 1)).mul square_ratio).comp index_grows
  rw [div_one] at hl
  rw [mul_one] at hu
  have he := (eventually_ge_atTop 1).mono fun x hx =>
    sample_bounds H (index_bounds hx).1 (index_bounds hx).2.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem observed_iff (H : Finset ℕ) (c : ℝ) :
    Tendsto (normalized H) atTop (𝓝 c) ↔
      Tendsto (fun n => observed H n * scale H.card (square n)) atTop (𝓝 c) := by
  rw [sample_iff]
  constructor
  · intro h
    simpa only [sub_zero,sub_sub_cancel] using h.sub (window_error_limit H)
  intro h
  simpa only [zero_add,sub_add_cancel] using (window_error_limit H).add h

end
end TupleTransfer
