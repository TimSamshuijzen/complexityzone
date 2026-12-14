import Multisets.RamanujanModel

/-!
# A finite-difference estimate for a periodic multiplier

If the multiplier has period d then multiplication by 1 - e(dt)
takes a difference of the smooth weights alone. The vanishing of the
profile at the two endpoints avoids a loss at the ends of the sum.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped InnerProductSpace Classical

namespace Multisets.PrimeFourier

variable {x η C : ℝ} {M : ℝ → ℝ} {d N : ℕ}

theorem productProfile_endpoints (hη : 0 < η) (hη' : η < 1/2) :
    productProfile hη hη' 0 = 0 ∧ ∀ y, 1 ≤ y → productProfile hη hη' y = 0 := by
  have he (y : ℝ) (hy : y = 0 ∨ 1 ≤ y) : productProfile hη hη' y = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    have hz : primeBump hη hη' (y/v) = 0 := by
      by_contra hn
      obtain ⟨hl,hu⟩ := primeBump_support hη hη' hn
      rcases hy with rfl | hy
      · rw [zero_div] at hl
        linarith
      have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv.1
      have hh : 1 ≤ y/v := (le_div_iff₀ hv0).mpr (by linarith [hv.2])
      linarith
    simp [hz]
  exact ⟨he _ (.inl rfl),fun y h => he y (.inr h)⟩

noncomputable def packet (f : ℕ → ℝ) (N : ℕ) : Signal :=
  ∑ n ∈ range N, tone (f n) n

theorem packet_energy (f : ℕ → ℝ) (N : ℕ) :
    ‖asL2 (packet f N)‖^2 = ∑ n ∈ range N, (f n)^2 := by
  let v (n : ℕ) := asL2 (fourier (n:ℤ))
  let a (n : ℕ) : ℂ := ↑(f n)
  have ho : Orthonormal ℂ v :=
    orthonormal_fourier.comp (fun n : ℕ => (n:ℤ)) Nat.cast_injective
  have he : asL2 (packet f N) = ∑ n ∈ range N, a n • v n := by
    simp only [packet,tone,map_sum,map_smul,v,a]
  have hi := ho.inner_sum a a (range N)
  rw [← he,inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  refine hi.trans ?_
  apply sum_congr rfl
  intro i _
  unfold a
  rw [Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem packet_diff (f : ℕ → ℝ) (h0 : f 0 = 0) (he : ∀ n ≥ N, f n = 0) (d : ℕ) :
    (1 - (fourier (d:ℤ) : Signal)) * packet f N =
      packet (fun n => f n - f (n-d)) (N+d) := by
  have h₁ : packet f (N+d) = packet f N := by
    rw [packet,packet,sum_range_add,add_eq_left]
    exact sum_eq_zero fun n _ => by
      ext1 t
      simp [he _ (Nat.le_add_right N n),tone]
  have h₂ : packet (fun n => f (n-d)) (N+d) = fourier (d:ℤ) * packet f N := by
    rw [packet,add_comm N d,sum_range_add,packet,mul_sum]
    have hz : ∑ n ∈ range d, tone (f (n-d)) n = 0 := by
      apply sum_eq_zero
      intro n hn
      rw [Nat.sub_eq_zero_of_le (mem_range.mp hn).le,h0]
      ext1 t
      simp [tone]
    rw [hz,zero_add]
    apply sum_congr rfl
    intro n _
    rw [Nat.add_sub_cancel_left,show (fourier (d:ℤ) : Signal) = tone 1 d by simp [tone],
      tone_mul,one_mul]
  rw [sub_mul,one_mul,← h₂,← h₁,packet,packet,packet,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ext1 t
  simp [tone,smul_eq_mul,sub_mul]

private theorem diff_bound (hC : 0 ≤ C)
    (hM : ∀ y z : ℝ, ‖M y - M z‖ ≤ C * ‖y-z‖) (h0 : M 0 = 0)
    (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 2) (hp : ∀ n, d ≤ n → w n = w (n-d)) (n : ℕ) :
    |w n * M (n/x^2) - w (n-d) * M (((n-d:ℕ):ℝ)/x^2)| ≤ 2*C*d/x^2 := by
  have he : w (n-d) * M (((n-d:ℕ):ℝ)/x^2) = w n * M (((n-d:ℕ):ℝ)/x^2) := by
    rcases le_total d n with h|h
    · rw [hp n h]
    simp [Nat.sub_eq_zero_of_le h,h0]
  have hle : ((n-d:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n d
  have hhi : (n:ℝ) ≤ d + ((n-d:ℕ):ℝ) := by exact_mod_cast (show n ≤ d+(n-d) by omega)
  have ht := hM (n/x^2) (((n-d:ℕ):ℝ)/x^2)
  rw [Real.norm_eq_abs,← sub_div,Real.norm_eq_abs,abs_div,abs_of_nonneg (sub_nonneg.mpr hle),
    abs_of_nonneg (sq_nonneg x)] at ht
  rw [he,← mul_sub,abs_mul]
  refine (mul_le_mul (hw n) ht (abs_nonneg _) (by norm_num)).trans ?_
  rw [← mul_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (sq_nonneg _)

/-- The L² difference is O(d/x), uniformly in the multiplier. -/
theorem periodic_difference (hx : 1 < x) (hd : (d:ℝ) ≤ 2*x) (hC : 0 ≤ C)
    (hM : ∀ y z : ℝ, ‖M y - M z‖ ≤ C * ‖y-z‖)
    (h0 : M 0 = 0) (he : ∀ y, 1 ≤ y → M y = 0)
    (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 2) (hp : ∀ n, d ≤ n → w n = w (n-d)) :
    ‖asL2 ((1 - (fourier (d:ℤ) : Signal)) *
      packet (fun n => w n * M (n/x^2)) (⌊x^2⌋₊+1))‖ ≤ 4*C*d/x := by
  have hx0 : 0 < x := by linarith
  let f (n : ℕ) := w n * M (n/x^2)
  have hz : f 0 = 0 := by simp [f,h0]
  have ht (n : ℕ) (hn : ⌊x^2⌋₊+1 ≤ n) : f n = 0 := by
    have hy := (Nat.floor_lt (sq_nonneg x)).mp (show ⌊x^2⌋₊ < n by omega)
    unfold f
    rw [he _ ((le_div_iff₀ (by positivity)).mpr (by linarith)),mul_zero]
  apply le_of_sq_le_sq _ (by positivity)
  rw [packet_diff f hz ht,packet_energy]
  refine (sum_le_card_nsmul _ _ ((2*C*d/x^2)^2) ?_).trans ?_
  · intro n _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (diff_bound hC hM h0 w hw hp n) 2
  rw [nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have hle : (⌊x^2⌋₊:ℝ)+1+d ≤ 4*x^2 := by nlinarith [Nat.floor_le (sq_nonneg x)]
  refine (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp
  ring

end Multisets.PrimeFourier
