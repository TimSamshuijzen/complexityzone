import MeanSquare.ResonantMean

/-! A common choice of arc radius and interval length for a range of
band widths. The older uniform discrepancy assumption is sufficient,
but is only used for the unconditional application. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Sliding

def spanLength (N : ℕ) (B : ℝ) := ⌊(N:ℝ)/B⌋₊

structure Room (N : ℕ) (L B : ℝ) : Prop where
  log_le : 100 ≤ L
  size : 64*L^64 ≤ B
  cube : B^3 ≤ N

variable {N Y J x : ℕ} {L B : ℝ}

lemma Room.large (h : Room N L B) : 64 ≤ B :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith [h.log_le] : 1 ≤ L))).trans h.size

lemma Room.le (h : Room N L B) : B ≤ N :=
  (le_self_pow₀ (by linarith [h.large] : 1 ≤ B) (by decide : 3 ≠ 0)).trans h.cube

lemma Room.length (h : Room N L B) :
    spanLength N B ≤ N ∧ 32*(B/64)*spanLength N B ≤ N ∧ 8*L^52 ≤ spanLength N B ∧
      (N:ℝ)/B ≤ 2*spanLength N B := by
  have hb : 1 ≤ B := by linarith [h.large]
  have hb' : 0 < B := by linarith
  have hl : 1 ≤ L := by linarith [h.log_le]
  have he : (spanLength N B:ℝ) ≤ N/B := Nat.floor_le (by positivity)
  have ht : B ≤ N/B := (le_div_iff₀ hb').mpr (by
    rw [← sq];exact (pow_le_pow_right₀ hb (by decide : 2 ≤ 3)).trans h.cube)
  have hf : (N:ℝ)/B < spanLength N B + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.cast_le.mp (he.trans (div_le_self (by positivity) hb)),?_,?_,?_⟩
  · have := (le_div_iff₀ hb').mp he
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  · have hc : L^52 ≤ L^64 := pow_le_pow_right₀ hl (by decide)
    linarith only [ht,hf,h.size,hc,one_le_pow₀ (n:=52) hl]
  linarith [h.large]

lemma Room.spacing (h : Room N L B) : L^64 ≤ B/64 ∧ 3*(B/64)^3 < N ∧ B/64 ≤ N := by
  have hp : 0 < B := by linarith [h.large]
  refine ⟨by linarith [h.size],?_,by linarith [h.le]⟩
  linarith only [h.cube,pow_pos hp 3]

theorem quiet_of_room (hx : 0 < x) (hj : 0 < J) (h : Room (2*x) (scale 2 x) B)
    (hw : 64*(scale 2 x)^16*J ≤ B)
    (ha : ShortMean (2*x) (spanLength (2*x) B) (scale 2 x)) : Quiet x J := by
  obtain ⟨hy,ht,hY,_⟩ := h.length
  obtain ⟨hu,hs,hN⟩ := h.spacing
  exact quiet_of_mean hx hj h.log_le rfl hu (by linarith) hs hN hy ht hY ha

lemma mean_of_prefixes (hn : 0 < N) (hl : 1 ≤ L)
    (h : ∀ t ≤ N, ∀ q : ℕ, 0 < q → q ≤ radius L → ∀ a ∈ range q,
      |deviation t q a| ≤ Y/(4*L^20)) : ShortMean N Y L := by
  intro r hr
  have hL := zero_lt_one.trans_le hl
  have he (t : ℕ) : ‖twist N Y t r‖ ≤ (Y:ℝ)/(2*L^4) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (g:=fun _ => 2*((Y:ℝ)/(4*L^20))) ?_).trans ?_)
    · intro a ha
      rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,changeIn,two_mul]
      exact (abs_sub _ _).trans (add_le_add (h _ (min_le_left _ _) _ r.den_pos hr a ha)
        (h _ (min_le_left _ _) _ r.den_pos hr a ha))
    rw [sum_const,card_range,nsmul_eq_mul]
    have hq := (Nat.cast_le.mpr hr).trans (radius_le L)
    calc
      _ ≤ L^16*(2*((Y:ℝ)/(4*L^20))) := by gcongr
      _ = _ := by field_simp;ring
  unfold MeanAt
  apply (sum_le_sum (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (he t) 2)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have hc : ((2*(N+1):ℕ):ℝ) ≤ 4*N := by exact_mod_cast (show 2*(N+1) ≤ 4*N by omega)
  apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq
  ring

theorem mean_of_uniform (hn : 0 < N) (h : Room N L B)
    (hu : ∀ t ≤ N, ∀ q : ℕ, 0 < q → q ≤ radius L → ∀ a ∈ range q,
      |deviation t q a| ≤ N/(8*B*L^20)) : ShortMean N (spanLength N B) L := by
  have hb : 0 < B := by linarith [h.large]
  have hl : 0 < L := by linarith [h.log_le]
  apply mean_of_prefixes hn (by linarith [h.log_le])
  intro t ht q hq hq' a ha
  refine (hu t ht q hq hq' a ha).trans ?_
  have he := h.length.2.2.2
  rw [div_le_iff₀ hb] at he
  field_simp
  linarith

end Sliding

end TupleTransfer.MeanSquare
