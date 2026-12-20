import MeanSquare.RootBound
import MeanSquare.Selberg

/-! Quadratic cancellation at the two endpoints, and sufficient
progression estimates for the actual short-interval variance. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Sliding

def reducedSum (N Y q : ℕ) (g : ℕ → ℕ → ℝ) :=
  (q:ℝ) * ∑ t ∈ Icc (2*Y) N, ∑ a ∈ range q with a.Coprime q, g t a

variable {N Y q : ℕ} {L E : ℝ}

/-- The center can depend on the class and on the interval. Any component
common to both prefix errors cancels exactly, before taking absolute values. -/
theorem endpoint_identity (hq : 0 < q) (N Y : ℕ) (c : ℕ → ℕ → ℝ) :
    let u := fun t a => deviation t q a - c t a
    let v := fun t a => deviation (t-Y) q a - c t a
    q * variance N Y q + 2 * reducedSum N Y q (fun t a => u t a * v t a) =
      reducedSum N Y q (fun t a => u t a ^ 2 + v t a ^ 2) := by
  dsimp only [variance,reducedSum]
  rw [mul_left_comm 2,← mul_add,mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have hy : Y ≤ t := by have := (mem_Icc.mp ht).1;omega
  rw [primeDiff,deviation,deviation,rate_eq hq,if_pos (mem_filter.mp ha).2,Nat.cast_sub hy]
  ring

lemma interval_variance
    (h : ∀ t ∈ Icc (2*Y) N, ∀ a ∈ range q, a.Coprime q →
      |primeDiff Y t q a| ≤ 2*E) :
    q * variance N Y q ≤ N * (2*(q:ℝ)*E)^2 := by
  let S := (range q).filter (fun a => a.Coprime q)
  have he (t) (ht : t ∈ Icc (2*Y) N) :
      ∑ a ∈ S, (primeDiff Y t q a)^2 ≤ q * (2*E)^2 := by
    refine le_trans (sum_le_sum (g:=fun _ => (2*E)^2) ?_) ?_
    · intro a ha
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h t ht a (mem_filter.mp ha).1 (mem_filter.mp ha).2) 2
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range q))) (sq_nonneg _)
  have ht : #(Icc (2*Y) N) ≤ N ∨ Y = 0 := by rw [Nat.card_Icc];omega
  by_cases hy : Y = 0
  · subst Y
    simp [variance,primeDiff];positivity
  have hc := ht.resolve_right hy
  refine (mul_le_mul_of_nonneg_left (sum_le_sum he) (Nat.cast_nonneg q)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (q:ℝ)*(N * (q * (2*E)^2)) := by gcongr
    _ = _ := by ring

/-- A common center per interval and class is sufficient, even when it
is much larger than the fluctuations around it. -/
theorem interior_of_center (hl : 1 ≤ L) (he : 0 ≤ E)
    (hs : 4*L^20*E ≤ (Y:ℝ))
    (h : ∀ q : ℕ, 0 < q → q ≤ radius L → ∀ t ∈ Icc (2*Y) N,
      ∀ a ∈ range q, a.Coprime q → ∃ b : ℝ,
        |deviation t q a-b| ≤ E ∧ |deviation (t-Y) q a-b| ≤ E) :
    InteriorMean N Y L := by
  intro q hq hu
  have hL := zero_lt_one.trans_le hl
  have hq' := (Nat.cast_le.mpr hu).trans (radius_le L)
  have hw : 2*(q:ℝ)*E ≤ (Y/L^4)/2 := by
    calc
      _ ≤ 2*L^16*E := by gcongr
      _ ≤ _ := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ (by positivity)]
        linarith only [hs]
  refine (interval_variance (E:=E) ?_).trans ?_
  · intro t ht a ha hp
    obtain ⟨b,hb,hb'⟩ := h q hq hu t ht a ha hp
    have hy : Y ≤ t := by have := (mem_Icc.mp ht).1;omega
    rw [show primeDiff Y t q a = deviation t q a - deviation (t-Y) q a by
      rw [primeDiff,deviation,deviation,rate_eq hq,if_pos hp,Nat.cast_sub hy];ring]
    rw [two_mul]
    rw [abs_sub_comm] at hb'
    exact (abs_sub_le _ b _).trans (add_le_add hb hb')
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) (Nat.cast_nonneg N)).trans
  linarith only [show 0 ≤ (N:ℝ)*(Y/L^4)^2 by positivity]

end Sliding

open Sliding

/-- Only the exponent gap 2/3 - 1/2 is needed to absorb the logarithms. -/
theorem selberg_of_root (h : RootBound) : ∀ᶠ N in atTop, selbergInput N := by
  obtain ⟨C,hC,hθ⟩ := h.theta
  filter_upwards [power_room,twelfth_large,log_large (max C 10),eventually_ge_atTop 2]
    with N hr hlog hg hn
  let L := (log N)^2
  have hn' : 0 < N := by omega
  have hL : 100 ≤ L := hr.1.log_le
  have h1 : 1 ≤ L := by linarith
  have h2 := le_trans (le_max_right C 10) hg
  have h3 : C ≤ L := (le_trans (le_max_left C 10) hg).trans
    (le_self_pow₀ (by linarith : 1 ≤ log N) (by decide : 2 ≠ 0))
  have hs : (N:ℝ)^(1/12:ℝ)*√(N:ℝ) ≤ twoThirds N := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add (by positivity),twoThirds]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') (by norm_num)
  have he : 8*L^20*(C*√(N:ℝ)*(log N)^2) ≤ twoThirds N := by
    calc
      _ = 8*L^21*C*√(N:ℝ) := by unfold L;ring
      _ ≤ 8*L^21*L*√(N:ℝ) := by gcongr
      _ = 8*L^22*√(N:ℝ) := by ring
      _ ≤ 128*L^64*√(N:ℝ) := by gcongr <;> norm_num
      _ ≤ _ := (mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg _)).trans hs
  have hy : 2 ≤ ⌊twoThirds N⌋₊ := by
    rw [← span_eq hn']
    have hv := hr.1.length.2.2.1
    exact_mod_cast (show (2:ℝ) ≤ spanLength N (cubeScale N) by
      linarith only [hv,one_le_pow₀ (n:=52) h1])
  have hf : twoThirds N ≤ 2*(⌊twoThirds N⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one (twoThirds N),
      show (2:ℝ) ≤ ⌊twoThirds N⌋₊ by exact_mod_cast hy]
  refine interior_of_center h1 (E:=C*√(N:ℝ)*(log N)^2) (by positivity)
    (by linarith only [he,hf]) ?_
  intro q hq hu t ht a _ ha
  have hq' : q ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    have hc := (Nat.cast_le.mpr hu).trans (radius_le L)
    exact hc.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 128)).trans
      (hr.2.trans hr.1.le))
  have hb (u : ℕ) (hl : 2 ≤ u) (hh : u ≤ N) :
      |deviation u q a - 0| ≤ C*√(N:ℝ)*(log N)^2 := by
    rw [deviation,sub_zero,rate_eq hq,if_pos ha,← mul_div_assoc,mul_one]
    exact hθ N (by linarith) u q a hl hh hq hq' ha
  obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
  exact ⟨0,hb _ (by omega) ht2,hb _ (by omega) (by omega)⟩

end TupleTransfer.MeanSquare
