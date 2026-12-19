import MeanSquare.WindowTransform
import MeanSquare.ProgressionLevel

/-! A one-prime test at reduced rationals. Differences are taken before
squaring, and different residue classes can cancel. -/

open Chen.BombieriVinogradov
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Sliding

def deviation (t q a : ℕ) := progressionTheta t q a - t * rate q a

def changeIn (N Y t q a : ℕ) :=
  deviation (min N t) q a - deviation (min N (t-Y)) q a

def twist (N Y t : ℕ) (r : ℚ) : ℂ :=
  ∑ a ∈ range r.den, (changeIn N Y t r.den a : ℂ) * phase r a

def MeanAt (N Y : ℕ) (L : ℝ) (r : ℚ) : Prop :=
  ∑ t ∈ range (2*(N+1)), ‖twist N Y t r‖^2 ≤ N*((Y:ℝ)/L^4)^2

def ShortMean (N Y : ℕ) (L : ℝ) : Prop :=
  ∀ r : ℚ, r.den ≤ radius L → MeanAt N Y L r

variable {N Y q : ℕ} {L : ℝ} {r : ℚ}

lemma test_prefix (hq : 0 < q) (hu : q ≤ radius L)
    {f : ℕ → ℝ} (hf : Per q f) (hb : ∀ i, |f i| ≤ 1) (t : ℕ) :
    |(∑ i ∈ range t, residual L (i+1)*f (i+1)) -
      ∑ a ∈ range q, deviation t q a * f a| ≤ 2*L^48 := by
  have he : ∑ a ∈ range q, deviation t q a * f a =
      (∑ i ∈ range t, weight (i+1)*f (i+1)) - t*expected q f := by
    rw [theta_test hq hf,expected,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold deviation
    ring
  rw [he]
  simp only [residual,sub_mul,sum_sub_distrib,sub_sub_sub_cancel_left,abs_sub_comm
    ((t:ℝ)*expected q f)]
  refine (model_test hq hu hf hb t).trans ?_
  rw [show L^48 = (L^16)^3 by ring]
  gcongr
  exact radius_le _

lemma block_error (hu : r.den ≤ radius L) (N Y t : ℕ) :
    ‖block (residual L) N Y r t - twist N Y t r‖ ≤ 8*L^48 := by
  have hb (f : ℕ → ℝ) (hf : Per r.den f) (hg : ∀ i, |f i| ≤ 1) :
      |(∑ i ∈ range (min N t), residual L (i+1)*f (i+1)) -
        (∑ i ∈ range (min N (t-Y)), residual L (i+1)*f (i+1)) -
        ∑ a ∈ range r.den, changeIn N Y t r.den a * f a| ≤ 4*L^48 := by
    simp only [changeIn,sub_mul,sum_sub_distrib]
    rw [sub_sub_sub_comm]
    have h := test_prefix r.den_pos hu hf hg
    apply (abs_sub _ _).trans
    exact (add_le_add (h _) (h _)).trans_eq (by ring)
  have hp : ∀ {i j : ℕ}, i ≡ j [MOD r.den] → phase (r:ℝ) i = phase (r:ℝ) j := by
    intro i j h
    rw [Rat.cast_def]
    exact rational_per r.den_pos r.num h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [show (8:ℝ)*L^48 = 4*L^48+4*L^48 by ring]
  simp only [block,twist,ft,Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  exact add_le_add (hb _ (fun _ _ h => congrArg Complex.re (hp h))
      (fun i => (Complex.abs_re_le_norm _).trans_eq (phase_norm _ _)))
    (hb _ (fun _ _ h => congrArg Complex.im (hp h))
      (fun i => (Complex.abs_im_le_norm _).trans_eq (phase_norm _ _)))

lemma block_mean (hn : 0 < N) (hl : 1 ≤ L) (hy : 8*L^52 ≤ Y)
    (hu : r.den ≤ radius L) (h : MeanAt N Y L r) :
    ∑ t ∈ range (2*(N+1)), ‖block (residual L) N Y r t‖^2 ≤
      10*N*((Y:ℝ)/L^4)^2 := by
  have hL := zero_lt_one.trans_le hl
  have hd : 8*L^48 ≤ Y/L^4 := by
    rw [le_div_iff₀ (by positivity),show 8*L^48*L^4 = 8*L^52 by ring]
    exact hy
  have hv (t) : ‖block (residual L) N Y r t‖^2 ≤
      2*‖twist N Y t r‖^2 + 2*((Y:ℝ)/L^4)^2 := by
    have ha := (norm_le_norm_sub_add (block (residual L) N Y r t) (twist N Y t r)).trans
      (add_le_add_left ((block_error hu N Y t).trans hd) _)
    apply (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans
    nlinarith only [sq_nonneg ((Y:ℝ)/L^4-‖twist N Y t r‖)]
  apply (sum_le_sum (fun t _ => hv t)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have hc : ((2*(N+1):ℕ):ℝ) ≤ 4*N := by exact_mod_cast (show 2*(N+1) ≤ 4*N by omega)
  unfold MeanAt at h
  linarith only [h,mul_le_mul_of_nonneg_right hc (sq_nonneg ((Y:ℝ)/L^4))]

end Sliding

end TupleTransfer.MeanSquare
