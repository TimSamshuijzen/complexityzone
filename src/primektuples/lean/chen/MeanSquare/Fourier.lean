import MeanSquare.Distribution
import MeanSquare.Vaughan.ExponentialSums

/-! Fourier transforms of the first N positive terms. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def e (x : ℝ) : ℂ := Real.fourierChar x
def phase (α : ℝ) (i : ℕ) := e (α*i)
def ft (f : ℕ → ℝ) (N : ℕ) (α : ℝ) :=
  ∑ i ∈ range N, (f (i+1):ℂ)*phase α (i+1)

@[simp] lemma e_norm (x : ℝ) : ‖e x‖ = 1 := Circle.norm_coe _
@[simp] lemma phase_norm (α : ℝ) (i : ℕ) : ‖phase α i‖ = 1 := e_norm _

lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp [e,AddChar.map_add_eq_mul]

lemma phase_add (α : ℝ) (i j : ℕ) :
    phase α (i+j) = phase α i * phase α j := by simp [phase,mul_add,e_add]

lemma e_step (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (π*x)| := by
  rw [e,Real.fourierChar_apply,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_two,show 2*π*x/2 = π*x by ring]

lemma slow_phase (α : ℝ) (i : ℕ) : ‖phase α (i+1) - phase α i‖ ≤ 8*|α| := by
  rw [phase_add,← mul_sub_one,norm_mul,phase_norm,one_mul,
    show phase α 1 = e α by simp [phase],e_step]
  have h := Real.abs_sin_le_abs (x:=π*α)
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  linarith only [h,mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg α)]

lemma ft_sub (f g : ℕ → ℝ) (N : ℕ) (α : ℝ) :
    ft (fun i => f i - g i) N α = ft f N α - ft g N α := by
  simp [ft,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

lemma ft_abel {f : ℕ → ℝ} {N : ℕ} {α β B : ℝ} (hb : 0 ≤ B)
    (ht : ∀ t ≤ N, ‖ft f t α‖ ≤ B) :
    ‖ft f N (α+β)‖ ≤ B + N*(8*|β| *B) := by
  let g := fun i : ℕ => (f (i+1):ℂ) * phase α (i+1)
  let a := fun i : ℕ => phase β (i+1)
  have he : ft f N (α+β) = ∑ i ∈ range N, a i • g i := by
    refine sum_congr rfl fun i _ => ?_
    simp only [a,g,smul_eq_mul,phase,add_mul,e_add]
    ring
  rw [he,sum_range_by_parts]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [smul_eq_mul,norm_mul,phase_norm,one_mul]
    exact ht _ le_rfl
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => 8*|β| *B) ?_).trans ?_
  · intro i hi
    rw [smul_eq_mul,norm_mul]
    exact mul_le_mul (slow_phase β (i+1)) (ht (i+1) (by have := mem_range.mp hi; omega))
      (norm_nonneg _) (by positivity)
  rw [sum_const,card_range,nsmul_eq_mul]
  gcongr; omega

lemma e_eq (x : ℝ) : e x = 1 ↔ ∃ z : ℤ, x = z := by
  rw [e,Real.fourierChar_apply,Complex.exp_eq_one_iff]
  push_cast
  have ht : (2:ℂ)*π*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have he : (2:ℂ)*π*x*Complex.I = x*(2*π*Complex.I) := by ring
  rw [he]
  refine exists_congr fun z => ?_
  rw [mul_left_inj' ht,← Complex.ofReal_intCast,Complex.ofReal_inj]

lemma rational_per {q : ℕ} (hq : 0 < q) (a : ℤ) : Per q (phase (a/q)) := by
  intro i j h
  obtain ⟨z,hz⟩ := h.dvd
  have hr : (j:ℝ)-i=q*z := by exact_mod_cast hz
  have he : (a:ℝ)/q*j = (a:ℝ)/q*i + ((a*z:ℤ):ℝ) := by
    push_cast
    field_simp
    linarith only [congrArg (fun x : ℝ => (a:ℝ)*x) hr]
  rw [phase,phase,he,e_add,(e_eq _).mpr ⟨_,rfl⟩,mul_one]

def residual (L : ℝ) (n : ℕ) := weight n - model (radius L) n
def err (N n : ℕ) := residual (log N) n

lemma small_rational_at {L : ℝ} {N q t : ℕ} (ha : AccurateAt N L) (ht : t ≤ N)
    (hq : 0 < q) (hu : q ≤ radius L) (a : ℤ) :
    ‖ft (residual L) t (a/q)‖ ≤ 2*((N:ℝ)/L^84 + 2*L^48) := by
  have hb (f : ℕ → ℝ) (hf : Per q f) (hg : ∀ i, |f i| ≤ 1) :
      |∑ i ∈ range t, residual L (i+1)*f (i+1)| ≤ N/L^84 + 2*L^48 := by
    simp only [residual,sub_mul,sum_sub_distrib]
    apply (abs_sub_le _ ((t:ℝ)*expected q f) _).trans
    apply add_le_add (ha t ht q hq hu f hf hg)
    rw [abs_sub_comm]
    refine (model_test hq hu hf hg t).trans ?_
    rw [show L^48 = (L^16)^3 by ring]
    gcongr
    exact radius_le _
  have hp := rational_per hq a
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  simp only [ft,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  exact add_le_add (hb _ (fun _ _ h => congrArg Complex.re (hp h))
      (fun i => (Complex.abs_re_le_norm _).trans_eq (phase_norm _ _)))
    (hb _ (fun _ _ h => congrArg Complex.im (hp h))
      (fun i => (Complex.abs_im_le_norm _).trans_eq (phase_norm _ _)))

lemma small_rational {N q t : ℕ} (ha : Accurate N) (ht : t ≤ N)
    (hq : 0 < q) (hu : q ≤ cutoff N) (a : ℤ) :
    ‖ft (err N) t (a/q)‖ ≤ 2*((N:ℝ)/(log N)^84 + 2*(log N)^48) :=
  small_rational_at ha ht hq hu a

end TupleTransfer.MeanSquare
