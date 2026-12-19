import MeanSquare.Parseval

/-!
# Nearby Fourier frequencies

On a grid of size M, add J consecutive cross-spectrum coefficients
*before* taking norms. Subtract the constant coming from gap zero.
Positive gaps cannot see that constant. The sum of squared differences
over all pairs in each band gives the exact cancellation term.
-/

open scoped ComplexConjugate
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def spectrum (M x : ℕ) (f g : ℕ → ℝ) (j : ℕ) : ℂ :=
  ft f x (freq M j) * ft g (2*x) (-freq M j)

def centered (M x : ℕ) (f g : ℕ → ℝ) (j : ℕ) : ℂ :=
  spectrum M x f g j - (corr x f g 0:ℂ)

def band (J : ℕ) (A : ℕ → ℂ) (j : ℕ) : ℂ := ∑ t ∈ range J, A (j+t)
def power (M : ℕ) (A : ℕ → ℂ) := ∑ j ∈ range M, ‖A j‖^2

/-- Half the ordered sum, so each pair contributes once per band. -/
def variation (M J : ℕ) (A : ℕ → ℂ) : ℝ :=
  (∑ j ∈ range M, ∑ t ∈ range J, ∑ u ∈ range J, ‖A (j+t)-A (j+u)‖^2) / 2

variable {M J x H h : ℕ} {A : ℕ → ℂ}

lemma variation_nonneg (M J : ℕ) (A : ℕ → ℂ) : 0 ≤ variation M J A := by
  unfold variation; positivity

private lemma roll {α : Type} [AddCommGroup α] {F : ℕ → α}
    (hF : ∀ i, F (i+M) = F i) (t : ℕ) :
    ∑ i ∈ range M, F (i+t) = ∑ i ∈ range M, F i := by
  have he : ∑ i ∈ range t, F (M+i) = ∑ i ∈ range t, F i :=
    sum_congr rfl fun i _ => by rw [add_comm,hF]
  have h := sum_range_add F t M
  rw [add_comm t M,sum_range_add,he,add_comm (∑ i ∈ range M, F i)] at h
  simpa only [add_comm t] using (add_left_cancel h).symm

lemma spectrum_invert (f g : ℕ → ℝ) (hx : 2*x < M) (hh : h ≤ x) :
    ∑ j ∈ range M, phase (freq M j) h * spectrum M x f g j = (M:ℂ)*corr x f g h := by
  have hw (α : ℝ) : ft f x α = ∑ n ∈ range x, (f (n+1):ℂ)*phase α (n+1) := rfl
  simp only [spectrum,hw,corr,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have he := invert (i:=i+1+h) g hx (by omega) (by omega)
  calc
    _ = (f (i+1):ℂ)*(∑ j ∈ range M, phase (freq M j) (i+1+h) *
        ft g (2*x) (-freq M j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [phase_add _ (i+1) h]
      ring
    _ = _ := by rw [he]; ring

private lemma phase_period (hm : 0 < M) (j n : ℕ) :
    phase (freq M (j+M)) n = phase (freq M j) n := by
  have he : freq M (j+M) = freq M j + 1 := by unfold freq; push_cast; field_simp
  rw [he,phase,phase,add_mul,one_mul,e_add,(e_eq (n:ℝ)).mpr ⟨n,by simp⟩,mul_one]

lemma centered_period (hm : 0 < M) (x : ℕ) (f g : ℕ → ℝ) (j : ℕ) :
    centered M x f g (j+M) = centered M x f g j := by
  simp only [centered,spectrum,ft_neg]
  simp only [ft,phase_period hm]

lemma centered_invert (f g : ℕ → ℝ) (hx : 2*x < M) (hp : 0 < h) (hh : h ≤ x) :
    ∑ j ∈ range M, phase (freq M j) h * centered M x f g j = (M:ℂ)*corr x f g h := by
  have he := ortho (show h < M by omega) (show 0 < M by omega)
  have hz (α : ℝ) : phase α 0 = 1 := by
    rw [phase,e_eq]; exact ⟨0,by simp⟩
  simp only [hz,mul_one,if_neg hp.ne'] at he
  simp only [centered,mul_sub,sum_sub_distrib,← sum_mul,he,zero_mul,sub_zero]
  exact spectrum_invert f g hx hh

lemma band_invert (hm : 0 < M) (hA : ∀ j, A (j+M) = A j) (J h : ℕ) :
    ∑ j ∈ range M, phase (freq M j) h * band J A j =
      (∑ t ∈ range J, phase (-freq M t) h) * ∑ j ∈ range M, phase (freq M j) h * A j := by
  simp only [band,mul_sum]
  rw [sum_comm]
  rw [← mul_sum,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  have hp (i : ℕ) : phase (freq M (i+M)) h * A (i+M) = phase (freq M i) h * A i := by
    rw [phase_period hm,hA]
  rw [← roll (F:=fun j => phase (freq M j) h * A j) hp t,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,phase,phase,phase,← e_add,
    show -freq M t * h + freq M (j+t)*h = freq M j*h by unfold freq; push_cast; ring]

private lemma variance (J : ℕ) (B : ℕ → ℂ) :
    ∑ t ∈ range J, ∑ u ∈ range J, ‖B t-B u‖^2 =
      2 * ((J:ℝ)*(∑ t ∈ range J, ‖B t‖^2) - ‖∑ t ∈ range J, B t‖^2) := by
  have he : ∑ t ∈ range J, ∑ u ∈ range J, (B t * conj (B u)).re =
      ‖∑ t ∈ range J, B t‖^2 := by
    simp_rw [← Complex.re_sum,← mul_sum,← sum_mul,← map_sum]
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,sum_sub_distrib,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  rw [he,Complex.normSq_eq_norm_sq]
  ring

/-- Exact reduction in power when the complex coefficients are combined. -/
theorem band_identity (J : ℕ) (hA : ∀ j, A (j+M) = A j) :
    power M (band J A) + variation M J A = (J:ℝ)^2 * power M A := by
  have ht (t : ℕ) : ∑ j ∈ range M, ‖A (j+t)‖^2 = power M A :=
    roll (F:=fun j => ‖A j‖^2) (fun j => by rw [hA]) t
  have h : ∑ j ∈ range M, ∑ t ∈ range J, ‖A (j+t)‖^2 = J * power M A := by
    rw [sum_comm]
    simp only [ht,sum_const,card_range,nsmul_eq_mul]
  have hv (j : ℕ) := variance J (fun t => A (j+t))
  unfold variation
  simp_rw [hv,← mul_sum,sum_sub_distrib,← mul_sum,h]
  unfold power band
  ring

lemma centered_identity (f g : ℕ → ℝ) (hx : 2*x < M) :
    power M (centered M x f g) + (M:ℝ)*corr x f g 0 ^ 2 = power M (spectrum M x f g) := by
  have he := spectrum_invert f g hx (Nat.zero_le x)
  have hz (α : ℝ) : phase α 0 = 1 := by rw [phase,e_eq];exact ⟨0,by simp⟩
  simp only [hz,one_mul] at he
  unfold power centered
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.conj_ofReal,
    sum_sub_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum,← sum_mul,he,
    sum_const,card_range,nsmul_eq_mul,Complex.re_mul_ofReal,Complex.natCast_re,
    Complex.normSq_ofReal]
  ring

end TupleTransfer.MeanSquare
