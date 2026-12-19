import MeanSquare.LocalEnergy

/-! A finite Gallagher inequality. Zero padding keeps even the two
end intervals exact. Sampling at even frequencies recovers the original grid. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Sliding

def block (f : ℕ → ℝ) (N Y : ℕ) (θ : ℝ) (t : ℕ) :=
  ft f (min N t) θ - ft f (min N (t-Y)) θ

variable {N Y M J : ℕ}

lemma block_eq (f : ℕ → ℝ) (N Y : ℕ) (θ : ℝ) (t : ℕ) :
    block f N Y θ t = ∑ i ∈ range N, if i+1 ≤ t ∧ t < i+1+Y then
      (f (i+1):ℂ)*phase θ (i+1) else 0 := by
  unfold block ft
  rw [← sum_Ico_eq_sub _ (show min N (t-Y) ≤ min N t by omega),← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext i
  simp only [mem_Ico,mem_filter,mem_range]
  omega

lemma block_sum (f : ℕ → ℝ) (h : N+Y ≤ 2*M) (θ β : ℝ) :
    ∑ t ∈ range (2*M), phase β t * block f N Y θ t =
      ft f N (θ+β) * ∑ u ∈ range Y, phase β u := by
  simp only [block_eq,mul_sum,mul_ite,mul_zero]
  rw [sum_comm,← mul_sum,ft,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have he : {t ∈ range (2*M) | i+1 ≤ t ∧ t < i+1+Y} = Ico (i+1) (i+1+Y) := by
    ext t
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter,he,sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [phase_add,show phase (θ+β) (i+1) = phase θ (i+1) * phase β (i+1) by
    rw [phase,add_mul,e_add]; rfl]
  ring

lemma response_lower {β : ℝ} (hb : 16*|β| *Y ≤ 1) :
    (Y:ℝ)/2 ≤ ‖∑ u ∈ range Y, phase β u‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum,← show ∑ _u ∈ range Y, (1/2:ℝ) = Y/2 by simp;ring]
  refine sum_le_sum fun u hu => ?_
  have ha := slow_phase (β*u) 0
  have hz (α : ℝ) : phase α 0 = 1 := by rw [phase,e_eq];exact ⟨0,by simp⟩
  rw [hz,show phase (β*u) (0+1) = phase β u by simp [phase],abs_mul,
    abs_of_nonneg (Nat.cast_nonneg u : (0:ℝ) ≤ u)] at ha
  have ht := (Complex.abs_re_le_norm _).trans ha
  rw [Complex.sub_re,Complex.one_re] at ht
  have h : 16*|β| *u ≤ 1 :=
    le_trans (by gcongr; exact (mem_range.mp hu).le) hb
  linarith only [h,(abs_le.mp ht).1]

lemma even_sample (F : ℕ → ℂ) (hm : 0 < M) (hj : J ≤ M) (j : ℕ) :
    ∑ i ∈ range J, ‖transform (2*M) F (2*(j+i))‖^2 ≤
      ((2*M:ℕ):ℝ)*power (2*M) F := by
  have ht (i k) : phase (freq (2*M) i) k = phase (freq (2*M) k) i := by
    unfold phase freq
    congr 1;ring
  have hp (k) : transform (2*M) F (k+2*M) = transform (2*M) F k := by
    refine sum_congr rfl fun i _ => ?_
    rw [ht,phase_period (by omega : 0 < 2*M),ht]
  rw [← grid_parseval,power,← roll (F:=fun a => ‖transform (2*M) F a‖^2)
    (fun a => by rw [hp]) (2*j)]
  have hs : (range J).image (fun i => 2*i) ⊆ range (2*M) := by
    simp only [image_subset_iff,mem_range]
    omega
  have hh := sum_le_sum_of_subset_of_nonneg
    (f:=fun a => ‖transform (2*M) F (a+2*j)‖^2) hs (fun _ _ _ => sq_nonneg _)
  rw [sum_image (by intro a _ b _ hab; dsimp only at hab; omega)] at hh
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => by rw [show 2*(j+i)=2*i+2*j by ring])) hh

theorem gallagher (f : ℕ → ℝ) (hm : 0 < M) (hy : N+Y ≤ 2*M) (hj : J ≤ M)
    {j : ℕ} {θ : ℝ} (hb : ∀ i ∈ range J, 16*|freq M (j+i)-θ| *Y ≤ 1) :
    ((Y:ℝ)/2)^2 * localEnergy M N J j f ≤
      ((2*M:ℕ):ℝ) * ∑ t ∈ range (2*M), ‖block f N Y θ t‖^2 := by
  let F := fun t => phase (-θ) t * block f N Y θ t
  have he (k : ℕ) : transform (2*M) F (2*k) =
      ft f N (freq M k) * ∑ u ∈ range Y, phase (freq M k-θ) u := by
    have hu := block_sum f hy θ (freq M k-θ)
    rw [add_sub_cancel] at hu
    rw [← hu]
    refine sum_congr rfl fun t _ => ?_
    have hw : phase (freq (2*M) t) (2*k) * phase (-θ) t = phase (freq M k-θ) t := by
      unfold phase freq
      rw [← e_add]
      push_cast
      congr 1
      field_simp
      ring
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * block f N Y θ t) hw)
  have hs := even_sample F hm hj j
  have hu : power (2*M) F = ∑ t ∈ range (2*M), ‖block f N Y θ t‖^2 := by
    simp only [power,F,norm_mul,phase_norm,one_mul]
  rw [hu] at hs
  rw [localEnergy,mul_sum]
  refine le_trans (sum_le_sum fun i hi => ?_) hs
  rw [he,norm_mul,mul_pow,mul_comm]
  gcongr
  exact response_lower (hb i hi)

end Sliding

end TupleTransfer.MeanSquare
