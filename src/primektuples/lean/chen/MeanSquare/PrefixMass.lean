import MeanSquare.Selberg

/-! Control a short interval by the two prefix errors in mean square.
Only moduli up to the model radius are used. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Sliding

def massAt (q t : ℕ) := ∑ a ∈ range q, (deviation t q a)^2
def mass (N q : ℕ) := (q:ℝ) * ∑ t ∈ range (N+1), massAt q t

/-- Maximum over moduli, with both time and residue averaged quadratically.
The harmless entry q = 0 makes the maximum nonempty at every N. -/
def prefixRMS (N : ℕ) (L : ℝ) :=
  (range (radius L+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun q => √(mass N q / N))

variable {N Y q : ℕ} {L D B : ℝ}

lemma rms_nonneg (N : ℕ) (L : ℝ) : 0 ≤ prefixRMS N L := by
  apply le_trans (Real.sqrt_nonneg (mass N 0 / N))
  exact Finset.le_sup' (f:=fun q => √(mass N q / N)) (mem_range.mpr (Nat.succ_pos _))

lemma mass_bound (hn : 0 < N) (hq : q ≤ radius L) :
    mass N q ≤ N*(prefixRMS N L)^2 := by
  have he : √(mass N q / N) ≤ prefixRMS N L :=
    Finset.le_sup' (f:=fun q => √(mass N q / N)) (mem_range.mpr (Nat.lt_succ_iff.mpr hq))
  exact (div_le_iff₀' (by positivity : 0 < (N:ℝ))).mp
    ((Real.sqrt_le_left (rms_nonneg N L)).mp he)

lemma rms_of_uniform (hn : 0 < N) (hd : 0 ≤ D)
    (hu : ∀ t ≤ N, ∀ q : ℕ, 0 < q → q ≤ radius L → ∀ a ∈ range q,
      |deviation t q a| ≤ D) : prefixRMS N L ≤ 2*L^16*D := by
  apply Finset.sup'_le
  intro q hq
  have hqr := Nat.lt_succ_iff.mp (mem_range.mp hq)
  have he (t) (ht : t ∈ range (N+1)) : massAt q t ≤ q*D^2 := by
    refine le_trans (sum_le_sum (g:=fun _ => D^2) ?_) ?_
    · intro a ha
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu t (Nat.lt_succ_iff.mp (mem_range.mp ht)) q
        (lt_of_le_of_lt (Nat.zero_le a) (mem_range.mp ha)) hqr a ha) _
    rw [sum_const,card_range,nsmul_eq_mul]
  have hl := (Nat.cast_le.mpr hqr).trans (radius_le L)
  have h1 : ((N+1:ℕ):ℝ) ≤ 4*N := by exact_mod_cast (show N+1 ≤ 4*N by omega)
  rw [Real.sqrt_le_left (by positivity),div_le_iff₀ (by positivity),mass]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum he) (Nat.cast_nonneg _)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  calc
    _ ≤ L^16*(4*N*(L^16*D^2)) := by gcongr
    _ = _ := by ring

lemma variance_mass (hq : 0 < q) (N Y : ℕ) :
    q*variance N Y q ≤ 4 * mass N q := by
  have he (t) (ht : t ∈ Icc (2*Y) N) :
      ∑ a ∈ range q with a.Coprime q, (primeDiff Y t q a)^2 ≤
        2*massAt q t + 2*massAt q (t-Y) := by
    simp only [massAt,mul_sum,← sum_add_distrib,sum_filter]
    refine sum_le_sum fun a _ => ?_
    split_ifs with ha
    · have hy : Y ≤ t := by have := (mem_Icc.mp ht).1;omega
      rw [show primeDiff Y t q a = deviation t q a - deviation (t-Y) q a by
        rw [primeDiff,deviation,deviation,rate_eq hq,if_pos ha,Nat.cast_sub hy];ring]
      nlinarith only [sq_nonneg (deviation t q a+deviation (t-Y) q a)]
    positivity
  have ht : ∑ t ∈ Icc (2*Y) N, massAt q t ≤ ∑ t ∈ range (N+1), massAt q t := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold massAt;positivity)
    simp only [subset_iff,mem_Icc,mem_range]
    omega
  have hs : ∑ t ∈ Icc (2*Y) N, massAt q (t-Y) ≤ ∑ t ∈ range (N+1), massAt q t := by
    have hu : Set.InjOn (fun t => t-Y) (↑(Icc (2*Y) N) : Set ℕ) := by
      intro i hi j hj hij
      have := (mem_Icc.mp hi).1
      have := (mem_Icc.mp hj).1
      dsimp only at hij
      omega
    rw [← sum_image hu]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold massAt;positivity)
    simp only [image_subset_iff,mem_Icc,mem_range]
    omega
  apply (mul_le_mul_of_nonneg_left (sum_le_sum he) (Nat.cast_nonneg q)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,mass]
  rw [mul_left_comm 4]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [ht,hs]

lemma interior_of_rms (hn : 0 < N) (hl : 1 ≤ L)
    (he : 4*L^4*prefixRMS N L ≤ Y) : InteriorMean N Y L := by
  intro q hq hr
  have hp := zero_lt_one.trans_le hl
  have hd := rms_nonneg N L
  have hu : 4*prefixRMS N L ≤ Y/L^4 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine (variance_mass hq N Y).trans ((mul_le_mul_of_nonneg_left (mass_bound hn hr)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
    (by positivity : (0:ℝ) ≤ N/2))
  linarith only [show 0 ≤ (N:ℝ)*prefixRMS N L^2 by positivity]

end Sliding

end TupleTransfer.MeanSquare
