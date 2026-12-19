import MeanSquare.OddBands

/-! Exact cancellation of all prime pairs common to the two signs.
Only two short end intervals and progression errors remain. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {M x r : ℕ} {L : ℝ}

lemma reverse_self (f : ℕ → ℝ) (hr : r ≤ x) :
    reverseCorr x f f r = corr (x-r) f f r := by
  rw [reverseCorr,corr_sum]
  refine sum_nbij' (·-r) (·+r) ?_ ?_ ?_ ?_ ?_
  · simp;omega
  · simp;omega
  · simp;omega
  · simp
  intro i hi
  rw [Nat.sub_add_cancel (mem_Ioc.mp hi).1.le,mul_comm]

lemma prime_ends (hm : M = 2*x+1) (hr : r ∈ Icc 1 x) :
    |corr x weight weight r - backward M x weight weight r| ≤
      r * (2*log (↑(2*x:ℕ))^2) := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hr
  let B := log (↑(2*x:ℕ))^2
  have he (i h : ℕ) (hi : i+1+h ≤ 2*x) :
      |weight (i+1)*weight (i+1+h)| ≤ B := by
    rw [abs_of_nonneg (mul_nonneg (weight_nonneg _) (weight_nonneg _))]
    unfold B
    rw [sq]
    exact mul_le_mul (weight_le (by omega) (by omega)) (weight_le hi (by omega))
      (weight_nonneg _) ((weight_nonneg _).trans (weight_le (by omega : i+1 ≤ 2*x) (by omega)))
  have ht : |corr x weight weight r - corr (x-r) weight weight r| ≤ r*B := by
    rw [corr,corr,← sum_Ico_eq_sub (fun i => weight (i+1)*weight (i+1+r)) (Nat.sub_le x r)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => B) ?_).trans_eq ?_)
    · intro i hi
      have := mem_Ico.mp hi
      exact he i r (by omega)
    rw [sum_const,Nat.card_Ico,Nat.sub_sub_self hh,nsmul_eq_mul]
  have hw : |corr (r-1) weight weight (M-r)| ≤ r*B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => B) ?_).trans ?_)
    · intro i hi
      have := mem_range.mp hi
      exact he i (M-r) (by omega)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (sq_nonneg _)
  rw [backward,reverse_self _ hh,add_comm,← sub_sub]
  exact (abs_sub _ _).trans ((add_le_add ht hw).trans_eq (by unfold B; ring))

def edges (M : ℕ) (L : ℝ) (r : ℕ) :=
  2*L^2 + (|approx (radius L) r| + |approx (radius L) (M-r)|)

lemma edges_rms (hm : M = 2*x+1) (hx : 0 < x) (L : ℝ) :
    RMS x (edges M L) (2*L^2+3*total) := by
  have hn := (approx_bound 0 0).nn
  have ha : RMS x (fun r => |approx (radius L) r|) total :=
    (approx_bound (radius L) x).mono (by simp)
  have hb : RMS x (fun r => |approx (radius L) (M-r)|) (2*total) := by
    refine ⟨by positivity,?_⟩
    simp only [energy,sq_abs]
    have he := (reflect_energy (approx (radius L)) hm).trans (approx_bound _ _).le
    have hu : (M:ℝ) ≤ 4*x := by exact_mod_cast (show M ≤ 4*x by omega)
    linarith only [he,mul_le_mul_of_nonneg_right hu (sq_nonneg total)]
  have hc : RMS x (fun _ => 2*L^2) (2*L^2) :=
    RMS.of_abs (by positivity) fun _ _ => le_of_eq (abs_of_nonneg (by positivity))
  exact (hc.add (ha.add hb)).weaken (by linarith)

lemma model_ends (M : ℕ) (ht : AccurateAt (2*x) L) (hr : r ≤ x) :
    |corr x weight (model (radius L)) r - backward M x weight (model (radius L)) r| ≤
      x*(8/L^68) + r*(|approx (radius L) r| + |approx (radius L) (M-r)|) := by
  let s := reflected (radius L) r
  let F := model (radius L)
  let a := approx (radius L)
  have he (n) (hn : n ≤ x) (h) : |corr n weight F h - n*a h| ≤ x*(2/L^68) :=
    (approx_test_at ht (show n ≤ 2*x by omega) h).trans_eq (by push_cast; ring)
  have hf : a s = a r := reflected_main _ _
  have hu := abs_le.mp (he x le_rfl r)
  have hv := abs_le.mp (he x le_rfl s)
  have hw := abs_le.mp (he r hr s)
  have hz := abs_le.mp (he (r-1) (by omega) (M-r))
  rw [hf] at hv hw
  have ha := abs_le.mp (le_refl |(r:ℝ)*a r|)
  have hb := abs_le.mp (le_refl |(↑(r-1:ℕ):ℝ)*a (M-r)|)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)] at ha
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (r-1) : (0:ℝ) ≤ ↑(r-1:ℕ))] at hb
  have hi := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le r 1) : (↑(r-1:ℕ):ℝ) ≤ r)
    (abs_nonneg (a (M-r)))
  rw [backward,reverse_model _ _ hr,abs_le]
  change -(x*(8/L^68)+r*(|a r|+|a (M-r)|)) ≤ corr x weight F r -
      (corr (r-1) weight F (M-r) + (corr x weight F s - corr r weight F s)) ∧
    corr x weight F r - (corr (r-1) weight F (M-r) + (corr x weight F s - corr r weight F s)) ≤
      x*(8/L^68)+r*(|a r|+|a (M-r)|)
  simp only [div_eq_mul_inv] at hu hv hw hz ⊢
  constructor <;> linarith only [hu,hv,hw,hz,ha,hb,hi]

theorem residual_ends (hm : M = 2*x+1) (hx : 0 < x) (hl : log (↑(2*x:ℕ)) ≤ L)
    (ht : AccurateAt (2*x) L) (hr : r ∈ Icc 1 x) :
    |corr x weight (residual L) r - backward M x weight (residual L) r| ≤
      x*(8/L^68) + r*edges M L r := by
  have he : corr x weight (residual L) r - backward M x weight (residual L) r =
      (corr x weight weight r - backward M x weight weight r) -
      (corr x weight (model (radius L)) r - backward M x weight (model (radius L)) r) := by
    simp only [residual,backward,corr,reverseCorr,mul_sub,sum_sub_distrib]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (prime_ends hm hr) (model_ends M ht (mem_Icc.mp hr).2)).trans ?_)
  have hn := log_nonneg (by exact_mod_cast (show 1 ≤ 2*x by omega) : (1:ℝ) ≤ ↑(2*x:ℕ))
  unfold edges
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hl 2) (Nat.cast_nonneg r)]

end TupleTransfer.MeanSquare
