import MeanSquare.Localization

/-! Cancellation for the difference between two model cutoffs. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def changeModel (L K : ℝ) (n : ℕ) := model (radius K) n - model (radius L) n
def changeMain (L K : ℝ) (h : ℕ) := approx (radius K) h - approx (radius L) h
def majorant (L K : ℝ) (h : ℕ) := |changeMain L K h| + 12/L^68

variable {x J M r : ℕ} {L K : ℝ}

lemma change_rms (hl : 1 ≤ L) (hk : L ≤ K) (t : ℕ) :
    RMS t (majorant L K) ((2*cap+12)/L^4) := by
  have hp := zero_lt_one.trans_le hl
  have hq := hp.trans_le hk
  have ht := ((series_tail t (radius L)).weaken (tail_rate_at hp)).sub
    ((series_tail t (radius K)).weaken (tail_rate_at hq))
  have ha : RMS t (fun h => |changeMain L K h|) (cap/L^4+cap/K^4) := by
    refine ht.mono ?_
    intro i _
    simp [changeMain,sub_sub_sub_cancel_left]
  have hb : RMS t (fun _ => 12/L^68) (12/L^68) :=
    RMS.of_abs (by positivity) fun _ _ => le_of_eq (abs_of_nonneg (by positivity))
  apply (ha.add hb).weaken
  have hc := cap_pos
  have h1 : cap/K^4 ≤ cap/L^4 := by gcongr
  have h2 : (12:ℝ)/L^68 ≤ 12/L^4 := div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ hl (by decide))
  rw [add_div,mul_div_assoc]
  linarith

private lemma change_test (hl : 1 ≤ L) (hk : L ≤ K)
    (hL : AccurateAt (2*x) L) (hK : AccurateAt (2*x) K) {t : ℕ} (ht : t ≤ x) (h : ℕ) :
    |corr t weight (changeModel L K) h - t*changeMain L K h| ≤ 4*x/L^68 := by
  have hp := zero_lt_one.trans_le hl
  have hq := hp.trans_le hk
  have h1 : (↑(2*x:ℕ):ℝ)/K^68 ≤ (↑(2*x:ℕ):ℝ)/L^68 := by gcongr
  have hu : t ≤ 2*x := by omega
  have hs := abs_sub_le (corr t weight (model (radius K)) h - t*approx (radius K) h)
    0 (corr t weight (model (radius L)) h - t*approx (radius L) h)
  rw [sub_zero,zero_sub,abs_neg] at hs
  have hc := hs.trans (add_le_add ((approx_test_at hK hu h).trans h1) (approx_test_at hL hu h))
  have hi : corr t weight (changeModel L K) h =
      corr t weight (model (radius K)) h - corr t weight (model (radius L)) h := by
    simp [corr,changeModel,mul_sub,sum_sub_distrib]
  rw [hi,changeMain,mul_sub,sub_sub_sub_comm]
  exact hc.trans_eq (by push_cast;ring)

private lemma reverse_test {t : ℕ} (hr : r ≤ t) (ht : t ≤ x)
    (hl : 1 ≤ L) (hk : L ≤ K) (hL : AccurateAt (2*x) L) (hK : AccurateAt (2*x) K) :
    |reverseCorr t weight (changeModel L K) r - ((t:ℝ)-r)*changeMain L K r| ≤ 8*x/L^68 := by
  have hp := zero_lt_one.trans_le hl
  have hq := hp.trans_le hk
  have h1 : (↑(2*x:ℕ):ℝ)/K^68 ≤ (↑(2*x:ℕ):ℝ)/L^68 := by gcongr
  have bound (T : ℝ) (ha : AccurateAt (2*x) T) :
      |reverseCorr t weight (model (radius T)) r -
        ((t:ℝ)-r)*approx (radius T) r| ≤ 2*((↑(2*x:ℕ):ℝ)/T^68) := by
    let s := reflected (radius T) r
    have hu := approx_test_at ha (show t ≤ 2*x by omega) s
    have hv := approx_test_at ha (show r ≤ 2*x by omega) s
    change |corr t _ _ s - _| ≤ _ at hu
    change |corr r _ _ s - _| ≤ _ at hv
    have hs := abs_sub_le (corr t weight (model (radius T)) s - t*approx (radius T) s)
      0 (corr r weight (model (radius T)) s - r*approx (radius T) s)
    rw [sub_zero,zero_sub,abs_neg] at hs
    have hc := hs.trans (add_le_add hu hv)
    rw [reverse_model _ _ hr,← reflected_main (radius T) r,sub_mul,sub_sub_sub_comm,two_mul]
    exact hc
  have hs := abs_sub_le (reverseCorr t weight (model (radius K)) r -
      ((t:ℝ)-r)*approx (radius K) r) 0 (reverseCorr t weight (model (radius L)) r -
      ((t:ℝ)-r)*approx (radius L) r)
  rw [sub_zero,zero_sub,abs_neg] at hs
  have hc := hs.trans (add_le_add ((bound _ hK).trans
    (mul_le_mul_of_nonneg_left h1 zero_le_two)) (bound _ hL))
  have hi : reverseCorr t weight (changeModel L K) r =
      reverseCorr t weight (model (radius K)) r - reverseCorr t weight (model (radius L)) r := by
    simp [reverseCorr,changeModel,mul_sub,sum_sub_distrib]
  rw [hi,changeMain,mul_sub,sub_sub_sub_comm]
  exact hc.trans_eq (by push_cast;ring)

/-- The extra squarefree terms have a band power bound with only one
factor of J. It holds for arbitrary widths and all pairs of accurate scales. -/
theorem transition_power (hm : M = 2*x+1) (hx : 0 < x) (hj : 0 < J)
    (hl : 1 ≤ L) (hk : L ≤ K) (hL : AccurateAt (2*x) L) (hK : AccurateAt (2*x) K) :
    power M (band J (centered M x weight (changeModel L K))) ≤
      30*(M:ℝ)^2*J*x^2*((2*cap+12)/L^4)^2 := by
  apply localized_power _ _ _ hm hx hj (change_rms hl hk)
  · intro r hr
    have hu := abs_sub_le (corr x weight (changeModel L K) r) (x*changeMain L K r) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x)] at hu
    have he := change_test hl hk hL hK le_rfl r
    unfold majorant
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [hu,he,show 0 ≤ (x:ℝ)*(L^68)⁻¹ by positivity]
  intro r hr
  have hrx := (mem_Icc.mp hr).2
  have he := change_test hl hk hL hK (show r-1 ≤ x by omega) (M-r)
  have ht := reverse_test hrx le_rfl hl hk hL hK
  have h1 := abs_sub_le (corr (r-1) weight (changeModel L K) (M-r))
    ((↑(r-1:ℕ):ℝ)*changeMain L K (M-r)) 0
  have h2 := abs_sub_le (reverseCorr x weight (changeModel L K) r)
    (((x:ℝ)-r)*changeMain L K r) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg (r-1) : (0:ℝ) ≤ ↑(r-1:ℕ))] at h1
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hrx) : 0 ≤ (x:ℝ)-r)] at h2
  refine (abs_add_le _ _).trans ?_
  have h3 := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le r 1)) (abs_nonneg (changeMain L K (M-r)))
  unfold majorant
  simp only [div_eq_mul_inv] at he ht ⊢
  linarith only [h1,h2,h3,he,ht,show 0 ≤ (r:ℝ)*(L^68)⁻¹ by positivity,
    mul_nonneg (Nat.cast_nonneg r) (abs_nonneg (changeMain L K r))]

end TupleTransfer.MeanSquare
