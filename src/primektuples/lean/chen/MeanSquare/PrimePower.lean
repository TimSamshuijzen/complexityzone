import MeanSquare.PrimeEdges
import MeanSquare.PairCeiling

/-! Estimates for the actual prime error, including the two ends of the interval. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

open PairTest

def primeError (x : ℕ) (L : ℝ) := centered (2*x+1) x weight (residual L)
def bulk (x : ℕ) (L : ℝ) (r : ℕ) := ceiling x r + |approx (radius L) r| + 10
def bulkRMS := ceilingRMS + total + 10

variable {x r : ℕ} {L : ℝ}

lemma bulk_rms (x : ℕ) (L : ℝ) (t : ℕ) : RMS t (bulk x L) bulkRMS := by
  have ha : RMS t (fun r => |approx (radius L) r|) total :=
    (approx_bound (radius L) t).mono (by simp)
  have hc : RMS t (fun _ => 10) 10 := RMS.of_abs (by norm_num) (by norm_num)
  exact ((ceiling_rms x t).add ha).add hc

lemma forward_bound (hx : 0 < x) (hL : 1 ≤ L) (ht : AccurateAt (2*x) L) (hr : r ≤ x) :
    |corr x weight (residual L) r| + x*(8/L^68) ≤ x*bulk x L r := by
  have he : |corr x weight (model (radius L)) r - x*approx (radius L) r| ≤ x*(2/L^68) :=
    (approx_test_at ht (show x ≤ 2*x by omega) r).trans_eq (by push_cast;ring)
  have hu := abs_sub_le (corr x weight (model (radius L)) r) (x*approx (radius L) r) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x)] at hu
  have hi : corr x weight (residual L) r = corr x weight weight r -
      corr x weight (model (radius L)) r := by simp [corr,residual,mul_sub,sum_sub_distrib]
  rw [hi]
  have hv := (abs_sub _ _).trans (add_le_add (pair_ceiling hx hr)
    (hu.trans (add_le_add he le_rfl)))
  have hs : (10:ℝ)/L^68 ≤ 10 := div_le_self (by norm_num) (one_le_pow₀ hL)
  unfold bulk
  simp only [div_eq_mul_inv] at hv hs ⊢
  linarith only [hv,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg x)]

/-- A direct two-term bound for the full band. Only its first term grows with J. -/
theorem prime_edge_power (hx : 0 < x) (hL : 1 ≤ L) (hl : log (↑(2*x:ℕ)) ≤ L)
    (ht : AccurateAt (2*x) L) (J : ℕ) :
    power (2*x+1) (band J (primeError x L)) ≤
      (↑(2*x+1:ℕ):ℝ)^2*x^2*(16*J*bulkRMS^2+12*(2*L^2+3*total)^2) := by
  let M := 2*x+1
  have hm : 0 < M := Nat.succ_pos _
  apply edge_power (A:=primeError x L) (M:=M) rfl hx (centered_period hm _ _ _) (centered_zero _ _ (by omega))
    J (bulk_rms x L) (edges_rms rfl hx L)
  intro r hr
  obtain ⟨hp,hh⟩ := mem_Icc.mp hr
  have he : transform M (primeError x L) r = (M:ℂ)*corr x weight (residual L) r :=
    centered_invert weight (residual L) (by omega) hp hh
  have hn : transform M (primeError x L) (M-r) = (M:ℂ)*backward M x weight (residual L) r :=
    reverse_invert weight (residual L) hp hh rfl
  rw [he,hn]
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  have hu := forward_bound hx hL ht hh
  have hv := residual_ends (M:=M) rfl hx hl ht hr
  have hi := abs_sub_le (backward M x weight (residual L) r) (corr x weight (residual L) r) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at hi
  constructor <;> apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  · linarith only [hu,show 0 ≤ (x:ℝ)*(8/L^68) by positivity,
      show 0 ≤ (r:ℝ)*edges M L r by unfold edges;positivity]
  linarith only [hu,hv,hi]

/-- Reflection removes the bulk prime-pair term from the imaginary part. -/
theorem imaginary_edge_power (hx : 0 < x) (hl : log (↑(2*x:ℕ)) ≤ L)
    (ht : AccurateAt (2*x) L) (J : ℕ) :
    imagPower (2*x+1) (band J (primeError x L)) ≤
      (↑(2*x+1:ℕ):ℝ)^2*x^2*(4*J*(8/L^68)^2+3*(2*L^2+3*total)^2) := by
  let M := 2*x+1
  have hm : 0 < M := Nat.succ_pos _
  have hp (j) : skew (primeError x L) (j+M) = skew (primeError x L) j := by
    have he : primeError x L (j+M) = primeError x L j := centered_period hm _ _ _ j
    simp only [skew,he]
  have hz : transform M (skew (primeError x L)) 0 = 0 :=
    skew_zero (centered_zero weight _ (by omega))
  have ha (t) : RMS t (fun _ => 8/L^68) (8/L^68) :=
    RMS.of_abs (by positivity) fun _ _ => le_of_eq (abs_of_nonneg (by positivity))
  have hu := edge_power (M:=M) rfl hx hp hz J ha (edges_rms rfl hx L)
  have he := hu (by
    intro r hr
    obtain ⟨he,hf⟩ := skew_norm weight (residual L) (M:=M) rfl hr
    unfold primeError
    rw [he,hf]
    exact ⟨mul_le_mul_of_nonneg_left (residual_ends rfl hx hl ht hr) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (residual_ends rfl hx hl ht hr) (Nat.cast_nonneg _)⟩)
  rw [skew_power] at he
  unfold M at he
  linarith only [he]

end TupleTransfer.MeanSquare
