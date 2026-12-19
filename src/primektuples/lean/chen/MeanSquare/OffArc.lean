import MeanSquare.Distant

/-! No distribution hypothesis is used on bands outside the small arcs. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Spacing

theorem off_arc {M N J j : ℕ} {P L : ℝ} (hN : 0 < N) (hm : N ≤ M) (hM : M ≤ 2*N)
    (hj : 0 < J) (hl : 100 ≤ L) (hg : L = (log N)^2)
    (hu : L^64 ≤ P) (hp : L^16*J ≤ P) (hs : 3*P^3 < N) (hn : P ≤ N)
    (ho : ∀ r, ¬near M N J j (L^16) P r) :
    localEnergy M N J j (residual L) ≤ (N:ℝ)^2/(4*L^4) := by
  have hL : 1 ≤ L := by linarith
  have hL' := zero_lt_one.trans_le hL
  have hq := one_le_pow₀ hL (n:=16)
  have hP := (one_le_pow₀ hL).trans hu
  have hg1 : 1 ≤ log N := by
    have := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
    nlinarith
  obtain ⟨c,hc,ha⟩ := separated hN hm hM hj hq hp hs hn ho
  have hv (i) (hi : i ∈ range J) :
      ‖ft (residual L) N (freq M (j+i))‖^2 ≤
        (8*4000^2*(N:ℝ)^2/L^12)*(offset i c)⁻¹ := by
    let D₀ := L^16*offset i c/8
    have he : 0 < offset i c := by unfold offset; positivity
    have hd : 0 < D₀ := by unfold D₀; positivity
    have hu' : D₀ ≤ P := by
      unfold D₀
      apply le_trans _ hp
      exact (div_le_self (by positivity) (by norm_num)).trans (by gcongr; exact gap_le hi hc)
    obtain ⟨r,h1,h2,h3⟩ := ha i hi
    have hw := weight_point hN hg1 hP hs hd hu' h1 h2 h3
    have ht := (model_off hN hu hL ho hi).trans
      (show (N:ℝ)/√P ≤ N/√D₀*L^2 from
        le_trans (by gcongr : (N:ℝ)/√P ≤ N/√D₀)
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)))
    have hw' : ‖ft (residual L) N (freq M (j+i))‖ ≤ 4000*(N/√D₀)*L^2 := by
      unfold residual
      rw [ft_sub]
      apply (norm_sub_le _ _).trans
      rw [show (log N)^4 = L^2 by rw [hg];ring] at hw
      linarith only [hw,ht]
    apply (pow_le_pow_left₀ (norm_nonneg _) hw' 2).trans_eq
    rw [mul_pow,mul_pow,div_pow,sq_sqrt hd.le]
    unfold D₀
    field_simp
  have hJ := ((le_mul_of_one_le_left (Nat.cast_nonneg _) hq).trans hp).trans hn
  have hs' : ∑ i ∈ range J, (offset i c)⁻¹ ≤ 4*L := by
    apply (harmonic_offset hc).trans
    have := Real.log_le_log (by positivity) hJ
    nlinarith
  refine (sum_le_sum hv).trans ?_
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 8*4000^2*(N:ℝ)^2/L^12)).trans
  have hconst : (128:ℝ)*4000^2 ≤ L^7 :=
    le_trans (by norm_num : (128:ℝ)*4000^2 ≤ 100^7) (by gcongr)
  field_simp
  nlinarith

end Spacing

end TupleTransfer.MeanSquare
