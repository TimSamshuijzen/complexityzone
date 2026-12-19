import MeanSquare.Interior
import MeanSquare.PowerWindows

/-! A sufficient ordinary Selberg integral estimate for the power range.
This file removes the two ends from the analytic hypothesis. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Sliding

variable {N Y : ℕ} {L B : ℝ} {r : ℚ}

lemma trim (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t) {C : ℝ} (hb : ∀ t, F t ≤ C)
    (hz : ∀ t, N+Y ≤ t → F t = 0) :
    ∑ t ∈ range (2*(N+1)), F t ≤ (∑ t ∈ Icc (2*Y) N, F t) + 3*Y*C := by
  let I := Icc (2*Y) N
  let T := range (2*(N+1))
  let E := T \ I
  let D := range (2*Y) ∪ Ico N (N+Y)
  have he : I ⊆ T := by
    intro t ht
    have := (mem_Icc.mp ht).2
    exact mem_range.mpr (by omega)
  have hh : ∑ t ∈ E, F t = ∑ t ∈ E ∩ D, F t := by
    symm
    apply sum_subset inter_subset_left
    intro t ht h
    have h1 : t ∉ Icc (2*Y) N := (Finset.mem_sdiff.mp ht).2
    have h2 : t ∉ D := fun hd => h (mem_inter.mpr ⟨ht,hd⟩)
    simp only [mem_Icc] at h1
    simp only [D,mem_union,mem_range,mem_Ico] at h2
    exact hz t (by omega)
  have hd : #(E ∩ D) ≤ 3*Y := by
    refine (card_le_card inter_subset_right).trans ((card_union_le _ _).trans ?_)
    rw [card_range,Nat.card_Ico]
    omega
  change ∑ t ∈ T, F t ≤ (∑ t ∈ I, F t) + _
  rw [← sum_sdiff he,add_comm,hh]
  apply add_le_add le_rfl
  apply (sum_le_sum (fun t _ => hb t)).trans
  rw [sum_const,nsmul_eq_mul]
  have hc := (hF 0).trans (hb 0)
  gcongr
  exact_mod_cast hd

lemma ShortMean.of_interior (hn : 0 < N) (hg : 1 ≤ log N) (hl : L = (log N)^2)
    (h : Room N L B) (hy : Y = spanLength N B) (ha : InteriorMean N Y L) :
    ShortMean N Y L := by
  intro r hr
  have hL : 1 ≤ L := by linarith [h.log_le]
  have hL' := zero_lt_one.trans_le hL
  have hd := (Nat.cast_le.mpr hr).trans (radius_le L)
  have hY : r.den ≤ Y := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [hy]
    exact hd.trans ((pow_le_pow_right₀ hL (by decide : 16 ≤ 52)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans h.length.2.2.1))
  have hb (t) : ‖twist N Y t r‖^2 ≤ (2*L^17*Y)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 2*L*Y) ?_).trans ?_)
    · intro a _
      rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,hl]
      exact change_bound hn hg r.den_pos Y t a
    rw [sum_const,card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2*L*Y)).trans_eq (by ring)
  have hz (t) (ht : N+Y ≤ t) : ‖twist N Y t r‖^2 = 0 := by
    simp [twist,change_zero ht]
  have he : 24*L^42*(Y:ℝ) ≤ N := by
    have hu : 24*L^42 ≤ B :=
      (mul_le_mul (by norm_num : (24:ℝ) ≤ 64) (pow_le_pow_right₀ hL (by decide : 42 ≤ 64))
        (by positivity) (by norm_num)).trans h.size
    have hp : 0 < B := by linarith [h.large]
    rw [hy]
    exact (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans
      ((le_div_iff₀' hp).mp (Nat.floor_le (by positivity)))
  have ht : 3*Y*(2*L^17*Y)^2 ≤ (N:ℝ)/2*((Y:ℝ)/L^4)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
    exact le_of_eq (by field_simp;ring)
  refine (trim _ (fun t => sq_nonneg _) hb hz).trans ?_
  have hi := (twist_inside hY N).trans (ha _ r.den_pos hr)
  exact (add_le_add hi ht).trans_eq (by ring)

end Sliding

open Sliding

/-- Only coprime residue classes and full intervals of exactly one length. -/
def selbergInput (N : ℕ) := InteriorMean N ⌊twoThirds N⌋₊ ((log N)^2)

theorem power_mean_of_selberg :
    ∀ᶠ N in atTop, selbergInput N → powerMean N := by
  filter_upwards [power_room,eventually_gt_atTop 0,log_large 1] with N h hn hg
  exact fun ha => ShortMean.of_interior hn hg rfl h.1 (span_eq hn).symm ha

theorem real_band_of_selberg :
    ∀ᶠ x : ℕ in atTop, selbergInput (2*x) → ∀ H : ℕ,
      16*((log (2*x:ℕ))^2)^16*((2*x:ℕ):ℝ)^(2/3:ℝ) ≤ H → RealBandBound x H := by
  filter_upwards [double_limit.eventually power_mean_of_selberg,real_band_two_thirds] with x h hr
  exact fun ha => hr (h ha)

end TupleTransfer.MeanSquare
