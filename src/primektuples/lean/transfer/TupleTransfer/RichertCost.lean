import TupleTransfer.RichertRows

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Richert
open Collision
noncomputable section

variable {H : Finset ℕ} {u v x p h : ℕ} {a b c : ℝ}

namespace Weights

theorem band_cost {α β d : ℝ} (ha : 0 < α) (hu : α ≤ a) (hv : a ≤ b) (hb : b ≤ β)
    (hc' : 0 ≤ c) (hd : β * log (b/a) - (b-a) < d)
    (ht : ∀ᶠ x in atTop, ∀ p ∈ band (atExponent α x) (atExponent b x), ∀ h,
      (p:ℝ) * (row H (atExponent α x) x h p).card ≤ c * expectedStarts H x (atExponent α x)) :
    ∀ᶠ x in atTop, ∀ h, total H (atExponent α x) β x h (band (atExponent a x) (atExponent b x)) ≤
      c * expectedStarts H x (atExponent α x) * d := by
  filter_upwards [ht,atExponent_order hu,atExponent_order hv,atExponent_order hb,
    eventually_gt_atTop 1,(price_limit β (ha.trans_le hu) ((ha.trans_le hu).trans_le hv)).eventually_le_const hd]
    with x hr h0 h1 h2 hx hh
  intro h
  have hp := mul_nonneg hc' (show 0 ≤ expectedStarts H x (atExponent α x) from
    mul_nonneg (by positivity) (rho_nonneg _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hp)
  rw [price_eq β h1, mul_sum]
  unfold total charge
  rw [sum_comm]
  refine sum_le_sum fun p hm => ?_
  obtain ⟨hpr,hlo,hhi⟩ := mem_band.mp hm
  have hn := fee_nn hx hpr (hhi.trans h2)
  have he' := hr p (mem_band.mpr ⟨hpr,h0.trans_lt hlo,hhi⟩) h
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have hr' := (le_div_iff₀ hp').mpr ((mul_comm _ _).le.trans he')
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hr' hn).trans ?_
  rw [show c * expectedStarts H x (atExponent α x) / p * fee β x p =
    c * expectedStarts H x (atExponent α x) * (fee β x p * (1/(p:ℝ))) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Mertens.weight_bounds hpr).1 hn) hp

end Weights

theorem band_cost (ha : Admissible H) (hk : H.card = 2)
    (hu : 1/8 ≤ a) (hv : a ≤ b) (hb : b ≤ 3/8)
    {j : ℕ} (hj : 120 ≤ j) (hj' : j ≤ 840) (he : Grid.height 60 j * (1/8) < 1-b)
    (hc : 1 + (PairTable.hi j : ℝ)/10000000000 ≤ c)
    {d : ℝ} (hd : 3/8 * log (b/a) - (b-a) < d) :
    ∀ᶠ x in atTop, ∀ h, total H x h (band (atExponent a x) (atExponent b x)) ≤
      c * expectedStarts H x (base x) * d := by
  have ht := rows ha hk (by linarith : b < 1) hj hj' he hc
  have hc' : 0 ≤ c := le_trans (by positivity) hc
  exact Weights.band_cost (by norm_num) hu hv hb hc' hd ht

def trials (x : ℕ) := band (base x) (atExponent (3/8) x)

private theorem lower_entry : PairTable.lo 479 = 59619462 := by decide +kernel
private theorem first_entry : PairTable.hi 359 = 2377338390 := by decide +kernel
private theorem last_entry : PairTable.hi 299 = 7815302266 := by decide +kernel

theorem supply (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, 99/100 * expectedStarts H x (base x) ≤ roughCount H (base x) x := by
  filter_upwards [pair_grid (j := 479) ha hk base_depth (by norm_num)
    (by decide) (by decide) (by norm_num [Grid.height])] with x hx
  rw [lower_entry] at hx
  exact (mul_le_mul_of_nonneg_right (by norm_num :
    (99:ℝ)/100 ≤ 1 - (59619462:ℝ)/10000000000)
    (mul_nonneg (by positivity) (rho_nonneg _ _))).trans hx

theorem cost (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ h, total H x h (trials x) ≤
      23/100 * expectedStarts H x (base x) := by
  have h₁ := band_cost (a := 1/8) (b := 1/4) (j := 359) (c := 1.24) (d := 0.136)
    ha hk le_rfl (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num [Grid.height]) (by rw [first_entry]; norm_num)
    (by rw [show (1:ℝ)/4 / (1/8) = 2 by norm_num]; linarith [log_two_lt_d9])
  have hl := log_le_log (by norm_num : (0:ℝ) < (3/2)^5)
    (by norm_num : (3/2:ℝ)^5 ≤ 2^3)
  rw [log_pow,log_pow] at hl
  norm_num at hl
  have h₂ := band_cost (a := 1/4) (b := 3/8) (j := 299) (c := 1.79) (d := 0.032)
    ha hk (by norm_num) (by norm_num) le_rfl (by decide) (by decide)
    (by norm_num [Grid.height]) (by rw [last_entry]; norm_num)
    (by rw [show (3:ℝ)/8 / (1/4) = 3/2 by norm_num]; linarith [log_two_lt_d9])
  filter_upwards [h₁,h₂,atExponent_order (by norm_num : (1:ℝ)/8 ≤ 1/4),
    atExponent_order (by norm_num : (1:ℝ)/4 ≤ 3/8)] with x he hf hu hv
  intro h
  let I := band (base x) (atExponent (1/4) x)
  let J := band (atExponent (1/4) x) (atExponent (3/8) x)
  have heq : trials x = I ∪ J := by
    ext p
    simp only [trials,I,J,base,mem_union,mem_band]
    constructor
    · rintro ⟨hp,hl,hr⟩
      rcases le_or_gt p (atExponent (1/4) x) with h|h
      · exact Or.inl ⟨hp,hl,h⟩
      · exact Or.inr ⟨hp,h,hr⟩
    · rintro (⟨hp,hl,hr⟩|⟨hp,hl,hr⟩)
      · exact ⟨hp,hl,hr.trans hv⟩
      · exact ⟨hp,hu.trans_lt hl,hr⟩
  have hdis : Disjoint I J := disjoint_left.mpr fun _ hi hj =>
    (not_lt_of_ge (mem_band.mp hi).2.2) (mem_band.mp hj).2.1
  have hsum : total H x h (trials x) = total H x h I + total H x h J := by
    simp only [heq,total,charge,sum_union hdis,sum_add_distrib]
  rw [hsum]
  have hp : 0 ≤ expectedStarts H x (base x) := mul_nonneg (by positivity) (rho_nonneg _ _)
  unfold I J base
  unfold base at hp he hf
  linarith [he h,hf h]

end
end TupleTransfer.Lower.Richert
