import TupleTransfer.RichertRows

/-!
Repeated prime factors on any fixed member cost a negligible fraction.
The bound counts positive multiples of each square, starting at (u+1)^2.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Richert
open Collision
noncomputable section

variable {H : Finset ℕ} {u v x p h n : ℕ}

namespace Weights

def repeats (H : Finset ℕ) (u x h : ℕ) :=
  (sifted H u x).filter fun n => 2 ≤ n ∧ ¬Squarefree (n+h)

theorem repeat_bound {z : ℕ} (hh : h ∈ H) (hw : width H ≤ x) (hu : 0 < z) :
    ((repeats H z x h).card:ℝ) ≤ 2*x/(z:ℝ) := by
  let u := z
  let M := max u (2*x)
  let A (i : ℕ) := (range (2*x)).filter fun e => (i+1)*(i+1) ∣ e+1
  have hc : (repeats H z x h).card ≤ ((Ico u M).biUnion A).card := by
    refine card_le_card_of_injOn (fun n => n+h-1) ?_ ?_
    · intro n hn
      obtain ⟨hs,hn,hf⟩ := mem_filter.mp hn
      obtain ⟨hr,hs⟩ := mem_filter.mp hs
      have hm : n+h ≤ 2*x := by
        have := (le_width hh).trans hw
        have := mem_range.mp hr
        omega
      rw [Nat.squarefree_iff_prime_squarefree] at hf
      push_neg at hf
      obtain ⟨p,hp,hd⟩ := hf
      have hd' := dvd_trans (dvd_mul_right p p) hd
      have hlo : u < p := lt_of_not_ge fun hl =>
        coprime_primorial_iff.mp (hs h hh) p hp hl hd'
      have hhi := Nat.le_of_dvd (by omega : 0 < n+h) hd'
      refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by unfold M; omega⟩,
        mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩⟩
      rwa [Nat.sub_add_cancel hp.one_lt.le,Nat.sub_add_cancel (by omega : 1 ≤ n+h)]
    · intro n hn m hm he
      have := (mem_filter.mp hn).2.1
      have := (mem_filter.mp hm).2.1
      dsimp at he
      omega
  have ht := Nat.cast_le (α := ℝ) |>.mpr (hc.trans card_biUnion_le)
  rw [Nat.cast_sum] at ht
  let f (i : ℕ) := -(2*(x:ℝ)/i)
  refine ht.trans (le_trans (sum_le_sum (g := fun i => f (i+1) - f i) ?_) ?_)
  · intro i hi
    have hi' : (0:ℝ) < i := Nat.cast_pos.mpr (hu.trans_le (mem_Ico.mp hi).1)
    rw [show (A i).card = 2*x/((i+1)*(i+1)) from Nat.card_multiples _ _]
    refine Nat.cast_div_le.trans ?_
    unfold f
    push_cast
    refine (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < ((i:ℝ)+1)*i)
      (mul_le_mul_of_nonneg_left (by linarith : (i:ℝ) ≤ i+1) (by positivity))).trans_eq ?_
    field_simp
    ring
  rw [sum_Ico_sub f (le_max_left _ _)]
  unfold f u
  linarith [show (0:ℝ) ≤ 2*x/(M:ℝ) by positivity]

theorem repeat_small {a c : ℝ} (ha : Admissible H) (ha' : 0 < a) (hc : 0 < c) :
    ∀ᶠ x in atTop, ∀ h ∈ H, ((repeats H (atExponent a x) x h).card:ℝ) ≤
      c * expectedStarts H x (atExponent a x) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop (H.card:ℝ)
    ha').tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := ht.const_mul 4
  rw [mul_zero] at hl
  have hr := (plus_one_density H (atExponent_depth ha') ha').const_mul c
  filter_upwards [hl.eventually_lt hr (mul_pos hc (main_pos ha ha')),
    ((atExponent_depth ha').grows ha').eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (width H),eventually_gt_atTop 1] with x hx hu hw hx'
  intro h hh
  have he : (1:ℝ) ≤ atExponent a x := by exact_mod_cast hu
  have hv : (x:ℝ)^a < (atExponent a x:ℝ)+1 := Nat.lt_floor_add_one _
  have hp := log_pos (by exact_mod_cast hx' : (1:ℝ) < x)
  have hn : (0:ℝ) < x := by positivity
  have hz : (0:ℝ) < atExponent a x := by linarith
  refine (repeat_bound (z := atExponent a x) hh hw hu).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < scale H.card x by unfold scale; positivity)
  rw [mul_assoc]
  simp only [Function.comp_apply,Real.rpow_natCast] at hx
  refine le_trans ?_ hx.le
  unfold scale
  rw [show 2*(x:ℝ)/atExponent a x * (log x ^ H.card / x) = 2*log x ^ H.card / atExponent a x by field_simp; ring]
  rw [← mul_div_assoc,div_le_div_iff₀ hz (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (show (x:ℝ)^a ≤ 2*atExponent a x by linarith)
    (pow_nonneg hp.le H.card)]

end Weights

def repeats (H : Finset ℕ) (x h : ℕ) :=
  (sifted H (base x) x).filter fun n => 2 ≤ n ∧ ¬Squarefree (n+h)

theorem repeat_bound (hh : h ∈ H) (hw : width H ≤ x) (hu : 0 < base x) :
    ((repeats H x h).card:ℝ) ≤ 2*x/(base x:ℝ) :=
  Weights.repeat_bound (z := base x) hh hw hu

theorem repeat_small (ha : Admissible H) :
    ∀ᶠ x in atTop, ∀ h ∈ H, ((repeats H x h).card:ℝ) ≤
      1/100 * expectedStarts H x (base x) :=
  Weights.repeat_small ha (by norm_num : (0:ℝ) < 1/8) (by norm_num : (0:ℝ) < 1/100)

end
end TupleTransfer.Lower.Richert
