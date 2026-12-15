import TupleTransfer.PairTable
import TupleTransfer.LowerTransfer

/-!
# Unconditional lower bounds for every fixed admissible pair

No displacement of either offset and no averaging over x are used.
The same certificate controls the upper bound in each class at
relative depth just below 1.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {C : ℝ}

variable {α : ℝ} {z : ℕ → ℕ}

open Grid

theorem pair_grid (ha : Admissible H) (hk : H.card = 2)
    (hz : LogDepth z α) (hα : 0 < α) {j : ℕ} (hj : 120 ≤ j) (hj' : j ≤ 840)
    (he : height 60 j * α < 1) :
    ∀ᶠ x : ℕ in atTop,
      (1 - (PairTable.lo j:ℝ)/10000000000) * ((x+1:ℝ)*rho H (z x)) ≤ roughCount H (z x) x := by
  have hd : 0 < H.card := by omega
  have hp := height_lt (by decide : 0 < 60) (by omega : 2*60 ≤ j)
  obtain ⟨C,hC,hC'⟩ := choose_scale ha hd hα (zero_lt_one.trans hp) he
  obtain ⟨P⟩ := setup_exists ha hd (slack_lt (by decide : 0 < 10000000000))
    (by positivity : (0:ℝ) < 1/↑(10000000000:ℕ)) hC
  have hc : Certificate H.card 60 10000000000 840 20000 32000 PairTable.lo PairTable.hi :=
    by rw [hk]; exact PairTable.certificate
  exact count_lower P hz hα hC' (fun i hi => (hc.proves P i hi j hj hj').2)

theorem pair_lower (ha : Admissible H) (hk : H.card = 2)
    (hz : LogDepth z α) (hα : 0 < α) (he : α < 60/293) :
    ∀ᶠ x : ℕ in atTop,
      (9/1000) * ((x+1:ℝ)*rho H (z x)) ≤ roughCount H (z x) x := by
  have hb : height 60 293 * α < 1 := by norm_num [height]; linarith
  filter_upwards [pair_grid ha hk hz hα (by decide) (by decide) hb] with x hx
  rw [PairTable.at_293] at hx
  exact (mul_le_mul_of_nonneg_right (by norm_num : (9:ℝ)/1000 ≤
    1 - (9901069505:ℝ)/10000000000) (mul_nonneg (by positivity) (rho_nonneg _ _))).trans hx

theorem pair_fifth (ha : Admissible H) (hk : H.card = 2)
    (hz : LogDepth z (1/5)) :
    ∀ᶠ x : ℕ in atTop,
      (3/25) * ((x+1:ℝ)*rho H (z x)) ≤ roughCount H (z x) x := by
  have hb : height 60 299 * (1/5) < 1 := by norm_num [height]
  filter_upwards [pair_grid ha hk hz (by norm_num) (by decide) (by decide) hb] with x hx
  rw [PairTable.at_299] at hx
  exact (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ)/25 ≤
    1 - (8763919004:ℝ)/10000000000) (mul_nonneg (by positivity) (rho_nonneg _ _))).trans hx

theorem twins_lower :
    ∀ᶠ x in atTop, (9/1000)*mainTerm {0,2} (10/49)/2 <
      atPower {0,2} (10/49) x := by
  have hz := powerCut_depth (a := fun _ => 10/49) tendsto_const_nhds
    (by norm_num : (0:ℝ) < 10/49)
  have ht := (plus_one_density {0,2} hz (by norm_num)).const_mul (9/1000)
  have hp := main_pos twins_admissible (by norm_num : (0:ℝ) < 10/49)
  filter_upwards [pair_lower twins_admissible (by decide) hz (by norm_num) (by norm_num),
    ht.eventually_const_lt (half_lt_self (by positivity))] with x hx hl
  rw [atPower,scaledRough]
  exact hl.trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hx (scale_nonneg _ _))

theorem pair_bound (hk : H.card = 2)
    (P : Setup H (slack 10000000000) (1/↑(10000000000:ℕ)) C) :
    ∀ i ≥ P.N, P.Bound i 1 (199/200) 44 := by
  have hc : Certificate H.card 60 10000000000 840 20000 32000 PairTable.lo PairTable.hi :=
    by rw [hk]; exact PairTable.certificate
  intro i hi
  have hu : P.Through i 1 2 (100604574340/10000000000) := by
    intro m hm _ Q hQ
    obtain ⟨hb,-⟩ := hc.proves P m hm 120 (by decide) (by decide)
    rw [PairTable.at_120] at hb
    simpa only [show height 60 120 = 2 by norm_num [height],Nat.cast_ofNat] using hb hQ
  intro Q hQ
  refine Setup.descend_aux (Or.inl rfl) (Or.inr ⟨rfl,rfl⟩)
    (by norm_num) zero_le_one (by norm_num) ?_ hu (fun m _ _ => P.bottom m _) i hi le_rfl hQ
  norm_num [hk,slack]

end
end TupleTransfer.Lower
