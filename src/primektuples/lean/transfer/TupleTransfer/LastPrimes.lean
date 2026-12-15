import TupleTransfer.PairLower
import TupleTransfer.UniformLower

/-!
# Return to the cutoff near the square root

The upper side of the same proof controls every class deleted at
late primes. In dimension two the loss factor can be taken to be 45.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {S δ C a d : ℝ}

theorem late_classes (P : Setup H S δ C) (hC : a^H.card < mainTerm H 1 / C)
    (hu : ∀ i ≥ P.N, P.Bound i 1 a d) :
    ∀ᶠ i in atTop, ClassUpperAt H (1+d) i := by
  have hid : LogDepth (fun x => x) 1 := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_self (log_pos (by exact_mod_cast hx : (1:ℝ) < x)).ne').symm
  have he := size_lower P hid zero_lt_one hC
  filter_upwards [prm_strictMono.tendsto_atTop.eventually he,
    eventually_ge_atTop P.N] with i hi hn
  intro x hx c
  let q := prm (i+1)
  have hq : 0 < q := prm_pos _
  let t := (↑(x+1:ℕ):ℝ)/q
  have ht : (prm i+1:ℝ) ≤ t := by
    unfold t
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right q (show prm i+1 ≤ q from prm_lt_succ i)).trans
      ((Nat.le_sqrt.mp hx).trans (Nat.le_succ x))
  have hp := lt_of_lt_of_le (by positivity : 0 < (prm i+1:ℝ)) ht
  have hl := log_le_log (by positivity : 0 < (prm i+1:ℝ)) ht
  have hw : a^H.card ≤ P.w i t := by
    refine hi.2.2.trans ?_
    rw [Setup.w,Setup.w,sizeAt,sizeAt,dens_cut]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hi.2.1.le) (sub_le_sub_right hl P.B) _) P.cp.le)
        (rho_nonneg _ _)
  have hh := hu i hn hq (coprime_prm_succ_primorial i) c (x+1) hp (hi.2.1.trans_le hl) hw
  rw [one_mul] at hh
  have hv := mul_le_mul_of_nonneg_right hh (mul_pos hp (show 0 < dens H i from rho_pos P.adm _)).le
  rw [rel_eq P.adm c hp] at hv
  rw [add_mul,one_mul]
  exact (sub_le_iff_le_add'.mp hv)

theorem pair_late_classes (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ i in atTop, ClassUpperAt H 45 i := by
  have hd : 0 < H.card := by omega
  obtain ⟨C,hC,hC'⟩ := choose_scale ha hd zero_lt_one
    (by norm_num : (0:ℝ) < 199/200) (by norm_num)
  obtain ⟨P⟩ := setup_exists ha hd (Grid.slack_lt (by decide : 0 < 10000000000))
    (by positivity : (0:ℝ) < 1/↑(10000000000:ℕ)) hC
  simpa only [show (1:ℝ)+44 = 45 by norm_num] using late_classes P hC' (pair_bound hk P)

def lateFactor (H : Finset ℕ) := 1 + 4*(2*edge H)^H.card

theorem general_late_classes (ha : Admissible H) (hd : 0 < H.card) :
    ∀ᶠ i in atTop, ClassUpperAt H (lateFactor H) i := by
  obtain ⟨C,hC,hC'⟩ := choose_scale ha hd zero_lt_one
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨P⟩ := setup_exists ha hd (by norm_num : (1:ℝ) < 101/100) zero_lt_one hC
  have hb := edge_gt hd
  have hb' : 0 < edge H := by linarith
  have hh : 1 ≤ 4*(2*edge H)^H.card := by
    linarith [one_le_pow₀ (by linarith : 1 ≤ 2*edge H) (n := H.card)]
  refine late_classes (d := 4*(2*edge H)^H.card) P hC' ?_
  intro n hn Q hQ
  have hu : P.Through n 1 (edge H) 1 :=
    fun m hm _ => Setup.tail_bound hb'.le (Or.inl rfl) zero_le_one (general_tail P m hm)
  refine Setup.descend_aux (Or.inl rfl) (Or.inr ⟨rfl,rfl⟩) le_rfl zero_le_one hh
    ?_ hu (fun m _ _ => P.bottom m _) n hn le_rfl hQ
  rw [add_mul,mul_assoc (4:ℝ),← mul_pow,show 2*edge H*(1/2) = edge H by ring]
  linarith [pow_pos hb' H.card,show (0:ℝ) < (1/2)^H.card by positivity]

theorem pair_loss (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ z in atTop, ∀ x : ℕ, z ≤ x.sqrt →
      (roughCount H z x - (tupleCount H x + (width H + 2:ℕ):ℝ)) * gain z x ≤
        90 * ((x+1:ℝ) * rho H z) := by
  simpa only [hk,Nat.cast_ofNat,show (45:ℝ)*2 = 90 by norm_num] using
    quantitative_loss_with (by norm_num) (pair_late_classes ha hk)

theorem pairs_of_nearRoot (ha : Admissible H) (hk : H.card = 2)
    (hc : 180 * prediction H < d)
    (hr : ∃ᶠ x in atTop, d ≤ scaledRough H nearRoot x * rootLog x) :
    InfinitelyManyPrimeTuples H := by
  refine infinitelyMany_of_nearRoot_with (by norm_num) (pair_late_classes ha hk) ?_ hr
  rw [half_main,hk,Nat.cast_ofNat]
  linarith

theorem tuples_of_nearRoot (ha : Admissible H) (hd : 0 < H.card)
    (hc : 2 * (lateFactor H * H.card * prediction H) < d)
    (hr : ∃ᶠ x in atTop, d ≤ scaledRough H nearRoot x * rootLog x) :
    InfinitelyManyPrimeTuples H := by
  have hp := zero_lt_one.trans (edge_gt hd)
  refine infinitelyMany_of_nearRoot_with (by unfold lateFactor; positivity)
    (general_late_classes ha hd) ?_ hr
  rwa [half_main]

end
end TupleTransfer.Lower
