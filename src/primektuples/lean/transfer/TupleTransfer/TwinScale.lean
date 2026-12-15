import TupleTransfer.TwinBlocks
import TupleTransfer.ClassLength
import TupleTransfer.LastPrimes

/-!
# Uniform upper bound for long reflected windows

Use the dimension-two upper certificate at depth L, with a modulus
lifted so that the initial phase lies in its first period. The cost
is uniform in the step, even when it is much larger than L.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

theorem long_class {H : Finset ℕ} (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ L : ℕ in atTop, ∀ Q : ℕ, 0 < Q → Q.Coprime (primorial L) → ∀ c : ZMod Q,
      (classCount H (Depth.cutoff L) Q c (Q*(6*L)) : ℝ) ≤ 45 * (6*L * rho H L) := by
  have hd : 0 < H.card := by omega
  obtain ⟨C,hC,hC'⟩ := choose_scale ha hd zero_lt_one
    (by norm_num : (0:ℝ) < 199/200) (by norm_num)
  obtain ⟨P⟩ := setup_exists ha hd (Grid.slack_lt (by decide : 0 < 10000000000))
    (by positivity : (0:ℝ) < 1/↑(10000000000:ℕ)) hC
  have hid : LogDepth (fun x => x) 1 := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_self (log_pos (by exact_mod_cast hx : (1:ℝ) < x)).ne').symm
  have hl := length_lower P hid zero_lt_one (show (0:ℝ) < 1 by norm_num)
    (v := 199/200) (by rwa [div_one])
  filter_upwards [hl,eventually_gt_atTop 0] with L hs hp
  intro Q hQ hg c
  have he : (↑(Q*(6*L):ℕ):ℝ)/Q = 6*L := by push_cast; field_simp
  have ht : 0 < (↑(Q*(6*L):ℕ):ℝ)/Q := by rw [he]; positivity
  obtain ⟨hb,hw⟩ := hs.2 ((6:ℝ)*L) (by
    rw [one_mul]; exact log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) L]))
  rw [← cutoff_primorial L] at hg
  have hh := pair_bound hk P _ hs.1 hQ hg c (Q*(6*L)) ht (by rwa [he]) (by rwa [he])
  rw [one_mul] at hh
  have hv := mul_le_mul_of_nonneg_right hh
    (mul_pos ht (show 0 < dens H (Depth.cutoff L) from rho_pos ha _)).le
  rw [rel_eq ha c ht,he,dens_cut] at hv
  linarith only [hv]

theorem window_class (a : ℕ) (hd : d.Coprime (primorial L)) :
    ∃ Q : ℕ, 0 < Q ∧ Q.Coprime (primorial L) ∧ (twinWindow L (6*d) L a).card ≤
      classCount {0,2} (Depth.cutoff L) Q (a : ZMod Q) (Q*(6*L)) := by
  let Q := d + (a+1)*primorial L
  have ha : a < Q := by
    have hh := Nat.mul_le_mul_left (a+1) (show 1 ≤ primorial L from primorial_pos _)
    unfold Q; omega
  have hQ : 0 < Q := by omega
  have hm : Q ≡ d [MOD primorial L] :=
    Nat.ModEq.add_left d (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ (a+1)))
  refine ⟨Q,hQ,coprime_primorial_iff.mpr (fun r hr hv hh =>
    coprime_primorial_iff.mp hd r hr hv
      ((hm.dvd_iff ((prime_dvd_primorial_iff hr).mpr hv)).mp hh)),?_⟩
  rw [classCount,cutoff_primorial]
  apply card_le_card_of_injOn (fun j => a + Q*(6*j))
  · intro j hj
    obtain ⟨hl,hs⟩ := mem_filter.mp hj
    rw [mem_range] at hl
    refine mem_filter.mpr ⟨mem_range.mpr ?_,by push_cast; rw [ZMod.natCast_self,zero_mul,add_zero],?_⟩
    · have h := Nat.mul_le_mul_left Q (show 6*j+1 ≤ 6*L by omega)
      rw [mul_add,mul_one] at h; omega
    · apply (candidate_period ((hm.mul_right (6*j)).add_left a)).mpr
      rw [← mul_assoc,mul_comm d]; exact hs
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
      (Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel he))

theorem rhoTwo_scale :
    ∀ᶠ L : ℕ in atTop, ∀ u d : ℕ, L ≤ u → d.Coprime (primorial L) →
      (rhoTwo u (6*d) L : ℝ) ≤ 270 * L * rho {0,2} L := by
  filter_upwards [long_class twins_admissible (by decide)] with L hs
  intro u d hu hd
  refine le_trans (Nat.cast_le.mpr (rhoTwo_mono hu le_rfl)) ?_
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup (range (primorial L))
    (nonempty_range_iff.mpr (primorial_pos _).ne') (fun a => (twinWindow L (6*d) L a).card)
  rw [rhoTwo,ha]
  obtain ⟨Q,hQ,hg,hc⟩ := window_class a hd
  exact (Nat.cast_le.mpr hc).trans ((hs Q hQ hg a).trans (le_of_eq (by ring)))

theorem rhoTwo_log :
    ∀ᶠ L : ℕ in atTop, ∀ u d : ℕ, L ≤ u → d.Coprime (primorial L) →
      (rhoTwo u (6*d) L : ℝ) * log L ^ 2 ≤ 540 * mainTerm {0,2} 1 * L := by
  filter_upwards [rhoTwo_scale,(at_one {0,2}).eventually_le_const
    (show mainTerm {0,2} 1 < 2 * mainTerm {0,2} 1 by linarith [at_one_pos twins_admissible])]
    with L hh he
  intro u d hu hd
  rw [show ({0,2} : Finset ℕ).card = 2 by decide] at he
  refine (mul_le_mul_of_nonneg_right (hh u d hu hd) (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) L)]

end
end TupleTransfer.Lower.Collision
