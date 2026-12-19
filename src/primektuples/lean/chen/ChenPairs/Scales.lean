import ChenPairs.Accounting
import ChenTheorem.Main.ShiftedEstimate

/-! # The shifted sieve at every integer scale -/

open Chen Chen.LinearSieve Filter Finset Real
open scoped Classical

namespace ChenPairs.Sieve

noncomputable section

def mainTerm (h x : ℕ) : ℝ := (x : ℝ) * chenConst h / (Real.log x) ^ 2

/-- At the next even integer no prime crosses a prime-power cutoff
whose only possible even endpoint, 2^k, has already passed. -/
private theorem root_stable {x y k q : ℕ} (hk : 0 < k) (hx : 2 ^ k ≤ x)
    (hy : Even y) (hyx : y ≤ x + 1) (hq : q.Prime)
    (hle : (q : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / k)) :
    (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / k) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by positivity), Real.rpow_natCast] at hle ⊢
  have hp : q ^ k ≤ y := by exact_mod_cast hle
  suffices q ^ k ≤ x by exact_mod_cast this
  by_contra hn
  have he : q ^ k = y := by omega
  have heven : Even (q ^ k) := he.symm ▸ hy
  have := hq.even_iff.mp (Nat.even_pow.mp heven).1
  subst q
  exact hn hx

/-- Every switched witness remains valid when the scale is rounded up
to the next even integer. The product and square cutoffs are monotone.
The tenth, third and fourth root tests need the parity argument above. -/
theorem omega_round_up {x y : ℕ} (h : ℕ) (hx : 1024 ≤ x) (hxy : x ≤ y)
    (hyx : y ≤ x + 1) (hy : Even y) :
    shiftedSieveOmega h x ≤ shiftedSieveOmega h y := by
  rw [← shiftedKeyOmegaWitnesses_card, ← shiftedKeyOmegaWitnesses_card]
  apply card_le_card
  rintro ⟨⟨a, b⟩, c⟩ hw
  obtain ⟨hab, hc⟩ := mem_sigma.mp hw
  obtain ⟨hm, ha, hb, hal, hau, hbl, hbu⟩ := mem_filter.mp hab
  obtain ⟨ha', hb'⟩ := mem_product.mp hm
  obtain ⟨hc', hcp, hcle, hrough, hs⟩ := mem_filter.mp hc
  change a ∈ range (x + 1) at ha'
  change b ∈ range (x + 1) at hb'
  have hg {d : ℕ} (hd : d ∈ range (x + 1)) : d ∈ range (y + 1) :=
    mem_range.mpr ((mem_range.mp hd).trans_le (Nat.succ_le_succ hxy))
  apply mem_sigma.mpr
  constructor
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨hg ha', hg hb'⟩, ha, hb, ?_, ?_, ?_, ?_⟩
    · exact lt_of_not_ge (fun he => hal.not_ge
        (root_stable (k := 10) (by decide) (by omega) hy hyx ha (by simpa using he)))
    · exact hau.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxy) (by norm_num))
    · exact lt_of_not_ge (fun he => hbl.not_ge
        (root_stable (k := 3) (by decide) (by omega) hy hyx hb (by simpa using he)))
    · exact hbu.trans (by gcongr)
  · refine mem_filter.mpr ⟨hg hc', hcp, hcle.trans (by gcongr), hrough, ?_⟩
    intro q hq hle
    exact hs q hq (root_stable (k := 4) (by decide) (by omega) hy hyx hq (by simpa using hle))

theorem omega_upper {h : ℕ} (h0 : 0 < h) (hh : Even h) :
    ∀ᶠ x : ℕ in atTop, (shiftedSieveOmega h x : ℝ) ≤ 3.94041 * mainTerm h x := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (shiftedSieveOmega_le h h0 hh)
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop 400000] with x hx hx'
  let y := shiftedEvenFloor (x + 1)
  have he : Even y := shiftedEvenFloor_even _
  have hxy : x ≤ y := by have := le_shiftedEvenFloor_add_one (x + 1); unfold y; omega
  have hyx : y ≤ x + 1 := shiftedEvenFloor_le _
  have hm := omega_round_up h (by omega) hxy hyx he
  have hconst := twinConst_pos.trans_le (twinConst_le_chenConst h)
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hscale : 3.9404 * (y : ℝ) ≤ 3.94041 * x := by
    have hu : (y : ℝ) ≤ (x : ℝ) + 1 := by exact_mod_cast hyx
    have hlo : (400000 : ℝ) ≤ x := by exact_mod_cast hx'
    linarith
  calc
    _ ≤ (shiftedSieveOmega h y : ℝ) := by exact_mod_cast hm
    _ ≤ 3.9404 * (y : ℝ) * chenConst h / Real.log y ^ 2 := hX y (hx.trans hxy) he
    _ ≤ 3.94041 * (x : ℝ) * chenConst h / Real.log x ^ 2 := by
      have hlog := Real.log_le_log (by positivity : 0 < (x : ℝ)) (Nat.cast_le.mpr hxy)
      gcongr
    _ = _ := by unfold mainTerm; ring

/-- Use the profile estimate directly, before the final rounding and the
restriction to even scales in the public shifted Lemma 9. -/
theorem richert_lower {h : ℕ} (h0 : 0 < h) :
    ∀ᶠ x : ℕ in atTop, 2.640808 * mainTerm h x ≤
      (shiftedSievedPrimeCount h x : ℝ) - (middleTotal h x : ℝ) / 2 := by
  obtain ⟨a, ha, ha', hprofile⟩ := exists_chenContinuousSieveProfile_relative_loss
    0.000001 (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hK : 2.640808 < chenContinuousSieveProfile a := by
    rw [hlog4, hlog8] at hprofile
    linarith [Real.log_two_gt_d9, equation27_integral_bound]
  have hbound := eventually_shifted_chen_count_profile_lower
    BombieriVinogradov.bombieriVinogradov h h0.ne' a _ ha ha' hK
  filter_upwards [hbound] with x hb
  simpa only [mainTerm, middleTotal, Nat.cast_sum, div_eq_mul_inv, one_mul, mul_comm] using hb

end
end ChenPairs.Sieve
