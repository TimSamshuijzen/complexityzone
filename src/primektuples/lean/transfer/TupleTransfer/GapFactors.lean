import TupleTransfer.ShortGaps
import TupleTransfer.PairLower

/-!
# Local factors for positive even gaps

Relative to gap two, an odd prime dividing the gap replaces two
forbidden residues by one. Keep this dependence at every finite cutoff.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
noncomputable section

def bump (p : ℕ) : ℝ := ((p:ℝ)-1)/(p-2)

def correction (S : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ S, if p ∣ h then bump p else 1

def factor (h : ℕ) := correction (oddPrimes h) h

variable {p h z : ℕ}

theorem pair_card (hh : 0 < h) : ({0,h} : Finset ℕ).card = 2 := card_eq_two.mpr ⟨0,h,hh.ne,rfl⟩

theorem pair_nu (h p : ℕ) : nu {0,h} p = if p ∣ h then 1 else 2 := by
  simp only [nu,image_insert,image_singleton,Nat.zero_mod]
  split_ifs with hd
  · simp [Nat.mod_eq_zero_of_dvd hd]
  · have hn := mt Nat.dvd_of_mod_eq_zero hd
    rw [card_insert_of_not_mem (by simpa using Ne.symm hn),card_singleton]

theorem pair_admissible (he : Even h) : Admissible {0,h} := by
  intro p hp
  rw [pair_nu]
  split_ifs with hd
  · exact hp.one_lt
  exact lt_of_le_of_ne hp.two_le (by rintro rfl; exact hd (even_iff_two_dvd.mp he))

theorem mem_odd {p z : ℕ} : p ∈ oddPrimes z ↔ p ≤ z ∧ p.Prime ∧ 2 < p := by
  simp only [oddPrimes,mem_filter,mem_range,Nat.lt_succ_iff]

theorem bump_ge (hp : 2 < p) : 1 ≤ bump p := by
  have hp' : (2:ℝ) < p := by exact_mod_cast hp
  rw [bump,le_div_iff₀ (by linarith)]
  linarith

theorem correction_ge_of {S : Finset ℕ} (h : ℕ) (hs : ∀ p ∈ S, 2 < p) :
    1 ≤ correction S h := by
  calc
    (1:ℝ) = ∏ _p ∈ S, (1:ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p hp => by
      split_ifs
      · exact bump_ge (hs p hp)
      exact le_rfl)

theorem correction_ge (z h : ℕ) : 1 ≤ correction (oddPrimes z) h :=
  correction_ge_of h fun _ hp => (mem_odd.mp hp).2.2

theorem factor_ge (h : ℕ) : 1 ≤ factor h := correction_ge _ _

theorem correction_mono (h : ℕ) {y z : ℕ} (hy : y ≤ z) :
    correction (oddPrimes y) h ≤ correction (oddPrimes z) h := by
  have hs : oddPrimes y ⊆ oddPrimes z := fun p hp =>
    mem_odd.mpr ⟨(mem_odd.mp hp).1.trans hy,(mem_odd.mp hp).2⟩
  have hd : 1 ≤ correction (oddPrimes z \ oddPrimes y) h :=
    correction_ge_of h fun p hp => (mem_odd.mp (mem_sdiff.mp hp).1).2.2
  exact (le_mul_of_one_le_left (zero_le_one.trans (correction_ge y h)) hd).trans_eq
    (prod_sdiff hs)

theorem correction_eq (hh : 0 < h) (hz : h ≤ z) :
    correction (oddPrimes z) h = factor h := by
  unfold factor correction
  symm
  apply prod_subset
  · intro p hp
    exact mem_odd.mpr ⟨(mem_odd.mp hp).1.trans hz,(mem_odd.mp hp).2⟩
  · intro p hp hn
    have nd : ¬ p ∣ h := fun hd => hn (mem_odd.mpr
      ⟨Nat.le_of_dvd hh hd,(mem_odd.mp hp).2⟩)
    exact if_neg nd

theorem correction_le (hh : 0 < h) (z : ℕ) : correction (oddPrimes z) h ≤ factor h := by
  rcases le_total z h with hz|hz
  · exact correction_mono h hz
  exact (correction_eq hh hz).le

theorem pair_rho (he : Even h) (hz : 2 ≤ z) :
    rho {0,h} z = rho {0,2} z * correction (oddPrimes z) h := by
  rw [rho_eq_prod,rho_eq_prod,prod_primes_split_two _ hz,prod_primes_split_two _ hz,
    pair_nu h 2,if_pos (even_iff_two_dvd.mp he),pair_nu 2 2,if_pos (dvd_refl 2),
    correction,mul_assoc,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro p hp
  have h2 := (mem_odd.mp hp).2.2
  have hn : ¬p ∣ 2 := fun hd => not_le_of_gt h2 (Nat.le_of_dvd (by decide : 0 < 2) hd)
  rw [pair_nu,pair_nu,if_neg hn]
  split_ifs with hd
  · have hp' : (2:ℝ) < p := by exact_mod_cast h2
    have h₀ : (p:ℝ) ≠ 0 := by linarith
    have h₂ : (p:ℝ)-2 ≠ 0 := by linarith
    rw [bump,Nat.cast_one,Nat.cast_ofNat]
    field_simp
    ring
  · rw [mul_one]

theorem pair_series (hh : 0 < h) (he : Even h) :
    singularSeries {0,h} = singularSeries {0,2} * factor h := by
  apply tendsto_nhds_unique (singularPartial_tendsto {0,h})
  refine ((singularPartial_tendsto {0,2}).mul_const (factor h)).congr' ?_
  filter_upwards [eventually_ge_atTop h,eventually_ge_atTop 2] with z hz hz'
  rw [singularPartial,singularPartial,pair_card hh,pair_card (by decide : 0 < 2),
    pair_rho he hz',correction_eq hh hz,div_mul_eq_mul_div]

end
end TupleTransfer.ShortGaps
