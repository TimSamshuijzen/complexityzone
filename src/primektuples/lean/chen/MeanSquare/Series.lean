import MeanSquare.Tail
import BitstringSieve.SingularSeries

/-!
Identify the main term with the project's singular series. The limit in
the prime cutoff z is taken separately for each finite interval of gaps.
-/

open BitstringSieve
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def series (h : ℕ) := singularSeries {0,h}

-- The residue count used in TupleTransfer/GapFactors.
lemma pair_nu (h p : ℕ) : nu {0,h} p = if p ∣ h then 1 else 2 := by
  simp only [nu,image_insert,image_singleton,Nat.zero_mod]
  split_ifs with hd
  · simp [Nat.mod_eq_zero_of_dvd hd]
  · have hn := mt Nat.dvd_of_mod_eq_zero hd
    rw [card_insert_of_notMem (by simpa using Ne.symm hn),card_singleton]

lemma partial_eq {h : ℕ} (hh : 0 < h) (z : ℕ) :
    singularPartial {0,h} z = ∏ p ∈ primes z, (1+u p h) := by
  have hc : ({0,h} : Finset ℕ).card = 2 := card_eq_two.mpr ⟨0,h,hh.ne,rfl⟩
  rw [singularPartial,rho_eq_prod,rho_eq_prod,hc,← prod_pow,← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have ht := prime_two (mem_primes.mp hp).2
  have ha : (0:ℝ) < p := by linarith
  have hb : (0:ℝ) < p-1 := by linarith
  rw [pair_nu,nu_singleton,Nat.cast_one,show 1-1/(p:ℝ) = (p-1)/p by field_simp,u,localWeight]
  split_ifs <;> push_cast <;> field_simp <;> ring

lemma partial_tail (x R z : ℕ) (hz : R ≤ z) :
    RMS x (fun h => singularPartial {0,h} z - approx R h) (total-budget R) := by
  have hs : family R ⊆ (primes z).powerset := by
    intro s h
    exact (mem_filter.mp (sub_family hz h)).1
  have hb : (primes z).powerset ⊆ family (D (primes z)) := by
    intro t h
    have hu := mem_powerset.mp h
    have hg : Good (primes z) := fun _ h => (mem_primes.mp h).2
    exact mem_family.mpr ⟨hg.sub hu, Nat.le_of_dvd hg.pos (prod_dvd_prod_of_subset _ _ id hu)⟩
  let T := (primes z).powerset \ family R
  have ht : ∑ s ∈ T, mass s ≤ total-budget R := by
    rw [le_sub_iff_add_le, budget, sum_sdiff hs]
    exact (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => mass_nonneg _)).trans (budget_le _)
  have he := RMS.sum (F:=main) (A:=mass) (x:=x) T (fun s h =>
    main_bound (mem_family.mp (hb (mem_sdiff.mp h).1)).1 x)
  apply (he.weaken ht).mono
  intro h hh
  rw [partial_eq (mem_Icc.mp hh).1,prod_one_add]
  unfold T approx
  rw [sum_sdiff_eq_sub hs]
  exact le_rfl

theorem series_tail (x R : ℕ) :
    RMS x (fun h => series h - approx R h) (total-budget R) := by
  have hu : Tendsto (fun z => energy x (fun h => singularPartial {0,h} z - approx R h))
      atTop (nhds (energy x (fun h => series h - approx R h))) :=
    tendsto_finsetSum _ fun i _ => ((singularPartial_tendsto {0,i}).sub_const (approx R i)).pow 2
  exact ⟨sub_nonneg.mpr (budget_le _),le_of_tendsto hu
    ((eventually_ge_atTop R).mono fun z hz => (partial_tail x R z hz).le)⟩

lemma twin_pos : 0 < series 2 := by
  apply singularSeries_pos
  intro p hp
  rw [pair_nu]
  split_ifs with h
  · exact hp.one_lt
  exact lt_of_le_of_ne hp.two_le (by rintro rfl; exact h (dvd_refl _))

lemma twin_le {h : ℕ} (hh : 0 < h) (he : Even h) : series 2 ≤ series h := by
  apply le_of_tendsto_of_tendsto (singularPartial_tendsto {0,2}) (singularPartial_tendsto {0,h})
  filter_upwards with z
  rw [partial_eq (by decide : 0 < 2),partial_eq hh]
  apply Finset.prod_le_prod
  · intro p hp
    have ht := prime_two (mem_primes.mp hp).2
    have ha : (0:ℝ) < p-1 := by linarith
    have hb : 1 ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
    unfold u localWeight
    split_ifs <;> field_simp <;> nlinarith
  intro p hp
  have ht := prime_two (mem_primes.mp hp).2
  have ha : (0:ℝ) < p-1 := by linarith
  have hd : p ∣ 2 → p ∣ h := fun h2 => dvd_trans h2 (even_iff_two_dvd.mp he)
  unfold u localWeight
  by_cases h2 : p ∣ 2
  · rw [if_pos h2,if_pos (hd h2)]
  rw [if_neg h2]
  split_ifs
  · field_simp; linarith
  exact le_rfl

end TupleTransfer.MeanSquare
