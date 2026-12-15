import TupleTransfer.PairRecovery
import TupleTransfer.SieveMoments

/-!
# Conditioning on two obstructing primes

Choose u ≤ v ≤ y. One prime belongs to (u,v], the other to (u,y].
Count additional hits only in (u,v]. This avoids every intersection
with two primes above v. All observations use the same sifted set.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

def conditioned (H : Finset ℕ) (x u v y : ℕ) :=
  credits (sifted H u x) (stages u v) (stages u y)
    (obstructions H u v) (obstructions H u y)

theorem obs_subset (hv : v ≤ y) (n : ℕ) :
    obstructions H u v n ⊆ obstructions H u y n :=
  filter_subset_filter _ (Ico_subset_Ico le_rfl (cutoff_mono hv))

theorem first_total (H : Finset ℕ) (x u y : ℕ) :
    hitMoment H x u y 1 = hitTotal (sifted H u x) (obstructions H u y) := by
  simp [hitMoment,hitTotal]

theorem conditioned_sieve (H : Finset ℕ) (x : ℕ) (hu : u ≤ v) (hv : v ≤ y) :
    roughCount H u x - hitMoment H x u y 1 + conditioned H x u v y ≤ roughCount H y x := by
  have hh : (sifted H u x).filter (fun n => obstructions H u y n = ∅) = sifted H y x := by
    ext n
    rw [mem_filter]
    exact ⟨fun h => (no_obstruction h.1).mp h.2, fun hn => by
      have he := sifted_anti H x (hu.trans hv) hn
      exact ⟨he,(no_obstruction he).mpr hn⟩⟩
  rw [first_total,roughCount,roughCount,← hh]
  exact recovery_bound (fun _ => filter_subset _ _) (fun _ => filter_subset _ _)
    (fun n => obs_subset hv n) _

/-- Sums of early counts are counts of triple intersections, with the
two already specified trials contributing their own indicators. -/
theorem conditional_thirds (hu : ∀ n, U n ⊆ I) (h : ∀ n, U n = V n ∩ I)
    (S : Finset ℕ) (i j : ℕ) (hi : i ∈ I) (hj : j ≠ i) :
    let C := twoHits S U V i j
    hitTotal C U = C.card * (1 + if j ∈ I then (1:ℝ) else 0) +
      ∑ r ∈ (I.erase i).erase j, ((C.filter fun n => r ∈ U n).card:ℝ) := by
  intro C
  have he (n : ℕ) (hn : n ∈ C) :
      ((U n).card:ℝ) = (1 + if j ∈ I then (1:ℝ) else 0) +
        ∑ r ∈ (I.erase i).erase j, if r ∈ U n then (1:ℝ) else 0 := by
    obtain ⟨ha,hb⟩ := (mem_filter.mp hn).2
    have hc : (I.filter (· ∈ U n)) = U n := by
      ext r
      exact mem_filter.trans (and_iff_right_of_imp fun hr => hu n hr)
    have hd := sum_erase_add I (fun r => if r ∈ U n then (1:ℝ) else 0) hi
    dsimp only at hd
    rw [if_pos ha,← sum_filter (s := I),hc,sum_const,nsmul_eq_mul,mul_one] at hd
    by_cases hj' : j ∈ I
    · have h₁ := sum_erase_add (I.erase i) (fun r => if r ∈ U n then (1:ℝ) else 0)
        (mem_erase.mpr ⟨hj,hj'⟩)
      have h₂ : j ∈ U n := by rw [h]; exact mem_inter.mpr ⟨hb,hj'⟩
      dsimp only at h₁
      rw [if_pos h₂] at h₁
      rw [if_pos hj']
      linarith only [hd,h₁]
    rw [if_neg hj',erase_eq_of_not_mem (fun hj'' => hj' (mem_of_mem_erase hj''))]
    linarith only [hd]
  rw [hitTotal,sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem obs_inter (H : Finset ℕ) (u : ℕ) (hv : v ≤ y) (n : ℕ) :
    obstructions H u v n = obstructions H u y n ∩ stages u v := by
  ext i
  rw [mem_inter]
  exact ⟨fun h => ⟨obs_subset hv n h,(mem_filter.mp h).1⟩,
    fun h => mem_filter.mpr ⟨h.2,(mem_filter.mp h.1).2⟩⟩

end
end TupleTransfer.Lower.Collision
