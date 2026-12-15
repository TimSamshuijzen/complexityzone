import TupleTransfer.ClassLength
import TupleTransfer.PartnerTest
import TupleTransfer.WindowScale

/-!
# An unconditional upper bound on the starts with no witness

An exceptional class can occur only when the population BEFORE
the deletion is small. This avoids a correction for the last jump.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

open scoped Classical

theorem excess_le_hits (H : Finset ℕ) (x i h : ℕ) (B T : ℝ) :
    excess H x i h B T ≤ (hits H x i h).card := by
  unfold excess
  split
  · exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  exact Nat.cast_nonneg _

theorem excess_forces (acc : Accurate H x u y B E) (hi : i ∈ stages u y)
    (hh : h ∈ H) (ht : 0 ≤ T) (he : 0 < excess H x i h B T) :
    T * (alive H x i + B - E) < (trial i:ℝ) * (hits H x i h).card := by
  unfold excess at he
  split at he
  · rename_i hbad
    obtain ⟨n,hn⟩ := card_pos.mp (Nat.cast_pos.mp he)
    have hr := acc.mixed i hi h hh n (mem_filter.mp hn).1
    have hc : ((partners H x i h n B).card:ℝ) ≤ (hits H x i h).card :=
      Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [hr] :
      alive H x i + B - E ≤ (replacements H x i n B).card + B) ht)
      ((hbad n hn).trans_le (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)))
  exact (lt_irrefl _ he).elim

theorem charged_before (hr : rowBound H x u y c) (acc : Accurate H x u y B E)
    (hi : i ∈ stages u y) (ht : 0 < T) (he : 0 < charged H x i B T) :
    alive H x i < c * expectedStarts H x u / T - (B-E) := by
  have hx : ∃ h ∈ H, 0 < excess H x i h B T := by
    by_contra! h
    exact (not_le.mpr he) (sum_nonpos h)
  obtain ⟨h,hh,hg⟩ := hx
  have hc := (excess_forces acc hi hh ht.le hg).trans_le (hr i hi h)
  rw [lt_sub_iff_add_lt,lt_div_iff₀ ht]
  linarith only [hc]

theorem tail_with_rows (s : Segment H x u y K) (hr : rowBound H x u y c)
    (acc : Accurate H x u y B E) (ht : 0 < T) :
    exceptions H x u y B T ≤
      max 0 (c * expectedStarts H x u / T - (B-E) - roughCount H y x) := by
  let V := c * expectedStarts H x u / T - (B-E)
  have hc (i : ℕ) (hi : i ∈ stages u y) :
      charged H x i B T ≤ min (alive H x i) V - min (alive H x (i+1)) V := by
    have hm := alive_anti H x (Nat.le_succ i)
    rcases (charged_nn H x i B T).eq_or_lt with hz|hp
    · rw [← hz]
      exact sub_nonneg.mpr (min_le_min_right _ hm)
    have hl := charged_before hr acc hi ht hp
    rw [min_eq_left hl.le,min_eq_left (hm.trans hl.le)]
    change _ ≤ deleted H x i
    rw [← hits_total (s.start.trans (s.primes hi).1) x]
    exact sum_le_sum fun h _ => excess_le_hits H x i h B T
  refine (sum_le_sum hc).trans ?_
  rw [stages,Depth.telescope (fun i => min (alive H x i) V) (cutoff_mono s.order),
    alive_cut,alive_cut]
  rcases le_total (roughCount H y x) V with hv|hv
  · rw [min_eq_left hv]
    exact le_max_of_le_right (sub_le_sub_right (min_le_right _ _) _)
  rw [min_eq_right hv]
  exact le_max_of_le_left (sub_nonpos.mpr (min_le_right _ _))

theorem near_tail_ceiling (s : Start H z α K d) (hδ : 0 < δ) :
    ∀ᶠ x in atTop, ∀ T : ℝ, 0 < T →
      exceptions H x (z x) (nearRoot x) (nearBuffer H z x) T ≤
        max 0 (K * expectedStarts H x (z x) / T -
          (1-δ) * nearBuffer H z x - roughCount H (nearRoot x) x) := by
  filter_upwards [s.segments,precision_eventually s hδ] with x seg acc
  intro T ht
  rw [sub_mul,one_mul]
  exact tail_with_rows seg (fun _ hi h => hit_ceiling seg hi h) acc ht


end
end TupleTransfer.Lower.Collision
