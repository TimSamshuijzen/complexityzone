import TupleTransfer.FirstHits

/-!
# An individual upper bound at the prime of deletion

Use just the residue belonging to the specified offset. Summing
over all offsets first would introduce a factor of the dimension.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem hit_ceiling_at (s : Segment H x u y K) (hi : i ∈ stages u y) (h : ℕ) :
    (trial i:ℝ) * (hits H x i h).card ≤ K * expectedStarts H x (prm i) := by
  let c := -(h : ZMod (trial i))
  have he : (hits H x i h).card ≤ classCount H i (trial i) c (x+1) := by
    refine card_le_card fun m hm => ?_
    obtain ⟨hl,hg,hd⟩ := mem_hits.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr hl),eq_neg_of_add_eq_zero_left ?_,hg⟩
    rw [← Nat.cast_add,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact hd
  have hh := (Nat.cast_le (α := ℝ) |>.mpr he).trans
    (s.classes i (mem_Ico.mp hi).1 x (s.primes hi).2 c)
  have hp : (0:ℝ) < trial i := Nat.cast_pos.mpr (prm_pos _)
  refine (mul_le_mul_of_nonneg_left hh hp.le).trans_eq ?_
  unfold trial expectedStarts at *
  push_cast
  field_simp

theorem hit_ceiling (s : Segment H x u y K) (hi : i ∈ stages u y) (h : ℕ) :
    (trial i:ℝ) * (hits H x i h).card ≤ K * expectedStarts H x u := by
  have hr : dens H i ≤ rho H u := by
    rw [← dens_cut H u]
    exact rho_antitone H (prm_strictMono.monotone (mem_Ico.mp hi).1)
  exact (hit_ceiling_at s hi h).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr (by positivity)) s.kp.le)

end
end TupleTransfer.Lower.Collision
