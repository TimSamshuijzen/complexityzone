import TupleTransfer.EarlyConcentration

/-!
# Excess above twice the current mean

Only the positive part of the aggregate over all forbidden residues
is needed. It is bounded by the sum of the individual positive parts.
Count a residue only once, including at the small primes.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

def netExcess (H : Finset ℕ) (x i : ℕ) :=
  max 0 (deleted H x i - 2 * freq H i * alive H x i)

def residueExcess (H : Finset ℕ) (x i : ℕ) :=
  ∑ c ∈ H.image (fun h : ℕ => -(h : ZMod (trial i))),
    max 0 ((classCount H i (trial i) c (x+1):ℝ) - 2 * alive H x i / trial i)

theorem excess_le_residues (H : Finset ℕ) (x i : ℕ) :
    netExcess H x i ≤ residueExcess H x i := by
  let q := trial i
  let F := H.image (fun h : ℕ => -(h : ZMod q))
  let T (c : ZMod q) := (range (x+1)).filter fun n : ℕ =>
    (n : ZMod q) = c ∧ Candidate (primorial (prm i)) H n
  have hs : sifted H (prm i) x \ sifted H (trial i) x ⊆ F.biUnion T := by
    rw [first_partition]
    intro n hn
    obtain ⟨h,hh,hn⟩ := mem_biUnion.mp hn
    obtain ⟨hm,hc,hd⟩ := mem_hits.mp hn
    refine mem_biUnion.mpr ⟨-(h : ZMod q),mem_image_of_mem _ hh,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr hm),eq_neg_of_add_eq_zero_left ?_,hc⟩⟩
    rwa [← Nat.cast_add,ZMod.natCast_zmod_eq_zero_iff_dvd]
  have he := congrArg (Nat.cast : ℕ → ℝ)
    (card_sdiff_add_card_eq_card (sifted_anti H x (prm_lt_succ i).le))
  rw [Nat.cast_add] at he
  have hd : deleted H x i ≤ ∑ c ∈ F, (classCount H i q c (x+1):ℝ) := by
    rw [deleted,alive,alive,roughCount,roughCount,← he,add_sub_cancel_right,← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
  refine max_le (sum_nonneg (fun _ _ => le_max_left _ _)) ?_
  refine le_trans ?_ (sum_le_sum (s := F) fun c _ => le_max_right (0:ℝ)
    ((classCount H i q c (x+1):ℝ) - 2 * alive H x i / q))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,
    show F.card = nu H q from forbidden_card (prm_pos (i+1)) H]
  exact sub_le_sub hd (by unfold freq q trial; exact le_of_eq (by ring))

theorem balanced_excess (hb : balancedAt H x i) : residueExcess H x i = 0 := by
  apply sum_eq_zero
  intro c _
  rw [max_eq_left_iff,sub_nonpos,le_div_iff₀ (Nat.cast_pos.mpr (prm_pos _)),mul_comm]
  exact (hb c).trans (mul_le_mul_of_nonneg_right (by norm_num) (alive_nn _ _ _))

theorem early_excess (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ i, trial i ≤ earlyCut x →
      residueExcess H x i = 0 ∧ netExcess H x i = 0 := by
  filter_upwards [pair_concentration ha hk] with x hx
  intro i hi
  have he := balanced_excess (hx i hi)
  exact ⟨he,le_antisymm ((excess_le_residues H x i).trans_eq he) (le_max_left _ _)⟩

end
end TupleTransfer.Lower.Collision
