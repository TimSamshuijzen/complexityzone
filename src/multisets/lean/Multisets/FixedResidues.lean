import Multisets.PrimeProgressions
import Multisets.Obstruction
import Multisets.FixedInterval

/-!
# Avoiding a fixed finite set of residue classes

To insert a prime p, count the removed terms using the same sieve
with the progression modulus increased from q to qp. Taking q = 1
at the end gives the product in the research note.
-/

open Filter Topology Finset

namespace Multisets

private noncomputable def kept (S : Finset ℕ) (q r : ℕ) :=
  (survivors r S).filter (fun t => q ∣ t-2)

private theorem kept_empty (q r : ℕ) :
    kept ∅ q r = classPrimes (q := q) (↑(2:ℕ)) (rowPrime r) := by
  ext t
  rw [kept,survivors,classPrimes,primesTo_row]
  simp only [mem_filter,Finset.not_mem_empty,false_implies,implies_true,and_true]
  apply and_congr_right
  intro ht
  rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (mem_rowPrimes.mp ht).1.two_le]

private theorem kept_step {p q : ℕ} (h : q.Coprime p) (S : Finset ℕ) (r : ℕ) :
    (kept (insert p S) q r).card + (kept S (q*p) r).card = (kept S q r).card := by
  have he : kept (insert p S) q r = (kept S q r).filter (fun t => ¬ p ∣ t-2) := by
    ext t
    simp only [kept,survivors,mem_filter,forall_mem_insert]
    tauto
  have he' : kept S (q*p) r = (kept S q r).filter (fun t => p ∣ t-2) := by
    ext t
    simp only [kept,mem_filter,and_assoc]
    exact and_congr_right (fun _ => ⟨fun hd =>
      ⟨dvd_trans (dvd_mul_right _ _) hd,dvd_trans (dvd_mul_left _ _) hd⟩,
      fun hd => h.mul_dvd_of_dvd_of_dvd hd.1 hd.2⟩)
  rw [he,he',add_comm]
  exact filter_card_add_filter_neg_card_eq_card (fun t => p ∣ t-2)

private theorem kept_limit (S : Finset ℕ) (hs : OddModuli S) (q : ℕ)
    (hq : 0 < q) (h2 : Nat.Coprime 2 q) (hc : ∀ p ∈ S, q.Coprime p) :
    Tendsto (fun r => ((kept S q r).card:ℝ) / r) atTop
      (𝓝 (avoidance S / (q.totient:ℝ))) := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    haveI : NeZero q := ⟨hq.ne'⟩
    simpa only [kept_empty,avoidance,prod_empty,one_div] using
      progression_fraction ((ZMod.isUnit_iff_coprime 2 q).mpr h2)
  | @insert p S hp ih =>
    obtain ⟨pp,hp3⟩ := hs p (mem_insert_self _ _)
    have hqp := hc p (mem_insert_self _ _)
    have hs' : OddModuli S := fun t ht => hs t (mem_insert_of_mem ht)
    have hc' (t) (ht : t ∈ S) := hc t (mem_insert_of_mem ht)
    have hf := ih hs' q hq h2 hc'
    have h2p := Nat.coprime_two_left.mpr (pp.odd_of_ne_two (by omega))
    have hg := ih hs' (q*p) (Nat.mul_pos hq pp.pos) (h2.mul_right h2p) (by
      intro t ht
      have htp := (Nat.coprime_primes (hs' t ht).1 pp).mpr
        (show t ≠ p from fun he => hp (he ▸ ht))
      exact ((hc' t ht).symm.mul_right htp).symm)
    have he : avoidance S / (q.totient:ℝ) - avoidance S / ((q*p).totient:ℝ) =
        avoidance (insert p S) / (q.totient:ℝ) := by
      rw [Nat.totient_mul hqp, Nat.totient_prime pp, Nat.cast_mul,
        Nat.cast_sub pp.one_lt.le, Nat.cast_one, avoidance, avoidance, prod_insert hp]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, one_div]
      ring
    have hl := hf.sub hg
    rw [he] at hl
    refine hl.congr fun r => ?_
    rw [← kept_step hqp S r, Nat.cast_add, add_div, add_sub_cancel_right]

/-- Every factor of the fixed-modulus sieve density is now proved. -/
theorem fixedResidues : FixedResidues := by
  intro S hs
  have h := kept_limit S hs 1 one_pos (by decide) (fun _ _ => Nat.coprime_one_left _)
  simpa [kept] using h

/-- An unconditional zero relative density for upper twin primes. -/
theorem sparseTwins : SparseTwins := sparseTwins_of_residues fixedResidues

/-- The diagonal fraction missing distance one has exponential rate zero. -/
theorem zeroFraction_log_limit :
    Tendsto (fun r => Real.log (zeroFraction r) / r) atTop (𝓝 0) := by
  have hl := (missOne_log_limit sparseTwins).sub cell_log_limit
  rw [sub_self] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  have ho : 0 < (missOne r).card :=
    (missBoth_pos hr).trans_le (card_le_card inter_subset_left)
  have hc : 0 < (cell r r).card := ho.trans_le (card_le_card (filter_subset _ _))
  change _ = Real.log (((missOne r).card:ℝ) / (cell r r).card) / r
  rw [Real.log_div (Nat.cast_ne_zero.mpr ho.ne') (Nat.cast_ne_zero.mpr hc.ne'),sub_div]

end Multisets
