import TupleTransfer.FactorCount

/-!
# All extra shared divisors together

Control the excluded partners uniformly in the chosen first start.
The sieve cost later telescopes, so this estimate need not assume a
lower bound on the final population.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

open scoped Classical

def entangled (H : Finset ℕ) (x i h n : ℕ) :=
  (hits H x i h).filter (fun m => ¬ independent H (trial i) h n m)

def block (H : Finset ℕ) (x i h n g : ℕ) :=
  (reduced (trial i) h n g).primeFactors.biUnion
    (fun q => H.biUnion (fun t => factorHits H x i h t q))

theorem entangled_sub (hn : n ∈ hits H x i h) (hp : 2 < trial i) :
    entangled H x i h n ⊆ H.biUnion (block H x i h n) := by
  intro m hm
  obtain ⟨hm,he⟩ := mem_filter.mp hm
  unfold independent at he
  push_neg at he
  obtain ⟨g,hg,t,ht,hc⟩ := he
  obtain ⟨q,hq,hn',hm'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨q,
    Nat.mem_primeFactors.mpr ⟨hq,hn',(reduced_pos hn hg hp).ne'⟩,
    mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hm,hm'⟩⟩⟩⟩

theorem union_bound {S : Finset ℕ} {F : ℕ → Finset ℕ} {c : ℝ}
    (h : ∀ a ∈ S, ((F a).card:ℝ) ≤ c) : ((S.biUnion F).card:ℝ) ≤ S.card * c := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem block_bound (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) (hh : h ∈ H) (hg : g ∈ H)
    (hn : n ∈ hits H x i h) :
    ((block H x i h n g).card:ℝ) ≤ factorLimit x u * (H.card * (2 * B / trial i)) := by
  have hp := (s.primes hi).1
  have ht := buffer_prime s hi hu hb
  have hB := (Nat.cast_nonneg _).trans ht
  refine (union_bound ?_).trans (mul_le_mul_of_nonneg_right
    (factor_count s hi hu hn hg) (by positivity))
  intro q hq
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have he := hp.le.trans (before_prime hn hg hq (hd.trans (reduced_dvd g (mem_hits.mp hn).2.2)))
  exact union_bound (fun t ht => factor_hits_le s hi hu hb hh ht hq he)

theorem shared_bound (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) (hh : h ∈ H) (hn : n ∈ hits H x i h) :
    (trial i:ℝ) * (entangled H x i h n).card ≤ 2 * (H.card:ℝ)^2 * factorLimit x u * B := by
  have he := entangled_sub hn (hu.trans_lt (s.primes hi).1)
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card he)
  have hh' := hc.trans (union_bound (fun _ hg => block_bound s hi hu hb hh hg hn))
  refine (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)).trans_eq ?_
  have hp : (0:ℝ) < trial i := Nat.cast_pos.mpr (prm_pos _)
  field_simp
  ring

end
end TupleTransfer.Lower.Collision
