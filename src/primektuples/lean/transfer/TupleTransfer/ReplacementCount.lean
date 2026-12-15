import TupleTransfer.MixedPartners

/-!
# Most earlier starts are possible replacements up to an additive error

For each deleted n, a previous start m fails the coprimality test
only in a union of residue classes modulo prime factors of n+g.
This accounts also for every start that dies at the current prime.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

open scoped Classical

def multiples (x q t : ℕ) := (range (x+1)).filter (fun m => q ∣ m+t)

theorem multiple_count (hu : 2 ≤ u) (hq : u ≤ q)
    (hb : ((x:ℝ)+1)/u ≤ B) (hB : 1 ≤ B) (t : ℕ) :
    ((multiples x q t).card:ℝ) ≤ 2*B := by
  have hp : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have he := spaced_count (s := multiples x q t) (x := x) (by omega : 0 < q)
    (fun _ hm => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hm).1))
    (fun _ hm _ hn => same_class (mem_filter.mp hm).2 (mem_filter.mp hn).2)
  have hl := (div_le_div_of_nonneg_left (Nat.cast_nonneg x) hp (Nat.cast_le.mpr hq)).trans
    ((div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans hb)
  linarith

def forbidden (H : Finset ℕ) (x n : ℕ) :=
  H.biUnion fun g => (n+g).primeFactors.biUnion fun q => H.biUnion fun t => multiples x q t

theorem forbidden_count (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) (hB : 1 ≤ B) (hn : n ∈ hits H x i h) :
    ((forbidden H x n).card:ℝ) ≤ 2 * (H.card:ℝ)^2 * factorLimit x u * B := by
  have hp := zero_le_one.trans hB
  have he (g : ℕ) (hg : g ∈ H) :
      (((n+g).primeFactors.biUnion fun q => H.biUnion fun t => multiples x q t).card:ℝ) ≤
        factorLimit x u * (H.card * (2 * B)) := by
    refine (union_bound ?_).trans (mul_le_mul_of_nonneg_right
      (divisor_count s hi hu hn hg (dvd_refl _)) (by positivity))
    intro q hq
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hh := (s.primes hi).1.le.trans (before_prime hn hg hq hd)
    exact union_bound (fun t _ => multiple_count hu hh hb hB t)
  exact (union_bound he).trans_eq (by ring)

def shortWindow (n : ℕ) (B : ℝ) :=
  (range (⌊B⌋₊+1)) ∪ Icc (n-⌊B⌋₊) (n+⌊B⌋₊)

theorem short_count (n : ℕ) (hB : 1 ≤ B) : ((shortWindow n B).card:ℝ) ≤ 5*B := by
  have hh : (shortWindow n B).card ≤ 3 * ⌊B⌋₊ + 2 := by
    refine (card_union_le _ _).trans ?_
    rw [card_range,Nat.card_Icc]
    omega
  have he := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at he
  linarith [Nat.floor_le (zero_le_one.trans hB)]

theorem replacement_lower (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) (hn : n ∈ hits H x i h) :
    alive H x i - overhead H x u * B ≤ (replacements H x i n B).card := by
  have he := hu.trans_lt (s.primes hi).1
  have hB : 1 ≤ B := (show (1:ℝ) ≤ trial i by exact_mod_cast (prm_pos (i+1))).trans
    (buffer_prime s hi hu hb)
  have hh : sifted H (prm i) x ⊆ replacements H x i n B ∪ (shortWindow n B ∪ forbidden H x n) := by
    intro m hm
    by_cases hw : m ∈ shortWindow n B
    · exact mem_union_right _ (mem_union_left _ hw)
    by_cases hc : coprimeTuples H n m
    · simp only [shortWindow,mem_union,mem_range,mem_Icc] at hw
      exact mem_union_left _ (mem_filter.mpr ⟨hm,by omega,by omega,hc⟩)
    unfold coprimeTuples at hc
    push_neg at hc
    obtain ⟨g,hg,t,ht,hd⟩ := hc
    obtain ⟨q,hq,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hd
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr
      ⟨q,Nat.mem_primeFactors.mpr ⟨hq,h₁,(member_pos hn hg he).ne'⟩,
      mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨(mem_filter.mp hm).1,h₂⟩⟩⟩⟩))
  have hl := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hv := Nat.cast_le (α := ℝ) |>.mpr hl
  push_cast at hv
  unfold alive roughCount overhead
  linarith only [hv,short_count n hB,forbidden_count s hi hu hb hB hn,hB]

end
end TupleTransfer.Lower.Collision
