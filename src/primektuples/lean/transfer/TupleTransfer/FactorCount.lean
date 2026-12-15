import TupleTransfer.ExtraFactor

/-!
# Counting partners with a second shared prime

For fixed n, each factor q of a reduced member is at least p.
The partners sharing q in a specified member occupy a single
class modulo p q. Their number is bounded without a sieve estimate.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

def factorLimit (x u : ℕ) := log (2*((x:ℝ)+1)) / log u

theorem limit_nn (x u : ℕ) (hu : 1 < u) : 0 ≤ factorLimit x u :=
  div_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x]))
    (log_nonneg (by exact_mod_cast hu.le))

theorem divisor_count (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hn : n ∈ hits H x i h) (hg : g ∈ H)
    {r : ℕ} (hdiv : r ∣ n+g) :
    (r.primeFactors.card:ℝ) ≤ factorLimit x u := by
  have he := (s.primes hi).1
  have hr := Nat.pos_of_dvd_of_pos hdiv (member_pos hn hg (hu.trans_lt he))
  have hl (q : ℕ) (hq : q ∈ r.primeFactors) : u ≤ q := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact he.le.trans (before_prime hn hg hp (hd.trans hdiv))
  have hb : u ^ r.primeFactors.card ≤ r := by
    rw [← prod_const]
    exact (prod_le_prod' hl).trans (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r))
  have hh : r ≤ n+g := Nat.le_of_dvd (member_pos hn hg (hu.trans_lt he)) hdiv
  have hx : u ≤ x := he.le.trans ((s.primes hi).2.trans (show x.sqrt ≤ x by nlinarith [Nat.sqrt_le x]))
  have ht := hb.trans (hh.trans (Nat.add_le_add (mem_hits.mp hn).1
    ((le_width hg).trans (s.start.le.trans hx))))
  have hp : (1:ℝ) < u := by exact_mod_cast (show 1 < u from hu)
  have hv : (u:ℝ)^r.primeFactors.card ≤ 2*((x:ℝ)+1) := by
    have hh' : (u:ℝ)^r.primeFactors.card ≤ (x:ℝ)+x := by exact_mod_cast ht
    linarith
  have hw := log_le_log (pow_pos (zero_lt_one.trans hp) _) hv
  rw [log_pow] at hw
  exact (le_div_iff₀ (log_pos hp)).mpr hw

theorem factor_count (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hn : n ∈ hits H x i h) (hg : g ∈ H) :
    ((reduced (trial i) h n g).primeFactors.card:ℝ) ≤ factorLimit x u :=
  divisor_count s hi hu hn hg (reduced_dvd g (mem_hits.mp hn).2.2)

def factorHits (H : Finset ℕ) (x i h t q : ℕ) :=
  (hits H x i h).filter (fun m => q ∣ reduced (trial i) h m t)

theorem buffer_prime (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) : (trial i:ℝ) ≤ B := by
  have he := s.primes hi
  have hs : trial i * u ≤ x :=
    (Nat.mul_le_mul he.2 (he.1.le.trans he.2)).trans (Nat.sqrt_le x)
  exact le_trans ((le_div_iff₀ (by exact_mod_cast (by omega : 0 < u) : (0:ℝ) < u)).mpr
    ((show (trial i:ℝ)*u ≤ x by exact_mod_cast hs).trans (le_add_of_nonneg_right zero_le_one))) hb

theorem factor_hits_le (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) (hh : h ∈ H) (hg : g ∈ H)
    (hq : q.Prime) (hq' : u ≤ q) :
    ((factorHits H x i h g q).card:ℝ) ≤ 2 * B / trial i := by
  have hp : (0:ℝ) < trial i := Nat.cast_pos.mpr (prm_pos _)
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hu₀ : (0:ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have he := buffer_prime s hi hu hb
  refine (spaced_count (s := factorHits H x i h g q) (Nat.mul_pos (prm_pos _) hq.pos)
    (x := x) (fun _ hn => (mem_hits.mp (mem_filter.mp hn).1).1)
    (fun _ hn _ hm => extra_class (s.start.trans (s.primes hi).1) hh hg
      (mem_filter.mp hn).1 (mem_filter.mp hm).1 hq
      (mem_filter.mp hn).2 (mem_filter.mp hm).2)).trans ?_
  have hv : (x:ℝ) / q ≤ B := (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hu₀
    (Nat.cast_le.mpr hq')).trans ((div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hu₀.le).trans hb)
  rw [Nat.cast_mul,mul_comm (trial i:ℝ),← div_div,le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

end
end TupleTransfer.Lower.Collision
