import BitstringSieve.InverseProjection

/-!
Finite identities in LARGEST_PRIME.md. All sums are over actual residues.
The estimates for the distribution of sifted sequences are paper arguments.
-/

open Finset
namespace BitstringSieve.LargestPrime
open InverseProjection
noncomputable section

/-- All smaller selected primes can be summed before estimating the
term for q. The empty subset gives the term 1 on the left. -/
theorem sum_smaller (S : Finset ℕ) (m : ℕ) (ho : ∀ l ∈ S, 2 < l) :
    mean S * (∑ D ∈ S.powerset, ∏ l ∈ D, centered m l) =
      ∏ l ∈ S, pass m l := by
  rw [← expansion (Subset.refl S) ho]
  simp [projected, mean]

/-- At the largest prime q, after multiplication by the local density,
the centered term is the negative of a progression discrepancy. -/
theorem local_discrepancy (m q : ℕ) (hq : 2 < q) :
    density q * centered m q =
      1 / ((q : ℝ) - 1) - (1 - pass m q) := by
  have hp : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have he := local_factor m q hq
  have hd : density q = 1 - 1 / ((q : ℝ) - 1) := by
    unfold density
    field_simp [sub_ne_zero.mpr hp.ne']
    ring
  rw [mul_add, mul_one] at he
  linarith

/-- Inside K the residues are retained. The other primes U enter one
at a time in increasing order. Their sizes and number are unrestricted. -/
theorem ordered_loss {S K : Finset ℕ} (hK : K ⊆ S) (m : ℕ) :
    (∏ q ∈ S, pass m q) - projected S K m =
    (∏ l ∈ K, pass m l) * ∑ q ∈ S \ K,
      (pass m q - density q) * (∏ l ∈ S \ K with l < q, pass m l) *
        ∏ l ∈ S \ K with q < l, density l := by
  have h := prod_add_ordered (S \ K) density (fun q => pass m q - density q)
  simp only [add_sub_cancel] at h
  unfold projected mean
  rw [← prod_sdiff hK (f := pass m), h]
  ring

/-- The factor on the left is zero if any smaller prime hit m.
This expansion is over subsets of the *actual divisibility tests*. -/
theorem sieve_expansion (S : Finset ℕ) (m : ℕ) :
    (∏ l ∈ S, pass m l) =
      ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * ∏ l ∈ D, (1 - pass m l) := by
  have h := prod_one_add (f := fun l => (-1 : ℝ) * (1 - pass m l)) S
  simp only [prod_mul_distrib, prod_const,
    show ∀ l, (1 : ℝ) + -1 * (1 - pass m l) = pass m l from fun l => by ring] at h
  exact h

/-- Removing the principal terms in the two progression discrepancies,
where B and Q are the local unit counts and i,j the two hit indicators. -/
theorem remove_means {B Q : ℝ} (hB : B ≠ 0) (hQ : Q ≠ 0) (i j : ℝ) :
    (i - 1/B)/Q - (i*j - 1/(B*Q)) = i*(1/Q-j) := by
  field_simp
  ring

/-- Sum of the two oriented contributions. The Boolean variables mark
members hit after the retained cutoff. The joint survivor term remains
explicit, including in the case of two inactive members. -/
def charge (b : Bool) (w : ℝ) : ℝ := if b then w else 0

def survivor (a b : Bool) : ℝ := if a || b then 0 else 1

def score (a b : Bool) (w t : ℝ) : ℝ :=
  (if a || b then 1 else 0) - charge a w - charge b t

theorem pair_identity (a b : Bool) (w t : ℝ) :
    score a b w t + survivor a b =
    ((1 - 2*charge a w) + (1 - 2*charge b t))/2 := by
  cases a <;> cases b <;> simp [score, charge, survivor] <;> ring

theorem weighted_count {ι : Type*} (P : Finset ι) (a b : ι → Bool) (w t : ι → ℝ) :
    (∑ i ∈ P, score (a i) (b i) (w i) (t i)) + (∑ i ∈ P, survivor (a i) (b i)) =
    ((∑ i ∈ P, (1 - 2*charge (a i) (w i))) +
      (∑ i ∈ P, (1 - 2*charge (b i) (t i)))) / 2 := by
  rw [← sum_add_distrib, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun i _ => pair_identity _ _ _ _

/-- The two uses of Buchstab's identity have opposite signs. -/
theorem two_cuts {A B C l₁ l₂ lo hi u₁ u₂ v₁ v₂ : ℝ}
    (h₁ : B = A - l₁) (h₂ : l₁ = C - l₂)
    (hA : lo ≤ A ∧ A ≤ hi) (hC : u₁ ≤ C ∧ C ≤ u₂)
    (hl : v₁ ≤ l₂ ∧ l₂ ≤ v₂) :
    lo - u₂ + v₁ ≤ B ∧ B ≤ hi - u₁ + v₂ := by
  constructor <;> linarith

/-- An arithmetic check on the constants. P and N are positive and
negative masses with the sign removed, after the two orientations
have been averaged. The bounds themselves are analytic inputs. -/
theorem weighted_bounds {P N A B : ℝ}
    (ha : 1.1287 ≤ A ∧ A ≤ 1.1288) (hb : 0.8421 ≤ B ∧ B ≤ 0.8423)
    (hp : 3.175*A ≤ P ∧ P ≤ 3.533*A)
    (hn : 3.175*B ≤ N ∧ N ≤ 3.533*B) :
    0.6077 < P-N ∧ P-N < 1.3144 := by
  constructor <;> linarith

/-- A sufficient test at a single scale. No bound on R is assumed
elsewhere in the calculation. -/
theorem sufficient {R twins : ℝ} (hs : 0.6077 ≤ R + twins) (hr : R ≤ 0.607) :
    0.0007 ≤ twins := by linarith

end
end BitstringSieve.LargestPrime
