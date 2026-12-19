import TupleTransfer.RichertCount

/-!
# Infinitely many pairs of squarefree products of at most three primes

At a squarefree member the sum of the untruncated Richert weights is
3 Ω / 8 - log(m)/log(x). Discarding negative weights only increases it.
-/

open Filter Topology Finset BitstringSieve Real
open scoped Classical

namespace TupleTransfer.Lower.Richert
open Collision
noncomputable section

variable {H : Finset ℕ} {x h n m : ℕ}

theorem charge_nn (hx : 1 < x) (m : ℕ) : 0 ≤ charge x m (trials x) :=
  Weights.charge_nn hx m

theorem four_cost (hx : 1 < x) (hm : 1 < m) (hs : Squarefree m)
    (hc : Nat.Coprime m (primorial (base x))) (hlog : log m / log x ≤ 1.01)
    (hf : 4 ≤ m.primeFactorsList.length) : 0.49 ≤ charge x m (trials x) :=
  Weights.member_cost (r := 3) (ε := 0.01) (β := 3/8) hx hm hs hc (by linarith)
    (by norm_num) (by norm_num) hf

def good (H : Finset ℕ) (x : ℕ) :=
  (sifted H (base x) x).filter fun n =>
    2 ≤ n ∧ ∀ h ∈ H, Squarefree (n+h) ∧ (n+h).primeFactorsList.length ≤ 3

theorem count (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, 1/100 * expectedStarts H x (base x) ≤ ((good H x).card:ℝ)+2 := by
  exact Weights.count (r := 3) (α := 1/8) (β := 3/8) (ε := 0.01) (δ := 1/100)
    (t := 0.49) (s := 99/100) (f := 23/100) (d := 1/100) ha
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hk]; norm_num) (supply ha hk) (cost ha hk)

theorem infinitelyMany_three_factors (ha : Admissible H) (hk : H.card = 2) :
    ∀ B : ℕ, ∃ n ≥ B, ∀ h ∈ H, 1 < n+h ∧ Squarefree (n+h) ∧
      (n+h).primeFactorsList.length ≤ 3 := by
  intro B
  obtain ⟨x,n,hn,hb⟩ := exists_large_start (S := good H) ha base_depth
    (by norm_num) (by norm_num : (0:ℝ) < 1/100) (count ha hk) B
  obtain ⟨_,hn',hh⟩ := mem_filter.mp hn
  exact ⟨n,hb,fun i hi => ⟨by omega,hh i hi⟩⟩

end
end TupleTransfer.Lower.Richert
