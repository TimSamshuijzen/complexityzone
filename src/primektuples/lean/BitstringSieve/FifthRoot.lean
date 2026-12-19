import BitstringSieve.SimultaneousFactors

/-!
Finite part of FIFTH_ROOT.md. Factor lists retain multiplicities.
The real inequalities use the limiting weights u/6. The sieve estimates,
including the errors in replacing the weights, are separate analytic inputs.
-/

namespace BitstringSieve.FifthRoot
noncomputable section

open SimultaneousFactors

theorem product_bound {z : ℕ} (l : List ℕ) (h : ∀ a ∈ l, z ≤ a) :
    z ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Use the first integer z strictly above the real fifth root of X. -/
theorem four_factors {n X z : ℕ} (hn : 1 < n) (hx : n ≤ X)
    (hz : X < z^5) (hr : z ≤ n.minFac) :
    n.primeFactorsList.length ≤ 4 ∧
    (n.primeFactorsList.length = 4 → n.minFac ^ 4 ≤ X) := by
  have hp := Nat.minFac_prime (ne_of_gt hn)
  have he : n.minFac ^ n.primeFactorsList.length ≤ X := by
    refine (product_bound n.primeFactorsList ?_).trans ?_
    · intro p h
      obtain ⟨hl, hd⟩ := (Nat.mem_primeFactorsList (by omega : n ≠ 0)).mp h
      exact Nat.minFac_le_of_dvd hl.one_lt hd
    · rwa [Nat.prod_primeFactorsList (by omega : n ≠ 0)]
  constructor
  · by_contra! h
    have hg : z^5 ≤ n.minFac^5 := Nat.pow_le_pow_left hr _
    exact (not_le_of_gt hz) (hg.trans ((Nat.pow_le_pow_right hp.pos h).trans he))
  · intro h
    rwa [h] at he

/-- A member with at least four factors has u ≥ 4. -/
theorem heavy_payment {u v : ℝ} (hu : 4 ≤ u) (hv : 2 ≤ v) :
    (max (u-4) 0 + max (v-4) 0)/6 ≤ u/6 + v/6 - 1 := by
  rw [max_eq_left (by linarith : 0 ≤ u-4)]
  rcases le_total (v-4) 0 with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- A pair of primes is counted once in the prime marginal. A mixed pair
contributes half a prime and half the signed composite weight. -/
theorem marginal (a b : Bool) (u v : ℝ) :
    single a b u v - double a b u v + (if !a && !b then 1 else 0) =
      moment (!a) (!b) 1 1 - moment a b (2*u-1) (2*v-1) := by
  cases a <;> cases b <;> simp [single, double, moment] <;> ring

/-- P, S, Q are prime, short (two or three factors), four-factor
marginals. Mixed counts ps, pq, sq count both orientations together. -/
theorem short_pairs {P S Q pp ps pq ss sq qq : ℝ}
    (hp : P = pp + (ps+pq)/2) (hs : S = ss + (ps+sq)/2)
    (hq : Q = qq + (pq+sq)/2) (hpq : 0 ≤ pq) (hqq : 0 ≤ qq) :
    ss = S-P-Q+pp+pq+qq ∧ S-P-Q+pp ≤ ss := by
  constructor <;> linarith

theorem counts {P S Q pp ss e : ℝ}
    (h : S-P-Q+pp ≤ ss)
    (hp : P ≤ 3.26721+e) (hs : 2.34734*1.7923778-e ≤ S)
    (hq : Q ≤ 3.26721*0.0148918+e) :
    0.8914+pp-3*e ≤ ss := by linarith

/-- Opposite endpoints for the two signs of the composite moment. -/
theorem comparison {U D twins P pos neg e : ℝ}
    (h : U-D+twins = P+neg-pos)
    (hp : 2.34734-e ≤ P) (hp' : P ≤ 3.26721+e)
    (hn : 2.34734*0.1287631-e ≤ neg) (hn' : neg ≤ 3.26721*0.1287665+e)
    (ha : 2.34734*0.3743141-e ≤ pos) (ha' : pos ≤ 3.26721*0.3743220+e) :
    1.4266-3*e ≤ U-D+twins ∧ U-D+twins ≤ 2.8093+3*e := by
  constructor <;> linarith

theorem short_test {U D Us Ds twins e : ℝ}
    (h : 1.4266-e ≤ U-D+twins) (hu : U ≤ Us+0.02078+e)
    (hd : Ds ≤ D+e) (ht : Us-Ds ≤ 1.405+e) :
    0.00082-4*e ≤ twins := by linarith

/-- Diagnostic only. The first three bounds require stronger distribution. -/
theorem diagnostic {U D twins P pos neg e : ℝ}
    (hp : 2.77415-e ≤ P) (hn : 2.77415*0.1287631-e ≤ neg)
    (ha : pos ≤ 2.84106*0.3743220+e) (h : U-D+twins = P+neg-pos)
    (ht : U-D ≤ 1.0535+e) :
    1.0143-4*e ≤ twins := by linarith

end
end BitstringSieve.FifthRoot
