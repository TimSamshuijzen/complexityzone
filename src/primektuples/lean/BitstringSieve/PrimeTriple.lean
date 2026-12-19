import BitstringSieve.CofactorOverlap

/-!
The divisor counts and finite comparisons of PRIME_TRIPLE.md.
The sieve and integral estimates are separate analytic inputs.
-/

namespace BitstringSieve.PrimeTriple
noncomputable section

def hit (p y : ℕ) : ℕ := if p ≤ y then 1 else 0

/-- Above the short initial segment, at most two of three sorted factors
can be at most y. -/
theorem triple_marks {a b c y : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hx : y^3 < a*b*c) : hit a y + hit b y + hit c y ≤ 2 := by
  have hc : ¬ c ≤ y := by
    intro h
    apply (not_le_of_gt hx)
    rw [show y^3 = y*y*y by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hab.trans (hbc.trans h)) (hbc.trans h)) h
  simp only [hit, if_neg hc]
  split_ifs <;> omega

/-- z is the first integer above the fifth root. If three of four
factors exceed y the product is too large. -/
theorem four_marks {a b c d y z : ℕ} (ha : z ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hx : a*b*c*d < z*(y+1)^3) :
    2 ≤ hit a y + hit b y + hit c y + hit d y := by
  have hb : b ≤ y := by
    by_contra! h
    have hb' : y+1 ≤ b := h
    apply (not_le_of_gt hx)
    rw [show z*(y+1)^3 = z*(y+1)*(y+1)*(y+1) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb') (hb'.trans hbc))
      (hb'.trans (hbc.trans hcd))
  simp only [hit, if_pos hb, if_pos (hab.trans hb)]
  omega

inductive Kind where
  | prime | marked | unmarked | triple | four
  deriving DecidableEq

open Kind

def allowed : Kind → ℝ → Prop
  | prime, k | unmarked, k => k = 0
  | marked, k => 0 ≤ k
  | triple, k => 0 ≤ k ∧ k ≤ 2
  | four, k => 2 ≤ k

/-- The anchor is either a triple or an unmarked semiprime. -/
def reverseCount (x : Kind) (j : ℝ) : ℝ :=
  if x = triple ∨ x = unmarked then j else 0

def mixed (x y : Kind) : ℝ :=
  if x = triple ∧ (y = prime ∨ y = marked) then 1 else 0

def extra : Kind → Kind → ℝ → ℝ → ℝ
  | triple, prime, k, _ => 2-k
  | triple, marked, k, j => 2-k+j
  | triple, four, k, j => j-k
  | unmarked, marked, _, j | unmarked, four, _, j => j
  | _, _, _, _ => 0

theorem extra_nonneg (x y : Kind) {k j : ℝ} (hx : allowed x k) (hy : allowed y j) :
    0 ≤ extra x y k j := by
  cases x <;> cases y <;> simp [allowed, extra] at * <;> linarith

def difference (x y : Kind) (k j : ℝ) : ℝ :=
  reverseCount x j + 2*mixed x y - (if x = triple then k else 0) - extra x y k j

/-- In particular, two different triple multiplicities cancel after reversal. -/
theorem reversal (x y : Kind) {k j : ℝ} (hx : allowed x k) (hy : allowed y j) :
    difference x y k j + difference y x j k = 0 := by
  cases x <;> cases y <;>
    simp [allowed, difference, reverseCount, mixed, extra] at * <;> linarith

theorem sum_reversal {ι : Type*} (s : Finset ι) (x : ι → Kind) (k : ι → ℝ)
    (h : ∀ i ∈ s, allowed (x i) (k i)) (w : ι → ι → ℝ) (hw : ∀ i j, w i j = w j i) :
    ∑ i ∈ s, ∑ j ∈ s, w i j * difference (x i) (x j) (k i) (k j) = 0 := by
  let f := fun i j => w i j * difference (x i) (x j) (k i) (k j)
  have e : (∑ i ∈ s, ∑ j ∈ s, f i j) + (∑ j ∈ s, ∑ i ∈ s, f i j) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    unfold f
    rw [hw j i, ← mul_add, reversal _ _ (h i hi) (h j hj), mul_zero]
  have z : (∑ i ∈ s, ∑ j ∈ s, f i j) = ∑ j ∈ s, ∑ i ∈ s, f i j := Finset.sum_comm
  change (∑ i ∈ s, ∑ j ∈ s, f i j) = 0
  linarith

/-- The two useful types of neighbor of T occur with the same sign. -/
theorem regroup {v ap atc g2 ct p pp pt pu pq : ℝ}
    (hv : v = ap-atc-g2+ct) (hp : p = pp+ap+pt+pu+pq) :
    v+pp+pu+pq = p-g2+ct-(pt+atc) := by linarith

theorem mixed_lower {pt atc marks rev surplus e : ℝ}
    (h : rev+2*(pt+atc) = marks+surplus)
    (hm : 2.34734*0.48212-e ≤ marks) (hr : rev ≤ 1.95966*0.42611+e) :
    0.14833+surplus/2-e ≤ pt+atc := by linarith

theorem correction {pt atc marks rev surplus ct pos neg e : ℝ}
    (he : 0 ≤ e)
    (h : rev+2*(pt+atc) = marks+surplus)
    (hc : ct-marks/2 = pos-neg)
    (hr : rev ≤ 1.95966*0.42611+e)
    (hp : pos ≤ 3.26721*0.068753+e) (hn : 2.34734*0.064943-e ≤ neg) :
    ct-(pt+atc)+surplus/2 ≤ 0.48971+3*e := by linarith

theorem upper {v pp pu pq p g2 ct pt atc surplus e : ℝ}
    (h : v+pp+pu+pq = p-g2+ct-(pt+atc))
    (hc : ct-(pt+atc)+surplus/2 ≤ 0.48971+3*e)
    (hp : p ≤ 3.26721+e)
    (hg : 2.34734*0.20456-3.26721*0.128767-e ≤ g2) :
    v+pp+pu+pq+surplus/2 ≤ 3.69746+5*e := by linarith

theorem transfer {v pp pu pq surplus E L F C0 nu aq e : ℝ}
    (h : v+pp+pu+pq+surplus/2 ≤ 3.69746+5*e)
    (he : E-L = F-C0+v+nu+aq) (hf : F-C0 ≤ 74.1907+e)
    (hn : nu+aq ≤ 3.26721*(0.02001+0.014892)+e) :
    E-L+pp+pu+pq+surplus/2 ≤ 78.0022+7*e := by linarith

/-- The extra count on T minus the doubly marked triples, and on U.
A single-mark triple can pay for its own doubly marked neighbor. -/
def single (x : Kind) (k : ℝ) : ℝ := if x = triple ∧ k = 1 then 1 else 0

def second (x : Kind) (k j : ℝ) : ℝ :=
  if (x = triple ∧ k ≠ 2) ∨ x = unmarked then j else 0

def remainder (x y : Kind) (k j : ℝ) : ℝ :=
  extra x y k j + second x k j - single x k

theorem single_charge (x y : Kind) {k j : ℝ} (hx : allowed x k) (hy : allowed y j) :
    0 ≤ remainder x y k j + remainder y x j k := by
  cases x <;> cases y <;> simp [allowed, remainder, extra, second, single] at * <;>
    (try split_ifs) <;> first | contradiction | linarith

theorem adjusted {v pp pu pq p g2 ct pt atc marks rev surplus one more pos neg e : ℝ}
    (he : 0 ≤ e)
    (h : v+pp+pu+pq = p-g2+ct-(pt+atc))
    (hrev : rev+2*(pt+atc) = marks+surplus)
    (hc : ct-marks/2-one/4 = pos-neg)
    (hmore : one ≤ surplus+more)
    (hr : rev ≤ 1.95966*0.42611+e) (hr' : more ≤ 1.95966*0.30330+e)
    (hp : pos ≤ 3.26721*0.043439+e) (hn : 2.34734*0.098754-e ≤ neg)
    (hP : p ≤ 3.26721+e)
    (hg : 2.34734*0.20456-3.26721*0.128767-e ≤ g2) :
    v+pp+pu+pq+surplus/4 ≤ 3.68398+5*e := by linarith

theorem adjusted_transfer {v pp pu pq surplus E L F C0 nu aq e : ℝ}
    (h : v+pp+pu+pq+surplus/4 ≤ 3.68398+5*e)
    (he : E-L = F-C0+v+nu+aq) (hf : F-C0 ≤ 74.1907+e)
    (hn : nu+aq ≤ 3.26721*(0.02001+0.014892)+e) :
    E-L+pp+pu+pq+surplus/4 ≤ 77.98872+7*e := by linarith

end
end BitstringSieve.PrimeTriple
