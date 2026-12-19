import BitstringSieve.PrimeTriple

/-!
Finite comparisons for LARGE_DIVISOR.md. The distribution and sieve
estimates occur as hypotheses, and the factor lists use log coordinates.
-/

namespace BitstringSieve.LargeDivisor
noncomputable section

/-- Alternating sum over subsets of a list, counting the slots separately. -/
def diff (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], t => f t
  | a :: xs, t => diff f xs t - diff f xs (t+a)

def left (c t : ℝ) : ℝ := if t ≤ c then (c-t)^2 else 0
def right (c t : ℝ) : ℝ := if c < t then (c-t)^2 else 0

theorem split_square (xs : List ℝ) (c t : ℝ) :
    diff (left c) xs t + diff (right c) xs t = diff (fun z => (c-z)^2) xs t := by
  induction xs generalizing t with
  | nil =>
    simp only [diff, left, right]
    rcases le_or_gt t c with h | h
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mpr h]
  | cons a xs ih =>
    simp only [diff]
    linarith [ih t, ih (t+a)]

theorem prime_zero (a : ℝ) :
    diff (left (a/2)) [a] 0 + diff (right (a/2)) [a] 0 = 0 := by
  rw [split_square]
  simp only [diff]
  ring

theorem two_slots (a b c t : ℝ) :
    diff (left c) [a,b] t + diff (right c) [a,b] t = 2*a*b := by
  rw [split_square]
  simp only [diff]
  ring

/-- The third difference already vanishes, regardless of the shift. -/
theorem long_zero (a b d : ℝ) (xs : List ℝ) (c t : ℝ) :
    diff (left c) (xs ++ [a,b,d]) t + diff (right c) (xs ++ [a,b,d]) t = 0 := by
  rw [split_square]
  induction xs generalizing t with
  | nil =>
    simp only [List.nil_append, diff]
    ring
  | cons h xs ih =>
    rw [List.cons_append, diff, ih, ih, sub_zero]

/-- At fixed product, the two log weights have product at most 1/4. -/
theorem weight_cap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) :
    0 ≤ a*b ∧ a*b ≤ 1/4 := by
  refine ⟨mul_nonneg ha hb, ?_⟩
  nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+a+b by linarith)]

theorem cost {w z : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) (hz : z ≤ 1/4) :
    0 ≤ 1-16*w*z := by
  nlinarith [mul_le_mul_of_nonneg_left hz hw]

/-- a and b are the two selected row sums, b' is the complement of b.
The opposite corner is retained with a positive coefficient. -/
theorem corners {a b' ab ab' other : ℝ}
    (ha : a = ab+ab') (hb : b' = ab'+other) :
    ab = a-b'+other := by linarith

/-- h counts triple neighbors with no band factor, ab the weighted
semiprime pairs and slack the unweighted excess on those pairs. -/
theorem decomposition {d h ab slack a b' other small large : ℝ}
    (hd : d = 16*ab+slack+3*h) (hc : ab = a-b'+other)
    (hs : small+large = 2*(a-b')) :
    d = 8*small+8*large+16*other+slack+3*h := by linarith

theorem signed_lower {d h slack other small large e : ℝ}
    (hd : d = 8*small+8*large+16*other+slack+3*h)
    (hs : 0.295-1000/3501-e ≤ small) :
    0.074938+8*large+16*other+slack+3*h-8*e ≤ d := by linarith

theorem signed_test {v d h base slack other large e : ℝ}
    (hv : v = base+h-d)
    (hd : 0.074938+8*large+16*other+slack+3*h-8*e ≤ d)
    (hs : base-2*h-16*other-slack-8*large ≤ 1.361138+e) :
    v ≤ 1.2862+9*e := by linarith

/-- The four even-neighbor cases after reversing the zero-mark block
are accounted for by the semiprime row, the unmarked tail and length four. -/
theorem parity_identity {d h row imbalance even odd exc : ℝ}
    (hd : d = even-exc+2*h) (hr : row = even+odd) (hl : imbalance = even-odd) :
    d = (row+imbalance)/2-exc+2*h := by linarith

theorem parity_lower {d h row imbalance exc e : ℝ}
    (hd : d = (row+imbalance)/2-exc+2*h)
    (hr : 2.34734*(0.91669+0.04677)-e ≤ row)
    (he : exc ≤ 3.26721*(0.02001+0.014892)+e) :
    1.01675+imbalance/2+2*h-1.5*e ≤ d := by linarith

/-- A sign on the balanced semiprime and its neighbor. Errors account
for false positives forward and missed charges in the reverse direction. -/
theorem sign_lower {d h forward reverse err e : ℝ}
    (hf : 0.81093*0.91669-e ≤ forward)
    (hr : reverse ≤ 2*(0.02001+0.014892)+e)
    (hp : forward ≤ d-3*h+reverse+err) :
    0.67356+3*h-err-2*e ≤ d := by linarith

end
end BitstringSieve.LargeDivisor
