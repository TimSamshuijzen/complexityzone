import BitstringSieve.FifthRoot

/-!
Finite comparisons for SEMIPRIME_PAIRING.md.
No distribution or exceptional-zero assumption is a Lean axiom.
-/

namespace BitstringSieve.SemiprimePairing
noncomputable section

/-- At the auxiliary cutoff the only positive even lengths are two and four. -/
theorem even_lengths {z X : ℕ} (l : List ℕ) (hz : 0 < z) (h : ∀ a ∈ l, z ≤ a)
    (hx : l.prod ≤ X) (h6 : X < z^6) (hp : 0 < l.length) (he : Even l.length) :
    l.length = 2 ∨ l.length = 4 := by
  have bound : l.length < 6 := by
    by_contra! hlen
    exact (not_le_of_gt h6) ((Nat.pow_le_pow_right hz hlen).trans
      ((FifthRoot.product_bound l h).trans hx))
  obtain ⟨k, hk⟩ := he
  omega

/-- A disagreement with factor parity requires a positive character value
at a prime in the list. Values zero are excluded by roughness. -/
theorem wrong_sign (l : List ℕ) (χ : ℕ → ℤ)
    (hc : ∀ p ∈ l, χ p = -1 ∨ χ p = 1)
    (h : (l.map χ).prod ≠ (-1 : ℤ)^l.length) :
    ∃ p ∈ l, χ p = 1 := by
  by_contra! he
  apply h
  have hh : ∀ p ∈ l, χ p = -1 := fun p hp => (hc p hp).resolve_right (he p hp)
  clear hc he h
  induction l with
  | nil => simp
  | cons p t ih =>
    rw [List.map_cons, List.prod_cons, hh p (by simp), List.length_cons, pow_succ']
    rw [ih (fun a ha => hh a (by simp [ha]))]

/-- λ is the selected semiprime block. On a row anchored in λ the neighbor
is in λ, in the other even population W, or odd. The reverse sieve sees
the W case if the anchor has positive sign. -/
def flag (b : Bool) : ℝ := if b then 1 else 0

theorem reverse_charge (same other positiveAnchor positiveNeighbor : Bool) :
    flag positiveNeighbor ≤ flag same + flag (other && positiveAnchor) +
      flag (!same && !other && positiveNeighbor) + flag (other && !positiveAnchor) := by
  cases same <;> cases other <;> cases positiveAnchor <;> cases positiveNeighbor <;>
    norm_num [flag]

theorem block_bound {forward reverse paired badOdd badEven prime split e : ℝ}
    (hf : 1.11923-e ≤ forward) (hr : reverse ≤ 2*0.54343+e)
    (hc : forward ≤ paired+reverse+badOdd+badEven)
    (hb : badOdd+badEven ≤ prime+22*split+e) :
    0.03237-3*e ≤ paired+prime+22*split := by linarith

/-- A row has one half of each orientation. The P,2,3,4 columns of row
2 are a,b,c,d, and of row 3 are f,c,i,j. The two rows share c. -/
def bias (a b c d f i j : ℝ) : ℝ := (a+c-b-d)/2 + (f+i-c-j)

/-- gxy denotes the g moment of row x in column y. -/
theorem decomposition (a b c d f i j g2p g22 g23 g24 g3p g32 g33 g34 : ℝ) :
    (a-g2p)+(f-g3p)-g22-(g23+g32) =
      (a+b+c+d)/2-(g2p+g22+g23+g24)-(g3p+g32+g33+g34) +
      bias a b c d f i j + g24 + j + g34 - (i-g33) := by
  unfold bias
  ring

theorem allowance {d j g24 g34 g33 i Q : ℝ}
    (hd : g24 ≤ 2*d/3) (hj : g34 ≤ 2*j/3) (h33 : g33 ≤ 2*i/3)
    (hd0 : 0 ≤ d) (hq : d+j ≤ Q) :
    g24 + j + g34 - (i-g33) ≤ 5*Q/3 - i/3 := by linarith

/-- H controls the unsigned expression and J is the odd-minus-even bias. -/
theorem comparison {R A J Q i e : ℝ}
    (hr : R ≤ A+J+5*Q/3-i/3+e)
    (ha : A ≤ 3.26721*0.62824-2.34734*(0.01087+0.16120)+e)
    (hq : Q ≤ 3.26721*0.014892+e) (he : 0 ≤ e) :
    R ≤ 1.7298+J-i/3+4*e := by linarith

theorem level_test {R A J Q i e : ℝ}
    (hr : R ≤ A+J+5*Q/3-i/3+e)
    (ha : A ≤ 2.84106*0.62824-2.77415*(0.01087+0.16120)+e)
    (hq : Q ≤ 2.84106*0.014892+e) (hj : J-i/3 ≤ 0.0269+e)
    (he : 0 ≤ e) : R ≤ 1.405+5*e := by linarith

/-- A redistribution of size t leaves both row totals fixed. -/
theorem swap (a b c d f i j t : ℝ) :
    bias (a+t) (b-t) c d f i j = bias a b c d f i j + t ∧
    (a+t)+(b-t)+c+d = a+b+c+d := by
  unfold bias
  constructor <;> ring

end
end BitstringSieve.SemiprimePairing
