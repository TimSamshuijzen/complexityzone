import BitstringSieve.SemiprimePairing

/-!
Finite overlap inequalities in COFACTOR_OVERLAP.md. All analytic
bounds are explicit hypotheses of the numerical implications.
-/

namespace BitstringSieve.CofactorOverlap
noncomputable section

/-- Each marked prime exceeds the fifth root. -/
theorem mark_count {X z : ℕ} (p : List ℕ) (hz : 0 < z) (h : ∀ a ∈ p, z ≤ a)
    (hx : p.prod ≤ X) (h5 : X < z^5) : p.length ≤ 4 := by
  by_contra! hlen
  exact (not_le_of_gt h5) ((Nat.pow_le_pow_right hz hlen).trans
    ((FifthRoot.product_bound p h).trans hx))

/-- If q is the least factor and p is larger, removing p retains q. -/
theorem least_after_mark {n p r : ℕ} (hn : 1 < n) (hp : p.Prime)
    (he : n = p*r) (hlt : n.minFac < p) : r.minFac = n.minFac := by
  have hq := Nat.minFac_prime (ne_of_gt hn)
  have hd : n.minFac ∣ p*r := he ▸ Nat.minFac_dvd n
  have hr : n.minFac ∣ r := by
    rcases hq.dvd_mul.mp hd with h | h
    · exact (ne_of_lt hlt ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)).elim
    · exact h
  have hr1 : r ≠ 1 := by
    intro h
    rw [h] at hr
    exact hq.ne_one (Nat.eq_one_of_dvd_one hr)
  apply le_antisymm (Nat.minFac_le_of_dvd hq.one_lt hr)
  exact Nat.minFac_le_of_dvd (Nat.minFac_prime hr1).one_lt
    (by rw [he]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd r) p)

/-- After cancellation the positive and negative remainders cannot both
be nonzero. -/
theorem net (a b : ℝ) :
    a = min a b + max (a-b) 0 ∧ b = min a b + max (b-a) 0 ∧
    max (a-b) 0 * max (b-a) 0 = 0 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    simp
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    simp

/-- k counts the selected marks and m all marks. Subtract unordered
pairs of selected marks to account for repeated use of the same credit. -/
theorem sharing (k m : ℕ) (hk : k ≤ m) (hm : m ≤ 4) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 1 ≤ d) :
    min c 1 * k - (k.choose 2 : ℝ) ≤ min c (d*m) := by
  have h0 : 0 ≤ d*(m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have h1 : (k : ℝ) ≤ d*m := by
    have hu : (k : ℝ) ≤ m := by exact_mod_cast hk
    exact hu.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hd)
  have h4 : k ≤ 4 := hk.trans hm
  rcases le_total c 1 with h | h
  · rw [min_eq_left h]
    interval_cases k <;> apply le_min <;> norm_num [Nat.choose] at h1 ⊢ <;> linarith
  · rw [min_eq_right h]
    interval_cases k <;> apply le_min <;> norm_num [Nat.choose] at h1 ⊢ <;> linarith

theorem cancelled {paid marks pairs e : ℝ} (hm : 1.42658*0.8045-e ≤ marks)
    (hp : pairs ≤ 3.26721*0.15891+e) (h : marks-pairs ≤ paid) :
    0.6284-2*e ≤ paid := by linarith

/-- A is a semiprime with a mark, U one without, T a triple.
ap, aa, au, atc and aq are the five entries of the A row. -/
theorem regroup {E L F C0 a ap aa au atc aq ga cu ct : ℝ}
    (hf : F = E+aa+au+2*atc) (hl : C0 = L+a-ga+cu+ct)
    (ha : a = ap+aa+au+atc+aq) :
    E-L = F-C0+ap+aq-ga+cu+ct-atc := by linarith

/-- Differences from the row bounds, with the two semiprime terms combined. -/
def slack (ap aq ga cu ct : ℝ) : ℝ :=
  (3.26721-ap) + (3.26721*0.014892-aq) +
  (ga-cu-2.34734*0.20456+3.26721*(0.128767+0.02001)) +
  (3.26721*(0.40610-0.16120)-ct)

theorem upper {E L F C0 ap aq ga cu ct atc twins e : ℝ}
    (hf : F-C0 ≤ 74.1907+e)
    (h : E-L = F-C0+ap+aq-ga+cu+ct-atc)
    (hp : ap+twins ≤ 3.26721+e) (hq : aq ≤ 3.26721*0.014892+e)
    (hg : 2.34734*0.20456-3.26721*(0.128767+0.02001)-e ≤ ga-cu)
    (ht : ct ≤ 3.26721*(0.40610-0.16120)+e) :
    E-L+twins+atc ≤ 78.3127+5*e := by linarith

theorem test {E L F C0 ap aq ga cu ct atc e : ℝ}
    (hf : F-C0 ≤ 74.1907+e)
    (h : E-L = F-C0+ap+aq-ga+cu+ct-atc)
    (hs : 2.7217-e ≤ slack ap aq ga cu ct + atc) :
    E-L ≤ 75.591+2*e := by
  unfold slack at hs
  linarith

end
end BitstringSieve.CofactorOverlap
