import BitstringSieve.LongCofactor

/-!
Finite steps of LEAST_QUOTIENT.md. The distribution estimates and
integral enclosures are separate inputs to the numerical comparisons.
-/

namespace BitstringSieve.LeastQuotient
noncomputable section

/-- Strip exactly the least prime, allowing repeated prime factors. -/
theorem strip {q : ℕ} (hq : 1 < q) (hc : ¬q.Prime) :
    q.minFac.Prime ∧ q = q.minFac * (q / q.minFac) ∧
    q.minFac ≤ q / q.minFac ∧ q.minFac ≤ (q / q.minFac).minFac := by
  have hp := Nat.minFac_prime hq.ne'
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have hl := Nat.minFac_le_div (by omega : 0 < q) hc
  have ht := hp.two_le.trans hl
  have hd : q / q.minFac ∣ q := ⟨q.minFac, by rw [mul_comm, he]⟩
  exact ⟨hp, he.symm, hl, Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q / q.minFac ≠ 1)).two_le
    ((Nat.minFac_dvd _).trans hd)⟩

/-- The order on the remaining factors makes the choice of k unique. -/
theorem identify {q k l : ℕ} (hk : k.Prime) (hl : k ≤ l.minFac)
    (he : q = k*l) (hq : 1 < q) : q.minFac = k ∧ q / k = l := by
  have hp := Nat.minFac_prime hq.ne'
  have hd : q.minFac ∣ k*l := by rw [← he]; exact Nat.minFac_dvd q
  have hu : q.minFac ≤ k := Nat.minFac_le_of_dvd hk.two_le ⟨l, he⟩
  refine ⟨hu.antisymm ?_, by rw [he, Nat.mul_div_cancel_left _ hk.pos]⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hp hk).mp h).symm.le
  · exact hl.trans (Nat.minFac_le_of_dvd hp.two_le h)

/-- The same factorization works for both orientations of the shift. -/
theorem same_pair {p q h r : ℕ} (hq : 1 < q) (hc : ¬q.Prime)
    (gap : p*q = h*r+2 ∨ h*r = p*q+2) :
    ∃ k l : ℕ, k = q.minFac ∧ k.Prime ∧ k ≤ l ∧ k ≤ l.minFac ∧
      q = k*l ∧ (p*k*l = h*r+2 ∨ h*r = p*k*l+2) := by
  obtain ⟨hp, he, hl, hm⟩ := strip hq hc
  refine ⟨_, _, rfl, hp, hl, hm, he, ?_⟩
  rwa [mul_assoc, ← he]

/-- Difference of nested sifted counts, with all prime quotients retained. -/
theorem band {q a b : ℕ} (hab : a ≤ b) (hb : b < q) (w : ℝ) :
    (if a < q.minFac then w else 0) - (if b < q.minFac then w else 0) =
    (if ¬q.Prime ∧ a < q.minFac ∧ q.minFac ≤ b then w else 0) := by
  by_cases hp : q.Prime
  · simp [hp, hp.minFac_eq, hb, hab.trans_lt hb]
  by_cases h : b < q.minFac
  · simp [h, hab.trans_lt h, not_le.mpr h]
  simp [hp, h, le_of_not_gt h]

/-- No negative anchor passes the original threshold in the small band. -/
theorem negative_cut {v s : ℝ} (hv : v ≤ 1/5) (hs : 0 < s) (hu : s < 60) :
    1/200 < (1/2-v)/s := by
  rw [lt_div_iff₀ hs]
  linarith

theorem small_excess {a b x y e f : ℝ}
    (ha : 4.88172*x ≤ a+e) (hb : b ≤ 5.89968*y+f)
    (hx : 1/2 ≤ x) (hy : y ≤ 0.322468) :
    0.5384 ≤ a-b+e+f := by
  linarith

/-- A residual lower-sieve even cube test controls the second slot. -/
theorem second_slot {u v w d a b : ℝ}
    (h : a+3*b ≤ d-v-w) (hs : b ≤ a) (hu : d ≤ (20+3*(v+w))/35)
    (ht : u ≤ b) : 8*d+3*u ≤ 5 := by
  linarith

/-- On the decreasing branch, a group that fails its square test
cannot improve on the larger of the two single slots. -/
theorem group_cap {x y d : ℝ} (hx : 2/7 ≤ x) (hy : x ≤ 2*y)
    (hd : d ≤ 1-3*x/2) : d ≤ (1+y)/2 := by
  linarith

/-- The second removal is an upper estimate on the excluded population.
It increases the guaranteed first loss by the same amount. -/
theorem two_removals {p start loss initial holes basic gain extra e f g : ℝ}
    (hs : p+loss ≤ start) (hl : loss = initial-holes)
    (hu : start ≤ basic+e) (hi : gain ≤ initial+f)
    (hh : holes ≤ extra+g) :
    p ≤ basic-gain+extra+e+f+g := by
  linarith

theorem gains {a b : ℝ} (ha : 0.07711 ≤ a) (hb : 0.01140 ≤ b) :
    0.8-a-b ≤ 0.7115 := by
  linarith

/-- Keep the two favorable prime columns. Error arguments allow for
the asymptotic approximations in the application. -/
theorem full_excess {c p3 m3 p4 m4 model e f g : ℝ}
    (hc : |p3-m3-p4+m4+c-model| ≤ 0.000000054+e)
    (ht : 0.001663008 ≤ model)
    (hp : p3 ≤ 0.249975*3.26721/2+f)
    (hm : m4 ≤ 0.7115*0.322468+g) :
    m3+p4-0.63614 ≤ c+e+f+g := by
  rw [abs_le] at hc
  linarith

end
end BitstringSieve.LeastQuotient
