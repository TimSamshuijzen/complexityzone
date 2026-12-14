import BitstringSieve.TwoLargeCounts

/-!
See LOW_POSITIVE.md. The new weight is nonnegative on low members.
The estimates allowing its use at a fixed gap are outside Lean.
-/
namespace BitstringSieve.LowPositive

def replaceLow (low small : Prop) [Decidable low] [Decidable small]
    (i b c t : ℝ) :=
  if low then (if small then c*t^2 else i) else i*b

theorem positive {i b c t : ℝ} {low small : Prop} [Decidable low] [Decidable small]
    (hl : low) (hi : ¬small → 0 ≤ i) (hc : 0 ≤ c) :
    0 ≤ replaceLow low small i b c t := by
  rw [replaceLow, if_pos hl]
  split
  · exact mul_nonneg hc (sq_nonneg t)
  · exact hi (by assumption)

theorem unchanged {i b c t : ℝ} (low small : Prop) [Decidable low] [Decidable small]
    (hsmall : small → i = c*t) (hnone : ¬small → b = 1) (he : b = t) :
    replaceLow low small i b c t = i*b := by
  unfold replaceLow
  split
  · split
    · rw [hsmall (by assumption), he]
      ring
    · rw [hnone (by assumption), mul_one]
  · rfl

/-- Two independent changes, with the old weight in each mixed sum. -/
theorem error (u v e f : ℝ) :
    (u+e)*(v+f)-u*v = e*v+u*f+e*f := by ring

/-- The selected prime p by itself can exceed the lower boundary.
No minimum condition on the second selected prime is then needed. -/
theorem large_prime {p q r m : ℝ} (hp : 39/100 ≤ p) (hp' : p ≤ 391/1000)
    (hq : 4/100 ≤ q) (hq' : q ≤ 41/1000)
    (hm : 1 < m) (hm' : m ≤ 1001/1000) (he : m = p+q+r) :
    m-62/100 < p ∧ p+q < 62/100 ∧ m-62/100 < r ∧
    568/1000 < r ∧ r < 572/1000 ∧ p+q+1/100 < 49/100 := by
  repeat' constructor
  all_goals linarith

theorem room :
    (3:ℚ)*(5/100)+42/1000-1/5 < 0 ∧
    (2:ℚ)*(5/100)+21/1000 < 1/5 ∧
    (38:ℚ)/100+2/1000 < 1/2 ∧
    (3:ℚ)/5 > 1/2 ∧ (4:ℚ)/5-3/5 = 1/5 := by norm_num

/-- The net estimate and positive mass force a lower bound on
the magnitude of the negative mass, all of which is on high inputs. -/
theorem forced {pos neg main err a : ℝ} (h : |pos-neg-main| ≤ err) (hp : a ≤ pos) :
    a - main - err ≤ neg := by
  linarith [(abs_le.mp h).2]

end BitstringSieve.LowPositive
