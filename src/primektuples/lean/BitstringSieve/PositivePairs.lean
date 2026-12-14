import BitstringSieve.ThreePrimeRegion

/-!
See POSITIVE_PAIRS.md. Partition the divisors of p*q*r into the four
choices above each divisor of r. The sign of the latter selects one
of the two divisors avoiding p. The full cofactor gives a positive term.
-/
open Finset
namespace BitstringSieve.PositivePairs

def count (d m W : ℕ) (u : ℤ) := if u = 1 ∧ d * W < m then (1:ℤ) else 0

def contribution (p q d m W : ℕ) (u : ℤ) : ℤ :=
  2 - 2*(count d m W u + count (q*d) m W (-u) +
         count (p*d) m W (-u) + count (p*q*d) m W u)

/-- The only possible positive sign on a small divisor containing p
would require either q or a nontrivial divisor of r. -/
theorem orbit {p q d m W : ℕ} {u : ℤ} (hu : u = 1 ∨ u = -1)
    (hd : 1 ≤ d) (hcut : m ≤ p*q*W)
    (hmin : u = -1 → q ≤ d) :
    contribution p q d m W u =
      if (if u = 1 then d else q*d)*W < m then 0 else 2 := by
  have hbig : m ≤ p*q*d*W :=
    hcut.trans (Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ hd))
  rcases hu with rfl | rfl
  · simp [contribution, count, not_lt.mpr hbig]
    split <;> norm_num
  · have hp : m ≤ p*d*W :=
      hcut.trans (Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ (hmin rfl)))
    simp [contribution, count, not_lt.mpr hp]
    split <;> norm_num

theorem positive {p q r m W : ℕ} (S : Finset ℕ) (u : ℕ → ℤ)
    (hr : r ∈ S) (hu : ∀ d ∈ S, u d = 1 ∨ u d = -1)
    (hd : ∀ d ∈ S, 1 ≤ d) (hq : 1 ≤ q) (hcut : m ≤ p*q*W)
    (hmin : ∀ d ∈ S, u d = -1 → q ≤ d) (hfull : m ≤ r*W) :
    2 ≤ ∑ d ∈ S, contribution p q d m W (u d) := by
  have e := fun d h => orbit (hu d h) (hd d h) hcut (hmin d h)
  have he : m ≤ (if u r = 1 then r else q*r)*W := by
    split
    · exact hfull
    · exact hfull.trans (Nat.mul_le_mul_right W (Nat.le_mul_of_pos_left _ hq))
  calc
    2 = contribution p q r m W (u r) := by rw [e r hr, if_neg (not_lt.mpr he)]
    _ ≤ _ := single_le_sum (f := fun d => contribution p q d m W (u d))
      (fun d hd' => by dsimp only; rw [e d hd']; split_ifs <;> norm_num) hr

theorem cutoff {p q r m : ℝ} (hp : 333/1000 < p) (hp' : p ≤ 334/1000)
    (hq : 475/10000 < q) (hq' : q ≤ 48/1000) (hm : 1 < m)
    (hm' : m ≤ 10004/10000) (he : m = p+q+r) :
    618/1000 < r ∧ r < 620/1000 ∧ m < p+q+62/100 ∧ m < r+62/100 := by
  repeat' constructor
  all_goals linarith

theorem dispersion {n q₁ q₂ q₃ : ℝ} (hn : 3349/10000 ≤ n) (hn' : n ≤ 3361/10000)
    (hp : q₁ ≤ 3341/10000) (hd : q₂ ≤ 2311/10000) (hq : q₃ ≤ 481/10000) :
    q₁ + 1/100000 < n ∧ 2*n+q₂+2*q₃ < 1-15/100000 ∧
    2*n+5*q₂+2*q₃ < 2-40/100000 := by
  repeat' constructor
  all_goals linarith

theorem penalty (xs : List ℝ) (hn : 4 ≤ xs.length) (hx : xs.sum ≤ 620/1000) :
    (13:ℝ)/10 ≤ (xs.map (fun x => max 0 (1 - x / (230/1000)))).sum := by
  have hl : (4:ℝ) ≤ xs.length := by exact_mod_cast hn
  linarith [ThreePrimeRegion.penalty_aux xs (230/1000)]

theorem margin {f c : ℝ} (hf : 1098/1000 ≤ f) (hc : c ≤ 1388/1000) :
    3/100 < f - c / (13/10) := by linarith

theorem comparison :
    (2:ℚ)*(38/100+9/1000) < 1 ∧
    (3:ℚ)*9/1000+1/100+3/2*(62/100+1/100) < 1 ∧
    (38:ℚ)/100+9/1000 < 1/2 ∧
    (1:ℚ)/100+9/1000 < 1/10 ∧
    (1:ℚ)/100-9/1000 > 0 := by norm_num

/-- Pair the even subsets by complementation (and, in the odd case,
toggling one small prime). The paired masses cannot both be small. -/
theorem nonnegative {α : Type*} [Fintype α] (π : Equiv.Perm α)
    (x : α → ℝ) (c : ℝ) (h : ∀ i, 2*c ≤ x i + x (π i)) :
    0 ≤ (Fintype.card α : ℤ) - 2*∑ i, (if x i < c then (1:ℤ) else 0) := by
  let f (i : α) : ℤ := if x i < c then 1 else 0
  have he : ∑ i, (f i + f (π i)) ≤ ∑ _i : α, (1:ℤ) := by
    refine sum_le_sum fun i _ => ?_
    have hi := h i
    unfold f
    split_ifs <;> norm_num
    linarith
  rw [sum_add_distrib, Equiv.sum_comp π f] at he
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at he
  change 0 ≤ (Fintype.card α : ℤ) - 2 * ∑ i, f i
  linarith

theorem small_flip {m w x y z : ℝ} (hm : m ≤ 1001/1000) (hw : 62/100 ≤ w)
    (hz : z ≤ m/5) (h : m-z ≤ x+y) :
    2*(m-w) ≤ x+y := by linarith

/-- With exactly one prime below the short cutoff, the central
divisor contribution cancels except for the even divisors in one strip. -/
theorem one_small (k a b strip : ℤ) :
    (k - 2*((a+strip)+b)) - (k - 2*(a+b)) = -2*strip := by ring

/-- No divisor in the strip below the central cutoff. x is a divisor
of m/s and u is a divisor of s. Apply the strip exclusion to x and
also to the complementary divisor with log m-x-s. -/
theorem central {m t w x s u : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hs : s ≤ t)
    (hx : m-w-t ≤ x → m-w ≤ x)
    (hy : m-w-t ≤ m-x-s → m-w ≤ m-x-s) :
    (m-w-s ≤ x ∧ x ≤ w) ↔ (m-w ≤ x+u ∧ x+u ≤ w) := by
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · linarith [hx (by linarith)]
    · linarith [hy (by linarith)]
  · rintro ⟨hl,hr⟩
    constructor <;> linarith

theorem short_pair {m t w x u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (hx : m-w-t ≤ x → m-w ≤ x) :
    (x < m-w ↔ x+u < m-w) := by
  constructor
  · intro hl
    have h : x < m-w-t := lt_of_not_ge (fun h => (not_le_of_gt hl) (hx h))
    linarith
  · intro hl
    linarith

theorem square {c a b : ℝ} (hc : 0 ≤ c) (hab : a = b) :
    0 ≤ c*a*b := by
  rw [hab, mul_assoc]
  exact mul_nonneg hc (mul_self_nonneg b)

end BitstringSieve.PositivePairs
