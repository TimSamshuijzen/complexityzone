import BitstringSieve.OddNeighbors
import BitstringSieve.RelativePhase

/-!
Finite parts of ODD_PHASES.md. The distribution, hybrid large sieve and
subgroup exponential sum estimates are analytic inputs outside this file.
-/

open Finset
open scoped ComplexConjugate
namespace BitstringSieve.OddPhases

/-- Using a slot and its complementary pair in the local count.
Removing marked slots costs at most the conductor loss on each block. -/
theorem complementary {r x s z h c g₁ g₂ : ℝ}
    (hc : c ≤ 1/2) (hh : 0 ≤ h) (hg : g₁ ≤ h) (hg' : g₂ ≤ h)
    (hz : z+r = s+h)
    (h₁ : r ≤ x+max 0 (1/2-h-c+g₁))
    (h₂ : r ≤ s-x+max 0 (1/2-h-(1-c)+g₂)) :
    r ≤ z+(1/2-c) := by
  rw [max_def] at h₁ h₂
  split_ifs at h₁ h₂ <;> linarith

theorem required_energy {z r r' s h u c : ℝ}
    (hz : z+r = s+h) (ho : r' ≤ z+(1/2-c)) (hp : u ≤ r+r') :
    u ≤ s+h+(1/2-c) := by linarith

/-- A slot with zero loss forces zero total loss via a high power. -/
theorem zero_slot {a x s u h : ℝ} (ha : 3/20 ≤ a) (hu : u ≤ 1/2)
    (hh : 0 ≤ h) (hx : x ≤ 0) (hs : s ≤ 7*x+max 0 (u+1/2-2*h-7*a)) :
    s ≤ 0 := by
  rw [max_eq_left (by linarith : u+1/2-2*h-7*a ≤ 0)] at hs
  linarith

/-- The reciprocal exponents 1/5, 1/3, 1/2 add to 31/30. -/
theorem weighted_powers {s x y z e₁ e₂ e₃ : ℝ} (ht : s = x+y+z)
    (h₁ : s ≤ 5*x+e₁) (h₂ : s ≤ 3*y+e₂) (h₃ : s ≤ 2*z+e₃) :
    s ≤ 6*e₁+10*e₂+15*e₃ := by linarith

def cost (w a b c : ℝ) : ℝ :=
  6*max 0 (w-5*a)+10*max 0 (w-3*b)+15*max 0 (w-2*c)

theorem cost_growth {w t a b c : ℝ} (hw : w ≤ t) (hp : 0 < cost w a b c) :
    cost w a b c+6*(t-w) ≤ cost t a b c := by
  unfold cost at *
  have ha : max 0 (w-5*a) ≤ max 0 (t-5*a) := max_le_max le_rfl (by linarith)
  have hb : max 0 (w-3*b) ≤ max 0 (t-3*b) := max_le_max le_rfl (by linarith)
  have hc : max 0 (w-2*c) ≤ max 0 (t-2*c) := max_le_max le_rfl (by linarith)
  by_cases ea : 0 < w-5*a
  · rw [max_eq_right ea.le, max_eq_right (by linarith : 0 ≤ t-5*a)]
    linarith
  by_cases eb : 0 < w-3*b
  · rw [max_eq_right eb.le, max_eq_right (by linarith : 0 ≤ t-3*b)]
    linarith
  have ec : 0 < w-2*c := by
    by_contra! h
    rw [max_eq_left (le_of_not_gt ea), max_eq_left (le_of_not_gt eb),
      max_eq_left h] at hp
    linarith
  rw [max_eq_right ec.le, max_eq_right (by linarith : 0 ≤ t-2*c)]
  linarith

theorem right_conductor {v u h s a b c d : ℝ}
    (hh : 0 ≤ h) (hs : 0 < s) (hw : s ≤ cost (u+1/2-2*h) a b c)
    (ht : cost (v+1/2) a b c+d < v) (he : u ≤ s+h+d) :
    v+2*h < u := by
  by_contra! hbad
  have h := cost_growth (show u+1/2-2*h ≤ v+1/2 by linarith) (hs.trans_le hw)
  linarith

/-- Each pair of actual prime slots is too long to divide the modulus. -/
theorem single_mark_only {a b c u : ℝ} (ht : a+b+c = 1) (hc : c ≤ 499/1000)
    (hu : u ≤ 1/2) : u < a+b := by linarith

/-- Marking either of the two larger primes gives zero loss in
the smallest free slot. -/
theorem large_mark {u g h a x : ℝ} (hu : u ≤ 1/2)
    (hg : a ≤ g) (hh : g ≤ h)
    (hx : x ≤ max 0 (u+1/2-2*h-1+g+a)) : x ≤ 0 := by
  rw [max_eq_left (by linarith : u+1/2-2*h-1+g+a ≤ 0)] at hx
  exact hx

/-- Marking the first prime, use the square of the middle slot. -/
theorem marked_pair {u h a b c s x : ℝ} (hu : u ≤ 1/2)
    (ht : a+b+c = 1) (hc : c ≤ 1/2) (hh : a ≤ h)
    (hp : 0 < x) (hx : x ≤ max 0 (u+1/2-2*h-c))
    (hs : s ≤ 2*x+max 0 (u+1/2-2*h-2*b)) :
    s+h ≤ 2*u+1-3*h-2*c := by
  rw [max_eq_left (by linarith : u+1/2-2*h-2*b ≤ 0)] at hs
  rw [max_def] at hx
  split_ifs at hx <;> linarith

theorem exclude_right_mark {u h a c d s : ℝ} (hu : u ≤ 1/2)
    (hh : a ≤ h) (he : u ≤ s+h+d)
    (hs : s+h ≤ 2*u+1-3*h-2*c) (hc : 3*a+2*c > 3/2+d) : False := by
  linarith

theorem left_mark {u h c b s : ℝ} (hu : u ≤ 1/2)
    (hc : 431/1000 ≤ c) (hb : 45/100 ≤ b)
    (he : u ≤ s+h+(1/2-b)) (hs : s+h ≤ 2*u+1-3*h-2*c) :
    3*h+2*c+b ≤ u+3/2 ∧ h < 23/100 := by constructor <;> linarith

theorem left_free {u h a x : ℝ} (hu : u ≤ 1/2) (ha : a ≤ 1/5)
    (hp : 0 < x) (hx : x ≤ max 0 (u+1/2-2*h-1+a)) :
    2*h < u-1/2+a ∧ h < 1/10 := by
  rw [max_def] at hx
  split_ifs at hx <;> constructor <;> linarith

theorem local_square {a x h u r : ℝ} (hh : 0 ≤ h) (ha : a ≤ 1/4)
    (hp : 0 < x) (hx : x ≤ max 0 (u+1/2-2*h-1+a))
    (hr : r ≤ 2*x+max 0 (1/2-h-2*a)) :
    r ≤ 2*u-1/2-4*h := by
  rw [max_def] at hx hr
  split_ifs at hx hr <;> linarith

theorem local_mark {a g h u x r : ℝ} (hp : 0 < x)
    (hg : 3/20 ≤ g) (ha : 2*a ≤ 1-g) (hh : g ≤ h)
    (hx : x ≤ max 0 (u+1/2-2*h-1+g+a))
    (hr : r ≤ x+max 0 (1/2-h-a)) : r < u := by
  have he := OddNeighbors.single hh hp hx hr
  rw [max_def] at he
  split_ifs at he <;> linarith

/-- When all three slots have length at most half, summing their
three local inequalities restricts the common denominator count. -/
theorem triple_local {s z r h x y w a b c : ℝ}
    (hh : 0 ≤ h) (ht : a+b+c = 1)
    (ha : a ≤ 1/2) (hb : b ≤ 1/2) (hc : c ≤ 1/2)
    (hf : s = x+y+w) (hz : z+r = s+h)
    (hx : r ≤ x+max 0 (1/2-h-a))
    (hy : r ≤ y+max 0 (1/2-h-b))
    (hw : r ≤ w+max 0 (1/2-h-c)) : 2*r ≤ z+1/2 := by
  rw [max_def] at hx hy hw
  split_ifs at hx hy hw <;> linarith

theorem mixed_endpoint {z r u h k : ℝ} (hu : u ≤ 1/2)
    (hk : k ≤ u) (hh : 0 ≤ h) (hz : z = k)
    (hr : u ≤ r) (hs : r ≤ 2*u-1/2-4*h) (ht : 2*r ≤ z+1/2) :
    u = 1/2 ∧ h = 0 ∧ k = 1/2 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem progression {a b c : ℝ} (hl : 3/20 ≤ a)
    (hc : 431/1000 ≤ c) (hc' : c ≤ 499/1000) (ht : a+b+c = 1) :
    1/2 < a+b ∧ a+b < 4/7 ∧ b < 3/4*(a+b) := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem mixed_lengths {p k v j : ℝ} (hp : 3/20 ≤ p) (hp' : p ≤ 235/1000)
    (hk : k ≤ 1/100) (hv : v ≤ 1/100) (hj : j ≤ 1/100) :
    2*k+v < p ∧ 2*p < 1/2-j := by constructor <;> linarith

/-- In a multiplicative subgroup set the first variable to u*t.
This identity preserves the complex phase of the twist. -/
theorem twist_square {G : Type*} [Group G] [Fintype G]
    (ρ f : G → ℂ) (hm : ∀ u t, ρ (u*t) * conj (ρ t) = ρ u) :
    (∑ t, ρ t * f t) * conj (∑ t, ρ t * f t) =
      ∑ u, ρ u * ∑ t, f (u*t) * conj (f t) := by
  rw [map_sum, mul_sum]
  conv_rhs => simp only [mul_sum]
  rw [sum_comm (f := fun u t => ρ u * (f (u*t) * conj (f t)))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul]
  calc
    _ = ∑ u, ρ (u*t) * f (u*t) * conj (ρ t * f t) :=
      (Equiv.sum_comp (Equiv.mulRight t) (fun u => ρ u * f u * conj (ρ t * f t))).symm
    _ = _ := by
      refine sum_congr rfl fun u _ => ?_
      rw [map_mul]
      calc
        _ = (ρ (u*t) * conj (ρ t)) * (f (u*t) * conj (f t)) := by ring
        _ = _ := by rw [hm]

theorem twist_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (ρ f : G → ℂ) (hm : ∀ u t, ρ (u*t) * conj (ρ t) = ρ u)
    (hρ : ∀ u, ‖ρ u‖ = 1) (B : ℝ)
    (hf : ∀ u, ‖∑ t, f (u*t) * conj (f t)‖ ≤
      (if u = 1 then (Fintype.card G:ℝ) else B)) :
    ‖∑ t, ρ t * f t‖^2 ≤ Fintype.card G + (Fintype.card G - 1:ℝ)*B := by
  rw [sq]
  have h := congrArg norm (twist_square ρ f hm)
  rw [norm_mul, RCLike.norm_conj] at h
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, hρ, one_mul]
  refine (sum_le_sum (fun u _ => hf u)).trans ?_
  simp_rw [show ∀ u : G, (if u = 1 then (Fintype.card G:ℝ) else B) =
    (if u = 1 then (Fintype.card G:ℝ)-B else 0)+B by
      intro u
      split_ifs <;> ring]
  rw [sum_add_distrib]
  simp
  all_goals linarith

theorem product_index {e t b f : ℝ} (hf : f ≤ e/2)
    (ht : e ≤ t+f) (hb : t ≤ b) : e/2 ≤ b := by linarith

theorem target {main submain rem odd selected : ℝ}
    (hm : main < 26168/100000) (hs : 222/100000 < submain)
    (ht : -(54/100000) ≤ rem) (he : selected = submain+rem)
    (ho : selected ≤ odd) : -(26/100) < odd-main := by linarith

theorem second_target {main submain rem odd selected : ℝ}
    (hm : main < 26168/100000) (hs : 181/100000 < submain)
    (ht : -(13/100000) ≤ rem) (he : selected = submain+rem)
    (ho : selected ≤ odd) : -(26/100) < odd-main := by linarith

end BitstringSieve.OddPhases
