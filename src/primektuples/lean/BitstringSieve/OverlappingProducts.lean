import BitstringSieve.AdaptiveBudget

/-!
Finite steps of OVERLAPPING_PRODUCTS.md. Analytic distribution, the
continuous comparison measure and the integral enclosures are on paper.
-/

open Finset
namespace BitstringSieve.OverlappingProducts
open BitstringSieve.MobiusTail BitstringSieve.ActivePairs BitstringSieve.AdaptiveBudget
noncomputable section

def pairFee (a b : ℝ) : ℝ :=
  charge a b + if a ≤ 1/5 ∧ 1/5 < b then a/4 else 0

theorem pair_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ charge a b ∧ fee a b ≤ pairFee a b ∧ pairFee a b ≤ 1 := by
  refine ⟨(charge_bounds ha hb).1, ?_, ?_⟩
  · unfold fee pairFee
    split <;> linarith
  · unfold pairFee
    split
    · rename_i h
      obtain ⟨h₁, h₂⟩ := h
      have h₃ := ramp_antitone (by norm_num : (0:ℝ) ≤ 1/5) h₂.le
      have h₄ := (ramp_nonneg (add_nonneg ha hb)).1
      unfold charge
      rw [if_neg (by linarith : ¬ a+b ≤ 1/5), ramp_start h₁]
      rw [ramp_start le_rfl] at h₃
      rw [← le_sub_iff_add_le]
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    · simpa using (charge_bounds ha hb).2

theorem pair_support {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 6/25) (hb : b ≤ 6/25)
    (h : 0 < pairFee a b) : 1/5 < a+b ∧ a+b < 67/150 := by
  unfold pairFee at h
  split at h
  · constructor <;> linarith
  · rw [add_zero] at h
    exact charge_support ha' hb h

/-- Two differences of the ramp, using the two smallest slots. -/
def diff (a b t : ℝ) : ℝ :=
  ramp t - ramp (a+t) - ramp (b+t) + ramp (a+b+t)

def cost (a b t : ℝ) (j : ℕ) : ℝ := max 0 (-((-1:ℝ)^j * diff a b t))

theorem diff_size {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    |diff a b t| ≤ 1 := by
  rw [abs_le]
  unfold diff
  have h := ramp_antitone ht (show t ≤ a+t by linarith)
  have k := ramp_antitone (add_nonneg hb ht) (show b+t ≤ a+b+t by linarith)
  constructor <;> linarith [(ramp_nonneg ht).2, (ramp_nonneg (add_nonneg hb ht)).2,
    (ramp_nonneg (add_nonneg ha ht)).1, (ramp_nonneg (add_nonneg (add_nonneg ha hb) ht)).1]

theorem cost_bounds {a b t : ℝ} (j : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 ≤ cost a b t j ∧ cost a b t j ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  apply le_trans (le_abs_self _)
  rw [abs_neg, abs_mul, abs_neg_one_pow, one_mul]
  exact diff_size ha hb ht

theorem linear_zero {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b+t ≤ 1/5) :
    diff a b t = 0 := by
  unfold diff
  rw [ramp_start (by linarith : t ≤ 1/5), ramp_start (by linarith : a+t ≤ 1/5),
    ramp_start (by linarith : b+t ≤ 1/5), ramp_start ht]
  ring

theorem convex_end {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 1/5 ≤ t) :
    0 ≤ diff a b t := by
  have f : ∀ x : ℝ, 1/5 ≤ x → ramp x = 20*max 0 (6/25-x) := by
    intro x hx
    unfold ramp
    rw [max_eq_left (show 1/5-x ≤ 0 by linarith)]
    ring
  unfold diff
  rw [f t ht, f (a+t) (by linarith), f (b+t) (by linarith), f (a+b+t) (by linarith)]
  rcases le_total (6/25-(a+t)) 0 with h|h <;>
    rcases le_total (6/25-(b+t)) 0 with k|k <;>
    simp only [max_eq_left, max_eq_right, h, k] <;>
    linarith [le_max_left (0:ℝ) (6/25-t), le_max_right (0:ℝ) (6/25-t),
      le_max_left (0:ℝ) (6/25-(a+b+t)), le_max_right (0:ℝ) (6/25-(a+b+t))]

/-- Every non-pair mark has total exponent strictly between .2 and .4. -/
theorem short_mark {a b t : ℝ} {j : ℕ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hj : 2 ≤ j) (ht : (j:ℝ)*b ≤ t) (h : 0 < cost a b t j) :
    1/5 < a+b+t ∧ a+b+t < 2/5 := by
  have hb := ha.trans hab
  have hn : diff a b t ≠ 0 := by
    intro he
    simp [cost, he] at h
  constructor
  · by_contra! hle
    exact hn (linear_zero ha hb hle)
  · by_cases eq : j = 2
    · subst j
      norm_num [cost] at h ht
      by_contra! hle
      linarith [convex_end ha hb (show 1/5 ≤ t by linarith)]
    · have h₃ : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
      have ht' : t < 6/25 := by
        by_contra! hle
        apply hn
        unfold diff
        rw [ramp_stop hle, ramp_stop (by linarith : 6/25 ≤ a+t),
          ramp_stop (by linarith : 6/25 ≤ b+t), ramp_stop (by linarith : 6/25 ≤ a+b+t)]
        norm_num
      linarith [mul_le_mul_of_nonneg_right h₃ hb]

theorem single_slot {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/5)
    (ht : b ≤ t) : diff a b t ≤ charge a t + charge b t := by
  have hb' := ha.trans hab
  have ht' := hb'.trans ht
  unfold diff
  rcases le_total (a+b+t) (6/25) with h|h
  · have hs : a+b ≤ 1/5 := by linarith
    have H := three_active ha hb' ht'
    rw [show charge a b = 0 from if_pos hs] at H
    linarith [two_small ha hb' hs]
  · rw [ramp_stop h]
    linarith only [affine_charge ha ht', affine_charge hb' ht', ramp_start hb,
      ramp_start (hab.trans hb), loss_cap (a+t), loss_cap (b+t), hb, hab,
      (ramp_nonneg (add_nonneg ha ht')).1, (ramp_nonneg (add_nonneg hb' ht')).1]

variable {ι : Type*} [DecidableEq ι]

def weight (x : ι → ℝ) (A : Finset ι) : ℝ :=
  -∑ S ∈ A.powerset, (-1:ℝ)^S.card * ramp (∑ i ∈ S, x i)

theorem expand_two (x : ι → ℝ) (A : Finset ι) {p q : ι}
    (hp : p ∉ insert q A) (hq : q ∉ A) :
    weight x (insert p (insert q A)) =
    ∑ S ∈ A.powerset, -((-1:ℝ)^S.card * diff (x p) (x q) (∑ i ∈ S, x i)) := by
  unfold weight
  rw [sum_powerset_insert hp, sum_powerset_insert hq, sum_powerset_insert hq,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro S hS
  have sub := mem_powerset.mp hS
  have hn : q ∉ S := fun h => hq (sub h)
  have hm : p ∉ S := fun h => hp (mem_insert_of_mem (sub h))
  have hk : p ∉ insert q S := fun h => hp (insert_subset_insert q sub h)
  simp only [card_insert_of_not_mem hn, card_insert_of_not_mem hm,
    card_insert_of_not_mem hk, sum_insert hn, sum_insert hm, sum_insert hk, pow_succ]
  unfold diff
  rw [add_assoc (x p) (x q)]
  ring

/-- Only use charges on subsets containing both anchors or pairs
joining a singleton to one anchor. Additional charges are nonnegative. -/
def paymentBound (a b : ℝ) (x : ι → ℝ) (S : Finset ι) : ℝ :=
  let t := ∑ i ∈ S, x i
  if S.card = 0 then charge a b else
  if S.card = 1 then charge a t + charge b t else cost a b t S.card

theorem anchored_bound (x : ι → ℝ) (A : Finset ι) {p q : ι}
    (hp : p ∉ insert q A) (hq : q ∉ A)
    (ha : 0 ≤ x p) (hab : x p ≤ x q) (hb : x q ≤ 1/5)
    (ht : ∀ i ∈ A, x q ≤ x i) :
    weight x (insert p (insert q A)) ≤
      ∑ S ∈ A.powerset, paymentBound (x p) (x q) x S := by
  rw [expand_two x A hp hq]
  apply sum_le_sum
  intro S hS
  unfold paymentBound
  dsimp only
  split
  · rename_i hz
    rw [card_eq_zero.mp hz]
    simpa [diff, ramp_start (by norm_num : (0:ℝ) ≤ 1/5)] using
      (show -(1 - ramp (x p) - ramp (x q) + ramp (x p+x q)) ≤ charge (x p) (x q)
       by linarith [two_active ha (ha.trans hab)])
  · split
    · rename_i h
      obtain ⟨i, rfl⟩ := card_eq_one.mp h
      simpa using single_slot ha hab hb (ht i (mem_powerset.mp hS (mem_singleton_self _)))
    · exact le_max_right _ _

/-- Five active primes and exactly one below the first knot. -/
theorem five_one_small {a b c d e : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/5)
    (hb : 1/5 < b) (hc : 1/5 < c) (hd : 1/5 < d) (he : 1/5 < e) :
    ramp b + ramp c + ramp d + ramp e - a
      - ramp (a+b) - ramp (a+c) - ramp (a+d) - ramp (a+e) ≤
    pairFee a b + pairFee a c + pairFee a d + pairFee a e +
    pairFee b c + pairFee b d + pairFee b e + pairFee c d + pairFee c e + pairFee d e := by
  have cross : ∀ t : ℝ, 1/5 < t →
      (1-a + ramp t)/2 - 1/3 + a/4 ≤ pairFee a t + ramp (a+t) := by
    intro t ht
    have H := affine_charge ha (show 0 ≤ t by linarith)
    rw [ramp_start ha', show loss (a+t) = 0 from if_neg (by linarith)] at H
    unfold pairFee
    rw [if_pos ⟨ha', ht⟩]
    linarith [(ramp_nonneg (show 0 ≤ a+t by linarith)).1]
  have outer : ∀ x y : ℝ, 1/5 < x → 1/5 < y →
      (ramp x + ramp y)/2 - 1/3 ≤ pairFee x y ∧ 0 ≤ pairFee x y := by
    intro x y hx hy
    have hx' : 0 ≤ x := by linarith
    have hy' : 0 ≤ y := by linarith
    have H := affine_charge hx' hy'
    rw [ramp_stop (by linarith : 6/25 ≤ x+y), show loss (x+y) = 0 from if_neg (by linarith)] at H
    unfold pairFee
    rw [if_neg (show ¬(x ≤ 1/5 ∧ 1/5 < y) from fun h => (not_le.mpr hx) h.1)]
    constructor <;> linarith [(charge_bounds hx' hy').1]
  linarith only [cross b hb, cross c hc, cross d hd, cross e he, outer b c hb hc,
    outer b d hb hd, outer b e hb he, outer c d hc hd, outer c e hc he, outer d e hd he]

/-- Every competitor to (T,R) forces a marked prime in the reserved
intervals or an extra prime in a reserved interval or matching bin.
P denotes the reserved primes, B those in a bin of T. -/
theorem collision {T R V W P B : Finset ι}
    (hne : (T, R) ≠ (V, W)) (hw : W.Nonempty) (hwP : W ⊆ P)
    (hvw : Disjoint V W)
    (hkey : ∀ i ∈ W, i ∈ R → W.card = R.card ∧ V.card = T.card ∧ V ⊆ B) :
    (∃ i ∈ T, i ∈ P) ∨ (∃ i ∈ W, i ∉ T ∪ R) ∨
      (∃ i ∈ V, i ∉ T ∪ R ∧ i ∈ B) := by
  by_contra! h
  have sub : W ⊆ R := by
    intro i hi
    rcases mem_union.mp (h.2.1 i hi) with ht|hr
    · exact (h.1 i ht (hwP hi)).elim
    · exact hr
  obtain ⟨i, hi⟩ := hw
  obtain ⟨e, f, g⟩ := hkey i hi (sub hi)
  have he := eq_of_subset_of_card_le sub e.ge
  subst W
  have sv : V ⊆ T := by
    intro j hj
    by_contra hy
    have hn : j ∉ T ∪ R := by
      intro hk
      exact (mem_union.mp hk).elim hy (disjoint_left.mp hvw hj)
    exact h.2.2 j hj hn (g hj)
  have hv := eq_of_subset_of_card_le sv f.ge
  exact hne (by rw [hv])

/-- Up to five alternatives fit in a single estimate using the neighbor. -/
theorem five_fit {a b s t : ℝ} (ha : 13/100 ≤ a) (hb : 165/1000 ≤ b)
    (hu : b ≤ 178/1000) (ha' : a ≤ b) (hs : s ≤ 4441/10000)
    (ht : t ≤ 5*(75/10000)) :
    b+1/1000 ≤ 18/100 ∧
    2*(20/100)+a+2*(s+t-a-b+474/10000) ≤ 999/1000 ∧
    2*(20/100)+5*a+2*(s+t-a-b+474/10000) ≤ 1999/1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

def f2 (x : ℝ) := x*(x-1)
def f3 (x : ℝ) := f2 x*(x-2)
def f4 (x : ℝ) := f3 x*(x-3)
def f5 (x : ℝ) := f4 x*(x-4)

/-- Size-biased Bonferroni bounds. The multiplicity is an integer. -/
theorem repeated_bounds (y : ℕ) :
    f2 y - f3 y/2 + f4 y/6 - f5 y/24 ≤ (if 2 ≤ y then (y:ℝ) else 0) ∧
    (if 2 ≤ y then (y:ℝ) else 0) ≤ f2 y - f3 y/2 + f4 y/6 ∧
    (if 5 ≤ y then (y:ℝ) else 0) ≤ f5 y/24 := by
  by_cases hy : y < 5
  · interval_cases y <;> norm_num [f5, f4, f3, f2]
  have h : 5 ≤ y := by omega
  rw [if_pos (show 2 ≤ y by omega), if_pos h]
  have hk : (5:ℝ) ≤ y := by exact_mod_cast h
  have h₁ : 0 ≤ (y:ℝ)-1 := by linarith
  have h₂ : 0 ≤ (y:ℝ)-2 := by linarith
  have h₃ : 0 ≤ (y:ℝ)-3 := by linarith
  have h₄ : 0 ≤ (y:ℝ)-4 := by linarith
  have h₅ : 0 ≤ (y:ℝ)-5 := by linarith
  have H : (y:ℝ)*4*3*2*1 ≤ f5 y := by
    unfold f5 f4 f3 f2
    gcongr <;> linarith
  unfold f5 f4 f3 f2 at *
  have hl : 0 ≤ (y:ℝ)*(y-2)*(y-3)*(y-4)*(y-5) := by positivity
  have hu : 0 ≤ (y:ℝ)*(y-2)*(y-3)*(y-4) := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hl, hu, H]

theorem repeated_share {m p r t : ℝ} (hm : 0 < m)
    (hp : 50530/10^5*m ≤ p) (hp' : p ≤ 50533/10^5*m)
    (hr : 200315/10^6*m ≤ r) (hr' : r ≤ 20171/10^5*m)
    (ht : t ≤ 1374/10^6*m) :
    3964/10^4*p < r ∧ r < 3992/10^4*p ∧ t < 69/10^4*r := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem residual_space {x t : ℝ} (hx : x ≤ 5852/10000) (ht : t ≤ 6/25) :
    2/5 < 1-x ∧ 4/25 < 1-x-t := by constructor <;> linarith

theorem overlap_cost :
    (4:ℝ)*2000*(1000001/1000000)*221*55*6 / 10^100 < 1/10^90 ∧
    (4:ℝ)*221*2^221 / 10^100 < 1/10^29 := by norm_num

theorem nonpositive_without_payment {w p : ℝ} (h : w ≤ p) : w-p+0 ≤ 0 := by linarith

theorem collision_absolute {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    |r-s| ≤ r+s := by rw [abs_le]; constructor <;> linarith

theorem cost_error {l h : ℝ} (hl : l ≤ 21) (hh : h ≤ 28000) :
    l/10^7 + 8*h/10^11 ≤ 434/10^8 ∧
    22/10 * (l/10^7 + 8*h/10^11) < 96/10^7 := by constructor <;> linarith

/-- Only the normalized deficit on integers with zero repayments is needed. -/
theorem enough_slack {e q p s u m : ℝ}
    (he : e ≤ q + 1/10^6) (hq : q = p-s) (hp : p ≤ m+434/10^8)
    (hu : u ≤ s) (hl : m-570494/10^6 ≤ u) : e ≤ 5705/10000 := by linarith

theorem slack_lower {e q p s u m : ℝ}
    (he : q ≤ e + 1/10^6) (hq : q = p-s) (hp : m-434/10^8 ≤ p)
    (hu : s-u ≤ 1/10^29) (ht : e ≤ 121851/10^5) :
    m-1218516/10^6 ≤ u := by linarith

/-- The completion of a union of prescribed factors has either parity. -/
theorem parity_bracket {l f g u r : ℝ} (hl : l ≤ f) (hf : f ≤ u)
    (hg : l ≤ g) (hu : g ≤ u) (hr : |r| ≤ 1) :
    l ≤ ((1+r)*f+(1-r)*g)/2 ∧ ((1+r)*f+(1-r)*g)/2 ≤ u := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hr
  have a : 0 ≤ 1+r := by linarith
  have b : 0 ≤ 1-r := by linarith
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl a,
    mul_le_mul_of_nonneg_left hg b, mul_le_mul_of_nonneg_left hf a, mul_le_mul_of_nonneg_left hu b]

theorem parity_gap {a h v : ℝ} (ha : 16094/10000 < a) (hh : h < 22932/10000)
    (hv : |v-h| ≤ 2/10^6) : 92559/10^5 < 2*a-v := by
  linarith [(abs_le.mp hv).2]

theorem third_parameters {a b c r u : ℝ}
    (ha : a ≤ 1/6) (hb : b ≤ a) (hc : (5/8-a-b)/5 ≤ c) (hc' : c ≤ b)
    (hr : 3/5 ≤ r) (hu' : u ≤ 5/8) :
    0 < c ∧ c < r-a-b ∧ u-a-b ≤ 5*c ∧ a+2*b < r ∧ 3*a < r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem third_placement {a b t u : ℝ} (ha : a ≤ 1/6) (hb : b ≤ a)
    (hu : 3/5 < u) (ht : u ≤ (1+t)/2) (ht' : u ≤ (2-3*t)/2) :
    2*u-1 ≤ t ∧ t ≤ (2-2*u)/3 ∧ t+2*a < u ∧ t+2*b < u := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem lower_argument {a b c t : ℝ} (hc : 0 < c)
    (hl : a+b+3*c ≤ t) (hu : t ≤ a+b+5*c) :
    1 ≤ (t-a-b)/c-2 ∧ (t-a-b)/c-2 ≤ 3 := by
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hc]
    linarith

theorem third_upper {n h g : ℝ} (hn : n ≤ 352686/10^5) (hh : 229311/10^5 ≤ h)
    (hg : 1524/10^5 < g) :
    n-g < 351162/10^5 ∧ n-g-h < 121851/10^5 := by constructor <;> linarith

end
end BitstringSieve.OverlappingProducts
