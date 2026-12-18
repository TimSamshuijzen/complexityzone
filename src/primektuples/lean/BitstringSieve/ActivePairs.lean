import BitstringSieve.MobiusTail

/-!
Finite arguments for ACTIVE_PAIRS.md. Distribution in progressions,
linear sieve estimates and numerical integration are outside Lean.
-/

open Finset
namespace BitstringSieve.ActivePairs
open BitstringSieve.MobiusTail
noncomputable section

/-- A charge for one unordered pair of active primes. -/
def charge (a b : ℝ) : ℝ :=
  if a+b ≤ 1/5 then 0 else
    max 0 (max (ramp a + ramp b - 1 - ramp (a+b))
      ((ramp a + ramp b)/2 - 1/3 - 2*ramp (a+b)/3))

theorem charge_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ charge a b ∧ charge a b ≤ 1 := by
  obtain ⟨_, h⟩ := ramp_nonneg ha
  obtain ⟨_, k⟩ := ramp_nonneg hb
  obtain ⟨l, _⟩ := ramp_nonneg (add_nonneg ha hb)
  unfold charge
  split
  · norm_num
  · exact ⟨le_max_left _ _, max_le zero_le_one (max_le (by linarith) (by linarith))⟩

theorem ramp_cap {a : ℝ} (ha : a ≤ 6/25) : ramp a ≤ 20*(6/25-a) := by
  unfold ramp
  rw [max_eq_right (by linarith : 0 ≤ 6/25-a)]
  linarith [le_max_left (0:ℝ) (1/5-a)]

theorem charge_support {a b : ℝ} (ha : a ≤ 6/25) (hb : b ≤ 6/25)
    (h : 0 < charge a b) : 1/5 < a+b ∧ a+b < 67/150 := by
  unfold charge at h
  split at h
  · exact (lt_irrefl _ h).elim
  · rename_i hsum
    have hg := (ramp_nonneg (show 0 ≤ a+b by linarith)).1
    rw [lt_max_iff, lt_max_iff] at h
    refine ⟨by linarith, ?_⟩
    rcases h with h | h | h <;> linarith [ramp_cap ha, ramp_cap hb]

theorem two_active {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ramp a + ramp b - 1 - ramp (a+b) ≤ charge a b := by
  unfold charge
  split
  · rename_i h
    linarith [two_small ha hb h]
  · exact le_max_of_le_right (le_max_left _ _)

/-- The discrepancy from dropping the second affine charge on small pairs. -/
def loss (t : ℝ) : ℝ := if t ≤ 1/5 then t else 0

theorem affine_charge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3*(ramp a+ramp b) - 2 - 4*ramp (a+b) - loss (a+b) ≤ 6*charge a b := by
  unfold charge loss
  by_cases h : a+b ≤ 1/5
  · rw [if_pos h, if_pos h, ramp_start (by linarith : a ≤ 1/5),
        ramp_start (by linarith : b ≤ 1/5), ramp_start h]
    linarith
  · rw [if_neg h, if_neg h]
    have hh : (ramp a + ramp b)/2 - 1/3 - 2*ramp (a+b)/3 ≤
        max 0 (max (ramp a + ramp b - 1 - ramp (a+b))
          ((ramp a + ramp b)/2 - 1/3 - 2*ramp (a+b)/3)) :=
      le_max_of_le_right (le_max_right _ _)
    linarith

theorem ramp_drop {s t : ℝ} (hs : s ≤ t) (ht : t ≤ 6/25) :
    t-s ≤ ramp s - ramp t := by
  by_cases h : s ≤ 1/5
  · rw [ramp_start h]
    rcases le_total t (1/5) with k | k
    · rw [ramp_start k]
      linarith
    · linarith [ramp_cap ht]
  · unfold ramp
    rw [max_eq_left (by linarith : 1/5-s ≤ 0), max_eq_left (by linarith : 1/5-t ≤ 0),
        max_eq_right (by linarith : 0 ≤ 6/25-s), max_eq_right (by linarith : 0 ≤ 6/25-t)]
    linarith

theorem loss_le {s : ℝ} (h : 0 ≤ s) : loss s ≤ s ∧ loss s ≤ 2*ramp s := by
  unfold loss
  split
  · rename_i hs
    rw [ramp_start hs]
    constructor <;> linarith
  · constructor <;> linarith [(ramp_nonneg h).1]

theorem three_active {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ramp a + ramp b + ramp c - 1 - ramp (a+b) - ramp (a+c) - ramp (b+c)
      + ramp (a+b+c) ≤ charge a b + charge a c + charge b c := by
  have ab := affine_charge ha hb
  have ac := affine_charge ha hc
  have bc := affine_charge hb hc
  have x := loss_le (add_nonneg ha hb)
  have y := loss_le (add_nonneg ha hc)
  have z := loss_le (add_nonneg hb hc)
  rcases le_total (a+b+c) (6/25) with ht | ht
  · linarith only [ab, ac, bc, x.1, y.1, z.1,
      ramp_drop (show a+b ≤ a+b+c by linarith) ht,
      ramp_drop (show a+c ≤ a+b+c by linarith) ht,
      ramp_drop (show b+c ≤ a+b+c by linarith) ht]
  · rw [ramp_stop ht]
    linarith only [ab, ac, bc, x.2, y.2, z.2]

/-- At every charged pair, the smallest extra product fits below level 1/2. -/
theorem initial_level {a b : ℝ} (h : a+b < 67/150) :
    a+b+11/1000+41/1000 < 499/1000 ∧ (9:ℝ)/221 < 41/1000 := by
  constructor <;> linarith

/-- The extra primes must be distinct and different from both marks. -/
theorem ordered_pairs {ι : Type*} [DecidableEq ι] (A : Finset ι) (P : ι → ι → Prop)
    [DecidableRel P] :
    ∑ i ∈ A, ((A.erase i).filter (P i)).card ≤ A.card*(A.card-1) := by
  calc
    _ ≤ ∑ _i ∈ A, (A.card-1) := by
      refine sum_le_sum fun i hi => ?_
      simpa only [card_erase_of_mem hi] using card_filter_le (A.erase i) (P i)
    _ = _ := by simp

/-- New positive cost requires more than the given number of extra primes. -/
theorem extra_primes {h k b : ℕ} {u c : ℝ} (hc : 0 ≤ c)
    (hh : h ≤ k*(k-1)) (hbudget : c*(b*(b-1) : ℕ) ≤ u)
    (hgain : u < c*h) : b < k := by
  by_contra! hle
  have hm := hh.trans (Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1))
  have hr : (h:ℝ) ≤ ((b*(b-1) : ℕ) : ℝ) := by exact_mod_cast hm
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hr hc).trans hbudget)) hgain

theorem two_factor_example {u : ℝ} (hu : 18/100 ≤ u) (hv : u ≤ 19/100) :
    15/100 + 1/1000 ≤ u ∧
    2*u + 14/100 + 2*(19/100+41/1000) ≤ 999/1000 ∧
    2*u + 5*(14/100) + 2*(19/100+41/1000) ≤ 1999/1000 ∧
    (499:ℝ)/1000 < 14/100 + 15/100 + 19/100 + 41/1000 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Reordering all signed corrections includes every overlapping pair. -/
theorem exchange {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : ι → ℝ) (f : ι → κ → ℝ) :
    ∑ i ∈ I, (w i - ∑ j ∈ J, f i j) =
    ∑ i ∈ I, w i - ∑ j ∈ J, ∑ i ∈ I, f i j := by
  rw [sum_sub_distrib, sum_comm (s := I) (t := J)]

theorem moment_cost {p q m : ℝ} (hm : 0 ≤ m)
    (hp : (1-2/10^8)*m ≤ p) (hp' : p ≤ (1+2/10^8)*m)
    (hq : (1-2/10^8)*m ≤ q) (hq' : q ≤ (1+2/10^8)*m) :
    0 ≤ (1+5/10^8)*q-p ∧ (1+5/10^8)*q-p ≤ 91/10^9*m := by
  constructor <;> linarith

theorem sufficient {e q r : ℝ} (h : |e-q| ≤ 1/10^6) (hq : q ≤ r)
    (hr : r ≤ 570499/10^6) : e ≤ 5705/10000 := by
  linarith [(abs_le.mp h).2]

/-- A low-count bound alone cannot dispose of this exponent configuration. -/
theorem four_small :
    let a : ℝ := 55/1000
    charge a a = 0 ∧
    -1 + 4*ramp a - 6*ramp (2*a) + 4*ramp (3*a) - ramp (4*a) = 38/100 := by
  norm_num [charge, ramp, max_def]

/-- The second factor interval keeps all upper sieve parameters at most
three and the starting lower parameter at most four. -/
theorem parameters {a b l r : ℝ} (ha' : a ≤ 1/6)
    (hb : (5/8-a)/4 ≤ b) (hb' : b ≤ a) (hl : 3/5 ≤ l)
    (hr : l ≤ r) (hr' : r ≤ 5/8) :
    2*((5/8-a)/4) ≤ l-a ∧ l-a ≤ 4*((5/8-a)/4) ∧
    b ≤ l-a-b ∧ r-a-b ≤ 3*b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Placement using the actual second exponent b. -/
theorem place_three {a b c l : ℝ} (ha : 2/15 ≤ a) (ha' : a ≤ 1/6)
    (hb : b ≤ a) (hl : 3/5 ≤ l) (hu : l ≤ (3*a+8)/14)
    (hv : l ≤ (5+3*(b-a))/8) (hs : a+b+3*c ≤ l) :
    let u := (2-2*l)/3
    let v := 2*l-1
    (c ≤ u-v ∧ a ≤ v ∧ 2*b < 1-l) ∨
    (v ≤ a+b ∧ a+b ≤ u) ∨
    (v ≤ a+c ∧ a+c ≤ u ∧ a+2*b+c ≤ l) ∨
    (v ≤ b+c ∧ b+c ≤ u ∧ 2*a+b+c ≤ l) := by
  dsimp
  by_cases h : c ≤ (2-2*l)/3 - (2*l-1)
  · left
    refine ⟨h, ?_, ?_⟩ <;> linarith
  right
  by_cases h₁ : a+b ≤ (2-2*l)/3
  · left
    constructor <;> linarith
  right
  by_cases h₂ : a+c ≤ (2-2*l)/3
  · left
    refine ⟨?_, h₂, ?_⟩ <;> linarith
  right
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A set of active factors can use any disjoint grouping allowed
by the factor of the neighbor. -/
theorem grouped_level {x y z u : ℝ} (ht : x+y+z ≤ 54/100)
    (hx : x+1/1000 ≤ u) (hx' : u ≤ x+1/100)
    (hy : 21/100 ≤ y) (hy' : y ≤ 25/100) :
    x+1/1000 ≤ u ∧ 2*u+y+2*(z+52/1000) ≤ 999/1000 ∧
    2*u+5*y+2*(z+52/1000) ≤ 1999/1000 := by
  refine ⟨hx, ?_, ?_⟩ <;> linarith

section
variable {ι : Type*}

/-- Charge all eligible subsets of one size. The kernel is allowed to
depend on the ambient set. Its diagonal value must be one. -/
def update (E : Finset ι → Prop) [DecidablePred E]
    (K : Finset ι → Finset ι → ℝ) (j : ℕ) (w : Finset ι → ℝ) (A : Finset ι) :=
  w A - ∑ B ∈ (A.powersetCard j).filter E, max 0 (w B) * K B A

theorem update_below (E : Finset ι → Prop) [DecidablePred E]
    (K : Finset ι → Finset ι → ℝ) (j : ℕ) (w : Finset ι → ℝ) (A : Finset ι)
    (h : A.card < j) : update E K j w A = w A := by
  have he : A.powersetCard j = ∅ := by
    ext B
    have hn : B ∉ A.powersetCard j := by
      intro hB
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
      have hm := card_le_card hs
      omega
    simp [hn]
  simp [update, he]

theorem update_same (E : Finset ι → Prop) [DecidablePred E]
    (K : Finset ι → Finset ι → ℝ) (diag : ∀ B, K B B = 1)
    (w : Finset ι → ℝ) (A : Finset ι) (h : E A) :
    update E K A.card w A ≤ 0 := by
  have he : A.powersetCard A.card = {A} := by
    ext B
    rw [mem_powersetCard, mem_singleton]
    exact ⟨fun hB => eq_of_subset_of_card_le hB.1 hB.2.ge,
      by rintro rfl; exact ⟨Subset.rfl, rfl⟩⟩
  have hf : ({A} : Finset (Finset ι)).filter E = {A} := by
    ext B
    simp only [mem_filter, mem_singleton]
    exact ⟨And.left, by rintro rfl; exact ⟨rfl, h⟩⟩
  rw [update, he, hf, sum_singleton, diag, mul_one]
  exact sub_nonpos.mpr (le_max_right _ _)

/-- At step j+4 only sets of at least that size can change. -/
def repeatCharge (E : Finset ι → Prop) [DecidablePred E]
    (K : Finset ι → Finset ι → ℝ) (w : Finset ι → ℝ) : ℕ → Finset ι → ℝ
  | 0 => w
  | j+1 => update E K (j+4) (repeatCharge E K w j)

theorem no_positive (E : Finset ι → Prop) [DecidablePred E]
    (K : Finset ι → Finset ι → ℝ) (diag : ∀ B, K B B = 1)
    (w : Finset ι → ℝ) (hw : ∀ A, A.card ≤ 3 → w A ≤ 0)
    (j : ℕ) (A : Finset ι) (h : A.card ≤ j+3) (he : A.card ≤ 3 ∨ E A) :
    repeatCharge E K w j A ≤ 0 := by
  induction j with
  | zero => exact hw A h
  | succ j ih =>
    rw [repeatCharge]
    by_cases hlt : A.card < j+4
    · rw [update_below _ _ _ _ _ hlt]
      exact ih (by omega)
    · have hcard : j+4 = A.card := by omega
      rw [hcard]
      exact update_same E K diag _ A (he.resolve_left (by omega))

end

theorem new_upper {u h g : ℝ} (hu : u ≤ 35411/10000) (hh : 229311/100000 ≤ h)
    (hg : 177/100000 < g) : u-g-h < 124622/100000 := by linarith

end
end BitstringSieve.ActivePairs
