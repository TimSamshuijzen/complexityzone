import BitstringSieve.Main

/-!
COMPOSITE_TUPLES.md. A finite transfer valid for every pattern.
The analytic estimates on marked divisor sums and the rough
cutoff are external to this file.
-/
open Finset Filter
open scoped Topology
namespace BitstringSieve.CompositeTuples
noncomputable section

def failures (H : Finset ℕ) (n : ℕ) := H.filter fun h => ¬ (n+h).Prime

/-- Only starts with two or more nonprimes contribute. In the
dyadic application n is large enough that these are composite. -/
def term (H : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ (failures H n).card then
    ((failures H n).card - (1:ℝ)) * ∏ h ∈ H, a h
  else 0

def correction (H : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((H.card:ℝ) - 1) * (∏ h ∈ H, a h) -
    ∑ i ∈ H, if (n+i).Prime then ∏ h ∈ H.erase i, a h else 0

variable {H : Finset ℕ} {a : ℕ → ℝ} {n : ℕ}

theorem support (hw : term H a n ≠ 0) : 2 ≤ (failures H n).card := by
  by_contra h
  exact hw (if_neg h)

theorem one_prime (ha : ∀ i ∈ H, (n+i).Prime → a i = 1) :
    (∑ i ∈ H, if (n+i).Prime then ∏ h ∈ H.erase i, a h else 0) =
      ((H.filter fun i => (n+i).Prime).card : ℝ) * ∏ h ∈ H, a h := by
  rw [← sum_filter]
  refine (sum_congr rfl (g := fun _ => ∏ h ∈ H, a h) ?_).trans ?_
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have e := mul_prod_erase H a hi
    rwa [ha i hi hp, one_mul] at e
  · rw [sum_const, nsmul_eq_mul]

theorem point (ha : ∀ i ∈ H, (n+i).Prime → a i = 1) :
    term H a n = (if ∀ i ∈ H, (n+i).Prime then (1:ℝ) else 0) + correction H a n := by
  have hc : ((H.filter fun i => (n+i).Prime).card:ℝ) + (failures H n).card =
      (H.card:ℝ) := by
    exact_mod_cast filter_card_add_filter_neg_card_eq_card (s := H) (fun i => (n+i).Prime)
  rw [correction, one_prime ha]
  have e : ((H.card:ℝ) - 1) * (∏ h ∈ H, a h) -
      ((H.filter fun i => (n+i).Prime).card : ℝ) * (∏ h ∈ H, a h) =
      ((failures H n).card - (1:ℝ)) * (∏ h ∈ H, a h) := by
    linear_combination -(∏ h ∈ H, a h) * hc
  rw [e]
  by_cases hp : ∀ i ∈ H, (n+i).Prime
  · have hf : failures H n = ∅ := by
      ext i
      constructor
      · intro hi
        obtain ⟨hi,hp'⟩ := mem_filter.mp hi
        exact (hp' (hp i hi)).elim
      · simp
    have hprod := prod_eq_one (s := H) (fun i hi => ha i hi (hp i hi))
    rw [if_pos hp]
    simp [term, hf, hprod]
  · have hf : (failures H n).Nonempty := by
      push_neg at hp
      obtain ⟨i,hi,h⟩ := hp
      exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
    rw [if_neg hp, zero_add, term]
    split_ifs with h
    · rfl
    · have hpos := card_pos.mpr hf
      rw [show (failures H n).card = 1 by omega]
      norm_num

def sumOn (f : Finset ℕ → (ℕ → ℝ) → ℕ → ℝ) (H : Finset ℕ)
    (A : ℕ → ℕ → ℝ) (q : ℕ → ℝ) (x : ℕ) :=
  ∑ n ∈ range (x+1), q n * f H (A n) n

theorem transfer (H : Finset ℕ) (x : ℕ) (A : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (ha : ∀ n ≤ x, ∀ h ∈ H, (n+h).Prime → A n h = 1)
    (hq : ∀ n ≤ x, (∀ h ∈ H, (n+h).Prime) → q n = 1) :
    sumOn term H A q x = (tupleCount H x : ℝ) + sumOn correction H A q x := by
  unfold sumOn tupleCount
  rw [← sum_boole, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hnx := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [point (ha n hnx), mul_add]
  by_cases hp : ∀ h ∈ H, (n+h).Prime
  · rw [hq n hnx hp, one_mul]
  · simp [hp]

def scale (H : Finset ℕ) (x : ℕ) :=
  singularSeries H * x / Real.log x ^ H.card

/-- A and q can depend on the endpoint and the start. In particular
one can vary the local log scale across dyadic pieces of a prefix. -/
theorem hardyLittlewood_iff (H : Finset ℕ) (A : ℕ → ℕ → ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    (ha : ∀ x, ∀ n ≤ x, ∀ h ∈ H, (n+h).Prime → A x n h = 1)
    (hq : ∀ x, ∀ n ≤ x, (∀ h ∈ H, (n+h).Prime) → q x n = 1)
    (hc : Tendsto (fun x => sumOn correction H (A x) (q x) x / scale H x)
      atTop (𝓝 0)) :
    HardyLittlewood H ↔ Tendsto (fun x => sumOn term H (A x) (q x) x / scale H x)
      atTop (𝓝 1) := by
  change Tendsto (fun x => (tupleCount H x : ℝ) / scale H x) atTop (𝓝 1) ↔ _
  constructor
  · intro h
    have e := h.add hc
    rw [add_zero] at e
    refine e.congr' (Eventually.of_forall fun x => ?_)
    dsimp
    rw [transfer H x _ _ (ha x) (hq x), add_div]
  · intro h
    have e := h.sub hc
    rw [sub_zero] at e
    refine e.congr' (Eventually.of_forall fun x => ?_)
    dsimp
    rw [transfer H x _ _ (ha x) (hq x), add_div, add_sub_cancel_right]

/-- Every rejected subset product on the original list is covered
by a product that first crossed the threshold with one extra prime. -/
theorem crossing {ι : Type*} (S : Finset ι) (p : ι → ℕ) (R Y : ℕ)
    (hR : 1 ≤ R) (hp : ∀ i ∈ S, p i ≤ Y) (h : R < ∏ i ∈ S, p i) :
    ∃ T ⊆ S, R < (∏ i ∈ T, p i) ∧ (∏ i ∈ T, p i) ≤ R * Y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at h; omega
  | @insert i S hi ih =>
    by_cases hS : R < ∏ j ∈ S, p j
    · obtain ⟨T,ht,hu⟩ := ih (fun j hj => hp j (mem_insert_of_mem hj)) hS
      exact ⟨T, ht.trans (subset_insert _ _), hu⟩
    · refine ⟨insert i S, Subset.rfl, h, ?_⟩
      rw [prod_insert hi, mul_comm]
      exact Nat.mul_le_mul (le_of_not_gt hS) (hp i (mem_insert_self _ _))

/-- Each column is one marked prime. Its budget can pay for
several copies at the finitely many collision primes. -/
theorem small_shift {ι κ : Type*} (I : Finset ι) (S : Finset κ)
    (a : ι → κ → ℝ) (budget : κ → ℝ) (R : ℝ)
    (ha : ∀ i ∈ I, ∀ j ∈ S, 0 ≤ a i j) (hR : 0 ≤ R)
    (hb : ∀ j ∈ S, (∏ i ∈ I, a i j) ≤ budget j)
    (hprod : (∏ j ∈ S, budget j) < R ^ I.card) :
    ∃ i ∈ I, (∏ j ∈ S, a i j) < R := by
  by_contra! h
  have hp : R ^ I.card ≤ ∏ i ∈ I, ∏ j ∈ S, a i j := by
    simpa only [prod_const] using
      (prod_le_prod (s := I) (f := fun _ => R) (fun _ _ => hR) h)
  rw [Finset.prod_comm] at hp
  exact not_le_of_gt hprod (hp.trans (prod_le_prod
    (fun j hj => prod_nonneg (fun i hi => ha i hi j hj)) hb))

theorem exponents :
    (1:ℚ)/4 < 13/50 ∧ (13:ℚ)/50 < 261/1000 ∧
    2*(261:ℚ)/1000+13/50 < 1 ∧
    (47:ℚ)/1000 + 2*(475/1000) < 1 ∧
    12*(47:ℚ)/1000 + 7*(475/1000) < 4 ∧
    20*(47:ℚ)/1000 + 19*(475/1000) < 10 := by norm_num

end
end BitstringSieve.CompositeTuples
