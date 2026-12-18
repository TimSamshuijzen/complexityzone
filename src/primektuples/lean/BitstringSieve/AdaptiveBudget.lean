import BitstringSieve.ActivePairs

/-!
Finite arguments for ADAPTIVE_BUDGET.md. The distribution results,
limiting sieve estimates and integral enclosures are outside Lean.
-/

open Finset
namespace BitstringSieve.AdaptiveBudget
open BitstringSieve.MobiusTail BitstringSieve.ActivePairs
noncomputable section

/-- On ordered pairs, allow a little extra when the two primes
lie on opposite sides of the first knot. -/
def fee (a b : ℝ) : ℝ :=
  charge a b + if a ≤ 1/5 ∧ 1/5 < b then a/6 else 0

theorem fee_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ charge a b ∧ charge a b ≤ fee a b ∧ fee a b ≤ 2 := by
  obtain ⟨hl, hu⟩ := charge_bounds ha hb
  unfold fee
  split <;> refine ⟨hl, ?_, ?_⟩ <;> linarith

theorem fee_support {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 6/25) (hb : b ≤ 6/25)
    (h : 0 < fee a b) : 1/5 < a+b ∧ a+b < 67/150 := by
  unfold fee at h
  split at h
  · constructor <;> linarith
  · rw [add_zero] at h
    exact charge_support ha' hb h

theorem ramp_antitone {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : ramp y ≤ ramp x := by
  rcases le_total y (6/25) with ht | ht
  · linarith [ramp_drop h ht]
  · rw [ramp_stop ht]
    exact (ramp_nonneg hx).1

theorem ramp_last {x : ℝ} (hx : 1/5 ≤ x) (hu : x ≤ 6/25) :
    ramp x = 20*(6/25-x) := by
  unfold ramp
  rw [max_eq_left (by linarith : 1/5-x ≤ 0), max_eq_right (by linarith : 0 ≤ 6/25-x)]
  ring

/-- The second-smallest prime pays for the first when a triple is
still inside the support of the ramp. -/
theorem second_pays {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : a+2*b ≤ 6/25) (hd : 1/5 < d) (hu : d ≤ 6/25) :
    a ≤ charge b d := by
  have hb : 0 ≤ b := ha.trans hab
  rcases le_total (b+d) (6/25) with h | h
  · have H := two_active hb (show 0 ≤ d by linarith)
    rw [ramp_start (show b ≤ 1/5 by linarith), ramp_last hd.le hu,
        ramp_last (show 1/5 ≤ b+d by linarith) h] at H
    linarith
  · have H := affine_charge hb (show 0 ≤ d by linarith)
    have he : loss (b+d) = 0 := if_neg (by linarith)
    rw [ramp_start (show b ≤ 1/5 by linarith), ramp_stop h, he] at H
    linarith [(ramp_nonneg (show 0 ≤ d by linarith)).1]

def four (a b c d : ℝ) : ℝ :=
  -1+ramp a+ramp b+ramp c+ramp d
    -ramp (a+b)-ramp (a+c)-ramp (a+d)-ramp (b+c)-ramp (b+d)-ramp (c+d)
    +ramp (a+b+c)+ramp (a+b+d)+ramp (a+c+d)+ramp (b+c+d)
    -ramp (a+b+c+d)

def fees (a b c d : ℝ) : ℝ :=
  fee a b + fee a c + fee a d + fee b c + fee b d + fee c d

theorem inside_knot {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : d ≤ 6/25) (ht : 447/1000 ≤ a+b+c+d) (hi : a+b+c ≤ 6/25) :
    four a b c d ≤ fees a b c d := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd : 0 ≤ d := by linarith
  have h := three_active ha hb hc
  have h₁ := two_active ha hd
  rw [ramp_start (show a ≤ 1/5 by linarith)] at h₁
  have h₂ := second_pays ha hab (by linarith) (show 1/5 < d by linarith) hu
  have h₃ := ramp_antitone (add_nonneg hb hd) (show b+d ≤ a+b+d by linarith)
  have h₄ := ramp_antitone (add_nonneg hc hd) (show c+d ≤ a+c+d by linarith)
  unfold four fees
  rw [ramp_stop (show 6/25 ≤ b+c+d by linarith),
      ramp_stop (show 6/25 ≤ a+b+c+d by linarith)]
  linarith only [h, h₁, h₂, h₃, h₄, (charge_bounds hc hd).1,
    (fee_bounds ha hb).2.1, (fee_bounds ha hc).2.1, (fee_bounds ha hd).2.1,
    (fee_bounds hb hc).2.1, (fee_bounds hb hd).2.1, (fee_bounds hc hd).2.1]

theorem loss_cap (x : ℝ) : loss x ≤ 1/5 := by
  unfold loss
  split <;> linarith

theorem two_below {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (ha' : a ≤ 1/5) (hb' : b ≤ 1/5) :
    ramp a+ramp b+ramp c+ramp d-1-ramp (a+b)-ramp (a+c)-ramp (a+d)
      -ramp (b+c)-ramp (b+d)-ramp (c+d) ≤ fees a b c d := by
  unfold fees
  linarith only [ha', hb', ramp_start ha', ramp_start hb', two_active ha hb,
    affine_charge ha hc, affine_charge ha hd, affine_charge hb hc, affine_charge hb hd,
    loss_cap (a+c), loss_cap (a+d), loss_cap (b+c), loss_cap (b+d),
    (ramp_nonneg (add_nonneg ha hc)).1, (ramp_nonneg (add_nonneg ha hd)).1,
    (ramp_nonneg (add_nonneg hb hc)).1, (ramp_nonneg (add_nonneg hb hd)).1,
    (ramp_nonneg (add_nonneg hc hd)).1, (charge_bounds hc hd).1,
    (fee_bounds ha hb).2.1, (fee_bounds ha hc).2.1, (fee_bounds ha hd).2.1,
    (fee_bounds hb hc).2.1, (fee_bounds hb hd).2.1, (fee_bounds hc hd).2.1]

theorem one_below {a b c d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/5)
    (hb : 1/5 < b) (hc : 1/5 < c) (hd : 1/5 < d) :
    ramp a+ramp b+ramp c+ramp d-1-ramp (a+b)-ramp (a+c)-ramp (a+d)
      -ramp (b+c)-ramp (b+d)-ramp (c+d) ≤ fees a b c d := by
  have aux : ∀ x y : ℝ, 0 ≤ x → 1/5 < y →
      3*(ramp x+ramp y)-2-4*ramp (x+y) ≤ 6*charge x y := by
    intro x y hx hy
    have H := affine_charge hx (show 0 ≤ y by linarith)
    rw [show loss (x+y) = 0 from if_neg (by linarith), sub_zero] at H
    exact H
  have hb' : 0 ≤ b := by linarith
  have hc' : 0 ≤ c := by linarith
  have hd' : 0 ≤ d := by linarith
  unfold fees fee
  rw [if_pos ⟨ha', hb⟩, if_pos ⟨ha', hc⟩, if_pos ⟨ha', hd⟩,
      if_neg (show ¬(b ≤ 1/5 ∧ 1/5 < c) from fun h => (not_le.mpr hb) h.1),
      if_neg (show ¬(b ≤ 1/5 ∧ 1/5 < d) from fun h => (not_le.mpr hb) h.1),
      if_neg (show ¬(c ≤ 1/5 ∧ 1/5 < d) from fun h => (not_le.mpr hc) h.1)]
  linarith only [ramp_start ha', aux a b ha hb, aux a c ha hc, aux a d ha hd,
    aux b c hb' hc, aux b d hb' hd, aux c d hc' hd,
    (charge_bounds hb' hc').1, (charge_bounds hb' hd').1, (charge_bounds hc' hd').1,
    (ramp_nonneg (add_nonneg ha hb')).1, (ramp_nonneg (add_nonneg ha hc')).1,
    (ramp_nonneg (add_nonneg ha hd')).1, (ramp_nonneg (add_nonneg hb' hc')).1,
    (ramp_nonneg (add_nonneg hb' hd')).1, (ramp_nonneg (add_nonneg hc' hd')).1]

/-- Every uncharged quartet that can occur at full size has nonpositive score. -/
theorem four_covered {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hu : d ≤ 6/25) (ht : 447/1000 ≤ a+b+c+d)
    (hs : a+b+c+d ≤ 19/25) : four a b c d ≤ fees a b c d := by
  rcases le_total (a+b+c) (6/25) with hi | hi
  · exact inside_knot ha hab hbc hu ht hi
  have ha' : a ≤ 1/5 := by linarith
  unfold four
  rw [ramp_stop hi, ramp_stop (show 6/25 ≤ a+b+d by linarith),
      ramp_stop (show 6/25 ≤ a+c+d by linarith), ramp_stop (show 6/25 ≤ b+c+d by linarith),
      ramp_stop (show 6/25 ≤ a+b+c+d by linarith)]
  rcases le_or_gt b (1/5) with h | h
  · linarith only [two_below ha (ha.trans hab) ((ha.trans hab).trans hbc)
      (((ha.trans hab).trans hbc).trans hcd) ha' h]
  · linarith only [one_below ha ha' h (h.trans_le hbc) ((h.trans_le hbc).trans_le hcd)]

/-- Decimal safety margins after rounding exponents up. -/
theorem capacities :
    (67:ℝ)/150 + 2/100000 + 3*453/100000 + 383/10000 ≤ 499/1000 ∧
    (437:ℝ)/1000 + 2/100000 + 3*453/100000 + 474/10000 ≤ 499/1000 ∧
    (447:ℝ)/1000 + 4/100000 + 453/100000 + 474/10000 ≤ 499/1000 ∧
    (452:ℝ)/100000 < 1/221 ∧ (1:ℝ)/221 < 453/100000 := by norm_num

theorem placement_limit {x y v u d : ℝ} (hx : x+1/1000 ≤ u)
    (hy : 2*u+y+2*(v+d) ≤ 999/1000) (hz : 2*u+5*y+2*(v+d) ≤ 1999/1000) :
    x+y+v+d ≤ 6235/10000 := by linarith

/-- Two full bins of size at least 0.23556 would exceed the available space. -/
theorem group_count {x y r : ℝ} (hx : 23556/100000 ≤ x) (hy : 23556/100000 ≤ y)
    (hr : 0 ≤ r) (ht : x+y+r ≤ 3852/10000) : False := by linarith

/-- From here on, terminal means that even one more smallest slot cannot fit. -/
theorem terminal_inherited {ι : Type*} (fits : Finset ι → Prop)
    (down : ∀ A B, A ⊆ B → fits B → fits A)
    {A B : Finset ι} (h : A ⊆ B) (ha : ¬ fits A) : ¬ fits B :=
  fun hb => ha (down A B h hb)

/-- Paying only on terminal supersets makes every incoming payment
zero when a new coefficient is computed. -/
theorem no_recharge {ι : Type*} (I : Finset ι) (active : Prop) (h : active)
    (p : ι → ℝ) (hp : ∀ i ∈ I, p i ≠ 0 → ¬ active) : ∑ i ∈ I, p i = 0 := by
  apply sum_eq_zero
  intro i hi
  by_contra hn
  exact hp i hi hn h

theorem direct_charge {w prev : ℝ} (h : 0 ≤ prev) :
    w - (prev + max 0 (w-prev)) ≤ 0 ∧ max 0 (w-prev) ≤ max 0 w := by
  exact ⟨by linarith [le_max_right (0:ℝ) (w-prev)], max_le_max le_rfl (by linarith)⟩

theorem payment_size {t r k : ℕ} (h : t+r ≤ k)
    (hs : (t = 2 ∧ 3 ≤ r) ∨ (4 ≤ t ∧ 1 ≤ r)) : 5 ≤ k := by omega

/-- The gap of the upper and lower sieve functions suffices for both signs. -/
theorem payment_error {p q m e : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (hu : e ≤ 1/1000) (hp : |p-q| ≤ e*m)
    (hl : (1-e)*m ≤ q) (hh : q ≤ (1+e)*m) :
    0 ≤ (1+11/10*e)*q-p ∧ (1+11/10*e)*q-p ≤ 22/10*e*m := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hp
  have H := mul_le_mul_of_nonneg_right hu (mul_nonneg he hm)
  constructor <;> nlinarith only [H, h₁, h₂, mul_nonneg he hm,
    mul_le_mul_of_nonneg_left hl he, mul_le_mul_of_nonneg_left hh he]

theorem total_error {m₁ m₂ : ℝ} (h₁ : m₁ ≤ 21) (h₂ : m₂ ≤ 226000) :
    22/10*((1/10^7)*m₁ + (8/10^11)*m₂) < 45/10^6 := by linarith

/-- Changing the budgets affects only the higher-count sum. -/
theorem adaptive_difference {l x y q e : ℝ} (hx : q ≤ l+x) (hx' : l+x ≤ q+e)
    (hy : q ≤ l+y) (hy' : l+y ≤ q+e) : |x-y| ≤ e := by
  rw [abs_le]
  constructor <;> linarith

/-- Net compensation on the higher counts equals the debit on
the smaller ones up to the total comparison error. -/
theorem high_count_change {l x y q e c : ℝ} (h : q ≤ l-c+x) (hu : l-c+x ≤ q+e)
    (hq : q = l+y) : c ≤ x-y ∧ x-y ≤ c+e := by
  constructor <;> linarith

theorem bounded_window {k j r l : ℕ} (hk : 49 ≤ k) (h : k = j+r+l)
    (hr : r ≤ 4) : 45 ≤ j+l := by omega

theorem sufficient {e q low mid tail : ℝ}
    (h : e ≤ q+1/10^6) (hq : q ≤ low+mid+tail)
    (ht : tail ≤ 5/10^7) (hm : low+mid ≤ 5704985/10^7) :
    e ≤ 5705/10000 := by linarith

theorem wider_parameters {a b l r : ℝ} (ha : a ≤ 1/6)
    (hb : (5/8-a)/6 ≤ b) (hb' : b ≤ a) (hl : 3/5 ≤ l)
    (hr : l ≤ r) (hr' : r ≤ 5/8) :
    2*((5/8-a)/6) ≤ l-a ∧ l-a ≤ 6*((5/8-a)/6) ∧
    b ≤ l-a-b ∧ r-a-b ≤ 5*b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem upper_bound {integral density gain : ℝ}
    (hi : integral ≤ 35411/10000) (hd : 229311/100000 ≤ density)
    (hg : 809/100000 < gain) :
    integral-gain < 353301/100000 ∧ integral-gain-density < 12399/10000 := by
  constructor <;> linarith

end
end BitstringSieve.AdaptiveBudget
