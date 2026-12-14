import BitstringSieve.OrderedCorrection

/-!
See GROUPED_FACTORS.md. The correction at a product must respect the
set of usable divisors, which need not be closed under taking divisors.
This file proves the masked inversion and size comparisons.
-/

open Nat Finset ArithmeticFunction
namespace BitstringSieve.GroupedFactors
noncomputable section

def mask (E : ℕ → Prop) [DecidablePred E] (f : ArithmeticFunction ℤ) :
    ArithmeticFunction ℤ :=
  ⟨fun n => if E n then f n else 0, by simp⟩

def correction (E : ℕ → Prop) [DecidablePred E] (H U : ArithmeticFunction ℤ) :
    ℕ → ArithmeticFunction ℤ
  | 0 => 0
  | j+1 => mask E (H - correction E H U j * (U-1))

variable {E : ℕ → Prop} [DecidablePred E] {H U : ArithmeticFunction ℤ}

theorem inactive {n : ℕ} (h : ¬ E n) (j : ℕ) :
    correction E H U j n = 0 := by
  cases j <;> simp [correction, mask, h]

/-- Every further round has to pay for a nontrivial factor of size at least D. -/
theorem stable {D : ℕ} (hU : ∀ i, i < D → (U-1) i = 0) (j n : ℕ) (hn : n < D^j) :
    correction E H U (j+1) n = correction E H U j n := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero] at hn
    simp [show n = 0 by omega]
  | succ j ih =>
    have he : (correction E H U (j+1) * (U-1)) n =
        (correction E H U j * (U-1)) n := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      refine sum_congr rfl fun x hx => ?_
      by_cases h : x.2 < D
      · simp [hU _ h]
      have hl : x.1 < D^j := by
        by_contra! h'
        rw [pow_succ, ← (mem_divisorsAntidiagonal.mp hx).1] at hn
        exact (not_le_of_gt hn) (Nat.mul_le_mul h' (le_of_not_gt h))
      rw [ih _ hl]
    change (if E n then H n - (correction E H U (j+1) * (U-1)) n else 0) =
      if E n then H n - (correction E H U j * (U-1)) n else 0
    rw [he]

/-- At every active product we get back the prescribed coefficient. -/
theorem restore {D j n : ℕ} (hU : ∀ i, i < D → (U-1) i = 0)
    (hn : n < D^j) (ha : E n) :
    (correction E H U j * U) n = H n := by
  have h := stable (E := E) (H := H) hU j n hn
  change (if E n then H n - (correction E H U j * (U-1)) n else 0) =
    correction E H U j n at h
  rw [if_pos ha, mul_sub, mul_one] at h
  change H n - ((correction E H U j * U) n - correction E H U j n) =
    correction E H U j n at h
  omega

def short (u : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => ThreePrimeRegion.cofactor n u, by simp [ThreePrimeRegion.cofactor]⟩

theorem short_unit (u i : ℕ) (hi : i < u+1) : (short u - 1) i = 0 := by
  change ThreePrimeRegion.cofactor i u - (1 : ArithmeticFunction ℤ) i = 0
  have he : i.divisors.filter (fun d => d ≤ u) = i.divisors := by
    refine filter_true_of_mem fun d hd => ?_
    have h := Nat.mem_divisors.mp hd
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1).trans (by omega)
  rw [ThreePrimeRegion.cofactor, he, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      sub_self]

/-- On a product with a large prime, no active divisor can use the prime.
This proves the full finite cancellation, including all inactive divisors. -/
theorem cancel {r u k j : ℕ} (hr : r.Prime) (hu : u < r)
    (hk : k ≠ 0) (ha : E k) (hlarge : ∀ d, E d → ¬ r ∣ d)
    (hj : k < (u+1)^j) :
    (correction E H (short u) j * short u) (r*k) = H k := by
  let C := correction E H (short u) j
  have he : (C * short u) (r*k) = (C * short u) k := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun a b => C a * short u b),
        Nat.sum_divisorsAntidiagonal (fun a b => C a * short u b)]
    have sub : k.divisors ⊆ (r*k).divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (Nat.mem_divisors.mp hd).1 r,
        mul_ne_zero hr.ne_zero hk⟩
    rw [← sum_subset sub (f := fun d => C d * short u (r*k/d)) (by
      intro d hd hne
      have hh : ¬ E d := by
        intro hd'
        have hc := hr.coprime_iff_not_dvd.mpr (hlarge d hd')
        exact hne (Nat.mem_divisors.mpr
          ⟨hc.symm.dvd_of_dvd_mul_left (Nat.mem_divisors.mp hd).1, hk⟩)
      simp [C, inactive hh])]
    refine sum_congr rfl fun d hd => ?_
    rw [Nat.mul_div_assoc r (Nat.mem_divisors.mp hd).1]
    exact congrArg (fun z => C d * z) (OrderedCorrection.remove_prime hr hu)
  exact he.trans (restore (short_unit u) hj ha)

/-- Guaranteed region, allowing arbitrary integer factors, including units. -/
def region (g x y z u : ℝ) : Prop :=
  x ≤ 2/5 ∧ y ≤ 2/5 ∧ z ≤ 2/5 ∧ x+g ≤ u ∧ 2*u+y+2*z ≤ 1-3*g ∧
  2*u+x+4*y+3*z ≤ 2-4*g ∧ u+x+5*y+2*z ≤ 2-3*g

def allowed (g η x y z u : ℝ) : Prop :=
  x ≤ 2/5+4*η ∧ y ≤ 2/5+4*η ∧ z ≤ 2/5+4*η ∧ x+9*g/10 ≤ u ∧
  2*u+y+2*z ≤ 1-29*g/10 ∧ 2*u+x+4*y+3*z ≤ 2-39*g/10 ∧
  u+x+5*y+2*z ≤ 2-29*g/10

theorem rounded {g η x y z u x' y' z' u' : ℝ} (h : region g x y z u)
    (hη : η ≤ g/1000) (hx : x' ≤ x+4*η) (hy : y' ≤ y+4*η)
    (hz : z' ≤ z+4*η) (hu : |u'-u| ≤ 4*η) :
    allowed g η x' y' z' u' := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  unfold allowed
  repeat' constructor
  all_goals linarith

theorem previous {x y u : ℝ} (h : OrderedCorrection.eligible x y u) :
    region (1/1000) y x 0 u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold region
  repeat' constructor
  all_goals linarith

theorem sizes {g η x y z u : ℝ} (h : allowed g η x y z u)
    (hz : 0 ≤ z) (hg : 0 < g) :
    x+y+z < 3/5-2*g ∧ x+y+z+u < 1-3*g := by
  obtain ⟨_,_,_,h₁,h₂,h₃,_⟩ := h
  constructor <;> linarith

/-- The third modulus factor can absorb a short divisor and sieve marker. -/
theorem inputs {g η x y z u d ε : ℝ} (h : allowed g η x y z u)
    (hg : 0 < g) (hd : d ≤ 11*g/10) (he : ε ≤ g/100) :
    x < u-ε ∧ 2*u+y+2*(z+d) < 1-8*ε ∧
    2*u+x+4*y+3*(z+d) < 2-15*ε ∧ u+x+5*y+2*(z+d) < 2-15*ε := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ := h
  repeat' constructor
  all_goals linarith

/-- The three constraints behind the 3/5 ceiling, with no safety margins. -/
theorem ceiling {x y z u : ℝ} (ha : x ≤ u)
    (hb : 2*u+y+2*z ≤ 1) (hc : 2*u+x+4*y+3*z ≤ 2) :
    5*(x+y+z) + 4*(u-x) ≤ 3 ∧ x+y+z ≤ 3/5 := by
  constructor <;> linarith

/-- The newer three-factor input with either sign of the fixed residue. -/
def regionP (g x y z u : ℝ) : Prop :=
  x+g ≤ u ∧ 2*u+y+2*z ≤ 1-3*g ∧ 2*u+5*y+2*z ≤ 2-3*g

def allowedP (g x y z u : ℝ) : Prop :=
  x+9*g/10 ≤ u ∧ 2*u+y+2*z ≤ 1-29*g/10 ∧ 2*u+5*y+2*z ≤ 2-29*g/10

theorem roundedP {g η x y z u x' y' z' u' : ℝ} (h : regionP g x y z u)
    (hη : η ≤ g/1000) (hx : x' ≤ x+4*η) (hy : y' ≤ y+4*η)
    (hz : z' ≤ z+4*η) (hu : |u'-u| ≤ 4*η) :
    allowedP g x' y' z' u' := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  unfold allowedP
  repeat' constructor
  all_goals linarith

theorem sizesP {g x y z u : ℝ} (h : allowedP g x y z u) (hz : 0 ≤ z)
    (hg : 0 < g) :
    x+y+z < 5/8-2*g ∧ x+y+z+u < 1-3*g := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  constructor <;> linarith

theorem inputsP {g x y z u d ε : ℝ} (h : allowedP g x y z u)
    (hg : 0 < g) (hd : d ≤ 11*g/10) (he : ε ≤ g/100) :
    x < u-ε ∧ 2*u+y+2*(z+d) < 1-15*ε ∧
    2*u+5*y+2*(z+d) < 2-40*ε := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  repeat' constructor
  all_goals linarith

theorem ceilingP {x y z u : ℝ} (ha : x ≤ u)
    (hb : 2*u+y+2*z ≤ 1) (hc : 2*u+5*y+2*z ≤ 2) :
    8*(x+y+z) + 8*(u-x) ≤ 5 ∧ x+y+z ≤ 5/8 := by
  constructor <;> linarith

section Merge
variable {S B : Type*}

/-- Each entry specifies one block and one successful choice of groups.
The weight includes the reciprocal number of singleton entries after merging. -/
structure System (S B : Type*) where
  entries : S → Finset B
  single : S → B → Bool
  next : S → B → S
  coeff : S → B → ℚ
  rank : S → ℕ
  same : ∀ s b, b ∈ entries s → single s b → next s b = s
  drop : ∀ s b, b ∈ entries s → ¬single s b → coeff s b ≠ 0 →
    rank (next s b) < rank s

variable (R : System S B) (F : S → ℚ)

def residual : ℕ → S → ℚ
  | 0, s => F s
  | j+1, s => F s - ∑ b ∈ R.entries s with ¬R.single s b,
      R.coeff s b * residual j (R.next s b)

theorem stopped (j : ℕ) (s : S) (h : R.rank s ≤ j) :
    residual R F (j+1) s = residual R F j s := by
  induction j generalizing s with
  | zero =>
    rw [residual, residual, sub_eq_self]
    apply sum_eq_zero
    intro b hb
    obtain ⟨he,hs⟩ := mem_filter.mp hb
    have hc : R.coeff s b = 0 := by
      by_contra hn
      have := R.drop s b he hs hn
      omega
    rw [hc, zero_mul]
  | succ j ih =>
    rw [residual]
    conv_rhs => rw [residual]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    by_cases hc : R.coeff s b = 0
    · simp [hc]
    obtain ⟨he,hs⟩ := mem_filter.mp hb
    have := R.drop s b he hs hc
    rw [ih _ (by omega)]

def weight (j : ℕ) (s : S) : ℚ :=
  F s - ∑ b ∈ R.entries s, R.coeff s b * residual R F j (R.next s b)

/-- A single correction using all blocks cancels every state having at
least one eligible singleton, even if both members have several. -/
theorem cancel_both (j : ℕ) (s : S) (h : R.rank s ≤ j)
    (hs : ∑ b ∈ R.entries s with R.single s b, R.coeff s b = 1) :
    weight R F j s = 0 := by
  have he : ∑ b ∈ R.entries s with R.single s b,
      R.coeff s b * residual R F j (R.next s b) = residual R F j s := by
    conv_rhs => rw [← one_mul (residual R F j s), ← hs, sum_mul]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨he,hs'⟩ := mem_filter.mp hb
    rw [R.same s b he hs']
  have ht := stopped R F j s h
  rw [residual] at ht
  rw [weight, ← sum_filter_add_sum_filter_not (R.entries s)
    (fun b => R.single s b = true), he]
  linarith

end Merge

end
end BitstringSieve.GroupedFactors
