import BitstringSieve.RoughChanges

/-!
Finite steps of JOINT_COUNTS.md. The distribution theorems, linear sieve,
integral estimates and existence of the comparison sets are outside Lean.
-/

open Finset
namespace BitstringSieve.JointCounts
noncomputable section

/-- Each new survivor is assigned to its unique least prime divisor in the band. -/
theorem first_hit {ι : Type*} (I : Finset ι) (p : ι → ℕ) (u v : ℕ) (hu : u ≤ v) :
    (I.filter fun i => u < p i).card =
      (I.filter fun i => v < p i).card +
      ∑ a ∈ Ioc u v, (I.filter fun i => p i = a).card := by
  classical
  have h : ∑ a ∈ Ioc u v, (I.filter fun i => p i = a).card =
      ∑ i ∈ I, if u < p i ∧ p i ≤ v then 1 else 0 := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp [mem_Ioc]
  rw [h, card_filter, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

/-- The factor left for the upper sieve after prescribing the least prime. -/
theorem residual_range {t : ℝ} (hl : 1/7 ≤ t) (hu : t ≤ 1/4) :
    t ≤ (1-t)/2 ∧ (1-t)/2 ≤ 3*t ∧
    2*t ≤ (1+t)/2 ∧ (1+t)/2 ≤ (2-3*t)/2 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem prefix_level {t u b : ℝ} (h : t ≤ u)
    (hb : b ≤ (1-u)/2) : t+b ≤ (1+t)/2 := by linarith

/-- Clearing denominators in the integral of the least-factor contribution. -/
theorem kernel {t : ℝ} (h : 0 < t) (h' : t < 1) :
    2 / (t*((1-t)/2)) = 4*(1/t+1/(1-t)) := by
  have ht : 1-t ≠ 0 := by linarith
  field_simp
  ring

/-- The factor given to the convolution estimate has size at most X^(1/3). -/
theorem short_factor {a b c x : ℕ} (hab : a ≤ b) (hac : a ≤ c)
    (h : a*b*c ≤ x) : a^3 ≤ x := by
  calc
    _ = a*a*a := by ring
    _ ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) hac
    _ ≤ _ := h

/-- A survivor has a single charge in the joint budget. -/
theorem joint_upper {n p a b d : ℝ} (h : p+a+b+d ≤ n) (hu : n ≤ 3546/1000) :
    a+b ≤ 3546/1000-p-d := by linarith

/-- Interpolate the count at the stricter cutoff. The missing mass is
charged only on the part of the triple count being discarded. -/
theorem weighted_lower {p a b a' b' d n loss bound g h t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : a' ≤ a) (hb : b' ≤ b)
    (hn : bound ≤ n+loss) (hc : n ≤ p+a'+b'+d)
    (hd : d ≤ 10/3*g) (h3 : b' ≤ 10/3*h) :
    bound-loss-10/3*(g+(1-t)*h) ≤ p+a+t*b := by
  have h₁ := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left hb ht
  linarith

theorem sixth_root_gain {a g : ℝ}
    (ha : 311585/100000 ≤ a) (hg : g ≤ 75644/1000000) :
    28637/10000 < a-10/3*g := by linarith

theorem half_weight {a g h : ℝ}
    (ha : 311585/100000 ≤ a) (hg : g ≤ 75644/1000000)
    (hh : h ≤ 683699/1000000) :
    17242/10000 < a-10/3*(g+(1-1/2)*h) := by linarith

theorem quarter_weight {a g h : ℝ}
    (ha : 269441/100000 ≤ a) (hg : g ≤ 39328/1000000)
    (hh : h ≤ 544633/1000000) :
    12017/10000 < a-10/3*(g+(1-1/4)*h) := by linarith

theorem semiprime_only {a g h : ℝ}
    (ha : 214246/100000 ≤ a) (hg : g ≤ 12100/1000000)
    (hh : h ≤ 384180/1000000) :
    8215/10000 < a-10/3*(g+h) := by linarith

/-- The two endpoint constraints force a semiprime contribution and
a dependent interval for triples if the prime contribution is small. -/
theorem joint_interval {p a b ε : ℝ}
    (ha : 8215/10000 ≤ p+a+ε)
    (hl : 28637/10000 ≤ p+a+b+ε)
    (hu : p+a+b ≤ 3546/1000+ε) :
    8215/10000-p-ε ≤ a ∧ 28637/10000-p-a-ε ≤ b ∧
    b ≤ 3546/1000-p-a+ε ∧ b ≤ 27245/10000+2*ε := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem improves_target :
    (28637:ℝ)/10000 - 28029/10000 = 608/10000 ∧
    (3546:ℝ)/1000 - 28637/10000 = 6823/10000 := by norm_num

/-- Any one of the tested linear forms can supply a positive lower bound. -/
theorem positive_of_slack {p a b t c ε δ : ℝ} (h : c ≤ p+a+t*b+ε)
    (hu : a+t*b ≤ c-δ) (hs : ε < δ) : 0 < p := by linarith

/-- The comparison labels have nonnegative intensity. -/
theorem intensity {r : ℝ} (hr : |r| ≤ 1) (j : ℕ) :
    0 ≤ 1+r*(-1)^j ∧ 1+r*(-1)^j ≤ 2 := by
  have h : |r*(-1)^j| ≤ 1 := by simpa [abs_mul, abs_pow] using hr
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem split_sign (r : ℝ) (i j : ℕ) :
    1+r*(-1)^(i+j) = 1+(r*(-1)^i)*(-1)^j := by rw [pow_add, mul_assoc]

theorem parity_contrast (r a b : ℝ) :
    (1+r)*a+(1-r)*b = a+b+r*(a-b) := by ring

/-- A mixed example still exceeds the improved joint threshold. -/
theorem mixed_obstruction {a b : ℝ} (ha : 16094/10000 ≤ a)
    (hb : 6836/10000 ≤ b) :
    2987/1000 < (1+3/4)*a+(1-3/4)*b := by linarith

theorem even_obstruction {a : ℝ} (ha : 16094/10000 ≤ a) :
    32187/10000 < (1+1)*a := by linarith

end
end BitstringSieve.JointCounts
