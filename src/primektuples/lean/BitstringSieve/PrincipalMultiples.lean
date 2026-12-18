import BitstringSieve.CrossModuli
import Mathlib.NumberTheory.ArithmeticFunction

/-!
See PRINCIPAL_MULTIPLES.md. We use the divisor expression for the
Ramanujan sum. The spectral estimate for triple convolutions is external.
-/
open Nat ArithmeticFunction Finset
open scoped ComplexConjugate

namespace BitstringSieve.PrincipalMultiples
noncomputable section

def ram (d n : ℕ) : ℤ :=
  ∑ e ∈ (d.gcd n).divisors, μ (d/e) * (e : ℤ)

/-- Re-express the shifted Ramanujan sum using every divisor of d. -/
theorem ram_divisors (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (ram d n : ℂ) = ∑ l ∈ d.divisors,
      if l ∣ n then (μ (d/l) : ℂ)*l else 0 := by
  have hs : (d.gcd n).divisors = d.divisors.filter (fun l => l ∣ n) := by
    ext l
    have hg : d.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left n hd).ne'
    simp [Nat.mem_divisors, hg, hd.ne', Nat.dvd_gcd_iff]
  rw [ram, hs, sum_filter, Int.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- Reducing the complete additive sum into primitive denominators
and inverting gives the divisor formula. -/
theorem divisor_formula (c : ℕ → ℂ) (n : ℕ)
    (hc : ∀ d > 0, ∑ e ∈ d.divisors, c e = if d ∣ n then (d : ℂ) else 0)
    {d : ℕ} (hd : 0 < d) : c d = (ram d n : ℂ) := by
  have hi := (sum_eq_iff_sum_mul_moebius_eq (f := c)
    (g := fun j => if j ∣ n then (j : ℂ) else 0)).mp hc d hd
  rw [Nat.sum_divisorsAntidiagonal'
    (fun j e => (μ j : ℂ) * if e ∣ n then (e : ℂ) else 0)] at hi
  rw [← hi, ram_divisors n hd]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- Each prime of the right-hand product exceeds the multiplier. -/
theorem rough_product {v p q j f : ℕ} (hv : 0 < v)
    (hp : p.Prime) (hq : q.Prime) (hj : j.Prime) (hf : f.Prime)
    (hp' : v < p) (hq' : v < q) (hj' : v < j) (hf' : v < f) :
    (p*q*j*f).Coprime v := by
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨hp.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hv hp'),
    hq.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hv hq')⟩,
    hj.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hv hj')⟩,
    hf.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hv hf')⟩

theorem same_gcd {n v : ℕ} (l : ℕ) (hn : n.Coprime v) :
    (l*v).gcd n = l.gcd n := by
  apply Nat.dvd_antisymm
  · have hc := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right (l*v) n) hn
    exact Nat.dvd_gcd (hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) v)
      (Nat.gcd_dvd_right _ _)

/-- A shared prime remains in l/e because e divides the rough input. -/
theorem remaining_prime {l v e : ℕ} (he : e ∣ l) (hc : e.Coprime v)
    (h : ¬ l.Coprime v) : ¬ Squarefree ((l/e)*v) := by
  intro hs
  have h' := Nat.coprime_mul_iff_left.mpr
    (And.intro (Nat.coprime_of_squarefree_mul hs) hc)
  rw [Nat.div_mul_cancel he] at h'
  exact h h'

theorem ram_multiple {l v n : ℕ} (hn : n.Coprime v) :
    ram (l*v) n = if l.Coprime v then μ v * ram l n else 0 := by
  unfold ram
  rw [same_gcd l hn]
  split_ifs with h
  · rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    have ht := (Nat.mem_divisors.mp he).1.trans (Nat.gcd_dvd_left _ _)
    have hc := Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd ht) h
    rw [Nat.mul_comm l v, Nat.mul_div_assoc v ht,
      isMultiplicative_moebius.map_mul_of_coprime hc.symm, mul_assoc]
  · refine sum_eq_zero fun e he => ?_
    have ht := (Nat.mem_divisors.mp he).1.trans (Nat.gcd_dvd_left _ _)
    have hc := Nat.Coprime.of_dvd_left
      ((Nat.mem_divisors.mp he).1.trans (Nat.gcd_dvd_right _ _)) hn
    rw [Nat.mul_comm l v, Nat.mul_div_assoc v ht, Nat.mul_comm v (l/e),
      moebius_eq_zero_of_not_squarefree (remaining_prime ht hc h), zero_mul]

def response (I : Finset ℕ) (b : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ n ∈ I, b n * (ram d n : ℂ)

theorem response_multiple (I : Finset ℕ) (b : ℕ → ℂ) (l v : ℕ)
    (hc : ∀ n ∈ I, n.Coprime v) :
    response I b (l*v) =
      if l.Coprime v then (μ v : ℂ) * response I b l else 0 := by
  unfold response
  by_cases h : l.Coprime v
  · rw [if_pos h, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [ram_multiple (hc n hn), if_pos h, Int.cast_mul]
    ring
  · rw [if_neg h]
    refine sum_eq_zero fun n hn => ?_
    rw [ram_multiple (hc n hn), if_neg h, Int.cast_zero, mul_zero]

/-- The two Möbius factors have the same sign. The square is one
on squarefree multipliers and zero otherwise. -/
theorem multiple_weight (I : Finset ℕ) (b : ℕ → ℂ) (l v : ℕ) (w : ℂ)
    (hc : ∀ n ∈ I, n.Coprime v) :
    (μ v : ℂ) / (l*v).totient * w * conj (response I b (l*v)) =
    if l.Coprime v ∧ Squarefree v then
      conj (response I b l) / l.totient * (w / v.totient) else 0 := by
  rw [response_multiple I b l v hc]
  by_cases h : l.Coprime v
  · rw [if_pos h, Nat.totient_mul h, Nat.cast_mul, map_mul, map_intCast]
    have hs : (μ v : ℂ)^2 = if Squarefree v then (1:ℂ) else 0 := by
      rw [← Int.cast_pow, moebius_sq, Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [show (μ v : ℂ) / ((l.totient : ℂ)*v.totient) * w *
          ((μ v : ℂ)*conj (response I b l)) =
        (μ v : ℂ)^2 * (conj (response I b l) / l.totient * (w / v.totient)) by
          simp only [div_eq_mul_inv, mul_inv]
          ring, hs]
    by_cases h' : Squarefree v
    · rw [if_pos h', one_mul, if_pos (And.intro h h')]
    · rw [if_neg h', zero_mul, if_neg (fun h'' => h' h''.2)]
  · simp [h]

theorem kernel (I V : Finset ℕ) (b w : ℕ → ℂ) (l : ℕ)
    (hc : ∀ v ∈ V, ∀ n ∈ I, n.Coprime v) :
    (l : ℂ) * (∑ v ∈ V, (μ v : ℂ) / (l*v).totient * w v *
      conj (response I b (l*v))) =
    (l : ℂ) * (conj (response I b l) / l.totient *
      ∑ v ∈ V.filter (fun v => l.Coprime v ∧ Squarefree v), w v / v.totient) := by
  rw [mul_sum (a := conj (response I b l) / (l.totient : ℂ)), sum_filter]
  exact congrArg (fun z : ℂ => (l : ℂ) * z)
    (sum_congr rfl fun v hv => multiple_weight I b l v (w v) (hc v hv))

/-- Limiting exponents of K = sr, J = ℓ and M = ab. The formula
for K uses the retained product scale, including the case s = 1. -/
theorem group_lengths {a b j s r : ℝ}
    (ha : 201/1000 ≤ a) (ha' : a ≤ 202/1000)
    (hb : 203/1000 ≤ b) (hb' : b ≤ 204/1000)
    (hj : 1929/10000 ≤ j) (hj' : j ≤ 1/5)
    (h : a+b+j+s+r = 1) :
    404/1000 ≤ a+b ∧ a+b ≤ 406/1000 ∧
    394/1000 ≤ s+r ∧ s+r ≤ 4031/10000 ∧
    594/1000 ≤ s+r+j ∧ s+r+j ≤ 596/1000 ∧
    s+r+4*j ≤ 1196/1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- All the size inequalities from Maynard, Proposition 8.3, on
taking logarithms to base X. The lower cutoff for the modulus is
handled separately by choosing the logarithmic saving. -/
theorem triple_range {a b j s r u ε : ℝ}
    (ha : 201/1000 ≤ a) (ha' : a ≤ 202/1000)
    (hb : 203/1000 ≤ b) (hb' : b ≤ 204/1000)
    (hj : 1929/10000 ≤ j) (hj' : j ≤ 1/5)
    (h : a+b+j+s+r = 1)
    (hε : 0 < ε) (hε' : ε ≤ 1/100000) (hu : u + 10*ε < 2341/4000) :
    ε < s+r ∧ ε < j ∧ ε < a+b ∧ u < 7/10-ε ∧
    u+ε < s+r+j ∧ u+(s+r) < 1-2*ε ∧
    s+r+j+u/7 < 153/224-10*ε ∧ s+r+4*j+u < 57/32-10*ε := by
  obtain ⟨h₁, _, h₂, h₃, h₄, h₅, h₆⟩ :=
    group_lengths ha ha' hb hb' hj hj' h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem concrete_range :
    (585:ℝ)/1000 + 10*(1/100000) < 2341/4000 := by norm_num

/-- At each frequency one can take absolute values even before
summing over the different multiples of a given odd modulus. -/
theorem multiple_bound (H : Finset ℕ) (V : ℕ → Finset ℕ)
    (w : ℕ → ℕ → ℂ) (E : ℕ → ℂ) {M D : ℝ} (hm : 0 ≤ M)
    (hw : ∀ l ∈ H, ∑ v ∈ V l, ‖w l v‖ ≤ M)
    (he : ∑ l ∈ H, ‖E l‖ ≤ D) :
    ∑ l ∈ H, ∑ v ∈ V l, ‖w l v * E l‖ ≤ M*D := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he hm)
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  simp only [norm_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hw l hl) (norm_nonneg _)

/-- The coprime main term is subtracted at the divisor modulus,
before the sum over multiples. The progression has residue -2. -/
def mean (I : Finset ℕ) (f : ℕ → ℂ) (l : ℕ) : ℂ :=
  (∑ n ∈ I, if n.Coprime l then f n else 0) / l.totient

def errorTerm (I : Finset ℕ) (f : ℕ → ℂ) (l : ℕ) : ℂ :=
  (∑ n ∈ I, if l ∣ n+2 then f n else 0) - mean I f l

theorem centered_shift (I : Finset ℕ) (f : ℕ → ℂ) {d : ℕ} (hd : 0 < d)
    (ho : ∀ n ∈ I, Odd n) :
    ∑ n ∈ I, f n * (ram d (n+2) : ℂ) =
    ∑ l ∈ d.divisors.filter Odd, (μ (d/l) : ℂ)*l *
      (errorTerm I f l + mean I f l) := by
  simp only [ram_divisors _ hd, mul_sum, errorTerm, sub_add_cancel]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : Odd l
  · rw [if_pos h]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  · rw [if_neg h]
    refine sum_eq_zero fun n hn => ?_
    have ht : ¬ l ∣ n+2 := by
      intro hl
      have he : Even l := Nat.not_odd_iff_even.mp h
      have he' : Even (n+2) := by
        obtain ⟨k, hk⟩ := hl
        rw [hk]
        exact he.mul_right k
      have hn' := ho n hn
      rw [Nat.odd_iff] at hn'
      rw [Nat.even_iff] at he'
      omega
    rw [if_neg ht, mul_zero]

/-- Absolute estimate with the actual weight from Section 5.
The hypotheses are the frequency-wise majorant on W, the Ramanujan
response, the totient multiplier and the progression discrepancies. -/
theorem principal_bound (I H : Finset ℕ) (V : ℕ → Finset ℕ)
    (b E : ℕ → ℂ) (W : ℕ → ℕ → ℂ) {B R P D : ℝ}
    (hb : 0 ≤ B) (hr : 0 ≤ R) (hp : 0 ≤ P)
    (hc : ∀ l ∈ H, ∀ v ∈ V l, ∀ n ∈ I, n.Coprime v)
    (hw : ∀ l ∈ H, ∀ v ∈ V l, ‖W l v‖ ≤ B)
    (hram : ∀ l ∈ H, ‖response I b l‖ ≤ R)
    (hφ : ∀ l ∈ H, ∑ v ∈ V l, (l : ℝ) / l.totient / v.totient ≤ P)
    (he : ∑ l ∈ H, ‖E l‖ ≤ D) :
    ∑ l ∈ H, ∑ v ∈ V l,
      ‖((l : ℂ) * ((μ v : ℂ) / (l*v).totient * W l v *
        conj (response I b (l*v)))) * E l‖ ≤ R*B*P*D := by
  refine multiple_bound H V _ E (by positivity) ?_ he
  intro l hl
  apply le_trans _ (mul_le_mul_of_nonneg_left (hφ l hl) (mul_nonneg hr hb))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [multiple_weight I b l v (W l v) (hc l hl v hv)]
  split_ifs
  · simp only [norm_mul, norm_div, Complex.norm_conj, Complex.norm_natCast]
    calc
      _ = ‖response I b l‖ * ‖W l v‖ * ((l : ℝ) / l.totient / v.totient) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (hram l hl) (hw l hl v hv) (norm_nonneg _) hr) (by positivity)
  · rw [mul_zero, norm_zero]
    positivity

end
end BitstringSieve.PrincipalMultiples
