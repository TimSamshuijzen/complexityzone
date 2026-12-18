import BitstringSieve.ShortDeterminants

/-!
Finite parts of CONGRUENCE_ERRORS.md. The analytic input on trilinear
Kloosterman fractions and the sieving argument are in the note.
-/

open Finset
namespace BitstringSieve.CongruenceErrors
noncomputable section

/-- Write U = d u and V = e v. The two equations for the same
quotient m force the indicated shifted determinant. -/
theorem labelled_determinant {p y b h m d u e v : ℤ}
    (hb : b ≠ 0) (hy : y = p + 2*b*h)
    (hu : m*p = b*(d*u)+2) (hv : m*y = b*(e*v)+2) :
    (p*e)*v - (y*d)*u = 4*h := by
  simpa only [mul_assoc] using
    AnchoredCompletions.small_determinant hb hu hv hy

/-- The determinant forces integrality, with no division by b modulo d or e. -/
theorem recover_quotient {p y b h d u e v : ℤ}
    (hp : p ≠ 0) (hg : IsCoprime p (2*h)) (hy : y = p + 2*b*h)
    (he : (p*e)*v - (y*d)*u = 4*h) :
    ∃! m : ℤ, m*p = b*(d*u)+2 ∧ m*y = b*(e*v)+2 := by
  have ha : p*(e*v-d*u) = 2*h*(b*(d*u)+2) := by
    linear_combination he + d*u*hy
  have hd : p ∣ b*(d*u)+2 := hg.dvd_of_dvd_mul_left ⟨_, ha.symm⟩
  obtain ⟨m, hm⟩ := hd
  refine ⟨m, ⟨by rw [mul_comm, hm], ?_⟩, ?_⟩
  · apply mul_left_cancel₀ hp
    linear_combination -y*hm - b*he + 2*hy
  · intro j hj
    apply mul_right_cancel₀ hp
    rw [hj.1, hm, mul_comm]

/-- Thus one divisibility condition parametrizes the admissible u. -/
theorem inverse_condition {p y b h d u e : ℤ}
    (hp : p ≠ 0) (hb : b ≠ 0) (hg : IsCoprime p (2*h))
    (hy : y = p + 2*b*h) :
    (∃ m v : ℤ, m*p = b*(d*u)+2 ∧ m*y = b*(e*v)+2) ↔
      p*e ∣ (y*d)*u + 4*h := by
  constructor
  · rintro ⟨m, v, hu, hv⟩
    exact ⟨v, by linarith [labelled_determinant hb hy hu hv]⟩
  · rintro ⟨v, hv⟩
    obtain ⟨m, hm, _⟩ := recover_quotient (d := d) (u := u) (e := e) (v := v)
      hp hg hy (by linarith)
    exact ⟨m, v, hm⟩

/-- Combining the four coprimality conditions for the two large indices. -/
theorem coprime_indices {p y d e : ℤ}
    (h₁ : IsCoprime y p) (h₂ : IsCoprime d p)
    (h₃ : IsCoprime y e) (h₄ : IsCoprime d e) :
    IsCoprime (y*d) (p*e) :=
  (h₁.mul_left h₂).mul_right (h₃.mul_left h₄)

/-- Uniqueness modulo q for the inverse congruence. -/
theorem inverse_class {q n u w h : ℤ} (hg : IsCoprime q n)
    (hu : q ∣ n*u + 4*h) (hw : q ∣ n*w + 4*h) : q ∣ u-w := by
  apply hg.dvd_of_dvd_mul_left
  rw [show n*(u-w) = n*u+4*h-(n*w+4*h) by ring]
  exact dvd_sub hu hw

/-- With r n i + q j = 1, adding a small residue t modulo r leaves
just the inverse of r n modulo q in the large denominator. -/
theorem separate_phase {n q r i j h u t : ℤ}
    (hi : r*n*i + q*j = 1) (hu : q ∣ n*u + 4*h) (ht : r ∣ u-t) :
    ∃ w : ℤ, u = -4*h*r*i + t*q*j + r*q*w := by
  obtain ⟨v, hv⟩ := hu
  obtain ⟨k, hk⟩ := ht
  exact ⟨i*v+j*k, by linear_combination -u*hi + r*i*hv + q*j*hk⟩

theorem phase_converse {n q r i j h u t w : ℤ}
    (hi : r*n*i + q*j = 1) (hu : u = -4*h*r*i + t*q*j + r*q*w) :
    q ∣ n*u + 4*h ∧ r ∣ u-t := by
  constructor
  · exact ⟨4*h*j + n*t*j + n*r*w, by linear_combination n*hu - 4*h*hi⟩
  · exact ⟨-4*h*i - t*n*i + q*w, by linear_combination hu + t*hi⟩

/-- The corresponding real phases differ by an integer multiple
of the Fourier index. -/
theorem phase_frequency {q r u t h i j w : ℝ} (k : ℝ)
    (hq : q ≠ 0) (hr : r ≠ 0) (hu : u = -4*h*r*i + t*q*j + r*q*w) :
    k*u/(r*q) = (-4*h*k)*i/q + k*t*j/r + k*w := by
  rw [hu]
  field_simp
  ring

/-- Averaging the small congruences is independent of the label.
This permutation is on residue classes, not on lifted integers. -/
theorem uniform_residues {r : ℕ} (a : (ZMod r)ˣ) (F : ZMod r → ℝ)
    (S : Finset (ZMod r)) :
    ∑ i ∈ S, F (a * i) = ∑ i ∈ S.image (fun i => (a : ZMod r)*i), F i := by
  have hinj : Function.Injective (fun i : ZMod r => (a : ZMod r)*i) := by
    intro x y he
    simpa [← mul_assoc] using congrArg (fun z : ZMod r => (↑a⁻¹ : ZMod r)*z) he
  rw [sum_image hinj.injOn]

/-- Exponent before residue-class losses. Here x and y are the
exponents of the prime scale P and step scale B. D and E refer
to the exponents of dyadic label sizes, not their product. -/
def cost (s t x y D E : ℝ) : ℝ :=
  x+(D+E)/2 + (1-s)*(x+max D E) - t*(x+y+D+E-1)

/-- The four terms of Pascadi, Corollary 4.10. -/
def terms (s t : ℝ) : Prop :=
  (s = 1/12 ∧ t = 1/3) ∨ (s = 25/286 ∧ t = 79/286) ∨
  (s = 3/28 ∧ t = 79/700) ∨ (s = 1 ∧ t = -(1/2))

theorem error_exponent {s t x y D E : ℝ} (ht : terms s t)
    (hx : x ≤ 206/1000) (hy : 203/1000 ≤ y) (hz : y ≤ 204/1000)
    (hd : D ≤ 3255/10000) (he : E ≤ 3255/10000) :
    cost s t x y D E + 7/1000000 < 99998/100000 := by
  have hm := max_le hd he
  unfold cost
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith

theorem residue_loss {s t : ℝ} (ht : terms s t) :
    0 ≤ 5+(1-s)-t ∧ 5+(1-s)-t ≤ 7 := by
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

theorem product_range {D E : ℝ} (hd : D ≤ 3255/10000) (he : E ≤ 3255/10000) :
    D+E ≤ 651/1000 := by linarith

theorem sieve_budget :
    (4:ℝ)/10000000 < 1/1000000 ∧
    99998/100000 + (8:ℝ)/10000000 < 99999/100000 := by norm_num

/-- Two natural examples of the increase, and the obstruction for
two complete labels. -/
theorem examples :
    (202:ℝ)/1000 + 1235/10000 = 3255/10000 ∧
    (2:ℝ)*(200/1000 + 1255/10000) = 651/1000 ∧
    (2:ℝ)*(201/1000 + 1929/10000) > 651/1000 := by norm_num

theorem full_range_cost :
    1126/1000 < cost (3/28) (79/700) (206/1000) (203/1000)
      (402/1000) (402/1000) := by
  norm_num [cost]

/-- At the zero frequency, subtraction of the reciprocal mean
at the unit label kills the unrestricted product. -/
theorem center_at_one {α : Type*} [DecidableEq α] (S : Finset α)
    (one : α) (h : one ∈ S) (f : α → ℝ) :
    (∑ i ∈ S, (f i - if i = one then ∑ j ∈ S, f j else 0)) = 0 := by
  rw [sum_sub_distrib]
  simp [h]

theorem excluded_mass {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → ℝ) (g : β → ℝ) (ok : α → β → Prop) [∀ i j, Decidable (ok i j)]
    (hf : ∑ i ∈ S, f i = 0) :
    (∑ i ∈ S, ∑ j ∈ T, if ok i j then f i*g j else 0) =
      -(∑ i ∈ S, ∑ j ∈ T, if ok i j then 0 else f i*g j) := by
  rw [eq_neg_iff_add_eq_zero]
  have h : (∑ i ∈ S, f i)*(∑ j ∈ T, g j) = 0 := by rw [hf, zero_mul]
  rw [sum_mul_sum] at h
  refine Eq.trans ?_ h
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> ring

/-- Combining the old constant test with the new centered one. -/
theorem restore_mean {α : Type*} (S : Finset α) (F G : α → ℝ) (C : ℝ) :
    (∑ i ∈ S, (F i-C)^2) ≤
      2*(∑ i ∈ S, (F i-C*G i)^2) + 2*C^2*(∑ i ∈ S, (G i-1)^2) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (F i - 2*C*G i+C)]

end
end BitstringSieve.CongruenceErrors
