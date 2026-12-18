import BitstringSieve.NeighborCorrelations

/-!
Finite steps of ROUGH_CHANGES.md. The distribution results,
linear sieve and asymptotic comparisons are outside Lean.
-/

open Finset
namespace BitstringSieve.RoughChanges
noncomputable section

/-- A nontrivial common factor of two positions divides their distance. -/
theorem no_shared_divisor {m a d : ℕ} (hm : d ∣ m) (ha : 0 < a) (hd : a < d) :
    ¬ d ∣ m+a := by
  intro h
  exact not_le_of_gt hd (Nat.le_of_dvd ha ((Nat.dvd_add_right hm).mp h))

/-- The factor on the opposite corner cannot occur on any of
the three positions which are rough through the cutoff. -/
theorem opposite_divisor {m a q : ℕ} (hm : 2 ≤ m)
    (ha : 2 < a) (hq : q ∣ m-2+a) (hn : ¬ q ∣ m)
    (hl : ¬ q ∣ m-2) (hr : ¬ q ∣ m+a) :
    ¬ q ∣ a-2 ∧ ¬ q ∣ a ∧ ¬ q ∣ 2 := by
  refine ⟨fun h => hn ?_, fun h => hl ?_, fun h => hr ?_⟩
  · have e : m-2+a = m+(a-2) := by omega
    rw [e] at hq
    exact (Nat.dvd_add_left h).mp hq
  · exact (Nat.dvd_add_left h).mp hq
  · have e : m+a = m-2+a+2 := by omega
    rw [e]
    exact dvd_add hq h

/-- Each factor strictly exceeds the cutoff. At the endpoint
we can exclude the full number of factors. -/
theorem product_cutoff {ι : Type*} (I : Finset ι) (p : ι → ℕ)
    {z : ℕ} (h : ∀ i ∈ I, z < p i) (hi : I.Nonempty) :
    z^I.card < ∏ i ∈ I, p i := by
  classical
  obtain ⟨i, hi⟩ := hi
  by_cases hz : z = 0
  · rw [hz, zero_pow (card_pos.mpr ⟨i, hi⟩).ne']
    exact prod_pos fun j hj => lt_of_le_of_lt (Nat.zero_le _) (h j hj)
  have he : z^I.card = ∏ _i ∈ I, z := by simp
  rw [he, ← mul_prod_erase _ _ hi, ← mul_prod_erase I p hi]
  have h₁ : ∀ j ∈ I.erase i, z ≤ p j :=
    fun j hj => (h j (mem_erase.mp hj).2).le
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (h i hi) (prod_pos fun _ _ => Nat.pos_of_ne_zero hz))
    (Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) h₁))

/-- On the marked crossing, the raw changes have opposite signs. -/
theorem negative_crossing (p q : ℝ) :
    (p-0)*(0-q) = -(p*q) := by ring

/-- Cost of the two centering terms at a marked crossing. -/
theorem centered_crossing (p q u v : ℝ) :
    -((p-u)*(-q-v)) - p*q = p*v - u*q - u*v := by ring

/-- The average label weights over residue classes add to the
entire mass, including empty classes. -/
theorem class_mass {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (A : Finset α) (r : ι → α) (w : ι → ℝ) (hr : ∀ i ∈ I, r i ∈ A) :
    (∑ a ∈ A, ∑ i ∈ I, if r i = a then w i else 0) = ∑ i ∈ I, w i := by
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by simp [hr i hi]

theorem class_energy {α : Type*} (A : Finset α) (w : α → ℝ)
    {B : ℝ} (h : ∀ a ∈ A, 0 ≤ w a ∧ w a ≤ B) :
    (∑ a ∈ A, w a ^ 2) ≤ B * ∑ a ∈ A, w a := by
  rw [mul_sum]
  exact sum_le_sum fun a ha => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h a ha).2 (h a ha).1

/-- Centering the cross count and removing starts combine in
mean square. -/
theorem paired_error (a b c : ℝ) :
    (a-c)^2 ≤ 2*((a-b)^2+(b-c)^2) := by
  nlinarith [sq_nonneg (a-2*b+c)]

/-- A lower bound for all survivors and an upper sieve for
the discarded products give a lower bound for the marked sum. -/
theorem sieve_transfer {p g r a b : ℝ}
    (hl : a ≤ p+g+r) (hu : r ≤ 4*b) : a - 4*b ≤ p+g := by linarith

theorem sixth_root {a u v : ℝ} (ha : 310555/100000 ≤ a)
    (hu : u ≤ 74769/1000000) (hv : v ≤ 875/1000000) :
    28029/10000 < a-4*(u+v) := by linarith

theorem fifth_root {a u v : ℝ} (ha : 216663/100000 ≤ a)
    (hu : u ≤ 14889/1000000) (hv : v ≤ 87185/1000000) :
    17583/10000 < a-4*(u+v) := by linarith

theorem model_sixth {a b : ℝ}
    (ha : a ≤ 1609451/1000000) (hb : b ≤ 683699/1000000) :
    a+b < 22932/10000 := by linarith

theorem model_fifth {a b c : ℝ}
    (ha : a ≤ 1386306/1000000) (hb : b ≤ 406105/1000000)
    (hc : 87170/1000000 ≤ c) :
    a+b-c < 17053/10000 := by linarith

/-- All crossing statistics use the same normalized prime count p.
The error allowance includes both the sieve and the shift transfer. -/
theorem marked_bound {p g a c ε : ℝ} (h : a ≤ p+g+ε)
    (hc : g-c ≤ ε) : a-c-2*ε ≤ p := by linarith

theorem simultaneous_tests {p g a c b d ε : ℝ} (h : a ≤ p+g+ε)
    (h' : b ≤ p+d+ε) (hc : g ≤ c+ε) :
    max (a-c-2*ε) (b-d-ε) ≤ p := by
  exact max_le (by linarith) (by linarith)

/-- A positive count on arbitrarily large samples follows as
soon as a good shift has enough slack in its crossing bound. -/
theorem positive_of_crossing {p g a c ε δ : ℝ}
    (h : a ≤ p+g+ε) (hc : g-c ≤ ε)
    (hgap : c ≤ a-δ) (he : 2*ε < δ) : 0 < p :=
  lt_of_lt_of_le (by linarith) (marked_bound h hc)

theorem margins :
    (28029:ℝ)/10000-22932/10000 = 5097/10000 ∧
    (17583:ℝ)/10000-17053/10000 = 530/10000 := by norm_num

/-- A lower bound for the sum on a subset in terms of the squared
errors from one on the ambient set. -/
theorem subset_variance {ι : Type*} (I A : Finset ι) (h : A ⊆ I)
    (u : ι → ℝ) (r : ℝ) :
    (2*r - r^2) * A.card ≤
      2*r * ∑ i ∈ A, u i + ∑ i ∈ I, (u i - 1)^2 := by
  calc
    _ = ∑ _i ∈ A, (2*r - r^2) := by
      simp [nsmul_eq_mul]
      ring
    _ ≤ ∑ i ∈ A, (2*r*u i + (u i - 1)^2) := by
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - 1 + r)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg h
        fun i _ _ => sq_nonneg _)

/-- Finite form of the sixth-root alternative, with r = 0.18.
v denotes the normalized variance and e allows for analytic errors. -/
theorem variance_margin {b c v e : ℝ}
    (hb : 28029/10000 ≤ b+e) (hc : c ≤ 22932/10000+e)
    (hv : (2*(18/100)-(18/100)^2)*b ≤ 2*(18/100)*c+v+e)
    (he : 0 ≤ e) : 9267/100000 ≤ v+2*e := by linarith

/-- Decompose the variance of a sum into paired observations,
a first moment and the size of the ambient set. -/
theorem variance_pairs {ι κ : Type*} (I : Finset ι) (T : Finset κ)
    (x : ι → κ → ℝ) :
    ∑ i ∈ I, ((∑ t ∈ T, x i t) - 1)^2 =
      (∑ i ∈ I, ∑ t ∈ T, ∑ u ∈ T, x i t * x i u) -
      2 * (∑ i ∈ I, ∑ t ∈ T, x i t) + I.card := by
  simp_rw [← mul_sum, ← sum_mul]
  have h : (I.card : ℝ) = ∑ _i ∈ I, (1 : ℝ) := by simp
  rw [h, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end BitstringSieve.RoughChanges
