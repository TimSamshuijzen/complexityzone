import BitstringSieve.DirichletBounds

/-!
Finite steps of NEIGHBOR_CORRELATIONS.md. The analytic input
from Dirichlet GRH and the sieve estimates are outside Lean.
-/

open Finset
open scoped ComplexConjugate
namespace BitstringSieve.NeighborCorrelations
noncomputable section

/-- At each frequency the product of two short transforms
counts all ordered pairs of positions, including equal positions. -/
theorem short_product {ι α : Type*} (I : Finset ι) (A : Finset α)
    (u : ι → ℂ) (f g : ι → α → ℂ) :
    (∑ a ∈ A, (∑ i ∈ I, u i * f i a) * conj (∑ j ∈ I, u j * g j a)) =
    ∑ i ∈ I, ∑ j ∈ I, u i * conj (u j) *
      ∑ a ∈ A, f i a * conj (g j a) := by
  simpa only [one_mul, map_sum, map_mul] using ForcedPrime.expansion
    I I A u (fun i => conj (u i)) f (fun i a => conj (g i a)) (fun _ => 1)

/-- The Fourier grid separates signed lags, including the zero lag. -/
theorem lag_inversion {ι α : Type*} [DecidableEq ι] (I : Finset ι)
    (A : Finset α) (u : ι → α → ℂ) (z : ι → ℂ) (m : ℂ)
    (ho : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ A, u i a * conj (u j a)) =
      if i = j then m else 0) (j : ι) (hj : j ∈ I) :
    (∑ a ∈ A, (∑ i ∈ I, z i * u i a) * conj (u j a)) = z j * m := by
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem j hj]
  · rw [ho j hj j hj, if_pos rfl]
  · intro i hi hij
    rw [ho i hi j hj, if_neg hij, mul_zero]

/-- A uniform short-transform bound on just one factor suffices
when summed against the total energy of the others. -/
theorem spectrum_energy {ι α : Type*} (I : Finset ι) (A : Finset α)
    (f g : ι → α → ℂ) {U V : ℝ} (hu : 0 ≤ U)
    (hf : ∀ i ∈ I, ∑ a ∈ A, ‖f i a‖^2 ≤ U)
    (hg : ∑ i ∈ I, ∑ a ∈ A, ‖g i a‖^2 ≤ V) :
    (∑ i ∈ I, ‖∑ a ∈ A, f i a * conj (g i a)‖^2) ≤ U*V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hu)
  rw [mul_sum]
  exact sum_le_sum fun i hi => ConductorBands.sparse_energy A (f i)
    (fun a => conj (g i a)) (hf i hi) (by simp)

/-- Discrete Parseval transfers the energy to the middle
of the lag interval, where the taper is at least one half. -/
theorem middle_lags {ι α : Type*} [DecidableEq ι] (I J : Finset ι)
    (A : Finset α) (u : ι → α → ℂ) (z : ι → ℂ) (w : ι → ℝ)
    (m : ℝ) (hm : 0 ≤ m) (hj : J ⊆ I) (hw : ∀ i ∈ J, 1/2 ≤ w i)
    (ho : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ A, u i a * conj (u j a)) =
      if i = j then (m : ℂ) else 0) :
    m * (∑ i ∈ J, ‖z i‖^2) ≤
      4 * ∑ a ∈ A, ‖∑ i ∈ I, (w i : ℂ) * z i * u i a‖^2 := by
  rw [DirichletBounds.residue_variance I A u (fun i => (w i : ℂ)*z i) m ho,
    mul_left_comm 4 m]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [mul_sum]
  refine le_trans (b := ∑ i ∈ J, 4*‖(w i : ℂ)*z i‖^2) ?_
    (sum_le_sum_of_subset_of_nonneg hj (by intros; positivity))
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
  have h := hw i hi
  exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)

/-- Costs of couplings with bounded row sums and column sums. -/
theorem sparse_coupling {ι : Type*} (I : Finset ι) (z : ι → ℂ)
    (p : ι → ι → ℝ) (D : ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hr : ∀ i ∈ I, ∑ j ∈ I, p i j ≤ D)
    (hc : ∀ j ∈ I, ∑ i ∈ I, p i j ≤ D) :
    (∑ i ∈ I, ∑ j ∈ I, p i j * ‖z i * conj (z j)‖) ≤
      D * ∑ i ∈ I, ‖z i‖^2 := by
  have h : (∑ i ∈ I, ∑ j ∈ I, p i j * ‖z i * conj (z j)‖) ≤
      ∑ i ∈ I, ∑ j ∈ I, (p i j * ‖z i‖^2 + p i j * ‖z j‖^2)/2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [mul_nonneg (hp i j) (sq_nonneg (‖z i‖ - ‖z j‖))]
  refine h.trans ?_
  simp only [← sum_div, sum_add_distrib]
  have h₁ : (∑ i ∈ I, ∑ j ∈ I, p i j * ‖z i‖^2) ≤ D * ∑ i ∈ I, ‖z i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have h₂ : (∑ i ∈ I, ∑ j ∈ I, p i j * ‖z j‖^2) ≤ D * ∑ j ∈ I, ‖z j‖^2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)
  linarith

/-- An isolated discrepancy has a constant Fourier transform. -/
theorem isolated_lag {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (i : ι) (hi : i ∈ I) (u : ι → ℂ) (hu : u i = 1) (c : ℂ) :
    (∑ j ∈ I, (if j = i then c else 0) * u j) = c := by
  rw [sum_eq_single_of_mem i hi]
  · simp [hu]
  · intro j _ hji
    simp [hji]

/-- The diagonal product minus the symmetric neighboring products
is the correlation of two first differences. -/
theorem symmetric_change {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (f g : ι → ℝ) :
    (∑ i, (f i - f (σ i))*(g i - g (σ i))) =
      2 * (∑ i, f i * g i) -
        (∑ i, f i * g (σ i)) - ∑ i, f (σ i) * g i := by
  have h : ∑ i, f (σ i)*g (σ i) = ∑ i, f i*g i :=
    Fintype.sum_equiv σ _ _ fun _ => rfl
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  rw [h]
  ring

/-- Concentration around the comparison value transfers the same
mean-square error to changes measured from a fixed observation. -/
theorem changes {ι : Type*} (I : Finset ι) (x : ι → ℝ) (a b : ℝ) :
    (∑ i ∈ I, ((a - x i) - (a - b))^2) = ∑ i ∈ I, (x i - b)^2 := by
  exact sum_congr rfl fun _ _ => by ring

/-- A vanishing second moment controls the number of exceptions. -/
theorem exceptional_lags {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (δ : ℝ) (hd : 0 ≤ δ) :
    ((I.filter (fun i => δ ≤ |x i|)).card : ℝ) * δ^2 ≤
      ∑ i ∈ I, (x i)^2 := by
  let J := I.filter (fun i => δ ≤ |x i|)
  refine le_trans (b := ∑ i ∈ J, (x i)^2) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  have h : ∀ i ∈ J, δ^2 ≤ (x i)^2 := by
    intro i hi
    simpa using pow_le_pow_left₀ hd (mem_filter.mp hi).2 2
  simpa [J] using sum_le_sum h

/-- Given every bit except one, exactly one value of the last
bit gives odd parity. This also applies when more bits are hidden. -/
theorem odd_completion {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (i : ι) (hi : i ∈ I) (x : ι → ZMod 2) :
    ∃! b : ZMod 2, (∑ j ∈ I, Function.update x i b j) = 1 := by
  have h (b : ZMod 2) : (∑ j ∈ I, Function.update x i b j) =
      b + ∑ j ∈ I.erase i, x j := by
    rw [← add_sum_erase _ _ hi, Function.update_self]
    congr 1
    exact sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  refine ⟨1 - ∑ j ∈ I.erase i, x j, by dsimp only; rw [h]; ring, ?_⟩
  intro b hb
  rw [h] at hb
  exact eq_sub_of_add_eq hb

theorem odd_excludes {ι : Type*} (I : Finset ι) (x : ι → ZMod 2)
    (h : ∑ i ∈ I, x i = 1) : ¬ ∀ i ∈ I, x i = 0 := by
  intro hz
  have h0 := sum_eq_zero hz
  exact zero_ne_one (h0.symm.trans h)

theorem mean_square_budget (k b : ℝ) :
    (2-b/2) + (k-1) = k+1-b/2 := by ring

theorem mean_square_saving (k b ε : ℝ) (h : 2*k+2+ε ≤ b) :
    k+1-b/2 ≤ -ε/2 := by linarith

theorem pair_budget :
    (2:ℝ)+1-8/2 = -1 ∧ (2:ℝ)-8/2 = -2 := by norm_num

end
end BitstringSieve.NeighborCorrelations
