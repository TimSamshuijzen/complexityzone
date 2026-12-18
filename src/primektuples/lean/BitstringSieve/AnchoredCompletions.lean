import BitstringSieve.ThreePairings
import Mathlib.Algebra.Order.Chebyshev

/-!
See ANCHORED_COMPLETIONS.md. These are the finite parts of the
arguments for nearby shifted products and the simultaneous deletion.
-/

open Finset
namespace BitstringSieve.AnchoredCompletions
noncomputable section

/-- After fixing the other three primes m and the common label g,
the step in the free prime is a multiple of g. -/
theorem one_class {m g x y : ℕ} (hc : Nat.Coprime g m)
    (hx : g ∣ m*x-2) (hy : g ∣ m*y-2) (h : 2 ≤ m*x) :
    g ∣ y-x := by
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.mul_sub, show m*y-m*x = (m*y-2)-(m*x-2) by omega]
  exact Nat.dvd_sub hy hx

theorem residual_step {m g x y h u v : ℕ} (hg : 0 < g)
    (hu : m*x = g*u+2) (hv : m*y = g*v+2) (hy : y = x+2*g*h) :
    v = u + 2*h*m := by
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [hy, mul_add, hu] at hv
  rw [mul_add]
  rw [show g*(2*h*m) = m*(2*g*h) by ring]
  omega

/-- A common residual prime would divide the small step. -/
theorem residual_coprime {u v h m : ℕ} (hv : v = u + 2*h*m)
    (ho : Nat.Coprime u 2) (hh : Nat.Coprime u h)
    (hm : Nat.Coprime u m) : Nat.Coprime u v := by
  rw [hv, Nat.coprime_self_add_right]
  exact (ho.mul_right hh).mul_right hm

theorem small_determinant {m g x y h u v : ℤ} (hg : g ≠ 0)
    (hu : m*x = g*u+2) (hv : m*y = g*v+2) (hy : y = x+2*g*h) :
    x*v-y*u = 4*h := by
  apply mul_left_cancel₀ hg
  linear_combination y*hu - x*hv + 2*hy

/-- Eliminate the fourth prime f from the simultaneous congruences,
even if the other three positions all move. -/
theorem eliminate {m n f d r : ℤ} (hu : r ∣ m*f-2)
    (hv : r ∣ n*(f+d)-2) :
    r ∣ m*n*d+2*(n-m) := by
  rw [show m*n*d+2*(n-m) = m*(n*(f+d)-2)-n*(m*f-2) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hu _)

theorem nonzero_eliminant {m n d : ℤ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hne : d ≠ 0 ∨ m ≠ n) : m*n*d+2*(n-m) ≠ 0 := by
  have hp : 0 ≤ m*n := mul_nonneg (by omega) (by omega)
  rcases lt_trichotomy d 0 with h|h|h
  · have hh := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hp
    nlinarith
  · rw [h, mul_zero]
    omega
  · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hp
    nlinarith

theorem saving {g f v : ℝ} (hg : g ≤ 204/1000) (hf : 293/1000 ≤ f)
    (hv : v ≤ 7/100) :
    v + 1/300 ≤ 11/150 ∧ v + 1/300 < f-g := by
  constructor <;> linarith

/-- Three linear forms in the remaining prime progression.
A common zero of the residual forms forces the step to vanish. -/
theorem root_separation {K : Type*} [Field K] {p b h z : K}
    (ht : (2:K) ≠ 0) (hb : b ≠ 0)
    (hz : p*z = 2) (hz' : (p+2*b*h)*z = 2) : h = 0 := by
  have hn : z ≠ 0 := by
    intro he
    rw [he, mul_zero] at hz
    exact ht hz.symm
  have he : 2*b*h*z = 0 := by linear_combination hz' - hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)).resolve_left
    (mul_ne_zero ht hb)

/-- Maximise remaining mass minus the cost of the active sets.
This works for different thresholds on overlapping families. -/
theorem simultaneous_core {α ι : Type*} [DecidableEq α] [Fintype ι]
    (S : Finset α) (F : ι → Finset α) (w : α → ℝ)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ R ⊆ S, (∑ t ∈ S, w t) - ∑ i, c i ≤ ∑ t ∈ R, w t ∧
      ∀ i, (R ∩ F i).Nonempty → c i ≤ ∑ t ∈ R ∩ F i, w t := by
  classical
  let charge (R : Finset α) (i : ι) := if (R ∩ F i).Nonempty then c i else 0
  let score (R : Finset α) := (∑ t ∈ R, w t) - ∑ i, charge R i
  obtain ⟨R, hR, hmax⟩ := S.powerset.exists_max_image score
    ⟨S, mem_powerset.mpr (Subset.refl _)⟩
  have hrs := mem_powerset.mp hR
  refine ⟨R, hrs, ?_, ?_⟩
  · have hs : ∑ i, charge S i ≤ ∑ i, c i := by
      refine sum_le_sum fun i _ => ?_
      unfold charge
      split_ifs <;> first | exact le_rfl | exact hc i
    have hr : 0 ≤ ∑ i, charge R i := by
      refine sum_nonneg fun i _ => ?_
      unfold charge
      split_ifs <;> first | exact le_rfl | exact hc i
    have h := hmax S (mem_powerset.mpr (Subset.refl _))
    unfold score at h
    linarith
  · intro i hi
    let T := R \ F i
    have ht : T ⊆ R := sdiff_subset
    have h := hmax T (mem_powerset.mpr (ht.trans hrs))
    have hg : (∑ j, charge T j) + c i ≤ ∑ j, charge R j := by
      have hgi : c i ≤ ∑ j, (charge R j - charge T j) := by
        apply le_trans _ (single_le_sum (f := fun j => charge R j - charge T j)
          (s := univ) ?_ (mem_univ i))
        · have hn : ¬ (T ∩ F i).Nonempty := by
            rintro ⟨x,hx⟩
            exact (mem_sdiff.mp (mem_inter.mp hx).1).2 (mem_inter.mp hx).2
          simp [charge, hi, hn]
        · intro j _
          apply sub_nonneg.mpr
          unfold charge
          by_cases h₁ : (T ∩ F j).Nonempty
          · obtain ⟨x,hx⟩ := h₁
            have hh : (R ∩ F j).Nonempty :=
              ⟨x, mem_inter.mpr ⟨ht (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩⟩
            rw [if_pos hh, if_pos (show (T ∩ F j).Nonempty from ⟨x,hx⟩)]
          · rw [if_neg h₁]
            split_ifs <;> first | exact le_rfl | exact hc j
      rw [sum_sub_distrib] at hgi
      linarith
    have he : (∑ t ∈ T, w t) + ∑ t ∈ R ∩ F i, w t = ∑ t ∈ R, w t := by
      unfold T
      rw [← sum_union (by simp [disjoint_left]; tauto)]
      have hj : R \ F i ∪ R ∩ F i = R := by
        ext x
        simp only [mem_union, mem_sdiff, mem_inter]
        tauto
      rw [hj]
    unfold score at h
    linarith

/-- With two possible representations of a hit, a singleton in
a progression block costs at most two units of atomic mass. -/
theorem singleton_cost {α : Type*} (w : α → ℝ) (S : Finset α)
    (hu : ∀ a ∈ S, w a ≤ 2) (hs : 2 < ∑ a ∈ S, w a) :
    1 < S.card := by
  have he : ∑ a ∈ S, w a ≤ ∑ _ ∈ S, (2:ℝ) := sum_le_sum hu
  simp only [sum_const, nsmul_eq_mul] at he
  have ht : (1:ℝ) < S.card := by linarith
  exact_mod_cast ht

theorem deletion_budget :
    (4:ℝ)*(784/10000) + 4*(34+34+250)*21/10/20000000 +
      3/20000 < 3139/10000 := by norm_num

/-- A pair of different positions occurs in exactly K minus
the separation many translates of an interval, if positive.
Intervals are indexed by their right endpoint. -/
theorem common_windows {i j K : ℕ} (h : i ≤ j) :
    (Ico i (i+K) ∩ Ico j (j+K)).card = K-(j-i) := by
  have he : Ico i (i+K) ∩ Ico j (j+K) = Ico j (i+K) := by
    ext x
    simp only [mem_inter, mem_Ico]
    omega
  rw [he, Nat.card_Ico]
  omega

theorem off_diagonal {α : Type*} [DecidableEq α] (S : Finset α)
    (w : α → ℝ) :
    (∑ i ∈ S, w i)^2 - ∑ i ∈ S, w i ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j := by
  rw [sq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, ← add_sum_erase S w hi]
  ring

/-- Cauchy over all translated windows with the diagonal removed.
u is the normalizing mass per window occurrence. -/
theorem window_bound {α : Type*} (S : Finset α) (W D : α → ℝ) (u : ℝ)
    (hd : ∀ i ∈ S, D i ≤ 2*W i) :
    (u * ∑ i ∈ S, W i)^2 ≤
      2*(u*S.card)*(u * ∑ i ∈ S, W i) +
      u^2*S.card * ∑ i ∈ S, (W i ^ 2 - D i) := by
  have h₁ : (∑ i ∈ S, W i)^2 ≤ S.card * ∑ i ∈ S, W i ^ 2 :=
    sq_sum_le_card_mul_sum_sq ..
  have h₂ : (∑ i ∈ S, D i) ≤ 2 * ∑ i ∈ S, W i := by
    rw [mul_sum]
    exact sum_le_sum hd
  rw [sum_sub_distrib]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg u),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ u^2*S.card by positivity)]

theorem short_threshold {H J d : ℝ} (hH : 3139/10000 ≤ H)
    (hd : d ≤ 165/100000) (h : H^2 ≤ d*H + J) :
    9801/100000 < J := by
  have hp : 0 ≤ H := by linarith
  have hc := mul_le_mul_of_nonneg_right hd hp
  nlinarith [sq_nonneg (H-3139/10000)]

theorem long_threshold {H J : ℝ} (hH : 3139/10000 ≤ H)
    (h : H^2 ≤ J) : 9853/100000 < J := by nlinarith

end
end BitstringSieve.AnchoredCompletions
