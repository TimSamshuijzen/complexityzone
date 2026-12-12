import BitstringSieve.ClassSieve
import BitstringSieve.Main

/-!
Follow a fixed prime-square window through the sieve. Cutoffs are values,
not prime indices. A pair or tuple is assigned by its last member, as in Border.
-/
open Finset Real Filter
open scoped Topology
namespace BitstringSieve
noncomputable section

def stageStarts (H : Finset ℕ) (n z : ℕ) : Finset ℕ :=
  (range (prm (n+1) ^ 2)).filter fun a =>
    2 ≤ a ∧ InWindow H n a ∧ Candidate (primorial z) H a

theorem mem_stageStarts {H : Finset ℕ} {n z a : ℕ} :
    a ∈ stageStarts H n z ↔ 2 ≤ a ∧ InWindow H n a ∧ Candidate (primorial z) H a := by
  rw [stageStarts, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨by have := h.2.1.2; omega, h⟩⟩

theorem stage_final (H : Finset ℕ) (n : ℕ) : stageStarts H n (prm n) = windowStarts H n := rfl

theorem stage_antitone (H : Finset ℕ) (n : ℕ) : Antitone (stageStarts H n) := by
  intro z y h a ha
  obtain ⟨h2, hw, hc⟩ := mem_stageStarts.mp ha
  refine mem_stageStarts.mpr ⟨h2, hw, fun k hk => coprime_primorial_iff.mpr ?_⟩
  exact fun q hq hle => coprime_primorial_iff.mp (hc k hk) q hq (hle.trans h)

def losses (H : Finset ℕ) (n z : ℕ) : Finset ℕ := stageStarts H n z \ windowStarts H n

theorem losses_card_add {H : Finset ℕ} {n z : ℕ} (hz : z ≤ prm n) :
    (losses H n z).card + (windowStarts H n).card = (stageStarts H n z).card :=
  card_sdiff_add_card_eq_card (stage_antitone H n hz)

/-- Each loss can be assigned to an offset and a prime above the cutoff. -/
theorem loss_witness {H : Finset ℕ} {n z a : ℕ} (ha : a ∈ losses H n z) :
    ∃ h ∈ H, ∃ q, Nat.Prime q ∧ z < q ∧ q ≤ prm n ∧ q ∣ a + h := by
  obtain ⟨ha', hn⟩ := mem_sdiff.mp ha
  obtain ⟨h2, hw, hc⟩ := mem_stageStarts.mp ha'
  by_contra! h
  apply hn
  refine mem_windowStarts.mpr ⟨h2, hw, fun i hi => coprime_primorial_iff.mpr ?_⟩
  intro q hq hle
  by_cases hz : q ≤ z
  · exact coprime_primorial_iff.mp (hc i hi) q hq hz
  · exact h i hi q hq (by omega) hle

/-- Count a tuple once at the first prime that removes any member. -/
theorem stage_history (H : Finset ℕ) (n z y : ℕ) (hzy : z ≤ y) :
    (∑ i ∈ Ico z y, (stageStarts H n i \ stageStarts H n (i+1)).card) +
      (stageStarts H n y).card = (stageStarts H n z).card := by
  induction y, hzy using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    rw [sum_Ico_succ_top h, add_assoc,
      card_sdiff_add_card_eq_card (stage_antitone H n (Nat.le_succ y)), ih]

namespace Depth

/-- Largest prime ≤ z, or the initial symbol 1 when z < 2. -/
def cutoff (z : ℕ) : ℕ := Nat.find (show ∃ i, z < prm (i+1) from
  ⟨z, (Nat.lt_succ_self _).trans (lt_prm _)⟩)

theorem cutoff_spec (z : ℕ) : z < prm (cutoff z + 1) :=
  Nat.find_spec (show ∃ i, z < prm (i+1) from ⟨z, (Nat.lt_succ_self _).trans (lt_prm _)⟩)

theorem cutoff_le (z : ℕ) : prm (cutoff z) ≤ z ∨ cutoff z = 0 := by
  by_cases h : cutoff z = 0
  · exact Or.inr h
  left
  have hh : ¬ z < prm (cutoff z - 1 + 1) := Nat.find_min
    (show ∃ i, z < prm (i+1) from ⟨z, (Nat.lt_succ_self _).trans (lt_prm _)⟩)
    (show cutoff z - 1 < cutoff z by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ cutoff z)] at hh
  omega

theorem cutoff_lt {d q : ℕ} (hd : 2 ≤ d) (hq : q.Prime) : prm (cutoff (q / d)) < q := by
  rcases cutoff_le (q/d) with h | h
  · exact h.trans_lt (Nat.div_lt_self hq.pos hd)
  · rw [h, prm_zero]
    exact hq.one_lt

theorem cutoff_candidate {H : Finset ℕ} {a z y : ℕ} (hy : y ≤ z)
    (hc : Candidate (primorial z) H a) : Candidate (primorial (prm (cutoff y))) H a := by
  rcases cutoff_le y with h | h
  · exact fun i hi => coprime_primorial_iff.mpr fun q hq hle =>
      coprime_primorial_iff.mp (hc i hi) q hq (hle.trans (h.trans hy))
  · simp [h, primorial_one, Candidate]

/-- Every window which could lose a tuple to q after p_n/d ends below this value. -/
def stop (d q : ℕ) := (2*d*q)^2

def fiber (H : Finset ℕ) (d q h : ℕ) : Finset ℕ :=
  (range (stop d q)).filter fun a : ℕ =>
    (a : ZMod q) = -(h : ZMod q) ∧ Candidate (primorial (prm (cutoff (q/d)))) H a

theorem mem_fiber {H : Finset ℕ} {d n a : ℕ} (hd : 2 ≤ d)
    (ha : a ∈ losses H n (prm n / d)) :
    ∃ i < n, ∃ h ∈ H, a ∈ fiber H d (prm (i+1)) h := by
  obtain ⟨h, hh, q, hq, hz, hle, hdiv⟩ := loss_witness ha
  obtain ⟨i, rfl⟩ := exists_prm_eq hq
  obtain ⟨_, hw, hc⟩ := mem_stageStarts.mp (mem_sdiff.mp ha).1
  refine ⟨i, prm_strictMono.le_iff_le.mp hle, h, hh, mem_filter.mpr ⟨mem_range.mpr ?_, ?_, ?_⟩⟩
  · have hlt : prm n < prm (i+1) * d := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hz
    have hu : prm (n+1) ≤ 2*d*prm (i+1) := by
      nlinarith [next_le_twice n]
    exact (Nat.le_add_right _ _).trans_lt (hw.2.trans_le (Nat.pow_le_pow_left hu 2))
  · rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add] at hdiv
    exact eq_neg_of_add_eq_zero_left hdiv
  · exact cutoff_candidate (Nat.div_le_div_right hle) hc

theorem fiber_card (H : Finset ℕ) (d q h : ℕ) :
    (fiber H d q h).card = classCount H (cutoff (q/d)) q (-(h : ZMod q)) (stop d q) := rfl

def cost (H : Finset ℕ) (d : ℕ) : ℝ :=
  let U := (18 * (exponent H : ℝ)) ^ exponent H
  (1 + U) * (2*d)^3 * U

theorem cost_nonneg (H : Finset ℕ) (d : ℕ) : 0 ≤ cost H d := by
  unfold cost
  dsimp
  positivity

theorem fiber_bound {H : Finset ℕ} (ha : Admissible H) {d i N : ℕ} (hd : 2 ≤ d)
    (hi : i < N) (h : ℕ) :
    ((fiber H d (prm (i+1)) h).card : ℝ) ≤ cost H d * ((prm N : ℝ) * rho H (prm N)) := by
  let q := prm (i+1)
  let m := cutoff (q/d)
  have hq : q.Prime := prm_succ_prime _
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hm : prm m < q := cutoff_lt hd hq
  have hcop : q.Coprime (primorial (prm m)) := by
    rw [hq.coprime_iff_not_dvd, prime_dvd_primorial_iff hq]
    omega
  have hstop : (stop d q : ℝ) / q = (2 * (d : ℝ))^2 * q := by
    unfold stop
    push_cast
    rw [mul_pow, pow_two (q : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ hq0.ne']
  have ht : (prm m : ℝ) ≤ (stop d q : ℝ) / q := by
    rw [hstop]
    exact (Nat.cast_le.mpr hm.le).trans (le_mul_of_one_le_left hq0.le
      (one_le_pow₀ (by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                       linarith)))
  have hb := class_upper ha hq.pos m hcop (-(h : ZMod q)) (stop d q) ht
  rw [hstop] at hb
  have hmax : q ≤ 2 * d * prm m := by
    have h1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (cutoff_spec (q/d))
    have h2 := Nat.mul_le_mul_right d (next_le_twice m)
    change q < prm (m+1) * d at h1
    nlinarith
  have hc := density_compare ha (prm_strictMono.le_iff_le.mp
    (hm.le.trans (prm_strictMono.monotone (show i+1 ≤ N from hi))))
  let U := (18 * (exponent H : ℝ)) ^ exponent H
  have hprod := mul_le_mul_of_nonneg_right
    (show (q : ℝ) ≤ 2 * d * (prm m : ℝ) by exact_mod_cast hmax) (rho_nonneg H (prm m))
  have hs : (q : ℝ) * rho H (prm m) ≤ 2 * d * (U * ((prm N : ℝ) * rho H (prm N))) :=
    hprod.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc (by positivity))
  rw [fiber_card]
  refine hb.trans ?_
  have hu : 0 ≤ U := by unfold U; positivity
  change (1 + U) * ((2 * (d : ℝ))^2 * q * rho H (prm m)) ≤
    (1 + U) * (2 * (d : ℝ))^3 * U * _
  linarith only [mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (1 + U) * (2 * (d : ℝ))^2)]

end Depth
end
end BitstringSieve
