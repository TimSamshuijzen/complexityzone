import BitstringSieve.ProductSieve

/-!
Two elementary estimates used to sum rectangles of factors. One logarithm
comes from the primes in a band, the other from the singleton density.
-/
open Finset Real
namespace BitstringSieve.Quad
open Depth
noncomputable section

def rough (x n : ℕ) := (Icc 1 x).filter fun a => Nat.Coprime a (primorial (prm n))

def harmonicRough (x n : ℕ) : ℝ := ∑ a ∈ rough x n, (a : ℝ)⁻¹

theorem harmonic_step (x n : ℕ) :
    harmonicRough x n * (1 - 1 / prm (n+1)) ≤ harmonicRough x (n+1) := by
  let p := prm (n+1)
  let B := (rough x n).filter fun a => p ∣ a
  have he (a : ℕ) (ha : a ∈ B) : a / p * p = a :=
    Nat.div_mul_cancel (mem_filter.mp ha).2
  have sub : B.image (fun a => a / p) ⊆ rough x n := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨h, hc⟩ := mem_filter.mp (mem_filter.mp ha).1
    obtain ⟨hl, hu⟩ := mem_Icc.mp h
    have hpos : 1 ≤ a / p := by
      by_contra! h'
      have hzero : a / p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h')
      have := he a ha
      rw [hzero, zero_mul] at this
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, (Nat.div_le_self _ _).trans hu⟩,
      hc.of_dvd_left ⟨p, (he a ha).symm⟩⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => (a : ℝ)⁻¹) sub
    (fun _ _ _ => by positivity)
  rw [sum_image (by
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg (· * p) hab).trans (he b hb)))] at hsum
  have hbad : (∑ a ∈ B, (a : ℝ)⁻¹) ≤ harmonicRough x n * (1 / p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (1 : ℝ) / p))
    rw [sum_mul]
    apply le_of_eq
    refine sum_congr rfl fun a ha => ?_
    conv_lhs => rw [← he a ha]
    rw [Nat.cast_mul, mul_inv, one_div]
  have hgood : ((rough x n).filter fun a => ¬p ∣ a) = rough x (n+1) := by
    ext a
    simp only [rough, mem_filter, primorial_prm_succ, Nat.coprime_mul_iff_right]
    rw [Nat.coprime_comm (n := a) (m := prm (n+1)), (prm_succ_prime n).coprime_iff_not_dvd]
    exact and_assoc
  have ht := sum_filter_add_sum_filter_not (rough x n) (fun a => p ∣ a) (fun a => (a : ℝ)⁻¹)
  rw [hgood] at ht
  change (∑ a ∈ B, (a : ℝ)⁻¹) + harmonicRough x (n+1) = harmonicRough x n at ht
  change harmonicRough x n * (1 - 1 / (p : ℝ)) ≤ _
  linarith

theorem single_log (m : ℕ) : rho {0} (prm m) * log (prm m) ≤ 1 := by
  have h (n : ℕ) : rho {0} (prm n) * log (prm m) ≤ harmonicRough (prm m) n := by
    induction n with
    | zero =>
      rw [rho_prm_zero, one_mul]
      have h := log_add_one_le_harmonic (prm m)
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
      have he : rough (prm m) 0 = Icc 1 (prm m) := by simp [rough, primorial_one]
      rw [harmonicRough, he]
      exact (log_le_log (Nat.cast_pos.mpr (prm_pos m))
        (Nat.cast_le.mpr (Nat.le_succ (prm m)))).trans h
    | succ n ih =>
      have hf := factor_nonneg (prm_pos (n+1)) {0}
      rw [rho_prm_succ, mul_right_comm, nu_singleton, Nat.cast_one]
      rw [nu_singleton, Nat.cast_one] at hf
      exact (mul_le_mul_of_nonneg_right ih hf).trans (harmonic_step _ _)
  have he : rough (prm m) m = {1} := by
    ext a
    simp only [rough, mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨hl, hu⟩, hc⟩
      by_contra hn
      have h2 : 2 ≤ a := Nat.succ_le_of_lt (lt_of_le_of_ne hl (Ne.symm hn))
      exact not_coprime_primorial_of_lt h2 (hu.trans_lt (prm_lt_succ _)) hc
    · rintro rfl
      exact ⟨⟨le_rfl, prm_pos _⟩, Nat.coprime_one_left _⟩
  simpa only [harmonicRough, he, sum_singleton, Nat.cast_one, inv_one] using h m

def primeBand (P B : ℕ) := (Ico B (2*B)).filter fun q => q.Prime ∧ q < P

theorem primeBand_bound (P B m : ℕ) (hB : prm m ≤ B) :
    ((primeBand P B).card : ℝ) * log (prm m) ≤ 10 * B := by
  let j := Depth.cutoff (2*B)
  have hj : m ≤ j := by
    have h : prm m < prm (j+1) := lt_of_le_of_lt (by omega : prm m ≤ 2*B) (cutoff_spec _)
    exact Nat.le_of_lt_succ (prm_strictMono.lt_iff_lt.mp h)
  have htop : prm j ≤ 2*B := by
    rcases cutoff_le (2*B) with h | h
    · exact h
    · change j = 0 at h
      rw [h, prm_zero]
      have := prm_pos m
      omega
  have hcard : (primeBand P B).card ≤ j := by
    have hs : primeBand P B ⊆ (range j).image (fun i => prm (i+1)) := by
      intro q hq
      obtain ⟨hb, hp, _⟩ := mem_filter.mp hq
      obtain ⟨i,rfl⟩ := exists_prm_eq hp
      have hi := prm_strictMono.lt_iff_lt.mp ((mem_Ico.mp hb).2.trans (cutoff_spec (2*B)))
      exact mem_image.mpr ⟨i, mem_range.mpr (by unfold j; omega), rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)
  refine (mul_le_mul (Nat.cast_le.mpr hcard)
    (log_le_log (Nat.cast_pos.mpr (prm_pos _)) (Nat.cast_le.mpr (prm_strictMono.monotone hj)))
    (log_prm_nonneg m) (Nat.cast_nonneg _)).trans ((prime_log_bound j).trans ?_)
  have : (prm j : ℝ) ≤ 2*B := by exact_mod_cast htop
  linarith

def factor (z i : ℕ) := z * 2^i

theorem cover {z J b : ℕ} (hl : z ≤ b) (hu : b < factor z J) :
    ∃ i ∈ range J, b ∈ Ico (factor z i) (2 * factor z i) := by
  induction J with
  | zero => simp [factor] at hu; omega
  | succ J ih =>
    by_cases h : b < factor z J
    · obtain ⟨i, hi, hi'⟩ := ih h
      exact ⟨i, mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)), hi'⟩
    · refine ⟨J, mem_range.mpr (Nat.lt_succ_self _), mem_Ico.mpr ⟨le_of_not_gt h, ?_⟩⟩
      rwa [show 2 * factor z J = factor z (J+1) by unfold factor; ring]

end
end BitstringSieve.Quad
