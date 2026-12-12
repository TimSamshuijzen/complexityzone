import BitstringSieve.MovingPairs

/-!
Quadratic upper bound for composite pairs in prime-square windows. The
hypothesis Distribution is the modular hyperbola input in QUADRATIC.md.
All constants are independent of both exponents and the endpoint.
-/
open Finset Real
namespace BitstringSieve.Quad
open Depth
noncomputable section

def powerCut (α : ℝ) (n : ℕ) := ⌊(prm n : ℝ) ^ α⌋₊

def bands (N : ℕ) (α : ℝ) := ⌈(1-α) * log (prm N) / log 2⌉₊ + 1

def doubleCount (N : ℕ) (α β : ℝ) :=
  (moving N (prm N) (powerCut α) (powerCut β)).card

def mean (N : ℕ) := ∑ n ∈ range N, expectedCount {0,2} n

theorem power_fits {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (N : ℕ) :
    Fits N (bands N α) (powerCut α) := by
  intro n hn
  let j := ⌈(1-α) * log (prm N) / log 2⌉₊
  have hp : (0 : ℝ) < prm n := Nat.cast_pos.mpr (prm_pos n)
  have hp' : (1 : ℝ) ≤ prm n := by exact_mod_cast (show 1 ≤ prm n from prm_pos n)
  have ht := one_le_rpow hp' ha
  have hf : (prm n : ℝ)^α ≤ (powerCut α n : ℝ) * 2 := by
    have h₁ : 0 < powerCut α n := Nat.floor_pos.mpr ht
    have h₂ : (1 : ℝ) ≤ powerCut α n := by exact_mod_cast h₁
    have h₃ : (prm n : ℝ)^α < (powerCut α n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hu : (prm n : ℝ)^(1-α) ≤ 2^j := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_rpow hp, log_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (log_le_log hp
      (Nat.cast_le.mpr (prm_strictMono.monotone hn.le))) (sub_nonneg.mpr ha')) ?_
    exact (div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)).mp (Nat.le_ceil _)
  have h := mul_le_mul hf hu (by positivity) (by positivity)
  rw [← rpow_add hp, add_sub_cancel, rpow_one] at h
  change prm n ≤ powerCut α n * 2^(j+1)
  rw [pow_succ', ← mul_assoc]
  exact_mod_cast h

theorem bands_le (N : ℕ) {α : ℝ} (ha : α ≤ 1) :
    (bands N α : ℝ) + 2 ≤ 4 * (1 + (1-α) * log (prm N)) := by
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  have ht := mul_nonneg (sub_nonneg.mpr ha) (log_prm_nonneg N)
  have hu := Nat.ceil_lt_add_one (div_nonneg ht hl.le)
  have hh : (1-α) * log (prm N) / log 2 ≤ 2 * ((1-α) * log (prm N)) := by
    rw [div_le_iff₀ hl]
    nlinarith [mul_nonneg ht (show 0 ≤ 2 * log 2 - 1 by linarith [log_two_gt_d9])]
  rw [bands, Nat.cast_add, Nat.cast_one]
  linarith

def a₂ := exponent {0,2}
def compareCost : ℝ := 300 ^ a₂

theorem compare_twin {m N : ℕ} (hm : m ≤ N) (hl : log (prm N) ≤ 100 * log (prm m)) :
    rho {0,2} (prm m) ≤ compareCost * rho {0,2} (prm N) := by
  have hs : scale N ≤ 300 * scale m := by linarith [scale_upper N, scale_lower m]
  apply le_of_mul_le_mul_right _ (pow_pos (scale_pos m) a₂)
  refine (weight_mono twins_admissible hm).trans ?_
  unfold weight
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos N).le hs a₂)
    (rho_nonneg {0,2} (prm N))).trans_eq ?_
  rw [mul_pow, compareCost]
  ring

def initialCost : ℝ := 3^(a₂+2) * (Nat.factorial (a₂+2) : ℝ) * exp 1

theorem initial_bound (N : ℕ) :
    (prm N : ℝ) * log (prm N)^2 ≤ initialCost * ((prm N : ℝ)^2 * rho {0,2} (prm N)) := by
  let t := 1 + log (prm N)
  have ht : 0 ≤ t := add_nonneg zero_le_one (log_prm_nonneg N)
  have h₀ : 1 ≤ rho {0,2} (prm N) * scale N ^ a₂ := by
    have h := weight_mono twins_admissible (Nat.zero_le N)
    rw [weight, rho_prm_zero, show scale 0 = 1 by simp [scale], one_pow, mul_one] at h
    exact h
  have hp : 0 < (prm N : ℝ) := Nat.cast_pos.mpr (prm_pos N)
  have hexp := pow_div_factorial_le_exp t ht (a₂+2)
  rw [div_le_iff₀ (by positivity)] at hexp
  have ht' : exp t = exp 1 * (prm N : ℝ) := by rw [show t = 1 + log (prm N) by rfl,
    exp_add, exp_log hp]
  rw [ht'] at hexp
  have hs : scale N ^ a₂ * log (prm N)^2 ≤ initialCost * prm N := by
    refine (mul_le_mul (pow_le_pow_left₀ (scale_pos _).le (scale_upper N) a₂)
      (pow_le_pow_left₀ (log_prm_nonneg N) (by linarith [log_prm_nonneg N] :
        log (prm N) ≤ 3 * (1 + log (prm N))) 2) (sq_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, mul_pow]
    exact (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (3:ℝ)^(a₂+2))).trans_eq
      (by unfold initialCost; ring)
  have hu := mul_le_mul_of_nonneg_left hs (mul_nonneg hp.le (rho_nonneg {0,2} (prm N)))
  have hb := mul_le_mul_of_nonneg_left h₀ (mul_nonneg hp.le (sq_nonneg (log (prm N))))
  linarith only [hu, hb]

def totalCost : ℝ := initialCost + 100^2 * 20 * sieveCost * compareCost

theorem cost_pos : 0 < totalCost := by
  unfold totalCost initialCost sieveCost compareCost
  positivity

theorem initial_nonneg : 0 ≤ initialCost := by unfold initialCost; positivity

theorem sieve_nonneg : 0 ≤ sieveCost := by unfold sieveCost; positivity

theorem main_bound {N J K m : ℕ} {z w : ℕ → ℕ} (hz : Fits N J z) (hw : Fits N K w)
    (hm : m ≤ N) (hl : log (prm N) ≤ 100 * log (prm m))
    (h : Distribution (prm N) J K m) :
    ((moving N (prm N) z w).card : ℝ) * log (prm N)^2 ≤
      totalCost * ((J+2 : ℝ) * (K+2 : ℝ)) * ((prm N : ℝ)^2 * rho {0,2} (prm N)) := by
  let D : ℝ := (moving N (prm N) z w).card
  let P : ℝ := prm N
  let t : ℝ := ((J:ℝ)+2) * ((K:ℝ)+2)
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) J])
    (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hb : (D - P) * log (prm m)^2 ≤ 2 * bandCost J K m * P^2 := by
    rw [sub_mul, sub_le_iff_le_add']
    exact moving_bound hz hw h _ le_rfl
  have hl' : (D - P) * log (prm N)^2 ≤ 100^2 * (2 * bandCost J K m * P^2) := by
    rcases le_total D P with hd | hd
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (sq_nonneg _)).trans
        (by have := bandCost_nonneg J K m; positivity)
    · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_prm_nonneg _) hl 2)
        (sub_nonneg.mpr hd)).trans ?_
      rw [mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have h₁ := initial_bound N
  have hp := rho_nonneg {0,2} (prm N)
  have hcost := sieve_nonneg
  have hv := initial_nonneg
  have h₂ := mul_le_mul_of_nonneg_left ht (mul_nonneg hv
    (mul_nonneg (sq_nonneg P) hp))
  have h₃ := mul_le_mul_of_nonneg_left (compare_twin hm hl)
    (show 0 ≤ 100^2 * 20 * sieveCost * t * P^2 by have := zero_le_one.trans ht; positivity)
  change D * log (prm N)^2 ≤ totalCost * t * (P^2 * rho {0,2} (prm N))
  change P * log (prm N)^2 ≤ initialCost * (P^2 * rho {0,2} (prm N)) at h₁
  unfold bandCost at hl'
  unfold totalCost
  unfold t at *
  linarith only [hl', h₁, h₂, h₃]

/-- Uniform in both exponents. The argument in QUADRATIC.md supplies Distribution for
α, β ≥ 15/16 and all sufficiently large N. -/
theorem quadratic_bound {N m : ℕ} {α β : ℝ} (hN : 1 ≤ N)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hm : m ≤ N) (hl : log (prm N) ≤ 100 * log (prm m))
    (h : Distribution (prm N) (bands N α) (bands N β) m) :
    (doubleCount N α β : ℝ) / mean N ≤ 32 * totalCost *
      ((1-α) + 1 / log (prm N)) * ((1-β) + 1 / log (prm N)) := by
  have hp : (2 : ℝ) ≤ prm N := by exact_mod_cast (prm_prime hN).two_le
  have ht := log_pos (show (1 : ℝ) < prm N by linarith)
  have hρ := rho_pos twins_admissible (prm N)
  have he : ((prm N : ℝ)^2 - 1) * rho {0,2} (prm N) ≤ mean N := expected_lower _ _
  have he' : 0 < mean N := (mul_pos (by nlinarith) hρ).trans_le he
  have hs : (prm N : ℝ)^2 * rho {0,2} (prm N) ≤ 2 * mean N := by
    linarith only [he, mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ≤ (prm N : ℝ)^2 by nlinarith) hρ.le]
  have hw := mul_le_mul (bands_le N ha') (bands_le N hb') (by positivity)
    (by have := sub_nonneg.mpr ha'; positivity)
  have hh := (main_bound (power_fits ha ha' N) (power_fits hb hb' N) hm hl h).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hw cost_pos.le) hs (by positivity)
      (by have := cost_pos; have := sub_nonneg.mpr ha'; have := sub_nonneg.mpr hb'; positivity))
  rw [div_le_iff₀ he']
  apply le_of_mul_le_mul_right _ (pow_pos ht 2)
  refine hh.trans_eq ?_
  field_simp
  ring

end
end BitstringSieve.Quad
