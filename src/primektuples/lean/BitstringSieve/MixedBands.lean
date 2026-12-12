import BitstringSieve.Mixed

/-!
For a change from exponent α to β, charge a mixed pair to the least
prime q of its composite member. In a dyadic piece q lies in only
O(1 + (β - α) log P) bands. A single residue class suffices for each q.
-/
open Finset Real
namespace BitstringSieve.Mixed
open Depth Quad
noncomputable section

def fiber (L h m q : ℕ) :=
  (range (L^2)).filter fun a : ℕ =>
    (a : ZMod q) = -(h : ZMod q) ∧ Candidate (primorial (prm m)) {0,2} a

def layer (L h m B : ℕ) :=
  (primeBand L B).biUnion fun q => fiber L h m q

def C := upperFactor {0,2}

theorem C_pos : 0 < C := zero_lt_one.trans_le (upperFactor_ge _)

theorem layer_bound {L B m : ℕ} (h : ℕ) (hB : prm m < B) :
    ((layer L h m B).card : ℝ) * log (prm m) ≤
      10 * C * (L : ℝ)^2 * rho {0,2} (prm m) := by
  have hb : (0 : ℝ) < B := Nat.cast_pos.mpr ((prm_pos _).trans hB)
  have hc := C_pos
  have hr := rho_nonneg {0,2} (prm m)
  have hh (q : ℕ) (hq : q ∈ primeBand L B) :
      ((fiber L h m q).card : ℝ) ≤ C * ((L : ℝ)^2 / B * rho {0,2} (prm m)) := by
    obtain ⟨hl, hp, hu⟩ := mem_filter.mp hq
    have hqB := (mem_Ico.mp hl).1
    have hgt := hB.trans_le hqB
    have hcop : Nat.Coprime q (primorial (prm m)) :=
      hp.coprime_iff_not_dvd.mpr fun hd =>
        (not_le_of_gt hgt) ((prime_dvd_primorial_iff hp).mp hd)
    have ht : (prm m : ℝ) ≤ (↑(L^2 : ℕ) : ℝ) / q := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hp.pos)]
      exact_mod_cast (show prm m * q ≤ L^2 by
        rw [sq]; exact Nat.mul_le_mul (hgt.le.trans hu.le) hu.le)
    refine (class_upper twins_admissible hp.pos m hcop (-(h : ZMod q)) (L^2) ht).trans ?_
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg _) hb (Nat.cast_le.mpr hqB)) hr) hc.le
  have ht := sum_le_sum hh
  rw [← Nat.cast_sum, sum_const, nsmul_eq_mul] at ht
  have hcnt : ((layer L h m B).card : ℝ) ≤ _ := (Nat.cast_le.mpr card_biUnion_le).trans ht
  refine (mul_le_mul_of_nonneg_right hcnt (log_prm_nonneg m)).trans ?_
  calc
    _ = (((primeBand L B).card : ℝ) * log (prm m)) *
        (C * ((L : ℝ)^2 / B * rho {0,2} (prm m))) := by ring
    _ ≤ 10 * B * (C * ((L : ℝ)^2 / B * rho {0,2} (prm m))) :=
      mul_le_mul_of_nonneg_right (primeBand_bound L B m hB.le) (by positivity)
    _ = _ := by field_simp; ring

def bottom (L : ℕ) (α : ℝ) := ⌊(L : ℝ)^α / 4⌋₊ + 1

def numBands (N : ℕ) (α β : ℝ) := bands N (1-(β-α)) + 2

theorem covers {L N n q : ℕ} {α β : ℝ}
    (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) (hL : L ≤ prm N)
    (hlo : L ≤ 4 * prm n) (hu : prm n < L)
    (hl : (prm n : ℝ)^α < q) (hq : (q : ℝ) ≤ (prm n : ℝ)^β) :
    ∃ i ∈ range (numBands N α β),
        q ∈ Ico (factor (bottom L α) i) (2 * factor (bottom L α) i) := by
  have hp : (0:ℝ) < prm n := Nat.cast_pos.mpr (prm_pos n)
  have hP : (0:ℝ) < prm N := Nat.cast_pos.mpr (prm_pos N)
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.mpr ((prm_pos _).trans hu)
  have hx : (L : ℝ)^α / 4 < (bottom L α : ℝ) := by
    rw [bottom, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  apply cover
  · have hs : (L : ℝ)^α ≤ 4 * (prm n : ℝ)^α := by
      have h := rpow_le_rpow hL₀.le (by exact_mod_cast hlo : (L : ℝ) ≤ 4 * prm n) ha
      rw [mul_rpow (by norm_num) hp.le] at h
      have ht := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) (hab.trans hb)
      rw [rpow_one] at ht
      exact h.trans (mul_le_mul_of_nonneg_right ht (by positivity))
    exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity : 0 ≤ (L : ℝ)^α/4)).mpr
      (by linarith))
  · let j := ⌈(β-α) * log (prm N) / log 2⌉₊
    have hpow : (prm N : ℝ)^(β-α) ≤ 2^j := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_rpow hP, log_pow]
      exact (div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)).mp (Nat.le_ceil _)
    have h₁ : (L : ℝ)^(β-α) ≤ 2^j :=
      (rpow_le_rpow hL₀.le (Nat.cast_le.mpr hL) (sub_nonneg.mpr hab)).trans hpow
    have h₂ := hq.trans (rpow_le_rpow hp.le (Nat.cast_le.mpr hu.le) (ha.trans hab))
    have hj : numBands N α β = j+1+2 := by rw [numBands, bands, sub_sub_cancel]
    have h₃ : (L : ℝ)^β = (L : ℝ)^α * (L : ℝ)^(β-α) := by
      rw [← rpow_add hL₀, add_sub_cancel]
    rw [h₃] at h₂
    rw [factor, hj, ← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine h₂.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (by positivity)) ?_)
    rw [pow_add, pow_add]
    have h₄ : (L : ℝ)^α < 8 * (bottom L α : ℝ) := by
      linarith [rpow_pos_of_pos hL₀ α]
    linarith only [mul_lt_mul_of_pos_right h₄ (by positivity : (0:ℝ) < 2^j)]

theorem choose_level {L N : ℕ} {α : ℝ} (ha : 1/2 ≤ α) (hb' : α ≤ 1)
    (hN : 20 ≤ log (prm N)) (hL : L ≤ prm N) (hs : prm N < L^2) :
    ∃ m ≤ N, prm m < bottom L α ∧ log (prm N) ≤ 100 * log (prm m) := by
  let m := Depth.cutoff ⌊(L : ℝ)^α / 4⌋₊
  have hp : (0:ℝ) < prm N := Nat.cast_pos.mpr (prm_pos _)
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (by nlinarith [prm_pos N])
  have ht := log_le_log hp (by exact_mod_cast hs.le : (prm N : ℝ) ≤ (L : ℝ)^2)
  rw [log_pow, Nat.cast_ofNat] at ht
  have hx : (L : ℝ)^α/4 < (prm (m+1) : ℝ) :=
    (Nat.floor_lt (by positivity)).mp (cutoff_spec _)
  have h₂ : (prm (m+1) : ℝ) ≤ 2 * prm m := by exact_mod_cast next_le_twice m
  have hv : (L : ℝ)^α ≤ 2^3 * prm m := by linarith
  have hu := log_le_log (rpow_pos_of_pos hl α) hv
  rw [log_rpow hl, log_mul (by norm_num) (Nat.cast_ne_zero.mpr (prm_pos m).ne'),
    log_pow, Nat.cast_ofNat] at hu
  have hb : log (prm N) ≤ 100 * log (prm m) := by
    nlinarith [log_two_lt_d9]
  have hm : prm m < bottom L α := by
    rcases cutoff_le ⌊(L : ℝ)^α / 4⌋₊ with h | h
    · exact Nat.lt_succ_of_le h
    · change m = 0 at h
      rw [h, prm_zero, Nat.cast_one, log_one] at hb
      linarith
  refine ⟨m, prm_strictMono.le_iff_le.mp ?_, hm, hb⟩
  have he : (prm m : ℝ) ≤ (L : ℝ)^α / 4 :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hm)).trans (Nat.floor_le (by positivity))
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by nlinarith [prm_pos N])
  have h₃ := rpow_le_rpow_of_exponent_le h₁ hb'
  rw [rpow_one] at h₃
  exact Nat.cast_le.mp ((show (prm m : ℝ) ≤ L by linarith).trans (Nat.cast_le.mpr hL))

end
end BitstringSieve.Mixed
