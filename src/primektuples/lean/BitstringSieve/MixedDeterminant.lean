import BitstringSieve.MixedTwoBlock

/-!
Prime products rs and pq a signed distance h apart. We allow two
nonnegative offsets so the same formulas handle both orientations.
-/
open Finset
namespace BitstringSieve.Mixed.Determinant
noncomputable section

/-- Two ordered solutions on a determinant line differ by (r,p) times
one integer. This also applies when the two offsets are interchanged. -/
theorem line_iff {p r q s u v : ℕ} (hpr : p.Coprime r) (hr : 0 < r)
    (h : p*q + u = r*s + v) {q' s' : ℕ} (hq : q ≤ q') :
    p*q' + u = r*s' + v ↔ ∃ k : ℕ, q' = q + r*k ∧ s' = s + p*k := by
  constructor
  · intro h'
    have hd : r ∣ p * (q'-q) := by
      refine ⟨s'-s, ?_⟩
      rw [Nat.mul_sub, Nat.mul_sub]
      omega
    obtain ⟨k,hk⟩ := hpr.symm.dvd_of_dvd_mul_left hd
    have he : q' = q + r*k := by omega
    refine ⟨k, he, Nat.eq_of_mul_eq_mul_left hr ?_⟩
    rw [he, Nat.mul_add, mul_left_comm p r k] at h'
    rw [Nat.mul_add]
    omega
  · rintro ⟨k, rfl, rfl⟩
    rw [Nat.mul_add, Nat.mul_add, mul_left_comm p r k]
    omega

/-- If r divides the gap and the partner, it must be one of the
primes of the trial product. -/
theorem common_prime {p q r h : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : r ∣ h) : r ∣ p*q+h ↔ r = p ∨ r = q := by
  rw [Nat.dvd_add_left hd, hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr hp,
    Nat.prime_dvd_prime_iff_eq hr hq]

/-- Passing from a determinant solution with distinct ordered primes
to the original complementary-divisor weight. -/
theorem product_score {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hlt : r < s) :
    Complement.score (r*s) = 2 * Real.log r / Real.log (r*s : ℕ) := by
  have he : (r*s).primeFactors = {r,s} := by
    rw [Nat.primeFactors_mul hr.ne_zero hs.ne_zero, hr.primeFactors, hs.primeFactors]
    ext t
    simp
  have hf : (r*s).factorization r = 1 := by
    rw [Nat.factorization_mul hr.ne_zero hs.ne_zero]
    simp [hr.factorization, hs.factorization, hlt.ne, hlt.ne']
  have hg : (r*s).factorization s = 1 := by
    rw [Nat.factorization_mul hr.ne_zero hs.ne_zero]
    simp [hr.factorization, hs.factorization, hlt.ne, hlt.ne']
  have hx : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr.one_le)
  have hy : Real.log r ≤ Real.log s :=
    Real.log_le_log (by exact_mod_cast hr.pos) (by exact_mod_cast hlt.le)
  have h₁ : Complement.blockLog (r*s) r = Real.log r := by simp [Complement.blockLog, hf]
  have h₂ : Complement.blockLog (r*s) s = Real.log s := by simp [Complement.blockLog, hg]
  rw [Complement.score, he, Complement.two hlt.ne (by rwa [h₁]) (by rwa [h₁, h₂]), h₁]
  ring

variable {ℓ : ℕ} [Fact ℓ.Prime]

def allowed (d h : ZMod ℓ) :=
  univ.filter (fun t : ZMod ℓ => t ≠ 0 ∧ d*t ≠ h)

/-- The local count of cofactor classes t with t and d*t - h units. -/
theorem allowed_card (d h : ZMod ℓ) :
    (allowed d h).card =
      if d = 0 ∧ h = 0 then 0 else if d = 0 ∨ h = 0 then ℓ-1 else ℓ-2 := by
  have he : (univ.erase (0 : ZMod ℓ)).card = ℓ-1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  by_cases hd : d = 0
  · subst d
    by_cases hh : h = 0
    · simp [allowed, hh]
    · have ha : allowed 0 h = univ.erase 0 := by
        ext t
        simp [allowed, Ne.symm hh]
      simp [ha, hh, he]
  by_cases hh : h = 0
  · have ha : allowed d h = univ.erase 0 := by
      ext t
      simp [allowed, hh, hd]
    rw [ha, he]
    simp [hh, hd]
  have hb : h / d ∈ univ.erase (0 : ZMod ℓ) := by
    simp [div_ne_zero hh hd]
  have ha : allowed d h = (univ.erase 0).erase (h/d) := by
    ext t
    simp only [allowed, mem_filter, mem_univ, true_and, mem_erase, and_true]
    rw [and_comm, mul_comm d t]
    simp only [ne_eq, eq_div_iff hd]
  simp [ha, card_erase_of_mem hb, he, hd, hh, Nat.sub_sub]

/-- Normalize by the ordinary unit density twice. For an odd prime
not dividing the gap, a zero block residue multiplies the usual
factor by (ℓ-1)/(ℓ-2). A shared prime instead forces zero. -/
theorem local_factor (d h : ZMod ℓ) (hl : 2 < ℓ) :
    (ℓ : ℝ) * (allowed d h).card / ((ℓ : ℝ)-1)^2 =
      (if h = 0 then (ℓ : ℝ)/((ℓ : ℝ)-1)
       else 1 - 1/((ℓ : ℝ)-1)^2) *
      (if d ≠ 0 then 1 else if h = 0 then 0 else ((ℓ : ℝ)-1)/((ℓ : ℝ)-2)) := by
  have hp : (2 : ℝ) < ℓ := by exact_mod_cast hl
  have h₁ : (ℓ : ℝ)-1 ≠ 0 := by linarith
  have h₂ : (ℓ : ℝ)-2 ≠ 0 := by linarith
  rw [allowed_card]
  by_cases hd : d = 0 <;> by_cases hh : h = 0 <;>
    simp [hd, hh, Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_sub hl.le] <;>
    field_simp <;> ring

/-- Finite decomposition into the two one-sided counts, a shared
baseline, and the product of the two centered primality tests. -/
theorem center {ι : Type*} (T : Finset ι) (w P Q f g : ι → ℝ) :
    (∑ i ∈ T, w i * P i * Q i) =
      (∑ i ∈ T, w i * P i * g i) + (∑ i ∈ T, w i * f i * Q i) -
      (∑ i ∈ T, w i * f i * g i) +
      ∑ i ∈ T, w i * (P i - f i) * (Q i - g i) := by
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- A mean-square estimate only pays for the number of exceptions.
It cannot by itself rule out a specified determinant. -/
theorem exceptional_count (T : Finset ℕ) (err : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ((T.filter fun h => ε ≤ |err h|).card : ℝ) * ε^2 ≤
      ∑ h ∈ T, (err h)^2 := by
  calc
    _ = ∑ _h ∈ T.filter (fun h => ε ≤ |err h|), ε^2 := by simp
    _ ≤ ∑ h ∈ T.filter (fun h => ε ≤ |err h|), (err h)^2 := by
      refine sum_le_sum fun h hh => ?_
      simpa using pow_le_pow_left₀ hε (mem_filter.mp hh).2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

open Filter
open scoped Topology

/-- After normalization, the two marginal tests and the joint model
having a common limit leaves exactly one correlation to estimate. -/
theorem center_limit {ι : Type*} (T : ℕ → Finset ι) (w P Q f g : ℕ → ι → ℝ)
    {c : ℝ}
    (h₁ : Tendsto (fun n => ∑ i ∈ T n, w n i * P n i * g n i) atTop (𝓝 c))
    (h₂ : Tendsto (fun n => ∑ i ∈ T n, w n i * f n i * Q n i) atTop (𝓝 c))
    (h₃ : Tendsto (fun n => ∑ i ∈ T n, w n i * f n i * g n i) atTop (𝓝 c)) :
    Tendsto (fun n => ∑ i ∈ T n, w n i * P n i * Q n i) atTop (𝓝 c) ↔
      Tendsto (fun n => ∑ i ∈ T n, w n i * (P n i - f n i) * (Q n i - g n i))
        atTop (𝓝 0) := by
  have hm := (h₁.add h₂).sub h₃
  rw [add_sub_cancel_right] at hm
  constructor
  · intro h
    have e := h.sub hm
    rw [sub_self] at e
    refine e.congr' (Eventually.of_forall fun n => ?_)
    dsimp
    rw [center (T n) (w n) (P n) (Q n) (f n) (g n), add_sub_cancel_left]
  · intro h
    have e := hm.add h
    rw [add_zero] at e
    refine e.congr' (Eventually.of_forall fun n => ?_)
    exact (center (T n) (w n) (P n) (Q n) (f n) (g n)).symm

end
end BitstringSieve.Mixed.Determinant
