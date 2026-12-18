import BitstringSieve.NoBandHit

/-!
Exactly one band prime. The large-quotient count uses the absence
of a second band prime before inserting the exact factorization
filter. See SINGLE_HIT.md for the analytic inputs.
-/

open Finset
namespace BitstringSieve.SingleHit

/-- k is the number of prime factors of a squarefree rough c.
n is the number of those factors in the band. -/
def valid (k n : ℕ) : Prop :=
  n ≤ k ∧ n ≤ 3 ∧ (2 ≤ n → k ≤ 4) ∧ (3 ≤ n → k = 3)

theorem sizes {k n : ℕ} (h : n ≤ k)
    (budget : 5787*n + 2200*(k-n) ≤ 17880) : valid k n := by
  unfold valid
  omega

/-- Work with the exponents in units of 1/30000. -/
theorem budget (F B : Finset ℕ) (u : ℕ → ℝ)
    (hl : ∀ i ∈ F, 2200/30000 ≤ u i)
    (hb : ∀ i ∈ F ∩ B, 5787/30000 ≤ u i)
    (hu : ∑ i ∈ F, u i ≤ 596/1000) :
    valid F.card (F ∩ B).card := by
  have hs : F ∩ B ⊆ F := inter_subset_left
  apply sizes (card_le_card hs)
  have he : F \ (F ∩ B) ⊆ F := sdiff_subset
  have h₁ := sum_le_sum hb
  have h₂ : (∑ _i ∈ F \ (F ∩ B), (2200:ℝ)/30000) ≤ ∑ i ∈ F \ (F ∩ B), u i :=
    sum_le_sum fun i hi => hl i (he hi)
  rw [sum_const,nsmul_eq_mul] at h₁ h₂
  rw [card_sdiff hs] at h₂
  have hh : (5787:ℝ)*(F ∩ B).card + 2200*(↑(F.card-(F ∩ B).card):ℝ) ≤ 17880 := by
    linarith [sum_sdiff hs (f := u)]
  exact_mod_cast hh

/-- When k ≥ 4, dividing out any one hit leaves at least three
primes, one short enough for the reverse distribution estimate. -/
theorem small_factor (F : Finset ℕ) (u : ℕ → ℝ) {p : ℕ} (hp : p ∈ F)
    (hk : 4 ≤ F.card) (hu : ∑ i ∈ F, u i ≤ 596/1000)
    (hb : 1929/10000 < u p) :
    ∃ i ∈ F, u i ≤ 135/1000 := by
  by_contra! h
  have he : (∑ _i ∈ F.erase p, (135:ℝ)/1000) ≤ ∑ i ∈ F.erase p, u i :=
    sum_le_sum fun i hi => (h i (mem_of_mem_erase hi)).le
  rw [sum_const,nsmul_eq_mul] at he
  have hcard : (3:ℝ) ≤ (F.erase p).card := by
    exact_mod_cast (show 3 ≤ (F.erase p).card by rw [card_erase_of_mem hp]; omega)
  linarith [sum_erase_add _ u hp]

/-- Every residual containing at least three primes and a further
band prime consists of that prime and a rough semiprime. -/
theorem single_identity {k n : ℕ} (h : valid k n) :
    (if n = 1 ∧ 4 ≤ k then (1:ℝ) else 0) =
      (if 4 ≤ k then (n:ℝ) else 0) -
      2 * (if k = 4 then (n.choose 2:ℝ) else 0) := by
  unfold valid at h
  have hn : n ≤ 3 := h.2.1
  obtain ⟨_, _, h₂, h₃⟩ := h
  interval_cases n <;> norm_num [Nat.choose] at * <;>
    split_ifs <;> first | omega | norm_num

/-- A three-factor cofactor with three hits generates three unordered
pairs. Their total charge should be one. -/
theorem repeated_identity {k n : ℕ} (h : valid k n) (hk : 2 ≤ n → 3 ≤ k) :
    (if 2 ≤ n then (1:ℝ) else 0) =
      (if k = 4 then (n.choose 2:ℝ) else 0) +
      (if k = 3 then (n.choose 2:ℝ) * (if n = 3 then 1/3 else 1) else 0) := by
  unfold valid at h
  have hn : n ≤ 3 := h.2.1
  obtain ⟨_, _, h₂, h₃⟩ := h
  interval_cases n <;> norm_num [Nat.choose] at * <;>
    split_ifs <;> first | omega | norm_num

theorem partition {k n : ℕ} :
    (if n = 0 then (1:ℝ) else 0) +
    (if n = 1 ∧ k ≤ 3 then (1:ℝ) else 0) +
    (if n = 1 ∧ 4 ≤ k then (1:ℝ) else 0) +
    (if 2 ≤ n then (1:ℝ) else 0) = 1 := by
  split_ifs <;> first | omega | norm_num

/-- Transferring a difference through a positive majorant is valid
when the difference is nonnegative pointwise. -/
theorem subtract_first {ι : Type*} (T : Finset ι) (w W F G : ι → ℝ)
    (hw : ∀ i ∈ T, w i ≤ W i) (hp : ∀ i ∈ T, 2 * G i ≤ F i) :
    (∑ i ∈ T, w i * (F i - 2*G i)) ≤
      (∑ i ∈ T, W i * F i) - 2 * ∑ i ∈ T, W i * G i := by
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := mul_le_mul_of_nonneg_right (hw i hi) (sub_nonneg.mpr (hp i hi))
  linarith

/-- n is a short prime on the abc side. Use the first modulus for
a sieve factor, the second for q and the third for p times the rest. -/
theorem reverse_split {P Q N K : ℝ} (hq : Q ≤ 24/100)
    (hn : 22/300 ≤ N) (hn' : N ≤ 135/1000)
    (hk : 17/100 ≤ K) (hr : K < 1/2-P-Q/2) :
    ∃ h : ℝ, 0 < h ∧ h < N ∧ h < K ∧
       2*N+Q+2*(P+K-h) < 1 ∧ 2*N+5*Q+2*(P+K-h) < 2 := by
  let h := max (N/2) ((N+(N+P+K+Q/2-1/2))/2)
  have he : h < N := by unfold h; rw [max_lt_iff]; constructor <;> linarith
  have ha := le_max_left (N/2) ((N+(N+P+K+Q/2-1/2))/2)
  have hb := le_max_right (N/2) ((N+(N+P+K+Q/2-1/2))/2)
  change N/2 ≤ h at ha
  change _ ≤ h at hb
  refine ⟨h,?_,he,?_,?_,?_⟩ <;> linarith

theorem level_range {P Q : ℝ} (hp : 205/1000 ≤ P) (hp' : P ≤ 206/1000)
    (hq : 23/100 ≤ Q) (hq' : Q ≤ 24/100) :
    174/1000 ≤ 1/2-P-Q/2 ∧ 1/2-P-Q/2 ≤ 18/100 := by
  constructor <;> linarith

theorem ratio :
    (106:ℚ)/100 / (10049/10000) * (30471/100000) * (51/2) *
      (2/(177/1000) * (1+((5/1000)^2+(1/1000)^2)/(12*(177/1000)*(174/1000)))) <
      927/10 := by norm_num

theorem residual_ranges {C E F : ℝ}
    (hc : 594/1000 ≤ C) (hc' : C ≤ 596/1000)
    (he : 1929/10000 ≤ E) (he' : E ≤ 1/5)
    (hf : 1929/10000 ≤ F) (hf' : F ≤ 1/5) :
    5*(22/300) ≤ C-E ∧ C-E ≤ 6*(22/300) ∧
    194/1000 ≤ C-E-F ∧ C-E-F ≤ 2102/10000 ∧
    2*(22/300) < C-E-F ∧ C-E-F < 3*(22/300) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem third_hit {C E F : ℝ} (hc : 594/1000 ≤ C) (hc' : C ≤ 596/1000)
    (he : E ≤ 1/5) (hf : F ≤ 1/5) (hs : 396/1000 ≤ E+F) :
    1929/10000 < C-E-F ∧ C-E-F ≤ 1/5 := by
  constructor <;> linarith

/-- The arithmetic keeping a lower bound for the two-hit correction
inside the single-hit comparison. -/
theorem single_bound {g u v w r : ℝ} (hg : 3614/100000 ≤ g)
    (hg' : g ≤ 3615/100000) (hu : u ≤ (5615/10000)/(22/300))
    (hv : 6246/1000 ≤ v) (hw : 2767/1000 ≤ w)
    (hr : 0 ≤ r) (hr' : r ≤ 927/10) :
    r*(g*(u-v)-g^2*w) < 4393/1000 := by
  have h₀ : 0 ≤ g := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hu h₀
  have h₂ := mul_le_mul_of_nonneg_left hv h₀
  have h₃ := mul_le_mul_of_nonneg_left hw (sq_nonneg g)
  have h₄ := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3614/100000) hg
  have ht : g*(u-v)-g^2*w ≤ (3615/100000)*((5615/10000)/(22/300)-6246/1000)
      - (3614/100000)^2*(2767/1000) := by linarith
  linarith [mul_le_mul_of_nonneg_left ht hr]

theorem repeated_bounds :
    (927:ℚ)/10 * (3615/100000)^2/2 * (2788/1000) < 169/1000 ∧
    (553:ℚ)/2 * (5*(3615/100000)^2/2 -
      (5 - 1/(3*(194/1000))) * ((499/100000)^2/(4*(1/5)^2))) < 763/1000 := by
  norm_num


theorem rough_chords :
    (6229:ℚ)/1000 < 54/100 * (61979/10000) + 46/100 * (62675/10000) ∧
    (54:ℚ)/100 * (92166/10000) + 46/100 * (91325/10000) < 9178/1000 := by
  norm_num

/-- With the second hit excluded, either both factors exceed the
band or the smaller one is below it and the larger must exceed .201.
The variables here are limiting exponents. -/
theorem semiprime_split {D U V : ℝ} (hd : 394/1000 ≤ D)
    (huv : U + V = D) (ho : U ≤ V) (hn : U ≤ 1929/10000 ∨ 1/5 ≤ U) :
    (1/5 ≤ U ∧ 1/5 ≤ V) ∨ (U ≤ 1929/10000 ∧ 2011/10000 ≤ V) := by
  rcases hn with h | h
  · right; exact ⟨h,by linarith⟩
  · left; exact ⟨h,le_trans h ho⟩

/-- Chord for the triangular region where both factors are above
the band. -/
theorem triangle_chord {C : ℝ} (hl : 594/1000 ≤ C) (hr : C ≤ 596/1000) :
    (C-5929/10000)^2 ≤
      ((596/1000-C)*(11/10000)^2 + (C-594/1000)*(31/10000)^2)/(2/1000) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem triangle_bound :
    (553:ℚ)/2 * ((505/1000)*(31/10000)^2 + (495/1000)*(11/10000)^2)
      / (4*(1929/10000)*(1/5)^2) < 49/1000 := by norm_num

/-- All variables refer to the same normalization and cutoff.
B counts the semiprimes with both primes above the band. -/
theorem transfer {I Z H B S R₃ R₄ : ℝ} (hi : I = Z + H + B + S + R₃ + R₄)
    (hl : 6229/1000 ≤ I) (hu : I ≤ 9178/1000)
    (hz : 0 ≤ Z) (hr : 0 ≤ R₃ + R₄)
    (hs : S ≤ 4393/1000) (hb : B ≤ 49/1000)
    (h₃ : R₃ ≤ 763/1000) (h₄ : R₄ ≤ 169/1000) :
    H + B + S ≤ 9178/1000 ∧ 5297/1000 ≤ Z + H + B + S ∧
    855/1000 ≤ Z + H ∧ B + S ≤ 4442/1000 ∧
    (H ≤ 318/1000 → H + B + S ≤ 476/100) ∧
    (H + B + S ≤ 476/100 → 537/1000 ≤ Z) := by
  refine ⟨?_,?_,?_,?_,fun h => ?_,fun h => ?_⟩ <;> linarith

theorem contrast {H M S Z : ℝ} (hm : M ≤ 224/1000)
    (hs : S ≤ H + 4442/1000) (hz : 855/1000 ≤ Z + H) :
    (H - M ≤ 94/1000 → S ≤ 476/100) ∧
    (H - M ≤ 63/100 → 1/1000 ≤ Z) := by
  constructor <;> intro h <;> linarith

end BitstringSieve.SingleHit
