import BitstringSieve.RowBalance

/-!
# Candidate tuples in an interval: what can be proved

The paper compares the number of candidate tuples in the window between `p_n²` and
`p_{n+1}²` with the *expected* number `A_{k,p_n}`: the length of the window times the density
of candidate tuples in the whole bitstring `S_{p_n}`.  This file proves what the bitstring
sieve gives about that comparison, for an interval at any position.

* `sum_intervalCount_period`: the expected number is exactly the *mean over all positions*.
  Summed over the `p_n#` positions of an interval of length `L`, the candidate tuples number
  `L · p_n#_k`.
* `classCount_bound`: **Legendre's sieve for tuples.**  Among the numbers below `x` in one
  residue class modulo `Q` (coprime with `p_n#`), the starts of candidate tuples of `S_{p_n}`
  number `(x / Q) · ρ`, up to an error of at most `∏_{i ≤ n} (1 + ν_{p_i}(H))`.
* `intervalCount_bound_pow`: for an interval of length `L` at **any** position, the number of
  candidate tuples of `S_{p_n}` is `L · ρ`, up to an error of at most `2 · (k + 1)^n`.
* `longWindow_ratio_tendsto`: **long windows are statistically representative.**  If the
  window is made `(k + 2)^n` times as long as the window of the paper, then the ratio of the
  actual to the expected number of candidate tuples tends to `1`, wherever the window is.
* `windowStarts_card_le`: an upper bound for the window of the paper itself, from the sieve
  with fewer primes.

The error `2 · (k + 1)^n` does not depend on the length of the interval.  For the window of
the paper the expected number is about `p_n`, which is far less than `(k + 1)^n`, so these
theorems say nothing about a lower bound there.  That is the gap of the paper; see
`Main.lean`.

Everything in this file is proved.
-/

open scoped BigOperators Topology
open Filter

namespace BitstringSieve

/-! ### Counting in an interval -/

/-- The number of candidate tuples of `S_{p_n}` that start in `[y, y + L)`. -/
noncomputable def intervalCount (H : Finset ℕ) (n y L : ℕ) : ℕ :=
  ((Finset.Ico y (y + L)).filter (Candidate (primorial (prm n)) H)).card

/-- The number of `a < x` in the residue class `c` modulo `Q` that start a candidate tuple
of `S_{p_n}`. -/
noncomputable def classCount (H : Finset ℕ) (n Q : ℕ) (c : ZMod Q) (x : ℕ) : ℕ :=
  ((Finset.range x).filter fun a : ℕ =>
    (a : ZMod Q) = c ∧ Candidate (primorial (prm n)) H a).card

theorem classCount_one (H : Finset ℕ) (n : ℕ) (c : ZMod 1) (x : ℕ) :
    classCount H n 1 c x =
      ((Finset.range x).filter (Candidate (primorial (prm n)) H)).card := by
  rw [classCount]
  congr 1
  apply Finset.filter_congr
  intro a _
  exact ⟨fun h => h.2, fun h => ⟨Subsingleton.elim _ _, h⟩⟩

/-- An interval is the difference of two initial segments. -/
theorem classCount_add_intervalCount (H : Finset ℕ) (n y L : ℕ) :
    classCount H n 1 0 y + intervalCount H n y L = classCount H n 1 0 (y + L) := by
  rw [classCount_one, classCount_one, intervalCount, ← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : a < y
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha hb
    omega

/-! ### The expected number is the mean over all positions -/

theorem candidate_add_period (M : ℕ) (H : Finset ℕ) (a : ℕ) :
    Candidate M H (a + M) ↔ Candidate M H a := by
  unfold Candidate
  refine forall₂_congr fun h _ => ?_
  rw [show a + M + h = a + h + M by ring]
  exact Nat.coprime_add_self_left

/-- Every stretch of `M` consecutive positions contains the same number of candidate
tuples for the modulus `M`. -/
theorem card_candidate_Ico_period (M : ℕ) (H : Finset ℕ) (j : ℕ) :
    ((Finset.Ico j (j + M)).filter (Candidate M H)).card = candidateCount M H := by
  have hper : Function.Periodic (Candidate M H) M := fun a =>
    propext (candidate_add_period M H a)
  rw [Nat.filter_Ico_card_eq_of_periodic j M (Candidate M H) hper,
    Nat.count_eq_card_filter_range]
  rfl

/-- **The expected number is the mean over all positions.**  Let an interval of length `L`
take every one of the `p_n#` positions of the period once.  Then the candidate tuples in it
add up to `L · p_n#_k`.  So the mean is `L · ρ`, which is the paper's `A_{k,p_n}` when `L`
is the length of the window.  The paper needs the count at *one* position. -/
theorem sum_intervalCount_period (H : Finset ℕ) (n L : ℕ) :
    ∑ y ∈ Finset.range (primorial (prm n)), intervalCount H n y L =
      L * candidateCount (primorial (prm n)) H := by
  have h1 : ∀ y, intervalCount H n y L =
      ∑ j ∈ Finset.range L, if Candidate (primorial (prm n)) H (y + j) then 1 else 0 := by
    intro y
    rw [intervalCount, Finset.card_filter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h2 : ∀ j, (∑ y ∈ Finset.range (primorial (prm n)),
      if Candidate (primorial (prm n)) H (y + j) then 1 else 0) =
      candidateCount (primorial (prm n)) H := by
    intro j
    rw [← card_candidate_Ico_period (primorial (prm n)) H j, Finset.card_filter,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro y _
    rw [Nat.add_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Legendre's sieve for tuples -/

/-- The number of terms of the inclusion–exclusion: `∏_{i ≤ n} (1 + ν_{p_i}(H))`. -/
noncomputable def legendreTerms (H : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, (1 + nu H (prm (i + 1)))

theorem legendreTerms_zero (H : Finset ℕ) : legendreTerms H 0 = 1 := by
  simp [legendreTerms]

theorem legendreTerms_succ (H : Finset ℕ) (n : ℕ) :
    legendreTerms H (n + 1) = legendreTerms H n * (1 + nu H (prm (n + 1))) := by
  rw [legendreTerms, Finset.prod_range_succ]
  rfl

/-- The number of terms is at most `(k + 1)^n` for a pattern with `k` offsets. -/
theorem legendreTerms_le (H : Finset ℕ) (n : ℕ) : legendreTerms H n ≤ (H.card + 1) ^ n := by
  induction n with
  | zero => simp [legendreTerms]
  | succ n ih =>
    rw [legendreTerms_succ, pow_succ]
    have := nu_le_card H (prm (n + 1))
    exact Nat.mul_le_mul ih (by omega)

theorem rho_prm_zero (H : Finset ℕ) : rho H (prm 0) = 1 := by
  have h : (Finset.range (1 + 1)).filter Nat.Prime = ∅ := by decide
  rw [prm_zero, rho_eq_prod, h, Finset.prod_empty]

/-- The density of candidate tuples after one more sieve step. -/
theorem rho_prm_succ (H : Finset ℕ) (n : ℕ) :
    rho H (prm (n + 1)) =
      rho H (prm n) * (1 - (nu H (prm (n + 1)) : ℝ) / prm (n + 1)) := by
  have hp := prm_succ_prime n
  have hM : (primorial (prm n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (primorial_pos _).ne'
  have hp0 : (prm (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  rw [rho, rho, primorial_prm_succ,
    candidateCount_mul_prime hp (coprime_prm_succ_primorial n).symm (primorial_pos _)]
  push_cast [Nat.cast_sub (nu_le hp.pos H)]
  field_simp

/-- A residue class modulo `Q` has `x / Q` members below `x`, up to an error of at most 1. -/
theorem abs_count_sub_div_le_one {Q : ℕ} (hQ : 0 < Q) (v x : ℕ) :
    |(Nat.count (· ≡ v [MOD Q]) x : ℝ) - (x : ℝ) / Q| ≤ 1 := by
  obtain ⟨h1, h2⟩ := count_residue_bounds hQ v x
  generalize Nat.count (· ≡ v [MOD Q]) x = k at h1 h2 ⊢
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have h1' : (Q : ℝ) * k + 1 ≤ (x : ℝ) + Q := by exact_mod_cast h1
  have h2' : (x : ℝ) < (Q : ℝ) * k + Q := by exact_mod_cast h2
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlo : (x : ℝ) / Q ≤ k + 1 := by
    rw [div_le_iff₀ hQpos]
    nlinarith
  have hhi : (k : ℝ) - 1 ≤ (x : ℝ) / Q := by
    rw [le_div_iff₀ hQpos]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- No member of the tuple that starts at `a` is a multiple of `p`: `a` is in none of the
`ν_p(H)` forbidden residue classes modulo `p`. -/
theorem forall_not_dvd_iff {p : ℕ} (H : Finset ℕ) (a : ℕ) :
    (∀ h ∈ H, ¬p ∣ a + h) ↔ (a : ZMod p) ∉ H.image (fun h : ℕ => -(h : ZMod p)) := by
  rw [Finset.mem_image]
  constructor
  · rintro hall ⟨h, hh, he⟩
    apply hall h hh
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, Nat.cast_add, ← he]
    ring
  · intro hnot h hh hd
    apply hnot
    refine ⟨h, hh, ?_⟩
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, Nat.cast_add] at hd
    exact (add_eq_zero_iff_eq_neg.mp hd).symm

/-- A residue class modulo `Q · p` is a residue class modulo `Q` and one modulo `p`. -/
theorem natCast_eq_crt_symm_iff {Q p : ℕ} (hcop : Nat.Coprime Q p) (a : ℕ) (c : ZMod Q)
    (s : ZMod p) :
    (a : ZMod (Q * p)) = (ZMod.chineseRemainder hcop).symm (c, s) ↔
      (a : ZMod Q) = c ∧ (a : ZMod p) = s := by
  constructor
  · intro h
    have h2 := congrArg (ZMod.chineseRemainder hcop) h
    rw [RingEquiv.apply_symm_apply, map_natCast] at h2
    exact ⟨by simpa using congrArg Prod.fst h2, by simpa using congrArg Prod.snd h2⟩
  · rintro ⟨h1, h2⟩
    apply (ZMod.chineseRemainder hcop).injective
    rw [RingEquiv.apply_symm_apply, map_natCast]
    exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- **The sieve step.**  Adding the prime `p_{n+1}` to the sieve removes, from a residue
class modulo `Q`, the members of `ν_{p_{n+1}}(H)` residue classes modulo `Q · p_{n+1}`. -/
theorem classCount_succ (H : Finset ℕ) (n : ℕ) {Q : ℕ}
    (hcop : Nat.Coprime Q (prm (n + 1))) (c : ZMod Q) (x : ℕ) :
    classCount H (n + 1) Q c x +
        ∑ s ∈ H.image (fun h : ℕ => -(h : ZMod (prm (n + 1)))),
          classCount H n (Q * prm (n + 1)) ((ZMod.chineseRemainder hcop).symm (c, s)) x =
      classCount H n Q c x := by
  classical
  have hp := prm_succ_prime n
  set F : Finset (ZMod (prm (n + 1))) := H.image (fun h : ℕ => -(h : ZMod (prm (n + 1))))
    with hF
  set T : Finset ℕ := (Finset.range x).filter fun a : ℕ =>
    (a : ZMod Q) = c ∧ Candidate (primorial (prm n)) H a with hT
  have h1 : classCount H (n + 1) Q c x =
      (T.filter fun a : ℕ => ¬(a : ZMod (prm (n + 1))) ∈ F).card := by
    rw [classCount, hT, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro a _
    rw [primorial_prm_succ, candidate_step hp, forall_not_dvd_iff]
    tauto
  have h2 : ∀ s ∈ F,
      classCount H n (Q * prm (n + 1)) ((ZMod.chineseRemainder hcop).symm (c, s)) x =
        ((T.filter fun a : ℕ => (a : ZMod (prm (n + 1))) ∈ F).filter
          fun a : ℕ => (a : ZMod (prm (n + 1))) = s).card := by
    intro s hs
    rw [classCount, hT, Finset.filter_filter, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro a _
    rw [natCast_eq_crt_symm_iff]
    constructor
    · rintro ⟨⟨hc, hs'⟩, hcand⟩
      exact ⟨⟨hc, hcand⟩, by rw [hs']; exact hs, hs'⟩
    · rintro ⟨⟨hc, hcand⟩, _, hs'⟩
      exact ⟨⟨hc, hs'⟩, hcand⟩
  have h3 : (T.filter fun a : ℕ => (a : ZMod (prm (n + 1))) ∈ F).card =
      ∑ s ∈ F, ((T.filter fun a : ℕ => (a : ZMod (prm (n + 1))) ∈ F).filter
        fun a : ℕ => (a : ZMod (prm (n + 1))) = s).card :=
    Finset.card_eq_sum_card_fiberwise fun a ha =>
      (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
  rw [h1, Finset.sum_congr rfl h2, ← h3, Nat.add_comm]
  simpa [classCount, hT] using Finset.sum_filter_add_sum_filter_not T
    (fun a : ℕ => (a : ZMod (prm (n + 1))) ∈ F) (fun _ => (1 : ℕ))

/-- **Legendre's sieve for tuples.**  Let `Q` be coprime with `p_n#`.  Among the numbers
below `x` in a residue class modulo `Q`, the starts of candidate tuples of `S_{p_n}` number
`(x / Q) · ρ`, where `ρ` is the density of candidate tuples in the whole bitstring.  The
error is at most `∏_{i ≤ n} (1 + ν_{p_i}(H))`, whatever `x` is. -/
theorem classCount_bound (H : Finset ℕ) :
    ∀ n Q : ℕ, 0 < Q → Nat.Coprime Q (primorial (prm n)) → ∀ (c : ZMod Q) (x : ℕ),
      |(classCount H n Q c x : ℝ) - (x : ℝ) / Q * rho H (prm n)| ≤
        (legendreTerms H n : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro Q hQ _ c x
    haveI : NeZero Q := ⟨hQ.ne'⟩
    have hcount : classCount H 0 Q c x = Nat.count (· ≡ c.val [MOD Q]) x := by
      rw [Nat.count_eq_card_filter_range, classCount]
      congr 1
      apply Finset.filter_congr
      intro a _
      rw [primorial_prm_zero, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      simp [Candidate]
    rw [hcount, rho_prm_zero, mul_one, legendreTerms_zero, Nat.cast_one]
    exact abs_count_sub_div_le_one hQ c.val x
  | succ n ih =>
    intro Q hQ hcopQ c x
    have hp := prm_succ_prime n
    rw [primorial_prm_succ] at hcopQ
    obtain ⟨hcopM, hcopp⟩ := Nat.coprime_mul_iff_right.mp hcopQ
    have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hp0 : (prm (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
    have hsplit := classCount_succ H n hcopp c x
    have hcard : (H.image (fun h : ℕ => -(h : ZMod (prm (n + 1))))).card =
        nu H (prm (n + 1)) := forbidden_card hp.pos H
    have ih1 := ih Q hQ hcopM c x
    have ih2 : ∀ s ∈ H.image (fun h : ℕ => -(h : ZMod (prm (n + 1)))),
        |(classCount H n (Q * prm (n + 1)) ((ZMod.chineseRemainder hcopp).symm (c, s)) x : ℝ) -
          (x : ℝ) / ((Q * prm (n + 1) : ℕ) : ℝ) * rho H (prm n)| ≤
            (legendreTerms H n : ℝ) :=
      fun s _ => ih (Q * prm (n + 1)) (Nat.mul_pos hQ hp.pos)
        (Nat.coprime_mul_iff_left.mpr ⟨hcopM, coprime_prm_succ_primorial n⟩) _ x
    have hsum : |(∑ s ∈ H.image (fun h : ℕ => -(h : ZMod (prm (n + 1)))),
          (classCount H n (Q * prm (n + 1))
            ((ZMod.chineseRemainder hcopp).symm (c, s)) x : ℝ)) -
        (nu H (prm (n + 1)) : ℝ) *
          ((x : ℝ) / ((Q * prm (n + 1) : ℕ) : ℝ) * rho H (prm n))| ≤
        (nu H (prm (n + 1)) : ℝ) * (legendreTerms H n : ℝ) := by
      have hrew : (nu H (prm (n + 1)) : ℝ) *
          ((x : ℝ) / ((Q * prm (n + 1) : ℕ) : ℝ) * rho H (prm n)) =
          ∑ _s ∈ H.image (fun h : ℕ => -(h : ZMod (prm (n + 1)))),
            (x : ℝ) / ((Q * prm (n + 1) : ℕ) : ℝ) * rho H (prm n) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hrew, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ s ∈ H.image (fun h : ℕ => -(h : ZMod (prm (n + 1)))),
            |(classCount H n (Q * prm (n + 1))
              ((ZMod.chineseRemainder hcopp).symm (c, s)) x : ℝ) -
              (x : ℝ) / ((Q * prm (n + 1) : ℕ) : ℝ) * rho H (prm n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ H.image (fun h : ℕ => -(h : ZMod (prm (n + 1)))),
            (legendreTerms H n : ℝ) := Finset.sum_le_sum ih2
        _ = (nu H (prm (n + 1)) : ℝ) * (legendreTerms H n : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hcast : (classCount H (n + 1) Q c x : ℝ) =
        (classCount H n Q c x : ℝ) -
          ∑ s ∈ H.image (fun h : ℕ => -(h : ZMod (prm (n + 1)))),
            (classCount H n (Q * prm (n + 1))
              ((ZMod.chineseRemainder hcopp).symm (c, s)) x : ℝ) := by
      rw [← hsplit]
      push_cast
      ring
    have hid : (x : ℝ) / Q * (rho H (prm n) * (1 - (nu H (prm (n + 1)) : ℝ) / prm (n + 1))) =
        (x : ℝ) / Q * rho H (prm n) -
          (nu H (prm (n + 1)) : ℝ) *
            ((x : ℝ) / ((Q * prm (n + 1) : ℕ) : ℝ) * rho H (prm n)) := by
      rw [Nat.cast_mul, ← div_div]
      ring
    rw [hcast, rho_prm_succ, hid, legendreTerms_succ]
    push_cast at hsum ⊢
    rw [abs_le] at ih1 hsum ⊢
    constructor <;> nlinarith [ih1.1, ih1.2, hsum.1, hsum.2]

/-- **Candidate tuples in an interval, at any position.**  The number of candidate tuples
of `S_{p_n}` that start in `[y, y + L)` is `L · ρ`, up to an error of at most
`2 · ∏_{i ≤ n} (1 + ν_{p_i}(H))`. -/
theorem intervalCount_bound (H : Finset ℕ) (n y L : ℕ) :
    |(intervalCount H n y L : ℝ) - (L : ℝ) * rho H (prm n)| ≤
      2 * (legendreTerms H n : ℝ) := by
  have h1 := classCount_bound H n 1 one_pos (Nat.coprime_one_left _) 0 y
  have h2 := classCount_bound H n 1 one_pos (Nat.coprime_one_left _) 0 (y + L)
  have hadd := classCount_add_intervalCount H n y L
  have hcast : (intervalCount H n y L : ℝ) =
      (classCount H n 1 0 (y + L) : ℝ) - (classCount H n 1 0 y : ℝ) := by
    rw [← hadd]
    push_cast
    ring
  rw [hcast]
  simp only [Nat.cast_one, div_one, Nat.cast_add] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The same with the simpler error `2 · (k + 1)^n`, for a pattern with `k` offsets. -/
theorem intervalCount_bound_pow (H : Finset ℕ) (n y L : ℕ) :
    |(intervalCount H n y L : ℝ) - (L : ℝ) * rho H (prm n)| ≤
      2 * ((H.card : ℝ) + 1) ^ n := by
  have h := intervalCount_bound H n y L
  have hle : (legendreTerms H n : ℝ) ≤ ((H.card : ℝ) + 1) ^ n := by
    exact_mod_cast legendreTerms_le H n
  linarith

/-! ### Long windows are statistically representative -/

/-- **Long windows are statistically representative.**  Take, for each `n`, an interval
that is at least `(k + 2)^n` times as long as the window between `p_n²` and `p_{n+1}²`, at
any position `y n`.  Then the number of candidate tuples of `S_{p_n}` in it, divided by the
expected number, tends to `1`.

This is the statement that the paper needs, for a much longer window. -/
theorem longWindow_ratio_tendsto {H : Finset ℕ} (hadm : Admissible H) (y L : ℕ → ℕ)
    (hL : ∀ n, (H.card + 2) ^ n * (prm (n + 1) ^ 2 - prm n ^ 2) ≤ L n) :
    Tendsto (fun n : ℕ =>
      (intervalCount H n (y n) (L n) : ℝ) / ((L n : ℝ) * rho H (prm n))) atTop (𝓝 1) := by
  have hk : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ ((H.card : ℝ) + 1) / ((H.card : ℝ) + 2) := by positivity
  have hr1 : ((H.card : ℝ) + 1) / ((H.card : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hb : Tendsto (fun n : ℕ => 2 * (((H.card : ℝ) + 1) / ((H.card : ℝ) + 2)) ^ n)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul 2
  have hlo : Tendsto (fun n : ℕ => 1 - 2 * (((H.card : ℝ) + 1) / ((H.card : ℝ) + 2)) ^ n)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  have hhi : Tendsto (fun n : ℕ => 1 + 2 * (((H.card : ℝ) + 1) / ((H.card : ℝ) + 2)) ^ n)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hb
  have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ expectedCount H n :=
    tendsto_atTop.mp (expectedCount_tendsto_atTop hadm) 1
  have key : ∀ n : ℕ, 1 ≤ expectedCount H n →
      (0 : ℝ) < (L n : ℝ) * rho H (prm n) ∧
      2 * ((H.card : ℝ) + 1) ^ n ≤
        (L n : ℝ) * rho H (prm n) * (2 * (((H.card : ℝ) + 1) / ((H.card : ℝ) + 2)) ^ n) := by
    intro n hn
    have hρ := rho_nonneg H (prm n)
    have hle : prm n ^ 2 ≤ prm (n + 1) ^ 2 := Nat.pow_le_pow_left (prm_lt_succ n).le 2
    have hLn : ((H.card : ℝ) + 2) ^ n * ((prm (n + 1) : ℝ) ^ 2 - (prm n : ℝ) ^ 2) ≤
        (L n : ℝ) := by
      have h2 : (((H.card + 2) ^ n * (prm (n + 1) ^ 2 - prm n ^ 2) : ℕ) : ℝ) ≤ (L n : ℝ) := by
        exact_mod_cast hL n
      rw [Nat.cast_mul, Nat.cast_sub hle] at h2
      push_cast at h2
      exact h2
    have hpow : (0 : ℝ) < ((H.card : ℝ) + 2) ^ n := by positivity
    have hmain : ((H.card : ℝ) + 2) ^ n ≤ (L n : ℝ) * rho H (prm n) := by
      calc ((H.card : ℝ) + 2) ^ n
          ≤ ((H.card : ℝ) + 2) ^ n * expectedCount H n := le_mul_of_one_le_right hpow.le hn
        _ = ((H.card : ℝ) + 2) ^ n * ((prm (n + 1) : ℝ) ^ 2 - (prm n : ℝ) ^ 2) *
              rho H (prm n) := by
            rw [expectedCount]
            ring
        _ ≤ (L n : ℝ) * rho H (prm n) := mul_le_mul_of_nonneg_right hLn hρ
    refine ⟨lt_of_lt_of_le hpow hmain, ?_⟩
    rw [div_pow]
    calc 2 * ((H.card : ℝ) + 1) ^ n
        = ((H.card : ℝ) + 2) ^ n *
            (2 * (((H.card : ℝ) + 1) ^ n / ((H.card : ℝ) + 2) ^ n)) := by
          field_simp
      _ ≤ (L n : ℝ) * rho H (prm n) *
            (2 * (((H.card : ℝ) + 1) ^ n / ((H.card : ℝ) + 2) ^ n)) := by
          apply mul_le_mul_of_nonneg_right hmain
          positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with n hn
    obtain ⟨hpos, hk2⟩ := key n hn
    have h := (abs_le.mp (intervalCount_bound_pow H n (y n) (L n))).1
    rw [le_div_iff₀ hpos]
    nlinarith
  · filter_upwards [hev] with n hn
    obtain ⟨hpos, hk2⟩ := key n hn
    have h := (abs_le.mp (intervalCount_bound_pow H n (y n) (L n))).2
    rw [div_le_iff₀ hpos]
    nlinarith

/-! ### An upper bound for the window of the paper -/

/-- A candidate tuple of `S_{p_n}` is a candidate tuple of every earlier bitstring. -/
theorem candidate_mono {H : Finset ℕ} {m n a : ℕ} (hmn : m ≤ n)
    (h : Candidate (primorial (prm n)) H a) : Candidate (primorial (prm m)) H a := by
  intro h' hh
  rw [coprime_primorial_iff]
  intro r hr hle
  exact coprime_primorial_iff.mp (h h' hh) r hr (le_trans hle (prm_strictMono.monotone hmn))

/-- **An upper bound for the window of the paper.**  For every `m ≤ n`, the number of
candidate tuples between `p_n²` and `p_{n+1}²` is at most the length of the window times the
density in the earlier bitstring `S_{p_m}`, plus `2 · (k + 1)^m`.

So the sieve does give upper bounds for the window.  It is the lower bound that is missing. -/
theorem windowStarts_card_le (H : Finset ℕ) {m n : ℕ} (hmn : m ≤ n) :
    ((windowStarts H n).card : ℝ) ≤
      ((prm (n + 1) : ℝ) ^ 2 - (prm n : ℝ) ^ 2) * rho H (prm m) +
        2 * ((H.card : ℝ) + 1) ^ m := by
  have hle : prm n ^ 2 ≤ prm (n + 1) ^ 2 := Nat.pow_le_pow_left (prm_lt_succ n).le 2
  have hsub : windowStarts H n ⊆
      (Finset.Ico (prm n ^ 2 - width H)
        (prm n ^ 2 - width H + (prm (n + 1) ^ 2 - prm n ^ 2))).filter
          (Candidate (primorial (prm m)) H) := by
    intro a ha
    obtain ⟨_, hw, hc⟩ := mem_windowStarts.mp ha
    have h1 := hw.1
    have h2 := hw.2
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, candidate_mono hmn hc⟩
  have hcard : (windowStarts H n).card ≤
      intervalCount H m (prm n ^ 2 - width H) (prm (n + 1) ^ 2 - prm n ^ 2) :=
    Finset.card_le_card hsub
  have hcard' : ((windowStarts H n).card : ℝ) ≤
      (intervalCount H m (prm n ^ 2 - width H) (prm (n + 1) ^ 2 - prm n ^ 2) : ℝ) := by
    exact_mod_cast hcard
  have hb := (abs_le.mp (intervalCount_bound_pow H m (prm n ^ 2 - width H)
    (prm (n + 1) ^ 2 - prm n ^ 2))).2
  rw [Nat.cast_sub hle] at hb
  push_cast at hb
  linarith

end BitstringSieve
