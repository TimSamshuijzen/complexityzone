import BitstringSieve.Density

/-!
# An elementary lower bound for the density of candidate tuples

The paper's equations (11) and (13) say that the expected number of candidate
k-tuples between `p_n²` and `p_{n+1}²` tends to infinity.  The paper gives no proof.  The
claim is true, and this file proves what is needed for it:

* `rho_sq_mul_ge`: for an admissible pattern `H` there is a constant `c > 0` with
  `ρ_H(z)² · z ≥ c`, that is `ρ_H(z) ≥ √(c / z)`.
* `tendsto_mul_rho`: `z · ρ_H(z) → ∞`.

The usual proof goes through Mertens' theorem (`∏_{p ≤ z} (1 - 1/p) ~ e^{-γ} / log z`), which
is not in Mathlib.  The weaker bound here is enough and has a short elementary proof: the
primes above `2M` lie among the integers coprime with `M`, and `M` (a primorial) is chosen
with `2 k φ(M) ≤ M`, so that each block of `M` consecutive integers costs at most a factor
`(1 - 1/J)` in `ρ²`.

Everything in this file is proved.
-/

open scoped BigOperators Topology
open Filter

namespace BitstringSieve

/-- A product over a subset is larger, when all factors lie in `[0, 1]`. -/
theorem prod_le_prod_of_subset_of_le_one {A B : Finset ℕ} (hAB : A ⊆ B) (f : ℕ → ℝ)
    (h0 : ∀ i ∈ B, 0 ≤ f i) (h1 : ∀ i ∈ B, f i ≤ 1) : ∏ i ∈ B, f i ≤ ∏ i ∈ A, f i := by
  rw [← Finset.prod_sdiff hAB]
  have hA : 0 ≤ ∏ i ∈ A, f i := Finset.prod_nonneg fun i hi => h0 i (hAB hi)
  have hD : ∏ i ∈ B \ A, f i ≤ 1 :=
    Finset.prod_le_one (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  exact mul_le_of_le_one_left hA hD

/-- The density is antitone in the sieve bound. -/
theorem rho_antitone (H : Finset ℕ) {z w : ℕ} (hzw : z ≤ w) : rho H w ≤ rho H z := by
  rw [rho_eq_prod, rho_eq_prod]
  apply prod_le_prod_of_subset_of_le_one
  · exact Finset.filter_subset_filter _ fun _ hp =>
      Finset.mem_range.mpr ((Finset.mem_range.mp hp).trans_le (Nat.succ_le_succ hzw))
  · intro p hp
    exact factor_nonneg (Finset.mem_filter.mp hp).2.pos H
  · intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    have : (0 : ℝ) ≤ (nu H p : ℝ) / p := by positivity
    linarith

/-- The integers in the block `(J·M, (J+1)·M]` that are coprime with `M`. -/
def block (M J : ℕ) : Finset ℕ :=
  (Finset.Ico (J * M + 1) (J * M + 1 + M)).filter (Nat.Coprime M)

theorem card_block (M J : ℕ) : (block M J).card = Nat.totient M :=
  Nat.filter_coprime_Ico_eq_totient M _

/-- One block costs at most a factor `1 - 1/J` in the squared product. -/
theorem block_prod_sq_ge {M k J : ℕ} (hM : 0 < M) (hk : 2 * k * Nat.totient M ≤ M)
    (hJ : 1 ≤ J) :
    1 - 1 / (J : ℝ) ≤ (∏ m ∈ block M J, (1 - (k : ℝ) / m)) ^ 2 := by
  have hφ : 0 < Nat.totient M := Nat.totient_pos.mpr hM
  have hkM : k ≤ M := by nlinarith
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hJM : (0 : ℝ) < (J : ℝ) * M := mul_pos hJ' hM'
  have hkJM : (k : ℝ) ≤ (J : ℝ) * M := by
    have : k ≤ J * M := hkM.trans (Nat.le_mul_of_pos_left M hJ)
    exact_mod_cast this
  have ht0 : 0 ≤ 1 - (k : ℝ) / ((J : ℝ) * M) := by
    rw [sub_nonneg, div_le_one hJM]
    exact hkJM
  have hle : (1 - (k : ℝ) / ((J : ℝ) * M)) ^ Nat.totient M ≤
      ∏ m ∈ block M J, (1 - (k : ℝ) / m) := by
    rw [← card_block M J, ← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro m _
      exact ht0
    · intro m hm
      have hm' := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      have hmge : (J : ℝ) * M ≤ m := by
        have : J * M ≤ m := by omega
        exact_mod_cast this
      have : (k : ℝ) / m ≤ (k : ℝ) / ((J : ℝ) * M) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg k) hJM hmge
      linarith
  have hbern : 1 + ((2 * Nat.totient M : ℕ) : ℝ) * (-((k : ℝ) / ((J : ℝ) * M))) ≤
      (1 - (k : ℝ) / ((J : ℝ) * M)) ^ (2 * Nat.totient M) := by
    have h := one_add_mul_le_pow (a := -((k : ℝ) / ((J : ℝ) * M))) (by linarith)
      (2 * Nat.totient M)
    rwa [← sub_eq_add_neg] at h
  have hmain : 1 - 1 / (J : ℝ) ≤
      1 + ((2 * Nat.totient M : ℕ) : ℝ) * (-((k : ℝ) / ((J : ℝ) * M))) := by
    have h2 : ((2 * k * Nat.totient M : ℕ) : ℝ) ≤ M := by exact_mod_cast hk
    push_cast at h2 ⊢
    have h3 : (2 * (k : ℝ) * Nat.totient M) / ((J : ℝ) * M) ≤ 1 / J := by
      rw [div_le_div_iff₀ hJM hJ']
      nlinarith
    have h4 : 2 * (Nat.totient M : ℝ) * (-((k : ℝ) / ((J : ℝ) * M))) =
        -((2 * (k : ℝ) * Nat.totient M) / ((J : ℝ) * M)) := by ring
    rw [h4]
    linarith
  calc 1 - 1 / (J : ℝ)
      ≤ 1 + ((2 * Nat.totient M : ℕ) : ℝ) * (-((k : ℝ) / ((J : ℝ) * M))) := hmain
    _ ≤ (1 - (k : ℝ) / ((J : ℝ) * M)) ^ (2 * Nat.totient M) := hbern
    _ = ((1 - (k : ℝ) / ((J : ℝ) * M)) ^ Nat.totient M) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm 2 (Nat.totient M)]
    _ ≤ (∏ m ∈ block M J, (1 - (k : ℝ) / m)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg ht0 _) hle 2

/-- The integers in `(2M, J·M]` that are coprime with `M`. -/
def tailSet (M J : ℕ) : Finset ℕ :=
  (Finset.Ico (2 * M + 1) (J * M + 1)).filter (Nat.Coprime M)

theorem tailSet_succ (M J : ℕ) (hJ : 2 ≤ J) :
    tailSet M (J + 1) = tailSet M J ∪ block M J ∧ Disjoint (tailSet M J) (block M J) := by
  have h1 : (J + 1) * M + 1 = J * M + 1 + M := by ring
  have h2 : 2 * M ≤ J * M := Nat.mul_le_mul_right M hJ
  constructor
  · unfold tailSet block
    rw [← Finset.filter_union]
    congr 1
    ext m
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  · apply Finset.disjoint_filter_filter
    rw [Finset.disjoint_left]
    intro m h3 h4
    simp only [Finset.mem_Ico] at h3 h4
    omega

theorem tail_prod_sq {M k : ℕ} (hM : 0 < M) (hk : 2 * k * Nat.totient M ≤ M) (J : ℕ)
    (hJ : 2 ≤ J) :
    1 ≤ (∏ m ∈ tailSet M J, (1 - (k : ℝ) / m)) ^ 2 * ((J : ℝ) - 1) := by
  induction J, hJ using Nat.le_induction with
  | base => simp [tailSet]; norm_num
  | succ J hJ ih =>
    obtain ⟨hU, hD⟩ := tailSet_succ M J hJ
    rw [hU, Finset.prod_union hD, mul_pow]
    have hB := block_prod_sq_ge hM hk (by omega : 1 ≤ J)
    have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    have hQ0 : 0 ≤ (∏ m ∈ tailSet M J, (1 - (k : ℝ) / m)) ^ 2 := sq_nonneg _
    have h1 : (1 - 1 / (J : ℝ)) * J = J - 1 := by
      have : (J : ℝ) ≠ 0 := by linarith
      field_simp
    have h2 : (1 - 1 / (J : ℝ)) * J ≤ (∏ m ∈ block M J, (1 - (k : ℝ) / m)) ^ 2 * J :=
      mul_le_mul_of_nonneg_right hB (by linarith)
    push_cast
    calc (1 : ℝ) ≤ (∏ m ∈ tailSet M J, (1 - (k : ℝ) / m)) ^ 2 * ((J : ℝ) - 1) := ih
      _ = (∏ m ∈ tailSet M J, (1 - (k : ℝ) / m)) ^ 2 * ((1 - 1 / (J : ℝ)) * J) := by rw [h1]
      _ ≤ (∏ m ∈ tailSet M J, (1 - (k : ℝ) / m)) ^ 2 *
            ((∏ m ∈ block M J, (1 - (k : ℝ) / m)) ^ 2 * J) :=
          mul_le_mul_of_nonneg_left h2 hQ0
      _ = (∏ m ∈ tailSet M J, (1 - (k : ℝ) / m)) ^ 2 *
            (∏ m ∈ block M J, (1 - (k : ℝ) / m)) ^ 2 * ((J : ℝ) + 1 - 1) := by ring

/-- There is a modulus `M` whose totient is small enough: `2 k φ(M) ≤ M`.  (Because
`φ(z#) / z# = ∏_{p ≤ z} (1 - 1/p) → 0`.) -/
theorem exists_modulus (k : ℕ) : ∃ M : ℕ, 0 < M ∧ 2 * k * Nat.totient M ≤ M := by
  have hev := (tendsto_order.1 rho_single_tendsto_zero).2 (1 / (2 * (k : ℝ) + 1))
    (by positivity)
  obtain ⟨z, hz⟩ := hev.exists
  refine ⟨primorial z, primorial_pos z, ?_⟩
  rw [rho_single_eq] at hz
  have hpos : (0 : ℝ) < primorial z := by exact_mod_cast primorial_pos z
  rw [div_lt_div_iff₀ hpos (by positivity)] at hz
  have h : Nat.totient (primorial z) * (2 * k + 1) < 1 * primorial z := by exact_mod_cast hz
  nlinarith

/-- **Elementary sieve bound**: `ρ_H(z)² · z` is bounded below by a positive constant. -/
theorem rho_sq_mul_ge {H : Finset ℕ} (hadm : Admissible H) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℕ, 2 ≤ z → c ≤ rho H z ^ 2 * z := by
  obtain ⟨M, hM, hk⟩ := exists_modulus H.card
  have hφ : 0 < Nat.totient M := Nat.totient_pos.mpr hM
  have hkM : H.card ≤ M := by nlinarith
  refine ⟨rho H (2 * M) ^ 2, pow_pos (rho_pos hadm _) 2, ?_⟩
  intro z hz
  have hz' : (2 : ℝ) ≤ z := by exact_mod_cast hz
  by_cases hzM : z ≤ 2 * M
  · have h1 : rho H (2 * M) ≤ rho H z := rho_antitone H hzM
    have h2 : rho H (2 * M) ^ 2 ≤ rho H z ^ 2 :=
      pow_le_pow_left₀ (rho_nonneg H _) h1 2
    nlinarith [sq_nonneg (rho H z)]
  · push_neg at hzM
    -- split the primes `≤ z` at `2M`
    have hsplit : (Finset.range (z + 1)).filter Nat.Prime =
        (Finset.range (2 * M + 1)).filter Nat.Prime ∪
          (Finset.Ico (2 * M + 1) (z + 1)).filter Nat.Prime := by
      rw [← Finset.filter_union]
      congr 1
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint ((Finset.range (2 * M + 1)).filter Nat.Prime)
        ((Finset.Ico (2 * M + 1) (z + 1)).filter Nat.Prime) := by
      apply Finset.disjoint_filter_filter
      rw [Finset.disjoint_left]
      intro m h3 h4
      simp only [Finset.mem_range, Finset.mem_Ico] at h3 h4
      omega
    have hrho : rho H z = rho H (2 * M) *
        ∏ p ∈ (Finset.Ico (2 * M + 1) (z + 1)).filter Nat.Prime, (1 - (nu H p : ℝ) / p) := by
      rw [rho_eq_prod, rho_eq_prod, hsplit, Finset.prod_union hdisj]
    -- the factors of the tail are at least `1 - k/p`
    have hfac0 : ∀ m ∈ tailSet M z, 0 ≤ 1 - (H.card : ℝ) / m := by
      intro m hm
      have hm' := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      have hmpos : (0 : ℝ) < m := by
        have : 0 < m := by omega
        exact_mod_cast this
      have hkm : (H.card : ℝ) ≤ m := by
        have : H.card ≤ m := by omega
        exact_mod_cast this
      rw [sub_nonneg, div_le_one hmpos]
      exact hkm
    have hfac1 : ∀ m ∈ tailSet M z, 1 - (H.card : ℝ) / m ≤ 1 := by
      intro m _
      have : (0 : ℝ) ≤ (H.card : ℝ) / m := by positivity
      linarith
    have hsub : (Finset.Ico (2 * M + 1) (z + 1)).filter Nat.Prime ⊆ tailSet M z := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      have hp1' := Finset.mem_Ico.mp hp1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp1'.1, ?_⟩, ?_⟩
      · have : z ≤ z * M := Nat.le_mul_of_pos_right z hM
        omega
      · rw [Nat.coprime_comm, hp2.coprime_iff_not_dvd]
        intro hdvd
        have := Nat.le_of_dvd hM hdvd
        omega
    have htail : ∏ m ∈ tailSet M z, (1 - (H.card : ℝ) / m) ≤
        ∏ p ∈ (Finset.Ico (2 * M + 1) (z + 1)).filter Nat.Prime, (1 - (nu H p : ℝ) / p) := by
      refine le_trans (prod_le_prod_of_subset_of_le_one hsub _ hfac0 hfac1) ?_
      apply Finset.prod_le_prod
      · intro p hp
        exact hfac0 p (hsub hp)
      · intro p hp
        have hpp := (Finset.mem_filter.mp hp).2
        have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have h1 : (nu H p : ℝ) ≤ H.card := by exact_mod_cast nu_le_card H p
        have h2 : (nu H p : ℝ) / p ≤ (H.card : ℝ) / p := div_le_div_of_nonneg_right h1 hpos.le
        linarith
    have hQ0 : 0 ≤ ∏ m ∈ tailSet M z, (1 - (H.card : ℝ) / m) := Finset.prod_nonneg hfac0
    have hQ := tail_prod_sq hM hk z hz
    have hT2 : (∏ m ∈ tailSet M z, (1 - (H.card : ℝ) / m)) ^ 2 ≤
        (∏ p ∈ (Finset.Ico (2 * M + 1) (z + 1)).filter Nat.Prime,
          (1 - (nu H p : ℝ) / p)) ^ 2 :=
      pow_le_pow_left₀ hQ0 htail 2
    have hc0 : 0 ≤ rho H (2 * M) ^ 2 := sq_nonneg _
    rw [hrho, mul_pow]
    have hT : 1 ≤ (∏ p ∈ (Finset.Ico (2 * M + 1) (z + 1)).filter Nat.Prime,
        (1 - (nu H p : ℝ) / p)) ^ 2 * (z : ℝ) := by
      nlinarith [sq_nonneg (∏ m ∈ tailSet M z, (1 - (H.card : ℝ) / m))]
    calc rho H (2 * M) ^ 2 = rho H (2 * M) ^ 2 * 1 := by ring
      _ ≤ rho H (2 * M) ^ 2 * ((∏ p ∈ (Finset.Ico (2 * M + 1) (z + 1)).filter Nat.Prime,
            (1 - (nu H p : ℝ) / p)) ^ 2 * (z : ℝ)) := mul_le_mul_of_nonneg_left hT hc0
      _ = _ := by ring

/-- `z · ρ_H(z) → ∞` for every admissible pattern. -/
theorem tendsto_mul_rho {H : Finset ℕ} (hadm : Admissible H) :
    Tendsto (fun z : ℕ => (z : ℝ) * rho H z) atTop atTop := by
  obtain ⟨c, hc, hbound⟩ := rho_sq_mul_ge hadm
  rw [tendsto_atTop]
  intro b
  have h1 : Tendsto (fun z : ℕ => c * (z : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [tendsto_atTop.mp h1 (b ^ 2), eventually_ge_atTop 2] with z hz hz2
  by_contra hcon
  push_neg at hcon
  have h0 : 0 ≤ (z : ℝ) * rho H z := mul_nonneg (Nat.cast_nonneg z) (rho_nonneg H z)
  have hlt : ((z : ℝ) * rho H z) ^ 2 < b ^ 2 := pow_lt_pow_left₀ hcon h0 (by norm_num)
  have hge : c * z ≤ ((z : ℝ) * rho H z) ^ 2 := by
    have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    calc c * z = z * c := by ring
      _ ≤ z * (rho H z ^ 2 * z) := mul_le_mul_of_nonneg_left (hbound z hz2) hz0
      _ = ((z : ℝ) * rho H z) ^ 2 := by ring
  linarith

end BitstringSieve
