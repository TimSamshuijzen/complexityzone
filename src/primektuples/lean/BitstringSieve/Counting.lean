import BitstringSieve.Sieve

/-!
# Section 4: candidate prime k-tuples

A k-tuple pattern is a finite set `H` of offsets (for example `{0, 2}` for twin primes,
`{0, 2, 6, 8}` for prime quadruplets).  A *candidate* k-tuple of `S_{p_n}` starts at `a` when
all the bits at `a + h`, `h ∈ H`, are `1`.

Main results (all proved):

* `candidateCount_primorial`: the exact number of candidate k-tuples in one period is
  `∏_{p ≤ p_n} (p - ν_p(H))`, where `ν_p(H)` is the number of *distinct* residues of the
  offsets modulo `p`.  This is the corrected form of equation (4).
* `candidateCount_mul_prime`: the paper's observation "copied `p_{n+1}` times, eliminated
  `k` times per occurrence" holds exactly when the offsets are distinct modulo `p_{n+1}`.
* `count_ones_S` / `count_ones_formula`: equation (3), `p_n#_1 = ∏ (p_i - 1) = φ(p_n#)`.
* `twin_count`, `quadruplet_count`, `sextuplet_count`: the paper's formulas for
  `p_n#_2`, `p_n#_4`, `p_n#_6` are correct for these patterns.
* `sexy_count_ne_paper`, `literal_sexy_count_ne_paper`, `paper_formula_three_eq_zero`:
  equation (4) is *not* correct for every pattern of `k` ones, as the paper stated up to
  its revision of July 2026.

The Chinese-remainder part of this file (from `Candidate` to `candidateCount_primorial`) is
taken, with small changes, from the earlier formalization `PrimorialAudit.lean` (folder
`2026-09-05-gpt6-astra-primorial-lean`, removed from the repository on 4 December 2026; it is
in the git history, commit `64f4f61`).
-/

set_option maxRecDepth 4096

open scoped BigOperators

namespace BitstringSieve

/-! ### Candidate tuples -/

/-- `a` is the start of a candidate tuple with offsets `H`, for the sieve modulus `M`:
every `a + h` is coprime with `M`. -/
def Candidate (M : ℕ) (H : Finset ℕ) (a : ℕ) : Prop :=
  ∀ h ∈ H, Nat.Coprime (a + h) M

instance (M : ℕ) (H : Finset ℕ) (a : ℕ) : Decidable (Candidate M H a) :=
  inferInstanceAs (Decidable (∀ h ∈ H, Nat.Coprime (a + h) M))

/-- The candidate tuple starts in one period.  The start `a = 0` stands for the index `M`;
by periodicity this counts the tuples "with wrap-around", as the paper does. -/
def candidateStarts (M : ℕ) (H : Finset ℕ) : Finset ℕ :=
  (Finset.range M).filter (Candidate M H)

/-- The paper's `p_n#_k` (for the pattern `H`): the number of candidate tuples in one period. -/
def candidateCount (M : ℕ) (H : Finset ℕ) : ℕ :=
  (candidateStarts M H).card

/-- The number of prime tuples with pattern `H` that start at or before `x`. -/
def tupleCount (H : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun a => ∀ h ∈ H, (a + h).Prime).card

/-- A candidate tuple of the bitstring `S_{p_n}` is a set of `1` bits. -/
theorem candidate_iff_bits (n a : ℕ) (H : Finset ℕ)
    (hlo : ∀ h ∈ H, 1 ≤ a + h) (hhi : ∀ h ∈ H, a + h ≤ primorial (prm n)) :
    Candidate (primorial (prm n)) H a ↔ ∀ h ∈ H, bit n (a + h) = true := by
  constructor
  · intro hc h hh
    exact (bit_eq_true_iff n _ (hlo h hh) (hhi h hh)).mpr (hc h hh)
  · intro hb h hh
    exact (bit_eq_true_iff n _ (hlo h hh) (hhi h hh)).mp (hb h hh)

/-- Adding a prime to the sieve removes exactly its multiples among the survivors. -/
theorem sieve_step {M p a : ℕ} (hp : Nat.Prime p) :
    Nat.Coprime a (M * p) ↔ Nat.Coprime a M ∧ ¬p ∣ a := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (m := p), hp.coprime_iff_not_dvd]

/-- A tuple survives a sieve step iff no member is a multiple of the new prime. -/
theorem candidate_step {M p a : ℕ} {H : Finset ℕ} (hp : Nat.Prime p) :
    Candidate (M * p) H a ↔ Candidate M H a ∧ ∀ h ∈ H, ¬p ∣ a + h := by
  simp only [Candidate, sieve_step hp]
  constructor
  · intro h
    exact ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩
  · rintro ⟨h₁, h₂⟩ d hd
    exact ⟨h₁ d hd, h₂ d hd⟩

/-- `ν_p(H)`: the number of distinct residues of the offsets modulo `p`. -/
def nu (H : Finset ℕ) (p : ℕ) : ℕ :=
  (H.image (fun h => h % p)).card

/-- Admissible pattern: for no prime `p` do the offsets cover all residues modulo `p`. -/
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → nu H p < p

theorem nu_le_card (H : Finset ℕ) (p : ℕ) : nu H p ≤ H.card := Finset.card_image_le

theorem nu_le {p : ℕ} (hp : 0 < p) (H : Finset ℕ) : nu H p ≤ p := by
  have hsub : H.image (fun h => h % p) ⊆ Finset.range p := by
    intro r hr
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  simpa only [nu, Finset.card_range] using Finset.card_le_card hsub

theorem nu_pos {H : Finset ℕ} (hH : H.Nonempty) (p : ℕ) : 0 < nu H p :=
  Finset.card_pos.mpr (hH.image _)

theorem nu_singleton (h p : ℕ) : nu {h} p = 1 := by simp [nu]

/-- The paper's factor `p - k` needs the offsets to be distinct modulo `p`. -/
theorem nu_eq_card_of_residue_injective (H : Finset ℕ) (p : ℕ)
    (hinj : Set.InjOn (fun h : ℕ => h % p) (↑H : Set ℕ)) : nu H p = H.card :=
  Finset.card_image_iff.mpr hinj

/-- In particular this holds for every prime larger than all offsets. -/
theorem nu_eq_card_of_offsets_lt (H : Finset ℕ) (p : ℕ) (hlt : ∀ h ∈ H, h < p) :
    nu H p = H.card := by
  apply nu_eq_card_of_residue_injective
  intro a ha b hb he
  simpa only [Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)] using he

/-! ### Exact counting with the Chinese remainder theorem -/

def ResidueCandidate (M : ℕ) (H : Finset ℕ) (a : ZMod M) : Prop :=
  ∀ h ∈ H, IsUnit (a + (h : ZMod M))

noncomputable def residueCount (M : ℕ) (H : Finset ℕ) : ℕ :=
  Nat.card {a : ZMod M // ResidueCandidate M H a}

theorem residueCandidate_crt {m n : ℕ} (hcop : Nat.Coprime m n)
    (H : Finset ℕ) (a : ZMod (m * n)) :
    ResidueCandidate (m * n) H a ↔
      ResidueCandidate m H ((ZMod.chineseRemainder hcop a).1) ∧
      ResidueCandidate n H ((ZMod.chineseRemainder hcop a).2) := by
  let e := ZMod.chineseRemainder hcop
  have he (d : ℕ) : IsUnit (a + (d : ZMod (m * n))) ↔
      IsUnit ((e a).1 + (d : ZMod m)) ∧ IsUnit ((e a).2 + (d : ZMod n)) := by
    calc
      IsUnit (a + (d : ZMod (m * n))) ↔ IsUnit (e (a + (d : ZMod (m * n)))) :=
        ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
      _ ↔ _ := by simp [Prod.isUnit_iff]
  simp only [ResidueCandidate, he]
  constructor
  · intro h
    exact ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩
  · rintro ⟨h₁, h₂⟩ d hd
    exact ⟨h₁ d hd, h₂ d hd⟩

noncomputable def residueCRTEquiv {m n : ℕ} (hcop : Nat.Coprime m n)
    (H : Finset ℕ) :
    {a : ZMod (m * n) // ResidueCandidate (m * n) H a} ≃
      ({a : ZMod m // ResidueCandidate m H a} ×
       {a : ZMod n // ResidueCandidate n H a}) where
  toFun a :=
    (⟨(ZMod.chineseRemainder hcop a.val).1,
      ((residueCandidate_crt hcop H a.val).mp a.property).1⟩,
     ⟨(ZMod.chineseRemainder hcop a.val).2,
      ((residueCandidate_crt hcop H a.val).mp a.property).2⟩)
  invFun a :=
    ⟨(ZMod.chineseRemainder hcop).symm (a.1.val, a.2.val), by
      apply (residueCandidate_crt hcop H _).mpr
      simpa using And.intro a.1.property a.2.property⟩
  left_inv a := by
    apply Subtype.ext
    exact (ZMod.chineseRemainder hcop).symm_apply_apply a.val
  right_inv a := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply (a.1.val, a.2.val))
    · exact congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply (a.1.val, a.2.val))

theorem residueCount_mul {m n : ℕ} (hcop : Nat.Coprime m n) (H : Finset ℕ) :
    residueCount (m * n) H = residueCount m H * residueCount n H := by
  unfold residueCount
  rw [Nat.card_congr (residueCRTEquiv hcop H), Nat.card_prod]

/-- Natural starts and residue-ring starts are the same finite set. -/
noncomputable def startsResidueEquiv (M : ℕ) [NeZero M] (H : Finset ℕ) :
    {a : ℕ // a ∈ candidateStarts M H} ≃
      {a : ZMod M // ResidueCandidate M H a} where
  toFun a := ⟨(a.val : ZMod M), by
    intro h hh
    have hc := (Finset.mem_filter.mp a.property).2 h hh
    simpa only [Nat.cast_add] using (ZMod.isUnit_iff_coprime (a.val + h) M).mpr hc⟩
  invFun a := ⟨a.val.val, by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr a.val.val_lt, ?_⟩
    intro h hh
    apply (ZMod.isUnit_iff_coprime (a.val.val + h) M).mp
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using a.property h hh⟩
  left_inv a := by
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1)
  right_inv a := by
    apply Subtype.ext
    exact ZMod.natCast_zmod_val a.val

theorem candidateCount_eq_residueCount (M : ℕ) [NeZero M] (H : Finset ℕ) :
    candidateCount M H = residueCount M H := by
  rw [candidateCount, ← Nat.card_eq_finsetCard,
    Nat.card_congr (startsResidueEquiv M H)]
  rfl

/-- The forbidden residue set has exactly `ν_p(H)` elements. -/
theorem forbidden_card {p : ℕ} (hp : 0 < p) (H : Finset ℕ) :
    (H.image (fun h : ℕ => -(h : ZMod p))).card = nu H p := by
  classical
  let R := H.image (fun h => h % p)
  have hlt : ∀ r ∈ R, r < p := by
    intro r hr
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hr
    exact Nat.mod_lt _ hp
  have heq : H.image (fun h : ℕ => -(h : ZMod p)) =
      R.image (fun r : ℕ => -(r : ZMod p)) := by
    simp [R, Finset.image_image, Function.comp_def, ZMod.natCast_mod]
  have hinj : Set.InjOn (fun r : ℕ => -(r : ZMod p)) (↑R : Set ℕ) := by
    intro r hr s hs hrs
    have he := congrArg ZMod.val (neg_injective hrs)
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt r hr),
      Nat.mod_eq_of_lt (hlt s hs)] using he
  rw [heq, Finset.card_image_iff.mpr hinj]
  rfl

/-- One prime: the local factor is `p - ν_p(H)`. -/
theorem residueCount_prime {p : ℕ} (hp : Nat.Prime p) (H : Finset ℕ) :
    residueCount p H = p - nu H p := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let F : Finset (ZMod p) := H.image (fun h : ℕ => -(h : ZMod p))
  have he (a : ZMod p) : ResidueCandidate p H a ↔ a ∉ F := by
    simp [ResidueCandidate, F, isUnit_iff_ne_zero, add_eq_zero_iff_eq_neg, eq_comm]
  let e : {a : ZMod p // ResidueCandidate p H a} ≃ {a : ZMod p // a ∉ F} :=
    (Equiv.refl (ZMod p)).subtypeEquiv (fun a => he a)
  rw [residueCount, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  simp only [ZMod.card, Fintype.card_coe]
  rw [forbidden_card hp.pos H]

theorem residueCount_one (H : Finset ℕ) : residueCount 1 H = 1 := by
  classical
  letI : Inhabited {a : ZMod 1 // ResidueCandidate 1 H a} := ⟨⟨0, by
    intro h hh
    have he : (0 + (h : ZMod 1)) = 1 := Subsingleton.elim _ _
    rw [he]
    exact isUnit_one⟩⟩
  unfold residueCount
  exact Nat.card_unique

theorem residueCount_product_primes (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (H : Finset ℕ) :
    residueCount (∏ p ∈ S, p) H = ∏ p ∈ S, (p - nu H p) := by
  induction S using Finset.induction_on with
  | empty => simp [residueCount_one]
  | @insert p S hnot ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have heq := (Nat.prime_dvd_prime_iff_eq hp (hS' q hq)).mp hd
      exact hnot (heq.symm ▸ hq)
    rw [Finset.prod_insert hnot, residueCount_mul hc H,
      residueCount_prime hp H, ih hS', Finset.prod_insert hnot]

/-- **Corrected equation (4).**  For every pattern `H`, the number of candidate tuples in
one period of length `z#` is `∏_{p ≤ z} (p - ν_p(H))`. -/
theorem candidateCount_primorial (z : ℕ) (H : Finset ℕ) :
    candidateCount (primorial z) H =
      ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (p - nu H p) := by
  letI : NeZero (primorial z) := ⟨Nat.ne_of_gt (primorial_pos z)⟩
  rw [candidateCount_eq_residueCount, primorial]
  apply residueCount_product_primes
  intro p hp
  exact (Finset.mem_filter.mp hp).2

/-- **The paper's observation, made exact.**  Going from the modulus `M` to `M · q`, every
candidate tuple is copied `q` times and `ν_q(H)` of the copies are eliminated.  When the
offsets are distinct modulo `q`, this is the paper's "eliminated as many times as the number
of 1s in the pattern". -/
theorem candidateCount_mul_prime {M q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime M q)
    (hM : 0 < M) (H : Finset ℕ) :
    candidateCount (M * q) H = candidateCount M H * (q - nu H q) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : NeZero (M * q) := ⟨(Nat.mul_pos hM hq.pos).ne'⟩
  rw [candidateCount_eq_residueCount, candidateCount_eq_residueCount,
    residueCount_mul hcop, residueCount_prime hq]

/-- Every admissible pattern occurs in every primorial period. -/
theorem candidateCount_pos_of_admissible (z : ℕ) {H : Finset ℕ}
    (hadm : Admissible H) : 0 < candidateCount (primorial z) H := by
  rw [candidateCount_primorial]
  apply Finset.prod_pos
  intro p hp
  exact Nat.sub_pos_of_lt (hadm p (Finset.mem_filter.mp hp).2)

/-- Section 4's one-point count is Euler's totient. -/
theorem single_count_totient (M : ℕ) : candidateCount M {0} = Nat.totient M := by
  unfold candidateCount candidateStarts Nat.totient
  congr 1
  ext a
  simp [Candidate, Nat.coprime_comm]

/-! ### The paper's product formula, where it is valid -/

/-- **Equation (4), with its hypotheses.**  If the pattern occurs once in `S_{p_m}` and its
offsets are distinct modulo every later prime, then
`p_n#_k = ∏_{i = m+1}^{n} (p_i - k)`. -/
theorem candidateCount_paper_formula (H : Finset ℕ) (k m : ℕ)
    (hbase : candidateCount (primorial (prm m)) H = 1)
    (hbig : ∀ i, m < i → nu H (prm i) = k) (n : ℕ) (hn : m ≤ n) :
    candidateCount (primorial (prm n)) H = ∏ i ∈ Finset.Ioc m n, (prm i - k) := by
  induction n, hn using Nat.le_induction with
  | base => simp [hbase]
  | succ n hmn ih =>
    rw [primorial_prm_succ,
      candidateCount_mul_prime (prm_succ_prime n) (coprime_prm_succ_primorial n).symm
        (primorial_pos _),
      ih, hbig (n + 1) (by omega), Finset.prod_Ioc_succ_top hmn]

/-! #### k = 1: equation (3) -/

theorem count_map_range_coprime (M N : ℕ) :
    ((List.range N).map fun j => decide (Nat.Coprime (j + 1) M)).count true =
      ((Finset.Ico 1 (1 + N)).filter (Nat.Coprime M)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIco : Finset.Ico 1 (1 + (N + 1)) = insert (N + 1) (Finset.Ico 1 (1 + N)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [List.range_succ, List.map_append, List.count_append, ih, hIco, Finset.filter_insert]
    by_cases h : Nat.Coprime M (N + 1)
    · have hnot : N + 1 ∉ (Finset.Ico 1 (1 + N)).filter (Nat.Coprime M) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]
        omega
      have h' : decide (Nat.Coprime (N + 1) M) = true :=
        decide_eq_true (Nat.coprime_comm.mp h)
      rw [if_pos h, Finset.card_insert_eq_ite, if_neg hnot, List.map_singleton, h']
      simp
    · rw [if_neg h]
      have h' : ¬Nat.Coprime (N + 1) M := fun hc => h (Nat.coprime_comm.mp hc)
      simp [h']

/-- The number of `1`s in the bitstring `S_{p_n}` is `φ(p_n#)`. -/
theorem count_ones_S (n : ℕ) : (S n).count true = Nat.totient (primorial (prm n)) := by
  rw [S_eq, coprimeBits, count_map_range_coprime, Nat.filter_coprime_Ico_eq_totient]

/-- **Equation (3)**: `p_n#_1 = ∏_{i=1}^{n} (p_i - 1)`. -/
theorem count_ones_formula (n : ℕ) :
    (S n).count true = ∏ i ∈ Finset.Ioc 0 n, (prm i - 1) := by
  rw [count_ones_S, ← single_count_totient]
  refine candidateCount_paper_formula {0} 1 0 ?_ (fun i _ => nu_singleton 0 _) n (Nat.zero_le n)
  rw [primorial_prm_zero]
  decide

/-! #### k = 2: twin primes -/

theorem twins_admissible : Admissible {0, 2} := by
  intro p hp
  by_cases htwo : p = 2
  · subst htwo
    decide
  · have hle : nu {0, 2} p ≤ 2 := (nu_le_card _ _).trans (by decide)
    have hlow := hp.two_le
    omega

/-- **The paper's formula for candidate twin primes**:
`p_n#_2 = ∏_{i=2}^{n} (p_i - 2)` for `n ≥ 1`. -/
theorem twin_count (n : ℕ) (hn : 1 ≤ n) :
    candidateCount (primorial (prm n)) {0, 2} = ∏ i ∈ Finset.Ioc 1 n, (prm i - 2) := by
  refine candidateCount_paper_formula {0, 2} 2 1 ?_ ?_ n hn
  · rw [primorial_prm_one]
    decide
  · intro i hi
    have h3 : prm 2 ≤ prm i := prm_strictMono.monotone hi
    rw [prm_two] at h3
    rw [nu_eq_card_of_offsets_lt]
    · decide
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      omega

/-! #### k = 4 and k = 6: prime quadruplets and sextuplets -/

theorem nu_quadruplet {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) : nu {0, 2, 6, 8} r = 4 := by
  by_cases hlt : r < 9
  · interval_cases r <;> first | decide | exact absurd hr (by norm_num)
  · rw [nu_eq_card_of_offsets_lt]
    · decide
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      omega

/-- **The paper's formula for candidate prime quadruplets** `(p, p+2, p+6, p+8)`:
`p_n#_4 = ∏_{i=3}^{n} (p_i - 4)` for `n ≥ 2`. -/
theorem quadruplet_count (n : ℕ) (hn : 2 ≤ n) :
    candidateCount (primorial (prm n)) {0, 2, 6, 8} = ∏ i ∈ Finset.Ioc 2 n, (prm i - 4) := by
  refine candidateCount_paper_formula {0, 2, 6, 8} 4 2 ?_ ?_ n hn
  · rw [primorial_prm_two]
    decide
  · intro i hi
    have h5 : prm 3 ≤ prm i := prm_strictMono.monotone hi
    rw [prm_three] at h5
    exact nu_quadruplet (prm_prime (by omega)) h5

theorem nu_sextuplet {r : ℕ} (hr : r.Prime) (h7 : 7 ≤ r) :
    nu {0, 4, 6, 10, 12, 16} r = 6 := by
  by_cases hlt : r < 17
  · interval_cases r <;> first | decide | exact absurd hr (by norm_num)
  · rw [nu_eq_card_of_offsets_lt]
    · decide
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      omega

/-- **The paper's formula for candidate prime sextuplets**
`(p, p+4, p+6, p+10, p+12, p+16)`: `p_n#_6 = ∏_{i=4}^{n} (p_i - 6)` for `n ≥ 3`. -/
theorem sextuplet_count (n : ℕ) (hn : 3 ≤ n) :
    candidateCount (primorial (prm n)) {0, 4, 6, 10, 12, 16} =
      ∏ i ∈ Finset.Ioc 3 n, (prm i - 6) := by
  refine candidateCount_paper_formula {0, 4, 6, 10, 12, 16} 6 3 ?_ ?_ n hn
  · rw [primorial_prm_three]
    decide
  · intro i hi
    have h5 : prm 3 < prm i := prm_strictMono hi
    rw [prm_three] at h5
    have hp : (prm i).Prime := prm_prime (by omega)
    have h6 : prm i ≠ 6 := fun h => by rw [h] at hp; exact absurd hp (by norm_num)
    exact nu_sextuplet hp (by omega)

/-! ### Equation (4) does not hold for every pattern of `k` ones -/

/-- "Candidate sexy primes" `{0, 6}`: `S_5` (period 30) has 6 of them, not the 3 that
`p_n#_2 = (3 - 2)(5 - 2)` gives.  The offsets `0` and `6` coincide modulo `3`. -/
theorem sexy_count_ne_paper : candidateCount 30 {0, 6} = 6 ∧ (3 - 2) * (5 - 2) = 3 := by
  decide

/-- The starts of the literal bit pattern `1, 0, …, 0, 1` with `d - 1` zeros. -/
def literalGapStarts (M d : ℕ) : Finset ℕ :=
  (candidateStarts M {0, d}).filter
    (fun a => ∀ j ∈ Finset.Ioo 0 d, ¬Nat.Coprime (a + j) M)

/-- Under the literal reading (the bit pattern `1,0,0,0,0,0,1`), `S_5` has 2 occurrences,
again not 3.  Literal patterns can also be *created* by an elimination. -/
theorem literal_sexy_count_ne_paper : (literalGapStarts 30 6).card = 2 := by decide

/-- For twin and cousin primes the literal pattern and the offset pattern agree in `S_5`. -/
example : (literalGapStarts 30 2).card = 3 ∧ (literalGapStarts 30 4).card = 3 := by decide

/-- Equation (4) as the paper had it up to its revision of July 2026:
`∏_{i = π(k+1)}^{n} (p_i - k)`.  The revision of December 2026 has `π(k) + 1`. -/
noncomputable def paperFormula (k n : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc (Nat.primeCounting (k + 1)) n, (prm i - k)

/-- For `k = 3` the lower index `π(k+1) = π(4) = 2` gives the factor `p_2 - 3 = 0`, so
that formula predicts no candidate prime triplets at all. -/
theorem paper_formula_three_eq_zero (n : ℕ) (hn : 2 ≤ n) : paperFormula 3 n = 0 := by
  have hpi : Nat.primeCounting 4 = 2 := by decide
  unfold paperFormula
  apply Finset.prod_eq_zero (i := 2)
  · rw [hpi]
    exact Finset.mem_Icc.mpr ⟨le_refl 2, hn⟩
  · simp [prm_two]

/-- But the admissible triplet pattern `(p, p+2, p+6)` does occur: twice in `S_5`. -/
theorem triplet_count : candidateCount 30 {0, 2, 6} = 2 := by decide

end BitstringSieve
