import BitstringSieve.ClassSieve
import BitstringSieve.SingularSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Prime by prime evolution of the pattern correlation in CORRELATION_FLOW.md.
The interval stays fixed. The smaller sieve index is the *larger* u.
The calculus lemma at the end takes derivatives as inputs. Extraction of
limiting profiles and the estimates on their densities are paper arguments.
-/

open Finset
namespace BitstringSieve.CorrelationFlow
noncomputable section

/-- Old candidates in the class hit at offset h by the next prime. -/
def hits (H : Finset ℕ) (n y L h : ℕ) : Finset ℕ :=
  (Ico y (y + L)).filter fun a =>
    Candidate (primorial (prm n)) H a ∧ prm (n + 1) ∣ a + h

/-- The arithmetic count after writing a + h = p r. The guard on p r
prevents truncated subtraction from adding spurious starts. -/
def cofactors (H : Finset ℕ) (n y L h : ℕ) : Finset ℕ :=
  (range (y + L + h)).filter fun r =>
    let m := prm (n + 1) * r
    y + h ≤ m ∧ m < y + L + h ∧ Nat.Coprime r (primorial (prm n)) ∧
      Candidate (primorial (prm n)) (H.erase h) (m - h)

theorem cofactor_count {H : Finset ℕ} {h : ℕ} (hh : h ∈ H) (n y L : ℕ) :
    (cofactors H n y L h).card = (hits H n y L h).card := by
  let p := prm (n + 1)
  have hp : 0 < p := prm_pos _
  have hc : Nat.Coprime p (primorial (prm n)) := coprime_prm_succ_primorial n
  apply card_bij (fun r _ => p * r - h)
  · intro r hr
    obtain ⟨_, hlo, hhi, hr', hrH⟩ := mem_filter.mp hr
    change y + h ≤ p * r at hlo
    change p * r < y + L + h at hhi
    have e : p * r - h + h = p * r := by omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro j hj
      by_cases hjh : j = h
      · rw [hjh, e]
        exact Nat.coprime_mul_iff_left.mpr ⟨hc, hr'⟩
      · exact hrH j (mem_erase.mpr ⟨hjh, hj⟩)
    · rw [e]
      exact dvd_mul_right p r
  · intro r hr s hs he
    have h₁ : y + h ≤ p * r := (mem_filter.mp hr).2.1
    have h₂ : y + h ≤ p * s := (mem_filter.mp hs).2.1
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  · intro a ha
    obtain ⟨ha', haH, r, hr⟩ := mem_filter.mp ha
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp ha'
    change a + h = p * r at hr
    have hle : r ≤ p * r := Nat.le_mul_of_pos_left r hp
    have e : p * r - h = a := by omega
    have hcr := haH h hh
    rw [hr] at hcr
    refine ⟨r, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, e⟩
    change y + h ≤ p * r ∧ p * r < y + L + h ∧ _ ∧ Candidate _ _ (p * r - h)
    rw [e]
    exact ⟨by omega, by omega, (Nat.coprime_mul_iff_left.mp hcr).2,
      fun j hj => haH j (mem_erase.mp hj).2⟩

/-- Division by p in the *old* bitstring, with h anchored at zero. -/
def turn (M p h : ℕ) (H : Finset ℕ) : Finset ℕ :=
  H.image fun j : ℕ => ((p : ZMod M)⁻¹ * ((j : ZMod M) - h)).val

theorem turn_residue {M p : ℕ} [NeZero M] (hp : p.Coprime M) (h : ℕ)
    (H : Finset ℕ) (r : ZMod M) :
    ResidueCandidate M (turn M p h H) r ↔
      ResidueCandidate M H ((p : ZMod M) * r - h) := by
  have inv := ZMod.coe_mul_inv_eq_one p hp
  have back : (p : ZMod M)⁻¹ * p = 1 := by rw [mul_comm, inv]
  have step (j : ℕ) :
      IsUnit (r + (p : ZMod M)⁻¹ * ((j : ZMod M) - h)) ↔
        IsUnit ((p : ZMod M) * r - h + j) := by
    have e : (p : ZMod M) * r - h + j =
        (p : ZMod M) * (r + (p : ZMod M)⁻¹ * ((j : ZMod M) - h)) := by
      rw [mul_add, ← mul_assoc, inv]
      ring
    rw [e]
    refine ⟨fun t => ((ZMod.isUnit_iff_coprime p M).mpr hp).mul t, fun t => ?_⟩
    have hunit : IsUnit (p : ZMod M)⁻¹ := ((ZMod.unitOfCoprime p hp)⁻¹).isUnit
    have w := hunit.mul t
    rwa [← mul_assoc, back, one_mul] at w
  constructor
  · intro ht j hj
    apply (step j).mp
    have e := ht _ (mem_image_of_mem _ hj)
    rwa [ZMod.natCast_zmod_val] at e
  · intro ht a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    rw [ZMod.natCast_zmod_val]
    exact (step j).mpr (ht j hj)

/-- The affine change preserves the full period count, however large
the new representatives of the offsets may be. -/
theorem turn_period {M p : ℕ} [NeZero M] (hp : p.Coprime M) (h : ℕ) (H : Finset ℕ) :
    candidateCount M (turn M p h H) = candidateCount M H := by
  rw [candidateCount_eq_residueCount, candidateCount_eq_residueCount]
  have inv := ZMod.coe_mul_inv_eq_one p hp
  have back : (p : ZMod M)⁻¹ * p = 1 := by rw [mul_comm, inv]
  apply Nat.card_congr
  exact {
    toFun := fun a => ⟨(p : ZMod M)*a.val - h, (turn_residue hp h H _).mp a.property⟩
    invFun := fun a => ⟨(p : ZMod M)⁻¹ * (a.val+h), by
      apply (turn_residue hp h H _).mpr
      rw [← mul_assoc, inv, one_mul, add_sub_cancel_right]
      exact a.property⟩
    left_inv := fun a => by
      apply Subtype.ext
      change (p : ZMod M)⁻¹ * ((p : ZMod M)*a.val - h + h) = a.val
      rw [sub_add_cancel, ← mul_assoc, back, one_mul]
    right_inv := fun a => by
      apply Subtype.ext
      change (p : ZMod M) * ((p : ZMod M)⁻¹ * (a.val+h)) - h = a.val
      rw [← mul_assoc, inv, one_mul, add_sub_cancel_right]
  }

theorem turn_card {M p : ℕ} [NeZero M] (hp : p.Coprime M) (h : ℕ) (H : Finset ℕ)
    (hlt : ∀ j ∈ H, j < M) : (turn M p h H).card = H.card := by
  unfold turn
  apply card_image_iff.mpr
  intro i hi j hj he
  have eq := congrArg (fun x : ℕ => (p : ZMod M) * x) he
  dsimp at eq
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← mul_assoc, ← mul_assoc,
    ZMod.coe_mul_inv_eq_one p hp, one_mul, one_mul] at eq
  have e := congrArg ZMod.val (sub_left_inj.mp eq)
  rwa [ZMod.val_natCast_of_lt (hlt i hi), ZMod.val_natCast_of_lt (hlt j hj)] at e

theorem turn_candidate {M p a h r : ℕ} [NeZero M] (hp : p.Coprime M)
    (H : Finset ℕ) (e : a+h = p*r) :
    Candidate M (turn M p h H) r ↔ Candidate M H a := by
  have conv (S : Finset ℕ) (b : ℕ) :
      Candidate M S b ↔ ResidueCandidate M S (b : ZMod M) := by
    simp only [Candidate, ResidueCandidate, ← Nat.cast_add, ZMod.isUnit_iff_coprime]
  have eq : (p : ZMod M)*r - h = a := by
    rw [← Nat.cast_mul, ← e, Nat.cast_add, add_sub_cancel_right]
  rw [conv, conv, turn_residue hp, eq]

/-- Positions in the cofactor interval. This integer definition includes
both rounding corrections at its endpoints. -/
def smaller (p y L h : ℕ) : Finset ℕ :=
  (range (y+L+h)).filter fun r => y+h ≤ p*r ∧ p*r < y+L+h

theorem delay (H : Finset ℕ) (n y L h : ℕ) :
    (hits H n y L h).card =
      ((smaller (prm (n+1)) y L h).filter
        (Candidate (primorial (prm n)) (turn (primorial (prm n)) (prm (n+1)) h H))).card := by
  let p := prm (n + 1)
  have hp : 0 < p := prm_pos _
  let M := primorial (prm n)
  letI : NeZero M := ⟨(primorial_pos _).ne'⟩
  have hc : p.Coprime M := coprime_prm_succ_primorial n
  symm
  apply card_bij (fun r _ => p*r-h)
  · intro r hr
    obtain ⟨hr', hturn⟩ := mem_filter.mp hr
    have hbounds : y+h ≤ p*r ∧ p*r < y+L+h := (mem_filter.mp hr').2
    have e : p*r-h+h = p*r := by omega
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,
      (turn_candidate hc H e).mp hturn, e.symm ▸ dvd_mul_right p r⟩
  · intro r hr s hs he
    have h₁ : y+h ≤ p*r := (mem_filter.mp (mem_filter.mp hr).1).2.1
    have h₂ : y+h ≤ p*s := (mem_filter.mp (mem_filter.mp hs).1).2.1
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  · intro a ha
    obtain ⟨ha', haH, r, hr⟩ := mem_filter.mp ha
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp ha'
    change a+h = p*r at hr
    have hle : r ≤ p*r := Nat.le_mul_of_pos_left r hp
    refine ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩,
      (turn_candidate hc H hr).mpr haH⟩, by omega⟩
    change y+h ≤ p*r ∧ p*r < y+L+h
    omega

/-- Distinct offsets below p cannot both be hit at the same start. -/
theorem one_hit {p a i j : ℕ} (hi : i < p) (hj : j < p)
    (h₁ : p ∣ a + i) (h₂ : p ∣ a + j) : i = j := by
  have he : a + i ≡ a + j [MOD p] := by
    exact (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  have h : i % p = j % p := Nat.ModEq.add_left_cancel' a he
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

theorem count_step (H : Finset ℕ) (n y L : ℕ) (hlt : ∀ h ∈ H, h < prm (n+1)) :
    intervalCount H (n+1) y L + ∑ h ∈ H, (hits H n y L h).card =
      intervalCount H n y L := by
  unfold intervalCount hits
  simp only [card_filter]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ha : Candidate (primorial (prm n)) H a
  · by_cases hall : ∀ h ∈ H, ¬prm (n+1) ∣ a+h
    · have hnew := (candidate_step (prm_succ_prime n)).mpr ⟨ha, hall⟩
      rw [primorial_prm_succ, if_pos hnew, if_pos ha, sum_eq_zero]
      · simp
      · exact fun h hh => if_neg (fun e => hall h hh e.2)
    · have hn : ¬ Candidate (primorial (prm (n+1))) H a := by
        rw [primorial_prm_succ, candidate_step (prm_succ_prime n)]
        exact fun e => hall e.2
      push_neg at hall
      obtain ⟨i, hi, hd⟩ := hall
      rw [if_neg hn, if_pos ha, sum_eq_single_of_mem i hi, if_pos (And.intro ha hd), zero_add]
      exact fun j hj hji => if_neg fun e => hji (one_hit (hlt j hj) (hlt i hi) e.2 hd)
  · have hn : ¬ Candidate (primorial (prm (n+1))) H a := by
      rw [primorial_prm_succ, candidate_step (prm_succ_prime n)]
      exact fun e => ha e.1
    simp [ha, hn]

theorem hit_class (H : Finset ℕ) (n h X : ℕ) :
    (hits H n 0 X h).card =
      classCount H n (prm (n+1)) (-(h : ZMod (prm (n+1)))) X := by
  unfold hits classCount
  rw [zero_add, Nat.Ico_zero_eq_range]
  congr 1
  apply filter_congr
  intro a _
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add, add_eq_zero_iff_eq_neg, and_comm]

theorem hit_error {H : Finset ℕ} (ha : Admissible H) (n h X : ℕ)
    (ht : 1 ≤ (X : ℝ) / prm (n+1)) :
    |((hits H n 0 X h).card : ℝ) - (X : ℝ) / prm (n+1) * rho H (prm n)| ≤
      Depth.error H n ((X : ℝ) / prm (n+1)) := by
  rw [hit_class]
  exact Depth.class_estimate ha n _ (prm_pos _) (coprime_prm_succ_primorial n) _ X ht

theorem hit_bound {H : Finset ℕ} (ha : Admissible H) (n h X : ℕ)
    (ht : (prm n : ℝ) ≤ (X : ℝ) / prm (n+1)) :
    ((hits H n 0 X h).card : ℝ) ≤
      (1 + (18 * (Depth.exponent H : ℝ)) ^ Depth.exponent H) *
        ((X : ℝ) / prm (n+1) * rho H (prm n)) := by
  rw [hit_class]
  exact Depth.class_upper ha (prm_pos _) n (coprime_prm_succ_primorial n) _ X ht

/-- The exact singleton count raised to the pattern size, with the
partial singular series and interval length included. -/
def model (H : Finset ℕ) (n y L : ℕ) : ℝ :=
  L * singularPartial H (prm n) * ((intervalCount {0} n y L : ℝ) / L) ^ H.card

def correlation (H : Finset ℕ) (n y L : ℕ) : ℝ :=
  intervalCount H n y L / model H n y L

def loss (H : Finset ℕ) (n y L : ℕ) : ℝ :=
  ∑ h ∈ H, ((hits H n y L h).card : ℝ)

def drop (H : Finset ℕ) (n y L : ℕ) : ℝ :=
  model H n y L - model H (n+1) y L

theorem model_pos {H : Finset ℕ} (ha : Admissible H) {n y L : ℕ}
    (hL : 0 < L) (hb : 0 < intervalCount {0} n y L) : 0 < model H n y L := by
  unfold model
  have hs := singularPartial_pos ha (prm n)
  positivity

theorem model_mul {H : Finset ℕ} {n y L : ℕ} (hm : 0 < model H n y L) :
    model H n y L * correlation H n y L = intervalCount H n y L := by
  exact mul_div_cancel₀ _ hm.ne'

theorem correlation_eq_bias (H : Finset ℕ) (n y L : ℕ) :
    correlation H n y L =
      ((intervalCount H n y L : ℝ) / (L * rho H (prm n))) /
        ((intervalCount {0} n y L : ℝ) / (L * rho {0} (prm n))) ^ H.card := by
  unfold correlation model singularPartial
  rw [div_pow, div_pow, mul_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem drop_nonneg (H : Finset ℕ) (n y L : ℕ) (hn : cutoff H ≤ prm n) :
    0 ≤ drop H n y L := by
  have hs : singularPartial H (prm (n+1)) ≤ singularPartial H (prm n) := by
    have h := singularPartial_antitone H
      (Nat.sub_le_sub_right (prm_lt_succ n).le (cutoff H))
    dsimp only at h
    rwa [Nat.add_sub_of_le hn, Nat.add_sub_of_le (hn.trans (prm_lt_succ n).le)] at h
  have hb : intervalCount {0} (n+1) y L ≤ intervalCount {0} n y L := by
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,
      candidate_mono (Nat.le_succ n) (mem_filter.mp ha).2⟩
  apply sub_nonneg.mpr
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L))
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg L)) _)
    (by positivity) (mul_nonneg (Nat.cast_nonneg _) (singularPartial_nonneg _ _))

theorem split (H : Finset ℕ) (n y L : ℕ) (hlt : ∀ h ∈ H, h < prm (n+1)) :
    (intervalCount H (n+1) y L : ℝ) + loss H n y L = intervalCount H n y L := by
  unfold loss
  exact_mod_cast count_step H n y L hlt

/-- No division by the tuple count. This also covers a step to zero. -/
theorem evolution (H : Finset ℕ) (n y L : ℕ) (hlt : ∀ h ∈ H, h < prm (n+1))
    (hm : 0 < model H n y L) (hm' : 0 < model H (n+1) y L) :
    model H n y L * (correlation H n y L - correlation H (n+1) y L) =
      loss H n y L - drop H n y L * correlation H (n+1) y L := by
  rw [mul_sub, model_mul hm, drop, sub_mul, model_mul hm']
  linarith only [split H n y L hlt]

theorem delayed_evolution (H : Finset ℕ) (n y L : ℕ)
    (hlt : ∀ h ∈ H, h < prm (n+1)) (hm : 0 < model H n y L)
    (hm' : 0 < model H (n+1) y L) :
    model H n y L * (correlation H n y L - correlation H (n+1) y L) =
      (∑ h ∈ H, (((smaller (prm (n+1)) y L h).filter
        (Candidate (primorial (prm n)) (turn (primorial (prm n)) (prm (n+1)) h H))).card : ℝ))
        - drop H n y L * correlation H (n+1) y L := by
  rw [evolution H n y L hlt hm hm', loss]
  simp_rw [delay]

/-- In the direction of increasing u the step mixes the old correlation
and the ratio of actual to predicted losses. -/
theorem mixture (H : Finset ℕ) (n y L : ℕ) (hlt : ∀ h ∈ H, h < prm (n+1))
    (hm : 0 < model H n y L) (hm' : 0 < model H (n+1) y L)
    (hd : 0 < drop H n y L) :
    correlation H n y L =
      (1 - drop H n y L / model H n y L) * correlation H (n+1) y L +
        drop H n y L / model H n y L * (loss H n y L / drop H n y L) := by
  have e := evolution H n y L hlt hm hm'
  apply mul_left_cancel₀ hm.ne'
  rw [mul_add, ← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hm.ne',
    ← mul_assoc, mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hd.ne']
  linarith only [e]

theorem signed_sum (H : Finset ℕ) {m n y L : ℕ} (hmn : m ≤ n)
    (hlt : ∀ h ∈ H, h < prm (m+1)) :
    ∑ i ∈ Ico m n, (loss H i y L - drop H i y L) =
      ((intervalCount H m y L : ℝ) - model H m y L) -
      ((intervalCount H n y L : ℝ) - model H n y L) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Ico_succ_top h, ih, drop]
    have hs := split H n y L (fun i hi =>
      (hlt i hi).trans_le (prm_strictMono.monotone (Nat.succ_le_succ h)))
    linarith only [hs]

theorem relative_sum (H : Finset ℕ) {m n y L : ℕ} (hmn : m ≤ n)
    (hlt : ∀ h ∈ H, h < prm (m+1))
    (hm : 0 < model H m y L) (hn : 0 < model H n y L) :
    model H n y L * (correlation H n y L - 1) =
      model H m y L * (correlation H m y L - 1) -
        ∑ i ∈ Ico m n, (loss H i y L - drop H i y L) := by
  rw [signed_sum H hmn hlt, mul_sub, mul_sub, model_mul hm, model_mul hn]
  ring

/-- Calculus for an absolutely continuous limiting profile at a point
of differentiability. W = b^k and g is the mean normalized cofactor count. -/
theorem derivative {F W : ℝ → ℝ} {u w g : ℝ}
    (hf : HasDerivAt F (w*g) u) (hw : HasDerivAt W w u) (hn : W u ≠ 0) :
    HasDerivAt (fun v => F v / W v) (w / W u * (g - F u / W u)) u := by
  convert hf.div hw hn using 1
  field_simp
  ring

theorem buchstab_weight {b : ℝ → ℝ} {u v : ℝ} {k : ℕ} (hk : 0 < k)
    (hb : HasDerivAt b v u) (hn : b u ≠ 0) :
    HasDerivAt (fun t => b t ^ k) ((b u ^ k) * (k * v / b u)) u := by
  convert hb.pow k using 1
  field_simp
  have e : b u ^ (k-1) * b u = b u ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [← e]
  ring

/-- In the continuous equation b(u) = u ω(u), v = ω(u-1).
The derivative of the unnormalized count F is supplied by the
offset-specific limiting measures. No positivity of F is needed. -/
theorem profile_equation (H : Finset ℕ) (hk : 0 < H.card) (G : ℕ → ℝ)
    {b F : ℝ → ℝ} {u v : ℝ} (hb : HasDerivAt b v u) (hn : b u ≠ 0)
    (hf : HasDerivAt F (b u ^ H.card * (v / b u) * ∑ h ∈ H, G h) u) :
    HasDerivAt (fun t => F t / b t ^ H.card)
      (v / b u * ∑ h ∈ H, (G h - F u / b u ^ H.card)) u := by
  have hw := buchstab_weight hk hb hn
  convert hf.div hw (pow_ne_zero H.card hn) using 1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- A signed excess strictly smaller than the available margin gives a
lower bound at the final cutoff even when intermediate losses fluctuate. -/
theorem final_lower (H : Finset ℕ) {m n y L : ℕ} (hmn : m ≤ n)
    (hlt : ∀ h ∈ H, h < prm (m+1)) (c : ℝ)
    (bound : ∑ i ∈ Ico m n, (loss H i y L - drop H i y L) ≤
      ((intervalCount H m y L : ℝ) - model H m y L) + (1-c) * model H n y L) :
    c * model H n y L ≤ intervalCount H n y L := by
  rw [signed_sum H hmn hlt] at bound
  linarith

/-- In the delayed version D = u b'(u) / b(u) and K is the limiting
correlation for the inverse-dilated offsets on the shorter interval. -/
theorem delayed_derivative (k : ℕ) {b F : ℝ → ℝ} {u v D K : ℝ} (hk : 0 < k)
    (hb : HasDerivAt b v u) (hn : b u ≠ 0) (hu : u ≠ 0) (hd : D = u*v/b u)
    (hf : HasDerivAt F (b u ^ k * (k / u * D^k * K)) u) :
    HasDerivAt (fun t => F t / b t ^ k)
      (k / u * (D^k * K - D * (F u / b u ^ k))) u := by
  have hw := buchstab_weight hk hb hn
  have e : (k : ℝ)*v / b u = k / u * D := by rw [hd]; field_simp; ring
  rw [e] at hw
  convert hf.div hw (pow_ne_zero k hn) using 1
  field_simp
  ring

/-- A finite obstruction to using just marginal counts and the ordinary
smaller-scale twin count. Both intervals agree at modulus 30 and have one
singleton deletion at 7. Only the first loses a pair. -/
def sample (M y L : ℕ) : ℕ × ℕ :=
  (((Ico y (y+L)).filter (Candidate M {0})).card,
   ((Ico y (y+L)).filter (Candidate M {0,2})).card)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem different_steps :
    sample 30 70 14 = (5,2) ∧ sample 30 190 14 = (5,2) ∧
    sample 30 10 2 = (1,1) ∧ sample 30 28 2 = (1,1) ∧
    sample 210 70 14 = (4,1) ∧ sample 210 190 14 = (4,2) := by
  decide

end
end BitstringSieve.CorrelationFlow
