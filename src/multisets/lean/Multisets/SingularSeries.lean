import Multisets.Residues
import Multisets.PrimeProfile
import Mathlib.Analysis.PSeries

/-!
# Truncating the singular series by modulus

A set of distinct odd primes indexes a single squarefree modulus.
The cutoff is on their product, so every retained term can be
evaluated using arithmetic progressions of modulus at most Q.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets.PrimeFourier

variable {S T : Finset ℕ} {p Q N : ℕ}

def modulus (S : Finset ℕ) := ∏ p ∈ S, p

theorem modulus_pos (h : OddModuli S) : 0 < modulus S :=
  Finset.prod_pos fun p hp => (h p hp).1.pos

theorem mem_of_dvd_modulus (h : OddModuli S) (hp : p.Prime) (hd : p ∣ modulus S) : p ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one (by simpa [modulus] using hd))
  | @insert q S hq ih =>
    rw [modulus,prod_insert hq] at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp
        (h q (mem_insert_self _ _)).1).mp hd))
    exact mem_insert_of_mem (ih (fun t ht => h t (mem_insert_of_mem ht)) hd)

theorem le_modulus (hs : OddModuli S) (hp : p ∈ S) : p ≤ modulus S :=
  Nat.le_of_dvd (modulus_pos hs) (dvd_prod_of_mem (fun t => t) hp)

private def oddList (N : ℕ) := (Icc 3 (N+2)).filter Nat.Prime

private theorem oddList_spec (S : Finset ℕ) (N : ℕ) :
    S ⊆ oddList N ↔ OddModuli S ∧ ∀ p ∈ S, p ≤ N+2 := by
  constructor
  · intro hs
    exact ⟨fun p hp => ⟨(mem_filter.mp (hs hp)).2,(mem_Icc.mp (mem_filter.mp (hs hp)).1).1⟩,
      fun p hp => (mem_Icc.mp (mem_filter.mp (hs hp)).1).2⟩
  rintro ⟨hs,hu⟩ p hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs p hp).2,hu p hp⟩,(hs p hp).1⟩

noncomputable def levels (Q : ℕ) :=
  (oddList Q).powerset.filter fun S => modulus S ≤ Q

theorem mem_levels : S ∈ levels Q ↔ OddModuli S ∧ modulus S ≤ Q := by
  rw [levels,mem_filter,mem_powerset,oddList_spec]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun p hp =>
    (le_modulus h.1 hp).trans (h.2.trans (Nat.le_add_right _ _))⟩,h.2⟩⟩

theorem card_levels (Q : ℕ) : (levels Q).card ≤ Q := by
  have sub (S T : Finset ℕ) (hs : OddModuli S) (ht : OddModuli T)
      (he : modulus S = modulus T) : S ⊆ T := by
    intro p hp
    apply mem_of_dvd_modulus ht (hs p hp).1
    rw [← he]
    exact dvd_prod_of_mem (fun t => t) hp
  have h := card_le_card_of_injOn (s := levels Q) (t := Icc 1 Q) modulus (by
    intro S h
    exact mem_Icc.mpr ⟨modulus_pos (mem_levels.mp h).1,(mem_levels.mp h).2⟩) (by
    intro S hs T ht he
    have h := (mem_levels.mp hs).1
    have h' := (mem_levels.mp ht).1
    exact Subset.antisymm (sub _ _ h h' he) (sub _ _ h' h he.symm))
  simpa [Nat.card_Icc] using h

noncomputable def localMean (p : ℕ) : ℝ := -(1 / ((p:ℝ)-1)^2)

noncomputable def levelMean (S : Finset ℕ) : ℝ := ∏ p ∈ S, localMean p

noncomputable def singularSum (Q : ℕ) : ℝ := 2 * ∑ S ∈ levels Q, levelMean S

private theorem expand_partial (N : ℕ) :
    singularPartial N = 2 * ∑ S ∈ (oddList N).powerset, levelMean S := by
  unfold levelMean
  rw [← Finset.prod_one_add]
  induction N with
  | zero => simp [singularPartial,oddList]
  | succ N ih =>
    have he : oddList (N+1) = if (N+3).Prime then insert (N+3) (oddList N) else oddList N := by
      ext p
      simp only [oddList,mem_filter,mem_Icc]
      split
      · rw [mem_insert]
        simp only [oddList,mem_filter,mem_Icc]
        by_cases hp : p = N+3
        · subst p; simp [*]
        · by_cases ht : p.Prime <;> simp [ht,hp]
          omega
      · simp only [oddList,mem_filter,mem_Icc]
        by_cases hp : p = N+3
        · subst p; simp [*]
        · by_cases ht : p.Prime <;> simp [ht,hp]
          omega
    have hn : N+3 ∉ oddList N := fun h =>
      (by have := (mem_Icc.mp (mem_filter.mp h).1).2; omega)
    rw [singularPartial,prod_range_succ,← mul_assoc,← singularPartial,ih,he]
    split
    · rw [prod_insert hn,localMean,Nat.cast_add,Nat.cast_ofNat,show (N:ℝ)+3-1=N+2 by ring]
      ring
    · ring

private noncomputable def majorant (p : ℕ) := 4 * (1 / (p:ℝ) ^ (3/2:ℝ))

private theorem factor_bound (p : ℕ) (hp : 3 ≤ p) :
    Real.sqrt p * |localMean p| ≤ majorant p := by
  have ht : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  rw [localMean,abs_neg,abs_of_pos (by positivity),majorant,
    show (3/2:ℝ) = 2 - 1/2 by norm_num,Real.rpow_sub hp0,Real.rpow_two,
    ← Real.sqrt_eq_rpow,one_div,one_div,inv_div,← div_eq_mul_inv,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((p:ℝ)-2)]) (by positivity)

private theorem level_bound (hs : OddModuli S) :
    Real.sqrt (modulus S) * |levelMean S| ≤ ∏ p ∈ S, majorant p := by
  induction S using Finset.induction_on with
  | empty => simp [modulus,levelMean]
  | @insert p S hp ih =>
    have h' : OddModuli S := fun q hq => hs q (mem_insert_of_mem hq)
    rw [modulus,prod_insert hp,← modulus,Nat.cast_mul,Real.sqrt_mul (by positivity),
      levelMean,prod_insert hp,← levelMean,abs_mul,prod_insert hp,mul_mul_mul_comm]
    exact mul_le_mul (factor_bound p (hs p (mem_insert_self _ _)).2) (ih h')
      (by positivity) (by unfold majorant; positivity)

noncomputable def seriesBound := 2 * Real.exp (∑' n, majorant n)

private theorem majorant_bound (P : Finset ℕ) :
    2 * (∑ S ∈ P.powerset, ∏ p ∈ S, majorant p) ≤ seriesBound := by
  have ht : Summable majorant :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left 4
  have hn (p : ℕ) : 0 ≤ majorant p := by unfold majorant; positivity
  rw [← prod_one_add,seriesBound]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (Real.exp_le_exp.mpr (ht.sum_le_tsum P (fun p _ => hn p)))
  rw [Real.exp_sum]
  exact prod_le_prod (fun p _ => add_nonneg zero_le_one (hn p)) (fun p _ =>
    by rw [add_comm]; exact Real.add_one_le_exp _)

private theorem truncation (hq : 0 < Q) (hN : Q ≤ N) :
    |singularPartial N - singularSum Q| ≤ seriesBound / Real.sqrt Q := by
  let P := oddList N
  let R := P.powerset.filter fun S => ¬ modulus S ≤ Q
  have he : P.powerset.filter (fun S => modulus S ≤ Q) = levels Q := by
    ext S
    rw [mem_levels,mem_filter,mem_powerset,oddList_spec]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun p hp =>
      (le_modulus h.1 hp).trans (h.2.trans (by omega))⟩,h.2⟩⟩
  have hf := sum_filter_add_sum_filter_not P.powerset (fun S => modulus S ≤ Q) levelMean
  rw [he] at hf
  have hd : singularPartial N - singularSum Q = 2 * ∑ S ∈ R, levelMean S := by
    rw [expand_partial,singularSum,← hf]
    unfold R
    ring
  rw [hd,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),le_div_iff₀ (by positivity),
    mul_assoc,mul_comm _ (Real.sqrt _)]
  refine le_trans ?_ (majorant_bound P)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity :
    0 ≤ Real.sqrt Q)).trans ?_
  rw [mul_sum]
  refine le_trans (b := ∑ S ∈ R, ∏ p ∈ S, majorant p) ?_ ?_
  · apply sum_le_sum
    intro S h
    obtain ⟨hs,hu⟩ := mem_filter.mp h
    have hh := ((oddList_spec S N).mp (mem_powerset.mp hs)).1
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr
      (le_of_not_ge hu))) (abs_nonneg _)).trans (level_bound hh)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
    prod_nonneg fun p _ => by unfold majorant; positivity

/-- An absolute quantitative tail estimate for the actual Euler product. -/
theorem singularSum_error (hq : 0 < Q) :
    |singularConstant - singularSum Q| ≤ seriesBound / Real.sqrt Q :=
  le_of_tendsto ((singular_limit.sub_const (singularSum Q)).abs)
    ((eventually_ge_atTop Q).mono fun _ hn => truncation hq hn)

end Multisets.PrimeFourier
