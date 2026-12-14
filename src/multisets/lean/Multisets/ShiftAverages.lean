import Multisets.SingularSeries
import Multisets.FixedWeights

/-!
# Averaging the squarefree terms over the prime shifts

For an odd prime p the local correction is -1 at the forbidden
residue and 1/(p-1) elsewhere. Multiplying out the corrections
would require many separate congruences. Instead the induction
below changes only the modulus of a single progression.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets.PrimeFourier

variable {x η δ : ℝ} {S : Finset ℕ} {p q Q m : ℕ}

noncomputable def factor (p m a : ℕ) : ℝ :=
  if m ≡ 2*a [MOD p] then -1 else 1 / ((p:ℝ)-1)

noncomputable def block (S : Finset ℕ) (m a : ℕ) : ℝ :=
  ∏ p ∈ S, factor p m a

theorem block_bound (hs : OddModuli S) (m a : ℕ) : |block S m a| ≤ 1 := by
  rw [block,abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  have ht : 3 ≤ (p:ℝ) := by exact_mod_cast (hs p hp).2
  rw [factor]
  split
  · norm_num
  have h : 0 < (p:ℝ)-1 := by linarith
  rw [abs_of_pos (by positivity),div_le_iff₀ h]
  linarith

noncomputable def shiftAverage (x η : ℝ) (q m : ℕ) (S : Finset ℕ) : ℝ :=
  (∑ a ∈ active x η, if m ≡ 2*a [MOD q] then Real.log a * block S m a else 0) / x

private theorem average_empty (hx : 0 < x) (hη : 0 < η) (hη' : η < 1/2)
    (hu : IntervalUniform (η/4) (η/2) x Q δ) (hq : 0 < q) (hq' : q ≤ Q)
    (h2 : Nat.Coprime 2 q) (hm : m.Coprime q) :
    |shiftAverage x η q m ∅ - η/4 / (q.totient:ℝ)| ≤ δ := by
  cases q with
  | zero => omega
  | succ k =>
    obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime 2 (k+1)).mpr h2
    obtain ⟨w,hw⟩ := (ZMod.isUnit_iff_coprime m (k+1)).mpr hm
    let u := v⁻¹*w
    have he (a : ℕ) : m ≡ 2*a [MOD k+1] ↔ (a : ZMod (k+1)) = u.val := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,← hv,← hw,eq_comm]
      unfold u
      conv_rhs => rw [← v.isUnit.mul_right_inj,← Units.val_mul,mul_inv_cancel_left]
    have hs : (active x η).filter (fun a => m ≡ 2*a [MOD k+1]) =
        classPrimes u.val (η/2*x) \ classPrimes u.val (η/4*x) := by
      ext a
      rw [mem_filter,he,active,mem_filter,mem_primesTo hx.le,mem_sdiff,classPrimes,
        classPrimes,mem_filter,mem_filter,mem_primesTo (by positivity),mem_primesTo (by positivity)]
      have ht : η/2*x ≤ x := mul_le_of_le_one_left hx.le (by linarith)
      constructor
      · rintro ⟨⟨⟨ha,_⟩,hl,hr⟩,he⟩
        exact ⟨⟨⟨ha,by linarith⟩,he⟩,fun h => by linarith [h.1.2]⟩
      rintro ⟨⟨⟨ha,hb⟩,he⟩,hc⟩
      have hh := lt_of_not_ge (fun h => hc ⟨⟨ha,h⟩,he⟩)
      exact ⟨⟨⟨ha,hb.trans ht⟩,by linarith,by linarith⟩,he⟩
    have hl := hu k (mem_range.mpr (by omega)) u
    rw [intervalMass,← hs,show η/2-η/4=η/4 by ring,sum_filter] at hl
    simpa only [shiftAverage,block,prod_empty,mul_one] using hl.le

private theorem average_step (h : q.Coprime p) (h3 : 3 ≤ p) (hp : p ∉ S) (x η : ℝ) (m : ℕ) :
    shiftAverage x η q m (insert p S) =
      (shiftAverage x η q m S - p * shiftAverage x η (q*p) m S) / ((p:ℝ)-1) := by
  have ht : 3 ≤ (p:ℝ) := by exact_mod_cast h3
  have hn : (p:ℝ)-1 ≠ 0 := by linarith
  rw [shiftAverage,shiftAverage,shiftAverage,← mul_div_assoc,← sub_div,div_right_comm,
    mul_sum,← sum_sub_distrib]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  simp only [← Nat.modEq_and_modEq_iff_modEq_mul h,block,prod_insert hp,factor]
  by_cases hq : m ≡ 2*a [MOD q] <;> by_cases hp : m ≡ 2*a [MOD p] <;>
    simp [hq,hp] <;> field_simp
  ring

private theorem mean_step (hq : 0 < q) (h : q.Coprime p) (pp : p.Prime) (hp : p ∉ S) (η : ℝ) :
    η/4 * levelMean (insert p S) / q.totient =
      (η/4 * levelMean S / q.totient -
        p * (η/4 * levelMean S / (q*p).totient)) / ((p:ℝ)-1) := by
  rw [Nat.totient_mul h,Nat.totient_prime pp,Nat.cast_mul,Nat.cast_sub pp.one_lt.le,
    Nat.cast_one,levelMean,levelMean,prod_insert hp,localMean]
  have hn : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast pp.one_lt.ne')
  have hq0 : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [div_mul_eq_div_div]
  field_simp
  ring

private theorem error_step {A B C D R : ℝ} (hR : 0 ≤ R) (h3 : 3 ≤ p)
    (ha : |A-C| ≤ R) (hb : |B-D| ≤ R) :
    |(A-p*B)/((p:ℝ)-1) - (C-p*D)/((p:ℝ)-1)| ≤ p*R := by
  have ht : 3 ≤ (p:ℝ) := by exact_mod_cast h3
  have hp : 0 < (p:ℝ)-1 := by linarith
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,
    show A-p*B-(C-p*D) = A-C-p*(B-D) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
  refine (add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))).trans ?_
  have h : 1 + (p:ℝ) ≤ p*(p-1:ℝ) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h hR]

/-- Complete local average, with error measured only by the given
discrepancy on progressions of modulus at most Q. -/
theorem shiftAverage_bound (hx : 0 < x) (hη : 0 < η) (hη' : η < 1/2)
    (hu : IntervalUniform (η/4) (η/2) x Q δ) (hδ : 0 ≤ δ)
    (hS : OddModuli S) (hm : ∀ p ∈ S, m.Coprime p)
    (hq : 0 < q) (h2 : Nat.Coprime 2 q) (hmq : m.Coprime q)
    (hc : ∀ p ∈ S, q.Coprime p) (hQ : q * modulus S ≤ Q) :
    |shiftAverage x η q m S - η/4 * levelMean S / q.totient| ≤ modulus S * δ := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    simp only [modulus,prod_empty,mul_one] at hQ
    simpa [modulus,levelMean] using average_empty hx hη hη' hu hq hQ h2 hmq
  | @insert p S hp ih =>
    obtain ⟨pp,hp3⟩ := hS p (mem_insert_self _ _)
    have hqp := hc p (mem_insert_self _ _)
    have hs' : OddModuli S := fun t ht => hS t (mem_insert_of_mem ht)
    have hm' (t) (ht : t ∈ S) := hm t (mem_insert_of_mem ht)
    have hc' (t) (ht : t ∈ S) := hc t (mem_insert_of_mem ht)
    rw [modulus,prod_insert hp,← modulus,← mul_assoc] at hQ
    have hle : q * modulus S ≤ Q :=
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pp.pos)).trans hQ
    have h₂ := Nat.coprime_two_left.mpr (pp.odd_of_ne_two (by omega))
    have hg : ∀ t ∈ S, (q*p).Coprime t := by
      intro t ht
      have htp := (Nat.coprime_primes (hs' t ht).1 pp).mpr
        (show t ≠ p from fun he => hp (he ▸ ht))
      exact ((hc' t ht).symm.mul_right htp).symm
    rw [average_step hqp hp3 hp,mean_step hq hqp pp hp,modulus,prod_insert hp,
      ← modulus,Nat.cast_mul,mul_assoc]
    exact error_step (by positivity) hp3 (ih hs' hm' hq h2 hmq hc' hle)
      (ih hs' hm' (Nat.mul_pos hq pp.pos) (h2.mul_right h₂)
        (hmq.mul_right (hm p (mem_insert_self _ _))) hg hQ)

end Multisets.PrimeFourier
