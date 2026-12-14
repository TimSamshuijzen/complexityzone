import Multisets.PrimeProgressions

/-!
# Sieving the shifts uniformly in the target

For every odd prime p in a fixed finite set, exclude the class 2a ≡ m
modulo p. The target m may vary with x. The progression theorem only
needs fixed moduli because each has finitely many unit classes.
-/

open Filter Topology Finset

namespace Multisets.PrimeFourier

noncomputable def sieved (S : Finset ℕ) (q m : ℕ) (x : ℝ) :=
  (primesTo x).filter (fun a => m ≡ 2*a [MOD q] ∧ ∀ p ∈ S, ¬ m ≡ 2*a [MOD p])

private theorem sieved_step {p q : ℕ} (h : q.Coprime p) (S : Finset ℕ) (m : ℕ) (x : ℝ) :
    (sieved (insert p S) q m x).card + (sieved S (q*p) m x).card =
      (sieved S q m x).card := by
  have he : sieved (insert p S) q m x =
      (sieved S q m x).filter (fun a => ¬ m ≡ 2*a [MOD p]) := by
    ext a
    simp only [sieved,mem_filter,forall_mem_insert]
    tauto
  have he' : sieved S (q*p) m x =
      (sieved S q m x).filter (fun a => m ≡ 2*a [MOD p]) := by
    ext a
    simp only [sieved,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul h]
    tauto
  rw [he,he',add_comm]
  exact filter_card_add_filter_neg_card_eq_card (fun a => m ≡ 2*a [MOD p])

private theorem sieved_empty (q : ℕ) [NeZero q] (h2 : Nat.Coprime 2 q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ m : ℕ, m.Coprime q →
      |((sieved ∅ q m x).card:ℝ) * Real.log x / x - (q.totient:ℝ)⁻¹| < ε := by
  have hu : ∀ᶠ x in atTop, ∀ u : (ZMod q)ˣ,
      |((classPrimes u.val x).card:ℝ) * Real.log x / x - (q.totient:ℝ)⁻¹| < ε := by
    apply eventually_all.mpr
    intro u
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (progression_count u.isUnit) ε hε)
  filter_upwards [hu] with x hx
  intro m hm
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime 2 q).mpr h2
  obtain ⟨w,hw⟩ := (ZMod.isUnit_iff_coprime m q).mpr hm
  have he : sieved ∅ q m x = classPrimes (v⁻¹*w).val x := by
    ext a
    simp only [sieved,classPrimes,mem_filter,Finset.not_mem_empty,false_implies,
      implies_true,and_true]
    apply and_congr_right
    intro _
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,← hv,← hw,eq_comm]
    conv_rhs => rw [← v.isUnit.mul_right_inj,← Units.val_mul, mul_inv_cancel_left]
  rw [he]
  exact hx _

/-- Inclusion-exclusion with a uniform error over all admissible targets. -/
theorem sieved_uniform (S : Finset ℕ) (hs : OddModuli S) (q : ℕ)
    (hq : 0 < q) (h2 : Nat.Coprime 2 q) (hc : ∀ p ∈ S, q.Coprime p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ m : ℕ, m.Coprime q → (∀ p ∈ S, m.Coprime p) →
      |((sieved S q m x).card:ℝ) * Real.log x / x - avoidance S / (q.totient:ℝ)| < ε := by
  induction S using Finset.induction_on generalizing q ε with
  | empty =>
    haveI : NeZero q := ⟨hq.ne'⟩
    filter_upwards [sieved_empty q h2 hε] with x hx
    intro m hm _
    simpa only [avoidance,prod_empty,one_div] using hx m hm
  | @insert p S hp ih =>
    obtain ⟨pp,hp3⟩ := hs p (mem_insert_self _ _)
    have hqp := hc p (mem_insert_self _ _)
    have hs' : OddModuli S := fun t ht => hs t (mem_insert_of_mem ht)
    have hc' (t) (ht : t ∈ S) := hc t (mem_insert_of_mem ht)
    have hf := ih hs' q hq h2 hc' (half_pos hε)
    have h2p := Nat.coprime_two_left.mpr (pp.odd_of_ne_two (by omega))
    have hg := ih hs' (q*p) (Nat.mul_pos hq pp.pos) (h2.mul_right h2p) (by
      intro t ht
      have htp := (Nat.coprime_primes (hs' t ht).1 pp).mpr
        (show t ≠ p from fun he => hp (he ▸ ht))
      exact ((hc' t ht).symm.mul_right htp).symm) (half_pos hε)
    have he : avoidance S / (q.totient:ℝ) - avoidance S / ((q*p).totient:ℝ) =
        avoidance (insert p S) / (q.totient:ℝ) := by
      rw [Nat.totient_mul hqp,Nat.totient_prime pp,Nat.cast_mul,
        Nat.cast_sub pp.one_lt.le,Nat.cast_one,avoidance,avoidance,prod_insert hp]
      rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv,one_div]
      ring
    filter_upwards [hf,hg] with x h₁ h₂
    intro m hm hmp
    have hm' (t) (ht : t ∈ S) := hmp t (mem_insert_of_mem ht)
    specialize h₁ m hm hm'
    specialize h₂ m (hm.mul_right (hmp p (mem_insert_self _ _))) hm'
    rw [← sieved_step hqp S m x,Nat.cast_add,add_mul,add_div] at h₁
    rw [← he,abs_lt]
    rw [abs_lt] at h₁ h₂
    constructor <;> linarith

end Multisets.PrimeFourier
