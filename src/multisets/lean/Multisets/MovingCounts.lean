import Multisets.MovingArcs

/-!
# The moving prime sum and the Fourier coefficient at st

The weight vanishes outside the band used in the definition of triples.
In the shared error term change variables from the prime a to h = a-s.
-/

open Filter Topology Finset AddCircle
open scoped InnerProductSpace Classical

namespace Multisets.PrimeFourier

variable {x η ρ H : ℝ} {w : ℝ → ℝ} {I : ℕ → Set ℕ}

noncomputable def movingShifts (x : ℝ) (I : ℕ → Set ℕ) (s : ℕ) : Signal :=
  ∑ a ∈ (primesTo x).filter (fun a => a ∈ I s), tone (Real.log a) (2*a)

theorem movingMass_eq (hx : 0 < x) (hw : Function.support w ⊆ Set.Icc ρ (1-ρ))
    (I : ℕ → Set ℕ) (st : PrimePair) :
    coeff (movingShifts x I st.1 * products w x) (st.1*st.2) =
      (weightedCount w x ρ I st : ℂ) := by
  have hb (p : ℕ) (hp : p ∈ primesTo x) (hn : w (p/x) ≠ 0) : p ∈ primeBand x ρ := by
    obtain ⟨hl,hu⟩ := hw (show (p:ℝ)/x ∈ Function.support w from hn)
    exact mem_filter.mpr ⟨hp,(le_div_iff₀ hx).mp hl,(div_le_iff₀ hx).mp hu⟩
  let T := (triples x ρ st).filter (fun q => q.1 ∈ I st.1)
  let S := (primesTo x ×ˢ primesTo x ×ˢ primesTo x).filter fun q =>
    q.1 ∈ I st.1 ∧ st.1*st.2 = 2*q.1 + q.2.1*q.2.2
  have hsub : T ⊆ S := by
    intro q hq
    obtain ⟨ht,hi⟩ := mem_filter.mp hq
    obtain ⟨hp,he⟩ := mem_filter.mp ht
    obtain ⟨ha,hbc⟩ := mem_product.mp hp
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr
      ⟨(mem_filter.mp hb).1,(mem_filter.mp hc).1⟩⟩,hi,he⟩
  have he : weightedCount w x ρ I st = ∑ q ∈ S, tripleWeight w x q := by
    apply sum_subset hsub
    intro q hq hn
    obtain ⟨hp,hi,he⟩ := mem_filter.mp hq
    obtain ⟨ha,hbc⟩ := mem_product.mp hp
    obtain ⟨hb',hc'⟩ := mem_product.mp hbc
    by_cases h : w (q.2.1/x) = 0
    · simp [tripleWeight,h]
    by_cases h' : w (q.2.2/x) = 0
    · simp [tripleWeight,h']
    exact (hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨ha,mem_product.mpr ⟨hb _ hb' h,hb _ hc' h'⟩⟩,he⟩,hi⟩)).elim
  rw [he,movingShifts,products,sum_filter,sum_mul,coeff_sum]
  unfold S
  rw [sum_filter,sum_product (primesTo x) (primesTo x ×ˢ primesTo x),Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,coeff_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  rintro ⟨b,c⟩ _
  by_cases ha : a ∈ I st.1
  · rw [if_pos ha,tone_mul,coeff_tone]
    by_cases h : st.1*st.2 = 2*a + b*c
    · simp [h,ha,pairWeight,tripleWeight]
      ring
    · simp [h]
  · simp [ha,coeff]

private theorem tone_coeff_mul (a : ℝ) (n m : ℕ) (E : Signal) :
    coeff (tone a n * E) m =
      (a:ℂ) * ⟪asL2 (fourier ((m:ℤ)-n)), asL2 E⟫_ℂ := by
  have he (k : ℤ) : ⟪asL2 (fourier k),asL2 E⟫_ℂ = fourierCoeff E k := by
    rw [← fourierCoeff_toLp, ← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  rw [coeff_eq,he,← fourierCoeff.const_mul]
  simp only [fourierCoeff,ContinuousMap.mul_apply,tone,ContinuousMap.smul_apply,smul_eq_mul,
    show -((m:ℤ)-n) = -(m:ℤ)+n by ring,fourier_add]
  congr 1
  funext t
  ring

theorem moving_error_eq (hh : 1 ≤ H) (hi : InWindow I H) (st : PrimePair)
    (ht : 2 ≤ st.2) (E : Signal) :
    coeff (movingShifts x I st.1 * E) (st.1*st.2) =
      ∑ h ∈ range (⌊3*H⌋₊+1), offsetWeight x I st h * offsetCoeff E st h := by
  have hb (a : ℕ) (ha : a ∈ I st.1) : st.1 ≤ a ∧ a-st.1 ≤ ⌊3*H⌋₊ := by
    obtain ⟨hl,hu⟩ := hi _ _ ha
    have hs : st.1 ≤ a := by exact_mod_cast (show (st.1:ℝ) ≤ a by linarith)
    refine ⟨hs,?_⟩
    rw [Nat.le_floor_iff (by linarith),Nat.cast_sub hs]
    exact hu
  rw [movingShifts,sum_mul,coeff_sum]
  simp only [offsetWeight,ite_mul,zero_mul,← sum_filter]
  refine sum_bij' (fun a _ => a-st.1) (fun h _ => st.1+h) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hp,hi⟩ := mem_filter.mp ha
    obtain ⟨hle,hu⟩ := hb a hi
    rw [mem_filter,mem_range,Nat.add_sub_of_le hle]
    exact ⟨Nat.lt_succ_of_le hu,hp,hi⟩
  · intro h hh
    exact mem_filter.mpr (mem_filter.mp hh).2
  · intro a ha
    exact Nat.add_sub_of_le (hb a (mem_filter.mp ha).2).1
  · intro h _
    exact Nat.add_sub_cancel_left _ _
  · intro a ha
    have hs := (hb a (mem_filter.mp ha).2).1
    rw [tone_coeff_mul,Nat.add_sub_of_le hs,offsetCoeff]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hs,Nat.cast_sub ht]
    rw [show (st.1:ℤ)*st.2-2*a = st.1*((st.2:ℤ)-2)-2*((a:ℤ)-st.1) by ring]

/-- The actual weighted prime shift against a common error signal. -/
theorem moving_error_energy (hx : 1 < x) (hl : 2 < η*x) (hc : x^2 < (η*x)^3)
    (hh : 1 ≤ H) (hi : InWindow I H) (E : Signal) :
    (∑ st ∈ primeBox x η, ‖coeff (movingShifts x I st.1 * E) (st.1*st.2)‖^2)
      ≤ 32 * H^2 * Real.log x ^ 2 * ‖asL2 E‖^2 := by
  refine le_trans (le_of_eq ?_) (moving_major_energy hx hl hc hh E I)
  apply sum_congr rfl
  intro st hst
  have ht := (mem_product.mp hst).2
  rw [moving_error_eq hh hi st (by exact_mod_cast (hl.trans_le (mem_filter.mp ht).2.1).le)]

end Multisets.PrimeFourier
