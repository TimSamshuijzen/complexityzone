import Multisets.ShiftSieve
import Multisets.LowEnergyTests

/-!
# A uniform little-o estimate on the rough set

If a small prime divides m - 2a then that shift cannot give a pair
of primes in the support of the bump. Sieve these shifts before using
the elementary bound on the number of ordered factorizations.
-/

open Filter Topology Finset
open scoped ComplexConjugate Classical

namespace Multisets.PrimeFourier

variable {η x ε : ℝ} {a m p : ℕ}

private theorem bad_shift (hη : 0 < η) (hη' : η < 1/2) (hx : 0 < x)
    (pp : p.Prime) (hp : (p:ℝ) < η*x/4) (hm : m ≡ 2*a [MOD p]) :
    coeff (tone (Real.log a) (2*a) * products (primeBump hη hη') x) m = 0 := by
  have hw : primeBump hη hη' (p / x) = 0 := by
    by_contra hn
    have := (primeBump_support hη hη' hn).1
    rw [le_div_iff₀ hx] at this
    linarith
  rw [products,mul_sum,coeff_sum]
  apply sum_eq_zero
  rintro ⟨b,c⟩ hbc
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  have pb := ((mem_primesTo hx.le).mp hb).1
  have pc := ((mem_primesTo hx.le).mp hc).1
  rw [tone_mul,coeff_tone]
  split
  · rename_i he
    change m = 2*a + b*c at he
    rw [he] at hm
    have hd : p ∣ b*c := Nat.modEq_zero_iff_dvd.mp
      ((Nat.ModEq.refl (2*a)).add_left_cancel (by simpa using hm : 2*a + b*c ≡ 2*a + 0 [MOD p]))
    rcases pp.dvd_mul.mp hd with hd | hd
    · have hpb : p = b := (Nat.prime_dvd_prime_iff_eq pp pb).mp hd
      subst b
      simp [pairWeight,hw]
    · have hpc : p = c := (Nat.prime_dvd_prime_iff_eq pp pc).mp hd
      subst c
      simp [pairWeight,hw]
  · rfl

private theorem coeff_sieved (hη : 0 < η) (hη' : η < 1/2) (hx : 1 < x)
    {S : Finset ℕ} (hs : OddModuli S) (hp : ∀ p ∈ S, (p:ℝ) < η*x/4) (m : ℕ) :
    ‖coeff (shifts x η * products (primeBump hη hη') x) m‖ ≤
      ((sieved S 1 m x).card:ℝ) * Real.log x * (2 * Real.log x^2) := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  let T := active x η ∩ sieved S 1 m x
  have hw (v) : |primeBump hη hη' v| ≤ 1 := by
    rw [abs_of_nonneg (primeBump hη hη').nonneg]
    exact (primeBump hη hη').le_one
  rw [shifts_active,sum_mul,coeff_sum,← sum_subset (show T ⊆ active x η from inter_subset_left) ?_]
  · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _
      (Real.log x * (2 * Real.log x^2)) ?_).trans ?_)
    · intro a ha
      obtain ⟨pa,hu⟩ := (mem_primesTo hx0.le).mp (mem_filter.mp (mem_inter.mp ha).1).1
      rw [coeff_shift]
      split
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pa.one_lt.le))]
        exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr pa.pos) hu)
          (products_coeff_bound hx hw _) (norm_nonneg _) hl.le
      · rw [norm_zero]; positivity
    rw [nsmul_eq_mul,← mul_assoc]
    have ht : T ⊆ sieved S 1 m x := inter_subset_right
    gcongr
  · intro a ha h
    by_contra hn
    apply h
    refine mem_inter.mpr ⟨ha,mem_filter.mpr ⟨(mem_filter.mp ha).1,by simp [Nat.ModEq,Nat.mod_one],?_⟩⟩
    exact fun p hp' hma => hn (bad_shift hη hη' hx0 (hs p hp').1 (hp p hp') hma)

/-- Uniformly in rough m, the weighted number of representations is
o(x log² x). The fixed finite sieve is chosen before x and m. -/
theorem rough_coeff_small (hη : 0 < η) (hη' : η < 1/2) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ m ∈ roughInterior x η,
      ‖coeff (shifts x η * products (primeBump hη hη') x) m‖ ≤ ε*x * Real.log x^2 := by
  obtain ⟨S,hs,hS⟩ := exists_small_avoidance (by positivity : 0 < ε/4)
  have hp : ∀ᶠ x : ℝ in atTop, ∀ p ∈ S, (p:ℝ) < η*x/4 := by
    apply (eventually_all_finset S).mpr
    intro p _
    filter_upwards [eventually_gt_atTop (4*p/η)] with x hx
    rw [div_lt_iff₀ hη] at hx
    linarith
  filter_upwards [sieved_uniform S hs 1 one_pos (by decide)
    (fun _ _ => Nat.coprime_one_left _) (by positivity : 0 < ε/4),
    hp,eventually_gt_atTop 1] with x he hp' hx
  intro m hm
  have hx0 : 0 < x := by linarith
  have hc : ∀ p ∈ S, m.Coprime p := by
    intro p h
    apply Nat.Coprime.symm
    rw [(hs p h).1.coprime_iff_not_dvd]
    intro hd
    have hu := (mem_filter.mp hm).2.2.2 p (hs p h).1 hd
    linarith [hp' p h,Nat.cast_nonneg (α := ℝ) p]
  specialize he m (Nat.coprime_one_right _) hc
  rw [Nat.totient_one,Nat.cast_one,div_one,abs_lt] at he
  have hcard : ((sieved S 1 m x).card:ℝ) * Real.log x ≤ ε/2*x := by
    rw [← div_le_iff₀ hx0]
    linarith [he.2]
  refine (coeff_sieved hη hη' hx hs hp' m).trans ?_
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * Real.log x^2)).trans
    (le_of_eq (by ring))

/-- The same uniform saving holds after subtracting the prediction. -/
theorem rough_discrepancy_small (hη : 0 < η) (hη' : η < 1/2) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ m ∈ roughInterior x η,
      ‖coeff (shifts x η * products (primeBump hη hη') x) m - prediction hη hη' x m‖
        ≤ ε*x * Real.log x^2 := by
  obtain ⟨C,hC,hb,_⟩ := mainTerm_regular hη hη'
  filter_upwards [rough_coeff_small hη hη' (half_pos hε),eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*C/ε+1))] with x he hx hl
  intro m hm
  have hx0 : 0 < x := by linarith
  have hy : (m:ℝ) / x^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (mem_filter.mp hm).2.2.1.trans (by nlinarith)⟩
  have hc : C ≤ ε/2 * Real.log x^2 := by
    have hu : 2*C/ε ≤ Real.log x^2 := by nlinarith [sq_nonneg (Real.log x-1)]
    rw [div_le_iff₀ hε] at hu
    linarith
  have hd : ‖prediction hη hη' x m‖ ≤ x * (ε/2 * Real.log x^2) := by
    rw [prediction,Complex.norm_real,norm_mul,Real.norm_eq_abs,abs_of_pos hx0]
    exact mul_le_mul_of_nonneg_left ((hb _ hy).trans hc) hx0.le
  exact (norm_sub_le _ _).trans ((add_le_add (he m hm) hd).trans (le_of_eq (by ring)))

/-- The former constant 5 in the energy threshold can be replaced
by *any* fixed positive number on the rough set. The L² term alone
pays for this regime. -/
theorem primeTest_sieved (hη : 0 < η) (hη' : η < 1/2) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ c : roughInterior x η → ℂ,
      ε * Real.log x^5 * (∑ i, ‖c i‖) ≤
        ‖asL2 (star (shifts x η) * poly (roughInterior x η) c)‖ →
      PrimeTest hη hη' x (1/2) c := by
  filter_upwards [rough_discrepancy_small hη hη' hε,eventually_gt_atTop 1] with x he hx
  intro c hc
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  rw [primeTest_iff]
  unfold ScalarBound
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((le_add_of_nonneg_left (mul_nonneg (by positivity) (minorCost_nonneg _ _))).trans
      (le_add_of_nonneg_right (by positivity))))
  calc
    _ ≤ (∑ i, ‖c i‖) * (ε*x * Real.log x^2) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (he i.val i.property) (norm_nonneg _)
    _ = x / Real.log x ^ 3 * (ε * Real.log x^5 * (∑ i, ‖c i‖)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

end Multisets.PrimeFourier
