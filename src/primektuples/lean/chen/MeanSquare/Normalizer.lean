import MeanSquare.Harmonic

/-! A lower bound for the value of the detector at a pair of primes. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace PairTest

def labels (R : ℕ) := (family R).sigma (fun s => s.powerset)
def fee (h : ℕ) (z : Σ _ : Finset ℕ, Finset ℕ) :=
  invD z.2 * ∏ p ∈ z.1 \ z.2, extra h p

lemma labeled (R h : ℕ) : normalizer R h = ∑ z ∈ labels R, fee h z := by
  rw [labels,sum_sigma]
  exact sum_congr rfl fun s _ => prod_add (fun p : ℕ => 1/(p:ℝ)) (extra h) s

lemma shared_bound (T : ℕ) : ∑ v ∈ family T, invD v ^ 2 ≤ squareSum := by
  have hi : Set.InjOn D (family T : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (mem_family.mp hs).1.factors.symm.trans
      ((congrArg Nat.primeFactors he).trans (mem_family.mp ht).1.factors)
  have he := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum
    ((family T).image D) (fun n _ => by positivity)
  rw [sum_image hi] at he
  simpa only [invD_eq,div_pow,one_pow,squareSum] using he

/-- Primes in both products are charged to the square-summable part.
Every other prime has a label specifying its unique product. -/
lemma combine (T h : ℕ) : singles T * restricted T h ≤ normalizer (T^2) h * squareSum := by
  have hn : 0 ≤ normalizer (T^2) h := sum_nonneg fun s _ => value_nn h s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shared_bound T) hn)
  rw [labeled,singles,restricted,cartesian,cartesian]
  refine pack _ _ _ _ (fun z => (z.1.2 ∪ z.2,(z.1.1 \ z.1.2) ∪ z.2))
    (fun z _ => mul_nonneg (mul_nonneg (invD_nn _) (prod_nonneg fun _ _ => extra_nn _ _))
      (sq_nonneg _)) ?_
  rintro ⟨s,t⟩ hz
  obtain ⟨hs,ht⟩ := mem_product.mp hz
  let v := s ∩ t
  let a := s \ v
  let b := t \ v
  have hv : v ∈ family T := sub_mem hs inter_subset_left
  have ha := sub_mem hs (show a ⊆ s from sdiff_subset)
  have hb := sub_mem ht (show b ⊆ t from sdiff_subset)
  have hd : Disjoint a b := by
    rw [disjoint_left]
    intro p hp hq
    exact (mem_sdiff.mp hp).2 (mem_inter.mpr ⟨(mem_sdiff.mp hp).1,(mem_sdiff.mp hq).1⟩)
  have he : (a ∪ b) \ a = b := by
    ext p
    have : p ∈ a → p ∉ b := fun h => disjoint_left.mp hd h
    simp only [Finset.mem_sdiff,Finset.mem_union];tauto
  have hu : a ∪ b ∈ family (T^2) := by
    obtain ⟨ha',ha''⟩ := mem_family.mp ha
    obtain ⟨hb',hb''⟩ := mem_family.mp hb
    refine mem_family.mpr ⟨fun p hp => (mem_union.mp hp).elim (ha' p) (hb' p),?_⟩
    rw [D,prod_union hd,sq]
    exact Nat.mul_le_mul ha'' hb''
  refine ⟨(⟨a ∪ b,a⟩,v),mem_product.mpr ⟨mem_sigma.mpr
    ⟨hu,mem_powerset.mpr subset_union_left⟩,hv⟩,?_,?_⟩
  · dsimp only
    rw [he,sdiff_union_of_subset (show v ⊆ s from inter_subset_left),
      sdiff_union_of_subset (show v ⊆ t from inter_subset_right)]
  have he1 : invD a * invD v = invD s := prod_sdiff inter_subset_left
  have he2 : (∏ p ∈ b, extra h p) * ∏ p ∈ v, extra h p = ∏ p ∈ t, extra h p :=
    prod_sdiff inter_subset_right
  have he3 : ∏ p ∈ v, extra h p ≤ invD v := by
    refine prod_le_prod (fun p _ => extra_nn _ _) fun p _ => ?_
    unfold extra;split <;> first | exact le_rfl | positivity
  dsimp only [fee]
  rw [he,← he1,← he2]
  calc
    _ ≤ invD a * invD v * ((∏ p ∈ b, extra h p) * invD v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he3
        (prod_nonneg fun _ _ => extra_nn _ _)) (mul_nonneg (invD_nn _) (invD_nn _))
    _ = _ := by ring

theorem normalizer_lower (T h : ℕ) :
    log (↑(T+1:ℕ)) ^ 2 ≤ normalizer (T^2) h * (squareSum^3 * penalty T h) := by
  have hl := log_nonneg (show (1:ℝ) ≤ ↑(T+1:ℕ) by exact_mod_cast Nat.succ_pos T)
  have hh := pow_le_pow_left₀ hl (harmonic_lower T) 2
  have hm := mul_le_mul_of_nonneg_left (strip T h) (singles_nn T)
  rw [← mul_assoc] at hm
  have ht := hm.trans (mul_le_mul_of_nonneg_right (combine T h) (penalty_nn T h))
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg squareSum)])

end PairTest

end TupleTransfer.MeanSquare
