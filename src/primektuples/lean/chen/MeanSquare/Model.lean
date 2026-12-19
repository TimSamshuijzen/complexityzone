import MeanSquare.Periods

/-! The truncated squarefree expansion of the prime weight and the pair series. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def primes (z : ℕ) := (range (z+1)).filter Nat.Prime
def D (s : Finset ℕ) := ∏ p ∈ s, p
def Good (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p
def family (R : ℕ) := (primes R).powerset.filter (fun s => D s ≤ R)
def localWeight (p n : ℕ) : ℝ := if p ∣ n then -1 else 1/((p:ℝ)-1)
def term (s : Finset ℕ) (n : ℕ) := ∏ p ∈ s, localWeight p n
def model (R n : ℕ) := ∑ s ∈ family R, term s n
def u (p h : ℕ) : ℝ := -localWeight p h / ((p:ℝ)-1)
def main (s : Finset ℕ) (h : ℕ) := ∏ p ∈ s, u p h
def approx (R h : ℕ) := ∑ s ∈ family R, main s h

variable {s : Finset ℕ} {R p q : ℕ}

lemma mem_primes : p ∈ primes R ↔ p ≤ R ∧ p.Prime := by simp [primes]
lemma Good.pos (hs : Good s) : 0 < D s := prod_pos fun _ h => (hs _ h).pos
lemma Good.factors (hs : Good s) : (D s).primeFactors = s := Nat.primeFactors_prod hs
lemma Good.sub (hs : Good s) {t : Finset ℕ} (ht : t ⊆ s) : Good t := fun _ h => hs _ (ht h)

lemma mem_family : s ∈ family R ↔ Good s ∧ D s ≤ R := by
  rw [family,mem_filter,mem_powerset]
  exact ⟨fun h => ⟨fun p hp => (mem_primes.mp (h.1 hp)).2,h.2⟩,
    fun h => ⟨fun p hp => mem_primes.mpr
      ⟨(Nat.le_of_dvd h.1.pos (dvd_prod_of_mem id hp)).trans h.2,h.1 p hp⟩,h.2⟩⟩

lemma card_family (R : ℕ) : #(family R) ≤ R := by
  have hi : Set.InjOn D (family R : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (mem_family.mp hs).1.factors.symm.trans
      ((congrArg Nat.primeFactors he).trans (mem_family.mp ht).1.factors)
  have he : (family R).image D ⊆ Icc 1 R := by
    intro n hn
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨(mem_family.mp hs).1.pos,(mem_family.mp hs).2⟩
  simpa [card_image_of_injOn hi] using card_le_card he

lemma prime_two (hp : p.Prime) : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le

lemma abs_local (hp : p.Prime) (n : ℕ) : |localWeight p n| ≤ 1 := by
  have := prime_two hp
  unfold localWeight
  split
  · norm_num
  have ht : 1 ≤ (p:ℝ)-1 := by linarith
  rw [abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le zero_lt_one ht |>.trans (by simp)

lemma Good.bound (hs : Good s) (n : ℕ) : |term s n| ≤ 1 := by
  rw [term,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun p h => abs_local (hs p h) _

lemma local_per (p : ℕ) : Per p (localWeight p) := by
  intro i j h
  simp only [localWeight,h.dvd_iff (dvd_refl p)]

lemma prod_per {f : ℕ → ℕ → ℝ} (hf : ∀ p ∈ s, Per p (f p)) :
    Per (D s) (fun n => ∏ p ∈ s, f p n) := by
  intro i j h
  exact prod_congr rfl fun p hp => hf p hp (h.of_dvd (dvd_prod_of_mem id hp))

lemma term_per (s : Finset ℕ) : Per (D s) (term s) := prod_per fun p _ => local_per p

lemma local_sum (hp : p.Prime) : ∑ i ∈ range p, localWeight p i = 0 := by
  have ht : (p:ℝ)-1 ≠ 0 := by linarith [prime_two hp]
  calc
    _ = ∑ i ∈ range p, (1/((p:ℝ)-1) -
        if i = 0 then 1/((p:ℝ)-1) + 1 else 0) := by
      refine sum_congr rfl fun i hi => ?_
      have he : p ∣ i ↔ i = 0 := by
        rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (mem_range.mp hi)]
      simp [localWeight,he]
      split <;> ring
    _ = 0 := by
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq']
      simp only [mem_range,hp.pos,if_true]
      field_simp
      ring

lemma coprime_rest (hs : Good s) (hp : p.Prime) (hn : p ∉ s) : p.Coprime (D s) := by
  refine Nat.coprime_prod_right_iff.mpr fun i hi => (Nat.coprime_primes hp (hs i hi)).mpr ?_
  exact fun he => hn (he.symm ▸ hi)

lemma prod_mean {f : ℕ → ℕ → ℝ} (hs : Good s) (hf : ∀ p ∈ s, Per p (f p))
    {M : ℕ} (hm : D s ∣ M) :
    ∑ i ∈ range M, ∏ p ∈ s, f p i =
      (M:ℝ)*∏ p ∈ s, ((∑ j ∈ range p, f p j) / (p:ℝ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht := hs.sub (subset_insert p s)
    have hg := fun i hi => hf i (mem_insert_of_mem (s:=s) hi)
    rw [show D (insert p s) = p * D s by simp [D,hn]] at hm
    have hd := dvd_trans (dvd_mul_left (D s) p) hm
    simp only [prod_insert hn]
    rw [split_sum hp.pos (coprime_rest ht hp hn) (hf p (mem_insert_self _ _)) (prod_per hg)
      (dvd_trans (dvd_mul_right _ _) hm) hd,ih ht hg hd]
    ring

end TupleTransfer.MeanSquare
