import MeanSquare.PairTest
import MeanSquare.Tail
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Harmonic mass of squarefree products and the cost of removing primes dividing h. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace PairTest

def invD (s : Finset ℕ) := ∏ p ∈ s, 1/(p:ℝ)
def singles (T : ℕ) := ∑ s ∈ family T, invD s
def restricted (T h : ℕ) := ∑ s ∈ family T, ∏ p ∈ s, extra h p
def penalty (T h : ℕ) := ∑ s ∈ family T, |main s h|
def squareSum : ℝ := ∑' n : ℕ, 1/(n:ℝ)^2

lemma invD_eq (s : Finset ℕ) : invD s = 1/(D s:ℝ) := by simp [invD,D]
lemma invD_nn (s : Finset ℕ) : 0 ≤ invD s := by rw [invD_eq]; positivity
lemma singles_nn (T : ℕ) : 0 ≤ singles T := sum_nonneg fun s _ => invD_nn s
lemma penalty_nn (T h : ℕ) : 0 ≤ penalty T h := sum_nonneg fun _ _ => abs_nonneg _
lemma restricted_nn (T h : ℕ) : 0 ≤ restricted T h :=
  sum_nonneg fun _ _ => prod_nonneg fun p _ => extra_nn h p
lemma squareSum_nn : 0 ≤ squareSum := tsum_nonneg fun _ => by positivity
lemma penalty_rms (T x : ℕ) : RMS x (penalty T) total :=
  (RMS.sum (family T) (F:=fun s n => |main s n|) (fun s hs =>
    (main_bound (mem_family.mp hs).1 x).mono (by simp))).weaken (budget_le T)

lemma pack {α β : Type} [Nonempty β] (A : Finset α) (B : Finset β)
    (f : α → ℝ) (g : β → ℝ) (decode : β → α) (hg : ∀ b ∈ B, 0 ≤ g b)
    (he : ∀ a ∈ A, ∃ b ∈ B, decode b = a ∧ f a ≤ g b) :
    ∑ a ∈ A, f a ≤ ∑ b ∈ B, g b := by
  classical
  choose! j hj hk hl using he
  have hi : Set.InjOn j (A : Set α) := by
    intro a ha b hb h
    exact (hk a ha).symm.trans ((congrArg decode h).trans (hk b hb))
  refine (sum_le_sum hl).trans ?_
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hj) fun b hb _ => hg b hb

lemma harmonic_lower (T : ℕ) : log (↑(T+1:ℕ)) ≤ singles T * squareSum := by
  have hu := log_add_one_le_harmonic T
  rw [harmonic_eq_sum_Icc] at hu
  push_cast at hu ⊢
  refine hu.trans ?_
  have hp := pack (Icc 1 T) (family T ×ˢ Icc 1 T) (fun n => (n:ℝ)⁻¹)
    (fun z => invD z.1*(1/(z.2:ℝ)^2)) (fun z => z.2^2*D z.1)
    (fun z _ => mul_nonneg (invD_nn _) (by positivity))
  refine (hp ?_).trans ?_
  · intro n hn
    obtain ⟨hl,ht⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hl
    have hd : D a.primeFactors = a := Nat.prod_primeFactors_of_squarefree hs
    have h1 : a ≤ T := (Nat.le_of_dvd hl (he ▸ dvd_mul_left a (b^2))).trans ht
    have h2 : b ≤ T := (Nat.le_of_dvd hl (by rw [← he,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans ht
    have hf : a.primeFactors ∈ family T := mem_family.mpr
      ⟨fun p hp => (Nat.mem_primeFactors.mp hp).1,hd.trans_le h1⟩
    refine ⟨(a.primeFactors,b),mem_product.mpr ⟨hf,mem_Icc.mpr ⟨hb,h2⟩⟩,by simp [hd,he],?_⟩
    simp [invD_eq,hd,← he,mul_comm]
  rw [sum_product]
  simp_rw [← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (fun n _ => by positivity))
    (singles_nn T)

lemma sub_mem {T : ℕ} {a s : Finset ℕ} (hs : s ∈ family T) (ha : a ⊆ s) : a ∈ family T := by
  obtain ⟨hg,hd⟩ := mem_family.mp hs
  exact mem_family.mpr ⟨hg.sub ha,(Nat.le_of_dvd hg.pos (prod_dvd_prod_of_subset _ _ id ha)).trans hd⟩

lemma cartesian {α β : Type} (A : Finset α) (B : Finset β) (f : α → ℝ) (g : β → ℝ) :
    (∑ i ∈ A, f i) * ∑ j ∈ B, g j = ∑ z ∈ A ×ˢ B, f z.1 * g z.2 := by
  rw [sum_product,sum_mul_sum]

lemma strip (T h : ℕ) : singles T ≤ restricted T h * penalty T h := by
  unfold singles restricted penalty
  rw [cartesian]
  refine pack _ _ _ _ (fun z => z.1 ∪ z.2)
    (fun z _ => mul_nonneg (prod_nonneg fun _ _ => extra_nn _ _) (abs_nonneg _)) ?_
  intro s hs
  let b := s.filter (· ∣ h)
  have hb : b ⊆ s := filter_subset _ _
  refine ⟨(s \ b,b),mem_product.mpr ⟨sub_mem hs sdiff_subset,sub_mem hs hb⟩,sdiff_union_of_subset hb,?_⟩
  have he : ∏ p ∈ s \ b, extra h p = invD (s \ b) := by
    refine prod_congr rfl fun p hp => if_neg fun hd => (mem_sdiff.mp hp).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hd⟩)
  dsimp only
  rw [he,main,abs_prod]
  conv_lhs => unfold invD; rw [← prod_sdiff hb]
  refine mul_le_mul_of_nonneg_left (prod_le_prod (by intros; positivity) ?_) (invD_nn _)
  intro p hp
  have ht := prime_two ((mem_family.mp hs).1 p (hb hp))
  have hl : (0:ℝ) < p-1 := by linarith
  rw [u,localWeight,if_pos (mem_filter.mp hp).2,neg_neg,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le hl (by linarith)

end PairTest

end TupleTransfer.MeanSquare
