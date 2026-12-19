import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Averaging products of local functions. Translation by a step coprime to p
runs through all residues mod p while fixing the other factors.
-/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def Per (p : ℕ) {α : Type} (f : ℕ → α) := ∀ ⦃i j⦄, i ≡ j [MOD p] → f i = f j

lemma shift_sum {M : ℕ} {f : ℕ → ℝ} (hf : Per M f) (t : ℕ) :
    ∑ i ∈ range M, f (t+i) = ∑ i ∈ range M, f i := by
  have he : ∑ i ∈ range t, f (M+i) = ∑ i ∈ range t, f i :=
    sum_congr rfl fun i _ => hf (by simp [Nat.ModEq])
  have h := sum_range_add f t M
  rw [add_comm t M,sum_range_add,he] at h
  linarith

lemma step_sum {p q : ℕ} {f : ℕ → ℝ} (hp : 0 < p) (hc : p.Coprime q)
    (hf : Per p f) (n : ℕ) :
    ∑ i ∈ range p, f (n+q*i) = ∑ i ∈ range p, f i := by
  let a := fun i => (n+q*i)%p
  have ha : Set.MapsTo a ↑(range p) ↑(range p) := fun i _ => mem_range.mpr (Nat.mod_lt _ hp)
  have hi : Set.InjOn a ↑(range p) := by
    intro i hi j hj he
    exact (Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' n
      (show n+q*i ≡ n+q*j [MOD p] from he))).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  exact sum_nbij a (fun i h => ha h) hi (surjOn_of_injOn_of_card_le a ha hi le_rfl)
    fun _ _ => hf (Nat.mod_modEq _ _).symm

lemma split_sum {p q M : ℕ} {f g : ℕ → ℝ} (hp : 0 < p) (hc : p.Coprime q)
    (hf : Per p f) (hg : Per q g) (h1 : p ∣ M) (h2 : q ∣ M) :
    ∑ i ∈ range M, f i * g i =
      ((∑ j ∈ range p, f j) / p) * ∑ i ∈ range M, g i := by
  have ht : Per M (fun i => f i * g i) :=
    fun _ _ h => congrArg₂ (· * ·) (hf (h.of_dvd h1)) (hg (h.of_dvd h2))
  have he (j : ℕ) : ∑ i ∈ range M, f (i+q*j) * g i = ∑ i ∈ range M, f i * g i := by
    rw [← shift_sum ht (q*j)]
    refine sum_congr rfl fun i _ => ?_
    rw [add_comm (q*j), hg (show i ≡ i+q*j [MOD q] by simp [Nat.ModEq])]
  have hs := sum_congr (s₁ := range p) rfl (fun j _ => he j)
  rw [sum_comm, sum_const,card_range,nsmul_eq_mul] at hs
  simp_rw [← sum_mul,step_sum hp hc hf,← mul_sum] at hs
  have : (p:ℝ) ≠ 0 := by positivity
  field_simp
  linarith

lemma shift_error {F : ℕ → ℝ} (hf : ∀ i, |F i| ≤ 1) (t n : ℕ) :
    |∑ i ∈ range n, F (t+i) - ∑ i ∈ range n, F i| ≤ 2*t := by
  have hb (a : ℕ) : |∑ i ∈ range t, F (a+i)| ≤ t :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hf (a+i))).trans (by simp))
  have h := sum_range_add F t n
  rw [add_comm t n,sum_range_add] at h
  have h0 := hb 0
  simp only [zero_add] at h0
  rw [abs_le] at h0 ⊢
  constructor <;> linarith [(abs_le.mp (hb n)).1,(abs_le.mp (hb n)).2]

lemma period_error {M : ℕ} {F : ℕ → ℝ} (hm : 0 < M) (hf : Per M F)
    (hb : ∀ i, |F i| ≤ 1) (n : ℕ) :
    |∑ i ∈ range n, F (i+1) - (n:ℝ)*((∑ i ∈ range M, F i)/M)| ≤ 2*M := by
  let G := fun i => F (i+1)
  have hg : Per M G := fun _ _ h => hf (h.add_right 1)
  have ht : ∑ i ∈ range M, G i = ∑ i ∈ range M, F i := by
    simpa [G,add_comm 1] using shift_sum hf 1
  have h : |∑ t ∈ range M, ((∑ i ∈ range n, G (t+i)) - ∑ i ∈ range n, G i)| ≤
      (M:ℝ)*(2*M) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply (sum_le_sum (g := fun _ => 2*(M:ℝ)) (fun t ht' =>
      (shift_error (F:=G) (fun _ => hb _) t n).trans
        (by gcongr; exact (mem_range.mp ht').le))).trans
    simp
  rw [sum_sub_distrib,sum_comm] at h
  have hu (i : ℕ) : ∑ t ∈ range M, G (t+i) = ∑ i ∈ range M, F i := by
    simpa only [add_comm i] using (shift_sum hg i).trans ht
  simp_rw [hu,sum_const,card_range,nsmul_eq_mul] at h
  have hp : (0:ℝ) < M := by positivity
  change |∑ i ∈ range n, G i - _| ≤ _
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul,abs_of_pos hp,mul_sub,mul_left_comm (M:ℝ) (n:ℝ),
    mul_div_cancel₀ _ hp.ne',abs_sub_comm]
  exact h

end TupleTransfer.MeanSquare
