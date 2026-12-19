import MeanSquare.Kernel
import MeanSquare.Window

/-!
For a reverse lag r split at n=r. The part before r wraps to lag M-r,
the part after r is an ordinary negative shift. All factors of a finite
model have a common period, so a nonnegative shift represents -r.
-/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def reflected (R r : ℕ) := D (primes R) * r - r

variable {x r R M : ℕ}

lemma reflected_add (R r : ℕ) : reflected R r + r = D (primes R) * r := by
  have hp : Good (primes R) := fun _ h => (mem_primes.mp h).2
  exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)

lemma reflected_main (R r : ℕ) : approx R (reflected R r) = approx R r := by
  refine sum_congr rfl fun s hs => prod_congr rfl fun p hp => ?_
  have hd : p ∣ reflected R r + r := by
    rw [reflected_add]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem id ((mem_powerset.mp (mem_filter.mp hs).1) hp)) _
  have he : p ∣ reflected R r ↔ p ∣ r :=
    ⟨fun h => (Nat.dvd_add_right h).mp hd, fun h => (Nat.dvd_add_left h).mp hd⟩
  simp only [u,localWeight,he]

lemma reflected_model {n : ℕ} (R : ℕ) (hn : r ≤ n) :
    model R (n+reflected R r) = model R (n-r) := by
  refine sum_congr rfl fun s hs => term_per s ?_
  have hd : D s ∣ D (primes R) := prod_dvd_prod_of_subset _ _ id
    (mem_powerset.mp (mem_filter.mp hs).1)
  have he : n+reflected R r = n-r + D (primes R)*r := by
    rw [← reflected_add]; omega
  rw [he]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd r)).add_left (n-r)

def reverseCorr (x : ℕ) (f g : ℕ → ℝ) (r : ℕ) :=
  ∑ n ∈ Ioc r x, f n * g (n-r)

lemma corr_sum (f g : ℕ → ℝ) (x h : ℕ) :
    corr x f g h = ∑ n ∈ Icc 1 x, f n * g (n+h) :=
  (sum_one (fun n => f n * g (n+h)) x).symm

lemma reverse_model (f : ℕ → ℝ) (R : ℕ) (hr : r ≤ x) :
    reverseCorr x f (model R) r = corr x f (model R) (reflected R r) -
      corr r f (model R) (reflected R r) := by
  have hs : Icc 1 r ⊆ Icc 1 x := Icc_subset_Icc_right hr
  rw [corr_sum,corr_sum,← sum_sdiff_eq_sub hs]
  have he : Icc 1 x \ Icc 1 r = Ioc r x := by ext; simp; omega
  rw [he]
  exact sum_congr rfl fun i hi => by rw [reflected_model R (mem_Ioc.mp hi).1.le]

private lemma invert_zero (g : ℕ → ℝ) (hm : 0 < M) :
    ∑ j ∈ range M, phase (freq M j) 0 * ft g (M-1) (-freq M j) = 0 := by
  simp only [ft,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  have he := ortho hm (show i+1 < M by omega)
  simp only [if_neg (Nat.succ_ne_zero i).symm] at he
  simp_rw [mul_left_comm (phase _ 0),← mul_sum,he,mul_zero]

lemma reverse_invert (f g : ℕ → ℝ) (hp : 0 < r) (hr : r ≤ x) (hm : M = 2*x+1) :
    transform M (centered M x f g) (M-r) =
      (M:ℂ)*((corr (r-1) f g (M-r) + reverseCorr x f g r:ℝ):ℂ) := by
  have hm' : 0 < M := by omega
  have he := ortho (show M-r < M by omega) hm'
  have hz (α : ℝ) : phase α 0 = 1 := by rw [phase,e_eq];exact ⟨0,by simp⟩
  simp only [hz,mul_one,if_neg (by omega : M-r ≠ 0)] at he
  let G := fun n => ∑ j ∈ range M, phase (freq M j) (n+(M-r)) * ft g (2*x) (-freq M j)
  have hw (j : ℕ) : ft f x (freq M j) = ∑ n ∈ Icc 1 x, (f n:ℂ)*phase (freq M j) n :=
    (sum_one (fun n => (f n:ℂ)*phase (freq M j) n) x).symm
  have hsum : transform M (centered M x f g) (M-r) = ∑ n ∈ Icc 1 x, (f n:ℂ)*G n := by
    simp only [transform,centered,mul_sub,sum_sub_distrib,← sum_mul,he,zero_mul,sub_zero]
    simp only [spectrum,hw,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold G
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [phase_add _ i (M-r)];ring
  have hshift (n : ℕ) (hn : r ≤ n) :
      G n = ∑ j ∈ range M, phase (freq M j) (n-r) * ft g (2*x) (-freq M j) := by
    refine sum_congr rfl fun j _ => ?_
    rw [show n+(M-r) = (n-r)+M by omega,phase_add _ (n-r) M]
    have hj : phase (freq M j) M = 1 := by
      rw [phase,freq,div_mul_cancel₀ _ (by positivity),e_eq]
      exact ⟨j,by simp⟩
    rw [hj,mul_one]
  have hr0 : G r = 0 := by
    rw [hshift r le_rfl,Nat.sub_self,show 2*x = M-1 by omega]
    exact invert_zero _ hm'
  have hs : Icc 1 x = (Icc 1 (r-1) ∪ Ioc r x) ∪ {r} := by ext; simp;omega
  rw [hsum,hs,sum_union (by simp;omega),sum_singleton,hr0,mul_zero,add_zero,
    sum_union (by rw [disjoint_left];simp;omega),corr_sum,reverseCorr]
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,mul_add,mul_sum]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    have := mem_Icc.mp hn
    have hu := invert (x:=2*x) (i:=n+(M-r)) g (by omega : 2*x < M) (by omega) (by omega)
    unfold G
    rw [hu];ring
  refine sum_congr rfl fun n hn => ?_
  have := mem_Ioc.mp hn
  rw [hshift n this.1.le,invert (i:=n-r) g (by omega : 2*x < M) (by omega) (by omega)]
  ring

end TupleTransfer.MeanSquare
