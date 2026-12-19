import MeanSquare.PairTest

/-! Second moment of the two-residue test summed over squarefree moduli. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace PairTest

variable {R n : ℕ}

lemma detector_eq (h : ℕ) (hn : R < n) (hp : n.Prime) (hq : (n+h).Prime) :
    detector R h n = normalizer R h := by
  refine sum_congr rfl fun s hs => prod_congr rfl fun p ha => ?_
  have ⟨hl,ht⟩ := mem_primes.mp (mem_powerset.mp (mem_filter.mp hs).1 ha)
  have h1 : ¬p ∣ n := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq ht hp).mp hd; omega
  have h2 : ¬p ∣ n+h := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq ht hq).mp hd; omega
  simp [test,hit,h1,h2]

lemma detector_second (R h x : ℕ) :
    ∑ i ∈ range x, detector R h (i+1)^2 ≤ x * normalizer R h + 2*(R:ℝ)^4 := by
  let F := family R
  have he (s) (hs : s ∈ F) (t) (ht : t ∈ F) :
      ∑ i ∈ range x, row h s (i+1)*row h t (i+1) ≤
        (x:ℝ)*(if t = s then value h s else 0)+2*(R:ℝ)^2 := by
    obtain ⟨ha,hb⟩ := mem_family.mp hs
    obtain ⟨hc,hd⟩ := mem_family.mp ht
    have hf : Per (D t*D s) (fun i => row h s i*row h t i) :=
      fun _ _ he => congrArg₂ (· * ·) (row_per h s (he.of_dvd (dvd_mul_left _ _)))
        (row_per h t (he.of_dvd (dvd_mul_right _ _)))
    have hu := (abs_le.mp (period_error (Nat.mul_pos hc.pos ha.pos) hf
      (fun i => by rw [abs_mul]; exact mul_le_one₀ (row_abs h ha i) (abs_nonneg _) (row_abs h hc i)) x)).2
    have hv : (↑(D t*D s):ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast (Nat.mul_le_mul hd hb).trans_eq (sq R).symm
    linarith only [hu,hv,mul_le_mul_of_nonneg_left (row_mean h ha hc) (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
  unfold detector
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s:=range x) (t:=family R)]
  refine (sum_le_sum (fun s hs => sum_le_sum (he s hs))).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',sum_const,nsmul_eq_mul]
  have hu : ∑ s ∈ family R, (if s ∈ family R then value h s else 0) = normalizer R h :=
    sum_congr rfl fun s hs => if_pos hs
  rw [hu]
  have ht : (#(family R):ℝ) ≤ R := by exact_mod_cast card_family R
  refine add_le_add le_rfl ?_
  have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (show (0:ℝ) ≤ 2*(R:ℝ)^2 by positivity)
  unfold F
  linarith only [hi]

end PairTest

end TupleTransfer.MeanSquare
