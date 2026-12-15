import BitstringSieve.Basic

/-!
# Weighted first deletions on an incomplete wheel

Keep an arbitrary finite set of starts. A first deletion at stage r can
be charged a weight depending on both the original start and r. No
averaging over full periods or assumption about the endpoint is needed.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def wheelRest (A : Finset ℕ) (h z : ℕ) :=
  A.filter fun n => (n+h).Coprime (primorial z)

def wheelLoss (A : Finset ℕ) (h z : ℕ) :=
  (wheelRest A h z).filter fun n => (z+1).Prime ∧ z+1 ∣ n+h

theorem wheel_step (A : Finset ℕ) (h z : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ wheelRest A h z, f n =
      (∑ n ∈ wheelRest A h (z+1), f n) + ∑ n ∈ wheelLoss A h z, f n := by
  have he : wheelRest A h (z+1) =
      (wheelRest A h z).filter fun n => ¬ ((z+1).Prime ∧ z+1 ∣ n+h) := by
    ext n
    simp only [wheelRest, mem_filter, coprime_primorial_iff]
    constructor
    · exact fun ⟨hn,hc⟩ => ⟨⟨hn,fun p hp hl => hc p hp (by omega)⟩,
        fun ⟨hp,hd⟩ => hc _ hp le_rfl hd⟩
    rintro ⟨⟨hn,hc⟩,he⟩
    refine ⟨hn,fun p hp hl hd => ?_⟩
    rcases Nat.eq_or_lt_of_le hl with rfl|hl
    · exact he ⟨hp,hd⟩
    exact hc p hp (by omega) hd
  rw [he,add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem mem_wheelLoss (hm : n+h ≠ 1) :
    n ∈ wheelLoss A h k ↔ n ∈ A ∧ (n+h).minFac = k+1 := by
  simp only [wheelLoss, wheelRest, mem_filter, coprime_primorial_iff]
  have hr := Nat.minFac_prime hm
  have hd := Nat.minFac_dvd (n+h)
  constructor
  · rintro ⟨⟨hn,hc⟩,hp,he⟩
    have := Nat.minFac_le_of_dvd hp.two_le he
    have : ¬ (n+h).minFac ≤ k := fun hle => hc _ hr hle hd
    exact ⟨hn,by omega⟩
  rintro ⟨hn,he⟩
  rw [← he]
  refine ⟨⟨hn,fun p hp hl hp' => ?_⟩,hr,hd⟩
  have := Nat.minFac_le_of_dvd hp.two_le hp'
  omega

def wheelSweep (A : Finset ℕ) (h : ℕ) (f : ℕ → ℕ → ℝ) (z : ℕ) :=
  ∑ k ∈ range z, ∑ n ∈ wheelLoss A h k, f n (k+1)

theorem wheel_sweep (hm : ∀ n ∈ A, n+h ≠ 1) (f : ℕ → ℕ → ℝ) (z : ℕ) :
    wheelSweep A h f z =
      ∑ n ∈ A, if (n+h).minFac ≤ z then f n (n+h).minFac else 0 := by
  induction z with
  | zero =>
    simp only [wheelSweep, range_zero, sum_empty]
    refine (sum_eq_zero fun n hn => ?_).symm
    exact if_neg (not_le.mpr (Nat.minFac_pos _))
  | succ z ih =>
    have he : wheelLoss A h z = A.filter fun n => (n+h).minFac = z+1 := by
      ext n
      by_cases hn : n ∈ A
      · rw [mem_wheelLoss (hm n hn), mem_filter]
      simp [wheelLoss,wheelRest,hn]
    unfold wheelSweep at *
    rw [sum_range_succ, ih, he, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    by_cases hr : (n+h).minFac = z+1
    · simp [hr]
    simp [hr,show (n+h).minFac ≤ z+1 ↔ (n+h).minFac ≤ z by omega]

end
end TupleTransfer.Lower.Collision
