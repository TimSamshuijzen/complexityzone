import TupleTransfer.MemberSweeps

/-!
# A quotient form of the truncated weighted recurrence

As in ZetaSieve.Recurrence, the deleted multiples at the next prime
are a copy of the preceding wheel on cofactors. Restrict its support
to the image of the given incomplete set, retaining the original
weight at r*a-h. The other member's conditions stay in the support.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def quotientSlice (A : Finset ℕ) (h r : ℕ) :=
  (A.filter fun n => r ∣ n+h).image fun n => (n+h)/r

theorem loss_quotient (A : Finset ℕ) (h k : ℕ) (hp : (k+1).Prime) (f : ℕ → ℝ) :
    (∑ n ∈ wheelLoss A h k, f n) =
      ∑ a ∈ wheelRest (quotientSlice A h (k+1)) 0 k, f ((k+1)*a-h) := by
  have hc : (k+1).Coprime (primorial k) := by
    refine coprime_primorial_iff.mpr fun p hq hl hd => ?_
    have := ((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one
    omega
  have he (n : ℕ) (hd : k+1 ∣ n+h) :
      (n+h).Coprime (primorial k) ↔ ((n+h)/(k+1)).Coprime (primorial k) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd]
    rw [Nat.coprime_mul_iff_left,and_iff_right hc]
  have hi (n : ℕ) (hd : k+1 ∣ n+h) : (k+1)*((n+h)/(k+1))-h = n := by
    rw [Nat.mul_div_cancel' hd,Nat.add_sub_cancel]
  refine sum_nbij' (fun n => (n+h)/(k+1)) (fun a => (k+1)*a-h) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl,_,hd⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨ha,hd⟩),(he n hd).mp hb⟩
  · intro a ha
    obtain ⟨hs,hb⟩ := mem_filter.mp ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    dsimp only
    rw [hi n hd]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hn,(he n hd).mpr hb⟩,hp,hd⟩
  · exact fun n hn => hi n (mem_filter.mp hn).2.2
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    dsimp only
    rw [hi n (mem_filter.mp hn).2]
  · intro n hn
    rw [hi n (mem_filter.mp hn).2.2]

theorem quotient_step (A : Finset ℕ) (h k : ℕ) (hp : (k+1).Prime) (f : ℕ → ℝ) :
    (∑ n ∈ wheelRest A h k, f n) =
      (∑ n ∈ wheelRest A h (k+1), f n) +
      ∑ a ∈ wheelRest (quotientSlice A h (k+1)) 0 k, f ((k+1)*a-h) := by
  rw [wheel_step A h k f,loss_quotient A h k hp f]

def quotientSweep (A : Finset ℕ) (h : ℕ) (f : ℕ → ℕ → ℝ) (z : ℕ) :=
  ∑ k ∈ (range z).filter (fun k => (k+1).Prime),
    ∑ a ∈ wheelRest (quotientSlice A h (k+1)) 0 k, f ((k+1)*a-h) (k+1)

theorem sweep_quotient (A : Finset ℕ) (h : ℕ) (f : ℕ → ℕ → ℝ) (z : ℕ) :
    wheelSweep A h f z = quotientSweep A h f z := by
  rw [wheelSweep,quotientSweep,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases hp : (k+1).Prime
  · rw [if_pos hp,loss_quotient A h k hp]
  simp [hp,wheelLoss]

theorem quotient_counts (A : Finset ℕ) (x p h : ℕ) :
    threeSweep x p h A =
      quotientSweep A h (fun n r => if p*r^2 < n+h then 1 else 0) (markDepth x p) ∧
    oneSweep x p h A = tally A (fun n => soloWindow x.sqrt p (n+h)) -
      quotientSweep A h (fun n r => if soloWindow x.sqrt p (n+h) ∧ p*r^2 ≤ n+h then 1 else 0)
        (markDepth x p) := by
  simp only [oneSweep,threeSweep,sweep_quotient,and_self]

end
end TupleTransfer.Lower.Collision
