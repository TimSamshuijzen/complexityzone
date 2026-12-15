import TupleTransfer.FixedPower

/-!
# Signed relative errors in a single residue class

At the step p the new error is the old error minus the errors in
the deleted classes, weighted by their expected counts. An upper
bound in the deleted classes therefore gives a lower bound here.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

def dens (H : Finset ℕ) (n : ℕ) := rho H (prm n)

def rel (H : Finset ℕ) (n Q : ℕ) (c : ZMod Q) (x : ℕ) : ℝ :=
  let m := (x:ℝ) / Q * dens H n
  ((classCount H n Q c x : ℝ) - m) / m

/-- After a fixed initial segment the density controls the log of the next prime.
The shift B is chosen after that segment to handle its finite counting error. -/
def sizeAt (H : Finset ℕ) (C B : ℝ) (n : ℕ) (t : ℝ) :=
  dens H n * ((log t - B)^H.card / C)

variable {H : Finset ℕ} {C B s f : ℝ} {n Q x : ℕ}

theorem rel_eq (ha : Admissible H) (c : ZMod Q) (ht : 0 < (x:ℝ)/Q) :
    rel H n Q c x * ((x:ℝ) / Q * dens H n) =
    classCount H n Q c x - (x:ℝ) / Q * dens H n :=
  div_mul_cancel₀ _ (mul_pos ht (rho_pos ha _)).ne'

theorem rel_ge (ha : Admissible H) (c : ZMod Q) (ht : 0 < (x:ℝ)/Q) :
    -1 ≤ rel H n Q c x := by
  apply le_of_mul_le_mul_right _ (mul_pos ht (show 0 < dens H n from rho_pos ha _))
  rw [rel_eq ha _ ht]
  linarith [Nat.cast_nonneg (α := ℝ) (classCount H n Q c x)]

theorem signed_step (ha : Admissible H)
    (hc : Nat.Coprime Q (primorial (prm (n+1)))) (c : ZMod Q)
    (ht : 0 < (x:ℝ)/Q) (hB : B < log ((x:ℝ)/Q)) (hC : 0 < C)
    (hk : ∀ c' : ZMod (Q * prm (n+1)), -s * rel H n (Q * prm (n+1)) c' x ≤ f) :
    (s * rel H (n+1) Q c x + f) * sizeAt H C B (n+1) ((x:ℝ)/Q) ≤
    (s * rel H n Q c x + f) * sizeAt H C B n ((x:ℝ)/Q) := by
  rw [primorial_prm_succ] at hc
  let hp := (Nat.coprime_mul_iff_right.mp hc).2
  let p := prm (n+1)
  let F := H.image (fun h : ℕ => -(h : ZMod p))
  let lift (u : ZMod p) := (ZMod.chineseRemainder hp).symm (c, u)
  let t := (x:ℝ)/Q
  let v := (x:ℝ)/(Q*p:ℕ)
  have hv : v = t / p := by simp only [v,t,Nat.cast_mul,div_div]
  have hvp : 0 < v := hv.symm ▸ div_pos ht (Nat.cast_pos.mpr (prm_pos _))
  have hl (u : ZMod p) (_ : u ∈ F) :
      -s * ((classCount H n (Q*p) (lift u) x:ℝ) - v * dens H n) ≤ f * (v * dens H n) := by
    rw [← rel_eq ha (lift u) hvp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk _) (mul_pos hvp (rho_pos ha _)).le
  have he : (classCount H (n+1) Q c x:ℝ) +
      ∑ u ∈ F, (classCount H n (Q*p) (lift u) x:ℝ) = classCount H n Q c x := by
    exact_mod_cast classCount_succ H n hp c x
  have hm : (F.card:ℝ) * (v * dens H n) = t * dens H n - t * dens H (n+1) := by
    rw [show F.card = nu H p from forbidden_card (prm_pos _) H,hv,dens,dens,rho_prm_succ]
    unfold p
    ring
  have hs := sum_le_sum hl
  rw [← mul_sum,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hm,
    mul_left_comm (F.card:ℝ),hm] at hs
  have hu : (s * rel H (n+1) Q c x + f) * (t * dens H (n+1)) ≤
      (s * rel H n Q c x + f) * (t * dens H n) := by
    rw [add_mul,add_mul,mul_assoc s,mul_assoc s,rel_eq ha _ ht,rel_eq ha _ ht]
    unfold t at *
    linarith only [hs,congrArg (fun u : ℝ => s*u) he]
  unfold sizeAt
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (pow_nonneg (sub_nonneg.mpr hB.le) _) hC.le)
  apply le_of_mul_le_mul_left _ ht
  rw [mul_left_comm ((x:ℝ)/Q),mul_left_comm ((x:ℝ)/Q) (_ + _)]
  exact hu

end
end TupleTransfer.Lower
