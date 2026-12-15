import TupleTransfer.SquareStep

/-!
# The threshold-two square bound

Multiply each local inequality by the cube of the density retained
from that step to the end. The main terms telescope exactly.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}

def transported (H : Finset ℕ) (x y i : ℕ) :=
  (rho H y / dens H i)^3 * squareCount H x i

theorem Segment.transport (s : Segment H x u y K) (hi : i ∈ stages u y) :
    transported H x y i - transported H x y (i+1) ≤ squareError H x u K i := by
  have hp : 0 < dens H i := rho_pos s.adm _
  have hn : 0 < dens H (i+1) := rho_pos s.adm _
  have hf : 0 < 1-freq H i := factor_pos (prm_succ_prime i) s.adm
  have hr : rho H y ≤ dens H (i+1) := by
    rw [← dens_cut H y]
    exact rho_antitone H (prm_strictMono.monotone (mem_Ico.mp hi).2)
  have he : rho H y / dens H i = rho H y / dens H (i+1) * (1-freq H i) := by
    rw [show dens H (i+1) = dens H i * (1-freq H i) from rho_prm_succ _ _]
    field_simp
    ring
  have hw := div_nonneg (rho_nonneg H y) hn.le
  have hd := pow_le_one₀ hw ((div_le_one hn).mpr hr) (n := 3)
  rw [transported,transported,he,mul_pow,mul_assoc,← mul_sub]
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (s.square_step hi))
    (pow_nonneg hw _)).trans (mul_le_of_le_one_left (s.error_nn _) hd)

theorem Segment.square_bound (s : Segment H x u y K) :
    let M := expectedStarts H x u
    (rho H y / rho H u)^3 * ((roughCount H u x : ℝ)^2 / M) ≤
      (roughCount H y x : ℝ)^2 / expectedStarts H x y +
        (2*K*H.card * weightedMass H x u y 2 +
          K^2 * M * mesh H u * (log (rho H u) - log (rho H y))) := by
  have he := sum_le_sum (s := stages u y) (fun _ hi => s.transport hi)
  simp only [squareError,sum_add_distrib,← mul_sum] at he
  rw [stages,Depth.telescope (transported H x y) (cutoff_mono s.order)] at he
  simp only [transported,squareCount,localMean,alive_cut,dens_cut,
    div_self (rho_pos s.adm y).ne',one_pow,one_mul] at he
  refine (sub_le_iff_le_add'.mp he).trans ?_
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left s.total_freq
    (mul_nonneg (mul_nonneg (sq_nonneg K) s.initial.le) (mesh_nn _ _))) _) _

theorem Segment.square_survival (s : Segment H x u y K) (hd : 0 ≤ d)
    (hs : d * expectedStarts H x u ≤ roughCount H u x) :
    (rho H y / rho H u)^3 * d^2 ≤
      (rho H u / rho H y) * finalFraction H x u y ^ 2 +
      (2*K*tailRatio H x u y 2 + K^2 * mesh H u * (log (rho H u) - log (rho H y))) := by
  let M := expectedStarts H x u
  have hm : 0 < M := s.initial
  have he : d^2 * M ≤ (roughCount H u x : ℝ)^2 / M := by
    rw [le_div_iff₀ hm]
    convert pow_le_pow_left₀ (mul_nonneg hd hm.le) hs 2 using 1
    ring
  have hp := rho_pos s.adm u
  have hy := rho_pos s.adm y
  have hg := mul_le_mul_of_nonneg_left he (pow_nonneg (div_nonneg hy.le hp.le) 3)
  have hh : rho H u / rho H y * finalFraction H x u y ^ 2 * M =
      (roughCount H y x : ℝ)^2 / expectedStarts H x y := by
    unfold M finalFraction expectedStarts
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hm
  rw [mul_assoc,add_mul,hh]
  refine (hg.trans s.square_bound).trans_eq ?_
  unfold M
  rw [add_mul,tailRatio,mul_assoc (2*K) (_ / _),div_mul_cancel₀ _ s.initial.ne']
  ring

end
end TupleTransfer.Lower
