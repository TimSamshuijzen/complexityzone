import MeanSquare.ShortProgressions
import MeanSquare.OffArc
import MeanSquare.Adaptive

/-! Local energy at the unique possible small rational, and a finite
criterion combining the two cases. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

open Sliding Spacing
open scoped Classical

variable {N J Y j x H : ℕ} {P L : ℝ} {r : ℚ}

theorem on_arc (hn : 0 < N) (hj : (J:ℝ) ≤ P) (hp : P ≤ N)
    (hy : Y ≤ N) (ht : 32*P*Y ≤ N) (hl : 100 ≤ L) (hu : 8*L^52 ≤ Y)
    (hr : near (N+1) N J j (L^16) P r) (ha : MeanAt N Y L r) :
    localEnergy (N+1) N J j (residual L) ≤ (N:ℝ)^2/(4*L^4) := by
  obtain ⟨hd,c,hc,hv⟩ := hr
  have hL : 0 < L := by linarith
  have hY : (0:ℝ) < Y := lt_of_lt_of_le (by positivity) hu
  have hJ : J ≤ N := by exact_mod_cast hj.trans hp
  have hb (i : ℕ) (hi : i ∈ range J) : 16*|freq (N+1) (j+i)-(r:ℝ)| *Y ≤ 1 := by
    have hg : |freq (N+1) (j+i)-freq (N+1) (j+c)| ≤ P/N := by
      rw [grid_dist]
      have he := (gap_le hi hc).trans hj
      unfold offset at he
      have hh : |(i:ℝ)-c| ≤ P := by linarith
      exact (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ ((N+1:ℕ):ℝ))).trans
        (div_le_div_of_nonneg_left (by linarith [abs_nonneg ((i:ℝ)-c)]) (by positivity)
          (Nat.cast_le.mpr (Nat.le_succ N)))
    have he : |freq (N+1) (j+i)-(r:ℝ)| ≤ 2*(P/N) := by
      linarith only [hg,hv,abs_sub_le (freq (N+1) (j+i)) (freq (N+1) (j+c)) (r:ℝ)]
    calc
      _ ≤ 16*(2*(P/N))*Y := by gcongr
      _ = 32*P*Y/N := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr ht
  have hw := gallagher (residual L) (Nat.succ_pos N) (by omega : N+Y ≤ 2*(N+1))
    (by omega : J ≤ N+1) hb
  have hc' : ((2*(N+1):ℕ):ℝ) ≤ 4*N := by exact_mod_cast (show 2*(N+1) ≤ 4*N by omega)
  have he := block_mean hn (by linarith : 1 ≤ L) hu (Nat.le_floor hd) ha
  apply (mul_le_mul_iff_right₀ (show 0 < ((Y:ℝ)/2)^2 by positivity)).mp
  refine hw.trans ((mul_le_mul hc' he (by positivity) (by positivity)).trans ?_)
  have hu' : 640 ≤ L^4 := le_trans (by norm_num : (640:ℝ) ≤ 100^4) (by gcongr)
  field_simp
  linarith

/-- Only the rational met by this band has to be tested. -/
theorem local_of_resonance (hn : 0 < N) (hj : 0 < J)
    (hl : 100 ≤ L) (hg : L = (log N)^2)
    (hu : L^64 ≤ P) (hp : L^16*J ≤ P) (hs : 3*P^3 < N) (hN : P ≤ N)
    (hy : Y ≤ N) (ht : 32*P*Y ≤ N) (hY : 8*L^52 ≤ Y)
    (ha : ∀ r, near (N+1) N J j (L^16) P r → MeanAt N Y L r) :
    localEnergy (N+1) N J j (residual L) ≤ (N:ℝ)^2/(4*L^4) := by
  by_cases ho : ∃ r, near (N+1) N J j (L^16) P r
  · obtain ⟨r,hr⟩ := ho
    have hJ := (le_mul_of_one_le_left (Nat.cast_nonneg J)
      (one_le_pow₀ (by linarith : 1 ≤ L))).trans hp
    exact on_arc hn hJ hN hy ht hl hY hr (ha r hr)
  exact off_arc hn (by omega) (by omega) hj hl hg hu hp hs hN (not_exists.mp ho)

theorem quiet_of_mean (hx : 0 < x) (hj : 0 < J)
    (hl : 100 ≤ L) (hg : L = scale 2 x)
    (hu : L^64 ≤ P) (hp : L^16*J ≤ P) (hs : 3*P^3 < (2*x:ℕ)) (hN : P ≤ (2*x:ℕ))
    (hy : Y ≤ 2*x) (ht : 32*P*Y ≤ (2*x:ℕ)) (hY : 8*L^52 ≤ Y)
    (ha : ShortMean (2*x) Y L) : Quiet x J := by
  intro j _
  rw [← hg]
  refine (local_of_resonance (by omega : 0 < 2*x) hj hl hg hu hp hs hN hy ht hY
    (j:=j) (fun r hr => ha r (Nat.le_floor hr.1))).trans_eq ?_
  push_cast
  ring

lemma start_of_quiet (hh : 0 < H) (hj : 0 < J) (he : J ≤ x) (hq : Quiet x J)
    (hw : width x H ≤ J) : shortStart x ≤ H := by
  have ht : J ≤ quietWidth x := Nat.le_findGreatest (P:=Quiet x) he hq
  exact (widths_iff hh (hj.trans_le ht)).mp (hw.trans ht)

end TupleTransfer.MeanSquare
