import MeanSquare.Short
import MeanSquare.Rate

/-!
# Short gap windows

Choose the number of neighboring frequencies from the length H, then
bound their centered sum. The implication from the band estimate has no
lower restriction on H. The unconditional estimate below pays the full
length loss and uses a higher log power to cover it.
-/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def width (x H : ℕ) := (2*x+1)/(16*H) + 1

/-- Only one local Fourier statistic of the prime weights is required. -/
def BandBound (x H : ℕ) (L : ℝ) : Prop :=
  let M := 2*x+1
  let J := width x H
  power M (band J (centered M x weight (residual L))) ≤
    (J:ℝ)^2 * M * (H*(x*(8000/L))^2)

def saving (L : ℝ) := (16002 + cap)/L

variable {x H : ℕ} {L : ℝ}

lemma width_ok (x H : ℕ) : 16*(width x H-1)*H ≤ 2*x+1 := by
  unfold width
  rw [Nat.add_sub_cancel,mul_right_comm,mul_comm]
  exact Nat.div_mul_le_self _ _

lemma band_to_residual (hh : H ≤ x) (hp : 0 < L) (hb : BandBound x H L) :
    RMS H (corr x weight (residual L)) (x*(16000/L)) := by
  let J := width x H
  let M := 2*x+1
  have hj : 0 < J := Nat.succ_pos _
  have hm : 0 < M := Nat.succ_pos _
  have hc := (short_bessel weight (residual L) (by omega : 2*x < 2*x+1) hh (width_ok x H)).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))
  refine ⟨by positivity,?_⟩
  apply (mul_le_mul_iff_right₀ (show 0 < (J:ℝ)^2*M by positivity)).mp
  exact hc.trans_eq (by change 4*((J:ℝ)^2*M*(H*(x*(8000/L))^2)) = _; ring)

/-- A finite sufficient condition even for windows shorter than the
unconditional range. The two inputs are periodic tests and band power. -/
theorem weighted_of_band (hx : 0 < x) (hh : H ≤ x) (hl : 1 ≤ L)
    (ht : AccurateAt (2*x) L) (hb : BandBound x H L) :
    RMS H (fun h => weighted x h - series h) (saving L) := by
  have hp : 0 < L := by linarith
  have h := mean_from_residual hx ht hp (band_to_residual hh hp hb)
  have he := h.sub (series_tail H (radius L))
  simp only [sub_sub_sub_cancel_right] at he
  refine he.weaken ?_
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp
    (le_self_pow₀ hl (by decide : 68 ≠ 0))
  have h2 := (tail_rate_at hp).trans
    (div_le_div_of_nonneg_left cap_pos.le hp (le_self_pow₀ hl (by decide : 4 ≠ 0)))
  unfold saving
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

lemma band_from_uniform (hx : 0 < x) (hg : log x ≤ L) (hp : 0 < L)
    (hu : ∀ α, ‖ft (residual L) (2*x) α‖ ≤ 4000*((↑(2*x:ℕ):ℝ)/L^4))
    (hsize : (x:ℝ) ≤ H*L^4) : BandBound x H L := by
  let J := width x H
  let M := 2*x+1
  let A := spectrum M x weight (residual L)
  have hw : energy x weight ≤ (x:ℝ)*L^2 :=
    (RMS.of_abs (x:=x) (f:=weight) hp.le fun i hi => by
      rw [abs_of_nonneg (weight_nonneg _)]
      exact (weight_le (mem_Icc.mp hi).2 hx).trans hg).le
  have he := cancellation_bound weight (residual L) (by omega : 2*x < 2*x+1) hu J
  have ht := variation_nonneg M J A
  have hd : 0 ≤ (J:ℝ)^2*M*corr x weight (residual L) 0 ^ 2 := by positivity
  apply ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right hd) |>.trans he).trans
  change (J:ℝ)^2*M*(4000*((↑(2*x:ℕ):ℝ)/L^4))^2*energy x weight ≤
    (J:ℝ)^2*M*(H*(x*(8000/L))^2)
  rw [mul_assoc ((J:ℝ)^2*M)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (4000*((↑(2*x:ℕ):ℝ)/L^4))^2 * ((x:ℝ)*L^2) := by gcongr
    _ = (x:ℝ)*(x*(8000/L))^2/L^4 := by push_cast; field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),mul_right_comm (H:ℝ)]
      gcongr

def scale (k x : ℕ) := (log (2*x:ℕ))^k

theorem band_power (k : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, (x:ℝ) ≤ H*(scale k x)^4 → BandBound x H (scale k x) := by
  filter_upwards [double_limit.eventually (uniform_fourier_power k hk),log_large 1,
    eventually_gt_atTop 0] with x hu hl hx
  have hg : log x ≤ log (2*x:ℕ) := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have ha := hg.trans (le_self_pow₀ (hl.trans hg) hk.ne')
  exact fun H h => band_from_uniform hx ha (zero_lt_one.trans_le (hl.trans ha)) hu h

/-- A saving of any fixed logarithmic order for the two prime log weights. -/
theorem weighted_power (k : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, H ≤ x → (x:ℝ) ≤ H*(scale k x)^4 →
      RMS H (fun h => weighted x h - series h) (saving (scale k x)) := by
  filter_upwards [band_power k hk,double_limit.eventually (accurate_power k),
    double_limit.eventually (log_large 1),eventually_gt_atTop 0] with x hb ht hl hx
  intro H hh hH
  exact weighted_of_band hx hh (one_le_pow₀ hl) ht (hb H hH)

end TupleTransfer.MeanSquare
