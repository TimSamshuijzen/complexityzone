import PowerRange.BandVaughan

/-! The resonant case only needs prefixes up to the square-root error.
Here L = log² N, the arc radius is P/N and the sliding length is Y. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing
set_option linter.unusedSectionVars false
variable [Fact RootBound]

open Sliding Chen.BombieriVinogradov

variable {N J x H : ℕ} {L : ℝ}

def window (N : ℕ) (L : ℝ) := ⌊√(N:ℝ)*L^23⌋₊

structure Scale (N : ℕ) (L : ℝ) : Prop where
  large : 10^10 ≤ L
  growth : L^88 ≤ √N
  log_le : log N + 1 ≤ L
  pos : 0 < N

lemma Scale.one (h : Scale N L) : 1 ≤ L := by linarith [h.large]

lemma Scale.below (h : Scale N L) {k : ℕ} (hk : k ≤ 88) :
    L^k ≤ √N := (pow_le_pow_right₀ h.one hk).trans h.growth

lemma Scale.lower (h : Scale N L) : 4*√N*L^22 ≤ window N L := by
  have hl := zero_lt_one.trans_le h.one
  have hh : 1 ≤ √(N:ℝ)*L^22 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by exact_mod_cast h.pos))
      (one_le_pow₀ h.one)
  have ht := Nat.lt_floor_add_one (√(N:ℝ)*L^23)
  unfold window
  linarith only [ht,hh,le_mul_of_one_le_right (show 0 ≤ √(N:ℝ)*L^22 by positivity)
    (show 1 ≤ L-4 by linarith [h.large])]

lemma Scale.length (h : Scale N L) :
    window N L ≤ N ∧ 32*(√N/L^24)*window N L ≤ (N:ℝ) ∧ 8*L^52 ≤ window N L := by
  have hl := zero_lt_one.trans_le h.one
  have hu : (window N L:ℝ) ≤ √N*L^23 := Nat.floor_le (by positivity)
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast hu.trans ((mul_le_mul_of_nonneg_left (h.below (k:=23) (by decide))
      (Real.sqrt_nonneg _)).trans_eq hs)
  · refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    have hh := mul_le_mul_of_nonneg_left (show 32 ≤ L by linarith [h.large])
      (Nat.cast_nonneg (α:=ℝ) N)
    field_simp
    nlinarith only [hh,hs]
  refine le_trans ?_ h.lower
  have hh : 2*L^30 ≤ √N :=
    (show 2*L^30 ≤ L^31 by rw [pow_succ' L 30];gcongr;linarith [h.large]).trans (h.below (by decide))
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ L^22 by positivity)]

lemma ready : ∀ᶠ N in atTop, Scale N ((log N)^2) := by
  filter_upwards [log_large (10^10), log_small 176 1 (by norm_num),
    eventually_gt_atTop 0] with N hl hs hn
  refine ⟨by nlinarith,?_,by nlinarith,hn⟩
  rw [← pow_mul]
  simpa using hs

private lemma small_class {q t a : ℕ} (ht : t ≤ N)
    (hq : 0 < q) (hu : (q:ℝ) ≤ √N) (he : (t:ℝ) ≤ √N ∨ ¬a.Coprime q) :
    progressionTheta t q a ≤ √(N:ℝ)*log N := by
  let s := (Icc 1 t).filter fun n => n.Prime ∧ n ≡ a [MOD q]
  have hs : s ⊆ Icc 1 ⌊√(N:ℝ)⌋₊ := by
    intro i hi
    obtain ⟨hi,hp,hm⟩ := mem_filter.mp hi
    refine mem_Icc.mpr ⟨(mem_Icc.mp hi).1,Nat.le_floor ?_⟩
    rcases he with he | he
    · exact (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans he
    have hd : i ∣ q := (not_not.mp ∘ (not_congr hp.coprime_iff_not_dvd).mp) (by
      rwa [Nat.coprime_iff_gcd_eq_one,hm.gcd_eq,← Nat.coprime_iff_gcd_eq_one])
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hq hd)).trans hu
  have hc : (#s:ℝ) ≤ √(N:ℝ) :=
    (Nat.cast_le.mpr (show #s ≤ ⌊√(N:ℝ)⌋₊ by simpa using card_le_card hs)).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
  rw [progressionTheta,← sum_filter]
  refine (sum_le_sum (s:=s) (g:=fun _ => log N) ?_).trans ?_
  · intro i hi
    have hi' := mem_Icc.mp (mem_filter.mp hi).1
    exact log_le_log (by exact_mod_cast hi'.1 : (0:ℝ) < i) (by exact_mod_cast hi'.2.trans ht)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg N)

theorem short_mean (hr : RootBound) :
    ∀ᶠ N in atTop, ShortMean N (window N ((log N)^2)) ((log N)^2) := by
  obtain ⟨C,hC,hθ⟩ := hr.theta
  filter_upwards [ready,log_large C,log_large 1] with N h hc hg
  let L := (log N)^2
  have hl := zero_lt_one.trans_le h.one
  have hu : √(N:ℝ)*L^2 ≤ window N L/(4*L^20) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by ring_nf;exact le_rfl : _ ≤ 4*√N*L^22) h.lower
  apply mean_of_prefixes h.pos h.one
  intro t ht q hq hqr a _
  refine le_trans ?_ hu
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast h.pos
  have hq' := ((Nat.cast_le.mpr hqr).trans (radius_le _)).trans (h.below (by decide))
  have hs : √(N:ℝ)*log N + √(N:ℝ) ≤ √N*L^2 := by
    have hh := h.log_le.trans (le_self_pow₀ h.one (by decide : 2 ≠ 0))
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
  rw [deviation,rate_eq hq]
  split_ifs with ha
  · rw [← mul_div_assoc,mul_one]
    rcases le_or_gt (t:ℝ) √(N:ℝ) with he|he
    · have h2 := (div_le_self (Nat.cast_nonneg t)
        (show (1:ℝ) ≤ q.totient by exact_mod_cast Nat.totient_pos.mpr hq)).trans he
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (progressionTheta_nonneg _ _ _),abs_of_nonneg (by positivity)]
      exact (add_le_add (small_class ht hq hq' (.inl he)) h2).trans hs
    have ht' : 2 ≤ t := by
      have hh : 1 < t := by exact_mod_cast (Real.one_le_sqrt.mpr h1).trans_lt he
      omega
    have hqn : q ≤ N := by exact_mod_cast hq'.trans (Real.sqrt_le_self_iff.mpr (.inr h1))
    refine (hθ N hg t q a ht' ht hq hqn ha).trans ?_
    have hc' : C ≤ L := hc.trans (le_self_pow₀ hg (by decide))
    rw [mul_comm C,sq L,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by positivity)) hl.le
  rw [mul_zero,sub_zero,abs_of_nonneg (progressionTheta_nonneg _ _ _)]
  exact (small_class ht hq hq' (.inr ha)).trans
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hs)

theorem bands (h : Scale N L) (hj : 0 < J) (hw : L^40*J ≤ √N)
    (hm : ShortMean N (window N L) L) (j : ℕ) :
    localEnergy (N+1) N J j (residual L) ≤ (N:ℝ)^2/(4*L^4) := by
  let P := √N/L^24
  have hl := zero_lt_one.trans_le h.one
  have hu : L^64 ≤ P := by
    unfold P
    rw [le_div_iff₀ (by positivity)]
    rw [← pow_add];exact h.growth
  have hp : L^16*J ≤ P := by
    apply (le_div_iff₀ (by positivity : 0 < L^24)).mpr
    linarith only [hw]
  have hr : 8*(J:ℝ)*L^32 ≤ √N := by
    have hh : 8 ≤ L^8 := le_trans (by linarith [h.large] : 8 ≤ L) (le_self_pow₀ h.one (by decide))
    linarith only [hw,mul_le_mul_of_nonneg_right hh (show 0 ≤ (J:ℝ)*L^32 by positivity)]
  have hn : P ≤ N := (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ h.one)).trans
    (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast h.pos)))
  by_cases ho : ∃ r, near (N+1) N J j (L^16) P r
  · obtain ⟨r,ha⟩ := ho
    obtain ⟨hy,ht,hY⟩ := h.length
    have hJ := (le_mul_of_one_le_left (Nat.cast_nonneg J) (one_le_pow₀ h.one)).trans hp
    exact on_arc h.pos hJ hn hy ht (by linarith [h.large]) hY ha (hm r (Nat.le_floor ha.1))
  exact far_energy (N:=N) (J:=J) (j:=j) (P:=P)
    ⟨h.pos,hj,h.large,h.log_le,hu,hp,hr,hn,not_exists.mp ho⟩

end RootBands

def rootThreshold (x : ℕ) : ℝ := √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^80

namespace RootBands
set_option linter.unusedSectionVars false
variable [Fact RootBound]
variable {x H : ℕ}

lemma width_le (hx : 0 < x) (h : Scale (2*x) (scale 2 x))
    (hh : rootThreshold x ≤ H) : (scale 2 x)^40*width x H ≤ √((2*x:ℕ):ℝ) := by
  let L := scale 2 x
  let N := 2*x
  have hl := zero_lt_one.trans_le h.one
  have hn : (0:ℝ) < N := by unfold N;positivity
  have hM : ((2*x+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by
    unfold N;exact_mod_cast (show 2*x+1 ≤ 2*(2*x) by omega)
  have he : √(N:ℝ)*L^40 ≤ H := by
    unfold L scale N
    rw [← pow_mul];exact hh
  have hw : (16:ℝ)*((↑(width x H - 1:ℕ)):ℝ)*H ≤ ((2*x+1:ℕ):ℝ) := by
    exact_mod_cast width_ok x H
  have ht := (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (16:ℝ)*((↑(width x H - 1:ℕ)):ℝ))).trans (hw.trans hM)
  rw [Nat.cast_sub (show 1 ≤ width x H from Nat.succ_pos _),Nat.cast_one] at ht
  have ha : 2*L^40 ≤ √N := by
    refine le_trans ?_ (h.below (k:=41) (by decide))
    change 2*L^40 ≤ L^41
    rw [pow_succ' L 40]
    gcongr;exact le_trans (by norm_num : (2:ℝ) ≤ 10^10) h.large
  have hb : 8*L^40*(width x H-1:ℝ) ≤ √N := by
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hn)).mp
    rw [Real.mul_self_sqrt hn.le]
    linarith only [ht]
  change L^40*width x H ≤ √N
  linarith only [hb,ha,Real.sqrt_nonneg (N:ℝ)]

lemma start (hr : RootBound) :
    ∀ᶠ x in atTop, ∀ H : ℕ, rootThreshold x ≤ H → shortStart x ≤ H := by
  filter_upwards [double_limit.eventually ready,double_limit.eventually (short_mean hr),
    eventually_gt_atTop 0] with x h hm hx
  intro H hh
  have hl : 0 < scale 2 x := zero_lt_one.trans_le h.one
  have hp : 0 < H := by
    have he : 0 < rootThreshold x := by
      unfold rootThreshold
      rw [show 80 = 2*40 by decide,pow_mul]
      change 0 < √((2*x:ℕ):ℝ)*(scale 2 x)^40
      positivity
    exact_mod_cast he.trans_le hh
  have he : width x H ≤ x := by
    rw [width,← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul (by positivity)]
    have := Nat.mul_le_mul_left x (show 16 ≤ 16*H by omega)
    omega
  apply start_of_quiet hp (Nat.succ_pos _) he _ le_rfl
  intro j _
  refine (bands h (Nat.succ_pos _) (width_le hx h hh) hm j).trans_eq ?_
  unfold scale
  push_cast
  ring

lemma threshold_le_power {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, rootThreshold x ≤ (x:ℝ)^(1/2+ε:ℝ) := by
  let δ := min ε (1/2)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop, 2*(log n)^80 ≤ (n:ℝ)^δ := by
    have ht := (isLittleO_log_rpow_rpow_atTop (80:ℕ) hd).def (by norm_num : (0:ℝ) < 1/2)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ht] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs,Real.rpow_natCast,abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at hn
    linarith
  filter_upwards [double_limit.eventually hsmall,eventually_gt_atTop 0] with x hh hx
  let N := 2*x
  have hd' : 1/2 + δ ≤ 1 := by linarith [show δ ≤ 1/2 from min_le_right _ _]
  have hu : (2:ℝ)^(1/2+δ:ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hd'
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  calc
    _ = √(N:ℝ) * (2*(log N)^80) := by unfold rootThreshold N;ring
    _ ≤ √(N:ℝ) * (N:ℝ)^δ := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (N:ℝ)^(1/2+δ:ℝ) := by rw [Real.sqrt_eq_rpow,Real.rpow_add (by unfold N;positivity)]
    _ ≤ 2*(x:ℝ)^(1/2+ε:ℝ) := by
      unfold N
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul hu (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
        (add_le_add_right (min_le_left _ _) _)) (by positivity) (by norm_num)

end RootBands
end TupleTransfer.MeanSquare
