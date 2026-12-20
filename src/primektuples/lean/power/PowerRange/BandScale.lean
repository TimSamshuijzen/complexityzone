import PowerRange.BandIsolation

/-! The resonant case uses a q-dependent sliding length. The test for
q ≤ G^12 has radius P/(qN), where G = c log N and P = √N/G^6. -/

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


def Prefixes (N : ℕ) (L G : ℝ) :=
  ∀ t ≤ N, ∀ q : ℕ, 0 < q → q ≤ radius L → ∀ a ∈ range q,
    |deviation t q a| ≤ √(N:ℝ)*G^2

theorem prefixes (hr : RootBound) :
    ∃ c : ℝ, 64 ≤ c ∧ ∀ᶠ N in atTop, Prefixes N ((log N)^2) (c*log N) := by
  obtain ⟨C,hC,hθ⟩ := hr.theta
  let c := max 64 C
  have hc : 64 ≤ c := le_max_left _ _
  have hc1 : 1 ≤ c := by linarith
  refine ⟨c,hc,?_⟩
  filter_upwards [ready,log_large 1] with N h hg
  have hl := zero_lt_one.trans_le hg
  intro t ht q hq hqr a _
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast h.pos
  have hq' := ((Nat.cast_le.mpr hqr).trans (radius_le _)).trans (h.below (by decide))
  have hs : √(N:ℝ)*log N + √(N:ℝ) ≤ √N*(c*log N)^2 := by
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (h.log_le.trans
      (pow_le_pow_left₀ hl.le (le_mul_of_one_le_left hl.le hc1) 2)) (Real.sqrt_nonneg _)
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
    have hh : C ≤ c^2 := (le_max_right _ _ : C ≤ c).trans (le_self_pow₀ hc1 (by decide))
    rw [mul_pow,mul_comm C,mul_assoc]
    gcongr
  rw [mul_zero,sub_zero,abs_of_nonneg (progressionTheta_nonneg _ _ _)]
  exact (small_class ht hq hq' (.inr ha)).trans
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hs)

-- The former uniform short-mean conclusion remains available.
theorem short_mean (hr : RootBound) :
    ∀ᶠ N in atTop, ShortMean N (window N ((log N)^2)) ((log N)^2) := by
  obtain ⟨c,hc,h⟩ := prefixes hr
  filter_upwards [ready,h,log_large 1,log_large (c^2)] with N h he hg hg'
  let L := (log N)^2
  have hl := zero_lt_one.trans_le h.one
  apply mean_of_prefixes h.pos h.one
  intro t ht q hq hqr a ha
  refine (he t ht q hq hqr a ha).trans ?_
  have hu : √(N:ℝ)*L^2 ≤ window N L/(4*L^20) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by ring_nf;exact le_rfl : _ ≤ 4*√N*L^22) h.lower
  refine le_trans ?_ hu
  unfold L
  rw [← pow_mul,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right hg' (sq_nonneg _)).trans
    (by rw [← pow_succ'];exact pow_le_pow_right₀ hg (by decide))

variable {G P : ℝ} {r : ℚ} {j : ℕ}

def arcSize (c : ℝ) (N : ℕ) := √(N:ℝ)/(c*log N)^6

private lemma slow_growth : ∀ᶠ G : ℝ in atTop, (log (G^12) + 1)^4 ≤ G := by
  have ht := (isLittleO_log_rpow_rpow_atTop (4:ℕ) (by norm_num : (0:ℝ) < 1)).def
    (by norm_num : (0:ℝ) < 1/14^4)
  filter_upwards [ht,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with G h hg hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, Real.rpow_one,
    abs_of_nonneg (by positivity),abs_of_nonneg hp.le] at h
  rw [Real.log_pow,Nat.cast_ofNat]
  refine le_trans (b:=(14*log G)^4) ?_ ?_
  · exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  rw [mul_pow];linarith only [h]

lemma planned {c : ℝ} (hc : 64 ≤ c) :
    ∀ᶠ N in atTop, Plan N ((log N)^2) (c*log N) (arcSize c N) := by
  have hc' : 0 < c := by linarith
  have ht : Tendsto (fun n : ℕ => c*log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc'
  filter_upwards [log_large (c^12), log_large (4*c),log_large (10^10),
    log_small 220 (c^220) (by positivity),ht.eventually slow_growth,
    eventually_gt_atTop 0] with N hl hb hg hs hslow hn
  have hp : 0 < log N := by linarith
  have ha : 64*log N ≤ c*log N := by gcongr
  have hu := pow_le_pow_left₀ (by positivity) ha 2
  refine ⟨hn,by linarith,by linarith,?_,by nlinarith,by nlinarith,?_,hslow,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hb hp.le]
  · have hh : c^12 ≤ (log N)^20 := hl.trans (le_self_pow₀ (by linarith) (by decide))
    rw [mul_pow,← pow_mul]
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)
  · rw [mul_pow];exact hs
  exact div_mul_cancel₀ _ (by positivity)

/-- At denominator q the usable sliding interval grows in proportion to q. -/
def span (N : ℕ) (G : ℝ) (q : ℕ) := ⌊(q:ℝ)*√N*G^6/32⌋₊

lemma span_bounds (a : Plan N L G P) (hq : (r.den:ℝ) ≤ G^12) :
    span N G r.den ≤ N ∧ 32*(P/r.den)*span N G r.den ≤ (N:ℝ) ∧
    64*((r.den:ℝ)*√N*G^2)*L^2 ≤ span N G r.den := by
  have hg := a.g
  have hp := a.p
  have hd : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hd' := zero_lt_one.trans_le hd
  have hu : (span N G r.den:ℝ) ≤ r.den*√N*G^6/32 := Nat.floor_le (by positivity)
  have he := Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  refine ⟨?_,?_,?_⟩
  · have hh : (r.den:ℝ)*G^6 ≤ √N :=
      (mul_le_mul_of_nonneg_right hq (by positivity)).trans (by rw [← pow_add];exact a.power (by decide))
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine hu.trans ((div_le_self (by positivity) (by norm_num)).trans ?_)
    linarith only [he,mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (N:ℝ))]
  · refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
    calc
      _ = (P*G^6)*√N := by field_simp
      _ = _ := by rw [a.height,he]
  have h1 : 64 ≤ (r.den:ℝ)*√N*G^6 := by
    refine le_trans (b:=G) (by linarith [a.big]) ?_
    exact (le_self_pow₀ a.one (by decide : 6 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hd a.n))
  have hh := pow_le_pow_left₀ (show 0 ≤ 4096*L by have := a.l;positivity) a.slack 2
  unfold span
  linarith only [Nat.lt_floor_add_one ((r.den:ℝ)*√N*G^6/32),h1,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (r.den:ℝ)*√N*G^2 by positivity)]

lemma block_bound (a : Plan N L G P) (h : Prefixes N L G)
    (hr : r.den ≤ radius L) (t Y : ℕ) :
    ‖Sliding.block (residual L) N Y r t‖ ≤ 4*((r.den:ℝ)*√N*G^2) := by
  have hg := a.g
  have hd : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have ht : ‖twist N Y t r‖ ≤ 2*((r.den:ℝ)*√N*G^2) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (g:=fun _ => 2*(√(N:ℝ)*G^2)) ?_).trans_eq ?_)
    · intro u hu
      rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,changeIn,two_mul]
      exact (abs_sub _ _).trans (add_le_add (h _ (min_le_left _ _) _ r.den_pos hr u hu)
        (h _ (min_le_left _ _) _ r.den_pos hr u hu))
    rw [sum_const,card_range,nsmul_eq_mul];ring
  have hv : L^48 ≤ √N := by
    refine (pow_le_pow_left₀ (zero_le_one.trans a.l) a.upper 48).trans ?_
    rw [← pow_mul];exact a.power (by decide)
  have hu : 4 ≤ (r.den:ℝ)*G^2 := by
    have hh : 4 ≤ G^2 := le_trans (by linarith [a.big] : 4 ≤ G) (le_self_pow₀ a.one (by decide))
    exact hh.trans (le_mul_of_one_le_left (by positivity) hd)
  refine (norm_le_norm_sub_add _ (twist N Y t r)).trans ?_
  linarith only [block_error hr N Y t,ht,hv,mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (N:ℝ))]

theorem resonant (a : Plan N L G P) (h : Prefixes N L G)
    (hw : G^12*J ≤ P) (hr : hits N J j G P r) :
    localEnergy (N+1) N J j (residual L) ≤ (N:ℝ)^2/(4*L^4) := by
  obtain ⟨hq,c,hc,hv⟩ := hr
  let Y := span N G r.den
  have hn := a.pos
  have hg := a.g
  have hp := a.p
  have hl := zero_lt_one.trans_le a.l
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨hy,ht,hY⟩ := span_bounds a hq
  have hpos : (0:ℝ) < Y := lt_of_lt_of_le (by positivity) hY
  have hJ : (J:ℝ) ≤ P/r.den := by
    rw [le_div_iff₀ hd,mul_comm]
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans hw
  have hJN : J ≤ N := by
    exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg J) (one_le_pow₀ a.one)).trans
      hw).trans a.top
  have hb (i : ℕ) (hi : i ∈ range J) : 16*|freq (N+1) (j+i)-(r:ℝ)| *Y ≤ 1 := by
    have hh : |freq (N+1) (j+i)-freq (N+1) (j+c)| ≤ P/r.den/N := by
      rw [grid_dist]
      have he := (gap_le hi hc).trans hJ
      unfold offset at he
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) (Nat.cast_le.mpr (Nat.le_succ N))
    have ha : |freq (N+1) (j+c)-(r:ℝ)| ≤ P/r.den/N := by
      rw [div_right_comm];exact (le_div_iff₀ hd).mpr hv
    have he := (abs_sub_le (freq (N+1) (j+i)) (freq (N+1) (j+c)) (r:ℝ)).trans
      (add_le_add hh ha)
    calc
      _ ≤ 16*(P/r.den/N + P/r.den/N)*Y := by gcongr
      _ = 32*(P/r.den)*Y/N := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr ht
  have hw' := gallagher (residual L) (Nat.succ_pos N) (by unfold Y;omega : N+Y ≤ 2*(N+1))
    (by omega : J ≤ N+1) hb
  have hq' : r.den ≤ radius L := by
    apply Nat.le_floor
    exact hq.trans a.contains
  have he (t : ℕ) : ‖Sliding.block (residual L) N Y r t‖^2 ≤ ((Y:ℝ)/(16*L^2))^2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((block_bound a h hq' t Y).trans ?_) _
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by ring_nf;exact le_rfl : _ ≤ 64*((r.den:ℝ)*√N*G^2)*L^2) hY
  have hs := sum_le_sum (s:=range (2*(N+1))) (fun t _ => he t)
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  have hc' : ((2*(N+1):ℕ):ℝ) ≤ 4*N := by exact_mod_cast (show 2*(N+1) ≤ 4*N by omega)
  apply (mul_le_mul_iff_right₀ (show 0 < ((Y:ℝ)/2)^2 by positivity)).mp
  refine hw'.trans ((mul_le_mul hc' (hs.trans (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)))
    (by positivity) (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem bands (a : Plan N L G P) (hj : 0 < J) (hw : 8*(J:ℝ)*G^18 ≤ √N)
    (h : Prefixes N L G) (j : ℕ) :
    localEnergy (N+1) N J j (residual L) ≤ (N:ℝ)^2/(4*L^4) := by
  have hg := a.g
  have hw' : G^12*J ≤ P := by
    apply (mul_le_mul_iff_left₀ (show 0 < G^6 by positivity)).mp
    rw [a.height]
    linarith only [hw,Real.sqrt_nonneg (N:ℝ)]
  by_cases he : ∃ r, hits N J j G P r
  · obtain ⟨r,hr⟩ := he
    exact resonant a h hw' hr
  have hu : G^64 ≤ P := by
    apply (mul_le_mul_iff_left₀ (show 0 < G^6 by positivity)).mp
    rw [a.height,← pow_add];exact a.power (by decide)
  exact far_energy a ⟨a.pos,hj,a.big,a.logs,hu,hw',hw,a.growth,a.top,not_exists.mp he⟩

end RootBands

def blockThreshold (c : ℝ) (x : ℕ) : ℝ := √((2*x:ℕ):ℝ) * (c*log (2*x:ℕ))^18

def iteratedThreshold (x : ℕ) : ℝ :=
  √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^18 * log (log (2*x:ℕ))

def sharpThreshold (x : ℕ) : ℝ := √((2*x:ℕ):ℝ) * (16*log (2*x:ℕ))^20

def rootThreshold (x : ℕ) : ℝ := √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^80

namespace RootBands
set_option linter.unusedSectionVars false
variable [Fact RootBound]
variable {x H : ℕ}

lemma width_le {c : ℝ} (hx : 2 ≤ x) (h : Plan (2*x) (scale 2 x) (c*log (2*x:ℕ)) (arcSize c (2*x)))
    (hh : blockThreshold c x ≤ H) :
    8*(width x H:ℝ)*(c*log (2*x:ℕ))^18 ≤ √((2*x:ℕ):ℝ) := by
  let N := 2*x
  let G := c*log N
  let W := (↑(width x H - 1:ℕ):ℝ)
  have hn : (0:ℝ) < N := by
    unfold N
    have : 0 < x := by omega
    positivity
  have hM : ((2*x+1:ℕ):ℝ) ≤ 5/4*(N:ℝ) := by
    have hu : (4:ℝ) ≤ N := by exact_mod_cast (show 4 ≤ 2*x by omega)
    rw [Nat.cast_add,Nat.cast_one]
    change (N:ℝ) + 1 ≤ _
    linarith
  have hw : (16:ℝ)*W*H ≤ ((2*x+1:ℕ):ℝ) := by
    unfold W;exact_mod_cast width_ok x H
  have hw' : 0 ≤ W := by unfold W;positivity
  have ht := (mul_le_mul_of_nonneg_left hh (show 0 ≤ 16*W by positivity)).trans (hw.trans hM)
  change 16*W*(√(N:ℝ)*G^18) ≤ _ at ht
  have hb : 16*W*G^18 ≤ 5/4*√N := by
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hn)).mp
    rw [mul_assoc (5/4:ℝ),Real.mul_self_sqrt hn.le]
    linarith only [ht]
  have hg : 10^10 ≤ G := h.big
  have ha : 64*G^18 ≤ √N := by
    refine le_trans ?_ (h.power (k:=19) (by decide))
    change 64*G^18 ≤ G^19
    rw [pow_succ' G 18]
    have : 0 < G := by linarith
    gcongr;linarith
  have h1 : (width x H:ℝ) = W + 1 := by
    unfold W
    rw [Nat.cast_sub (show 1 ≤ width x H from Nat.succ_pos _),Nat.cast_one,sub_add_cancel]
  rw [h1]
  change 8*(W+1)*G^18 ≤ √N
  linarith only [hb,ha,Real.sqrt_nonneg (N:ℝ)]

lemma block_start (hr : RootBound) :
    ∃ c : ℝ, 64 ≤ c ∧ ∀ᶠ x in atTop, ∀ H : ℕ, blockThreshold c x ≤ H → shortStart x ≤ H := by
  obtain ⟨c,hc,hpre⟩ := prefixes hr
  refine ⟨c,hc,?_⟩
  filter_upwards [double_limit.eventually (planned hc),double_limit.eventually hpre,
    eventually_ge_atTop 2] with x h hm hx
  intro H hh
  have hg : 0 < c*log (2*x:ℕ) := h.g
  have hx' : 0 < x := by omega
  have hp : 0 < H := by
    have he : 0 < blockThreshold c x := by unfold blockThreshold;positivity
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

lemma block_le_iterated (c : ℝ) : ∀ᶠ x : ℕ in atTop, blockThreshold c x ≤ iteratedThreshold x := by
  have ht : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [double_limit.eventually (ht.eventually_ge_atTop (c^18))] with x hx
  have hg := Real.log_natCast_nonneg (2*x)
  unfold blockThreshold iteratedThreshold
  rw [mul_pow,mul_comm (c^18),← mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

lemma iterated_le_log19 : ∀ᶠ x in atTop,
    iteratedThreshold x ≤ √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^19 := by
  filter_upwards [double_limit.eventually (log_large 1)] with x hx
  have hg := zero_lt_one.trans_le hx
  unfold iteratedThreshold
  rw [mul_assoc, pow_succ _ 18]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.log_le_self hg.le) (by positivity)) (by positivity)

lemma log19_le_sharp : ∀ᶠ x in atTop,
    √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^19 ≤ sharpThreshold x := by
  filter_upwards [double_limit.eventually (log_large 1)] with x hx
  unfold sharpThreshold
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hx (by decide : 19 ≤ 20)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))) (by positivity)

lemma iterated_le_sharp : ∀ᶠ x in atTop, iteratedThreshold x ≤ sharpThreshold x := by
  filter_upwards [iterated_le_log19,log19_le_sharp] with x h₁ h₂
  exact h₁.trans h₂

lemma sharp_start (hr : RootBound) :
    ∀ᶠ x in atTop, ∀ H : ℕ, sharpThreshold x ≤ H → shortStart x ≤ H := by
  obtain ⟨c,_,hb⟩ := block_start hr
  filter_upwards [hb,block_le_iterated c,iterated_le_sharp] with x hs ht hu
  exact fun H hh => hs H (ht.trans (hu.trans hh))

lemma sharp_le_log21 : ∀ᶠ x in atTop,
    sharpThreshold x ≤ √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^21 := by
  filter_upwards [double_limit.eventually (log_large (16^20))] with x hx
  have hg : 0 ≤ log (2*x:ℕ) := Real.log_natCast_nonneg _
  unfold sharpThreshold
  rw [mul_pow,pow_succ' _ 20]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)

lemma sharp_le_root : ∀ᶠ x in atTop, sharpThreshold x ≤ rootThreshold x := by
  filter_upwards [sharp_le_log21,double_limit.eventually (log_large 1)] with x he hx
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 21 ≤ 80)) (by positivity))

lemma start (hr : RootBound) :
    ∀ᶠ x in atTop, ∀ H : ℕ, rootThreshold x ≤ H → shortStart x ≤ H := by
  filter_upwards [sharp_start hr,sharp_le_root] with x hs ht
  exact fun H hh => hs H (ht.trans hh)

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
