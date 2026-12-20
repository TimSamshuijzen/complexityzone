import PowerRange.BandSwitch
import PowerRange.Complement

/-! The threshold for testing small denominators is G^12. Transferring
the signed difference of the Type I blocks down to G^11 gives
an extra power of G on that transition. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing

open scoped ArithmeticFunction.Moebius

variable {N J j D m i U V : ℕ} {G P : ℝ}

def splitAt (G : ℝ) := ⌊G^12⌋₊

lemma split_le {G : ℝ} (_hg : 0 ≤ G) : (splitAt G:ℝ) ≤ G^12 := Nat.floor_le (by positivity)

-- Logarithmic block count adapted from Vaughan/ExponentialSums.
-- Copyright (c) 2026 Abdulrahman Diaa, Apache 2.0. See ../SOURCES.md.
private lemma count (U D : ℕ) (hd : D ≤ N) (hl : log N + 1 ≤ G) :
    (↑(#(Icc (Nat.log 2 (U+1)) (Nat.log 2 D))):ℝ) ≤ 2*G := by
  have ha : (Nat.log 2 N : ℝ) ≤ log N / log 2 := by
    simpa only [← Real.log_div_log,Nat.cast_ofNat] using Real.natLog_le_logb N 2
  have hb : log N / log 2 ≤ 2 * log N := by
    rw [div_le_iff₀ (by linarith [Real.log_two_gt_d9])]
    nlinarith [Real.log_two_gt_d9, Real.log_natCast_nonneg N]
  have hc := Nat.log_mono_right (b:=2) hd
  refine (Nat.cast_le.mpr (show #(Icc (Nat.log 2 (U+1)) (Nat.log 2 D)) ≤
    Nat.log 2 N + 1 by rw [Nat.card_Icc];omega)).trans ?_
  push_cast
  linarith

private theorem grouped {Z : ℝ} (hz : 1 ≤ Z) (hz' : Z ≤ G^12)
    (h : Far N J j G P) (hu : (D:ℝ) ≤ G^6*√N)
    (V : ℕ) {a b : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : Moment D A a) (hb : Moment N B b) :
    ∑ i ∈ range J, ‖bilinear N j V (Ioc (⌊Z⌋₊) D) a b i‖^2 ≤
      (2*(log D+1))^2*((A*B)*(2000000*(N:ℝ)^2/Z)) := by
  let U := ⌊Z⌋₊
  let s := Icc (Nat.log 2 (U+1)) (Nat.log 2 D)
  let f := fun t => bilinear N j V (dyadicBlock U D t) a b
  have hl := h.positive
  have hc : (#s:ℝ) ≤ 2*(log D+1) := count U D le_rfl le_rfl
  have hz0 := zero_lt_one.trans_le hz
  have hD := Real.log_natCast_nonneg D
  have hf (t) : ∑ i ∈ range J, ‖f t i‖^2 ≤ (A*B)*(2000000*(N:ℝ)^2/Z) := by
    rcases (dyadicBlock U D t).eq_empty_or_nonempty with ht|⟨m,hm⟩
    · simp [f,bilinear,ht];positivity
    let R := min D (2^(t+1)-1)
    have hR : Z ≤ R := (Nat.lt_floor_add_one Z).le.trans (by
      have hh : U < R := lt_of_le_of_lt (le_max_left _ _) (mem_Ioc.mp hm).1 |>.trans_le
        (mem_Ioc.mp hm).2
      exact_mod_cast hh)
    have hu' := (Nat.cast_le.mpr (show R ≤ D from min_le_left _ _)).trans hu
    have hs (n) (hn : n ∈ dyadicBlock U D t) : n ∈ Ioc 0 R ∧ R ≤ 2*n := by
      obtain ⟨hl',hr⟩ := mem_Ioc.mp hn
      unfold R
      rw [pow_succ] at hr ⊢
      rw [mem_Ioc];omega
    have hh := sum_le_sum_of_subset_of_nonneg
      (show dyadicBlock U D t ⊆ Ioc 0 R from fun _ hn => (hs _ hn).1)
      (fun m _ _ => sq_nonneg (a m))
    exact block h hz hz' hR hu' hs V hA hB (hh.trans (ha R (min_le_left _ _))) hb
  have he (i) : bilinear N j V (Ioc U D) a b i = ∑ t ∈ s, f t i :=
    sum_Ioc_eq_sum_dyadic U D (fun m => a m • inner N j V b (m,i))
  change ∑ i ∈ range J, ‖bilinear N j V (Ioc U D) a b i‖^2 ≤ _
  simp_rw [he]
  have hi (i) : ‖∑ t ∈ s, f t i‖^2 ≤ (2*(log D+1)) * ∑ t ∈ s, ‖f t i‖^2 := by
    have hh := cauchy s (fun _ => 1) (fun t => f t i)
    simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [← mul_sum,sum_comm]
  have hh := sum_le_sum (s:=s) (fun t _ => hf t)
  rw [sum_const,nsmul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hc
    (by positivity))) (by positivity)).trans_eq ?_
  ring

theorem long (h : Far N J j G P) (hd : D ≤ N) (hu : (D:ℝ) ≤ G^6*√N)
    (V : ℕ) {a b : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hab : A*B ≤ 128*G^2) (ha : Moment D A a) (hb : Moment N B b) :
    ∑ i ∈ range J, ‖bilinear N j V (Ioc (splitAt G) D) a b i‖^2 ≤
      1024000000*(N:ℝ)^2/G^8 := by
  have hl := h.positive
  have he : log D + 1 ≤ G := by
    rcases D.eq_zero_or_pos with he|he
    · simpa [he] using h.one
    linarith [Real.log_le_log (Nat.cast_pos.mpr he) (Nat.cast_le.mpr hd : (D:ℝ) ≤ N),h.logs]
  have hD := Real.log_natCast_nonneg D
  refine (grouped (one_le_pow₀ h.one) le_rfl h hu V hA hB ha hb).trans ?_
  calc
    _ ≤ (2*G)^2*((128*G^2)*(2000000*(N:ℝ)^2/G^12)) := by gcongr
    _ = _ := by field_simp;ring

lemma Far.p (h : Far N J j G P) : 0 < P :=
  lt_of_lt_of_le (pow_pos h.positive _) h.size

lemma Far.log (h : Far N J j G P) (hm : 0 < m) (hm' : m ≤ N) :
    Real.log m ≤ G := by
  linarith [h.logs,Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hm' : (m:ℝ) ≤ N)]

lemma Far.distant (h : Far N J j G P) (hi : i ∈ range J)
    (hm : 0 < m) (hu : m ≤ splitAt G) :
    P/N < ‖((freq (N+1) (j+i)*m:ℝ) : UnitAddCircle)‖ := by
  let α := freq (N+1) (j+i)
  have hp := h.p
  have hn := h.pos
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have hb : P/N < ‖((α*m:ℝ) : UnitAddCircle)‖ := by
    rw [UnitAddCircle.norm_eq]
    by_contra! hh
    let z := round (α*m)
    let r := (z:ℚ)/m
    have hd : r.den ≤ m := by
      apply Nat.le_of_dvd hm
      have hv := Rat.den_dvd z m
      rw [Rat.divInt_eq_div] at hv
      change ((z:ℚ)/m).den ∣ m
      push_cast at hv
      exact_mod_cast hv
    refine h.away r ⟨(Nat.cast_le.mpr (hd.trans hu)).trans (split_le h.positive.le),i,hi,?_⟩
    change |α - (r:ℝ)| * r.den ≤ _
    have he : α - (r:ℝ) = (α*m-z)/m := by unfold r;push_cast;field_simp
    rw [he,abs_div,abs_of_pos hpos]
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)) ?_
    rw [div_mul_cancel₀ _ hpos.ne']
    exact hh
  exact hb

private lemma short_sum (h : Far N J j G P) (hi : i ∈ range J)
    (hm : 0 < m) (hu : m ≤ splitAt G) (t : ℕ) :
    ‖∑ k ∈ Ioc 0 t, phase (freq (N+1) (j+i)) (m*k)‖ ≤ N/P := by
  let α := freq (N+1) (j+i)
  have hp := h.p
  have hn := h.pos
  have hb := h.distant hi hm hu
  have hh : 0 < ‖((α*m:ℝ) : UnitAddCircle)‖ := lt_trans (by positivity) hb
  simp only [phase,Nat.cast_mul,← mul_assoc]
  refine (norm_sum_Ioc_fourierChar_le_minInvDist 0 t (α*m)).trans
    ((minInvDist_le_inv (norm_pos_iff.mp hh)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) hp]
  rw [div_lt_iff₀ (by positivity)] at hb
  linarith [mul_pos hh (Nat.cast_pos.mpr hn)]

lemma combine {f g : ℕ → ℂ} {A B : ℝ} (hf : Energy J f ≤ A) (hg : Energy J g ≤ B) :
    Energy J (fun i => f i + g i) ≤ 2*(A+B) := by
  refine le_trans (b:=2*(Energy J f + Energy J g)) ?_ (by gcongr)
  unfold Energy
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

lemma tiny (h : Far N J j G P) {f : ℕ → ℂ}
    (hf : ∀ i ∈ range J, ‖f i‖ ≤ 4*G^20*(N/P)) :
    Energy J f ≤ 16*(N:ℝ)^2/G^8 := by
  have hl := h.positive
  have hp := h.p
  refine (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hu : G^36 ≤ P := (pow_le_pow_right₀ h.one (by decide : 36 ≤ 64)).trans h.size
  have hh := mul_le_mul h.width hu (by positivity) hp.le
  field_simp
  nlinarith only [hh]

def IsShort (N J j : ℕ) (G P : ℝ) (b : ℕ → ℝ) :=
  ∀ i ∈ range J, ∀ m ∈ Ioc 0 (splitAt G),
    ‖inner N j 0 b (m,i)‖ ≤ 2*G*(N/P)

lemma typeI (h : Far N J j G P) (hd : D ≤ N) (hu : (D:ℝ) ≤ G^6*√N)
    (hu' : splitAt G ≤ D) {a b : ℕ → ℝ} {C B : ℝ}
    (hc : C ≤ G) (hB : 0 ≤ B) (hab : C^2*B ≤ 128*G^2)
    (ha : ∀ n ∈ Ioc 0 D, |a n| ≤ C) (hb : Moment N B b) (hs : IsShort N J j G P b) :
    Energy J (bilinear N j 0 (Ioc 0 D) a b) ≤ 2*(16*(N:ℝ)^2/G^8 + 1024000000*(N:ℝ)^2/G^8) := by
  have hl := h.positive
  have hp := h.p
  have hf : Energy J (bilinear N j 0 (Ioc 0 (splitAt G)) a b) ≤ 16*(N:ℝ)^2/G^8 := by
    apply tiny h
    intro i hi
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => G*(2*G*(N/P))) ?_).trans ?_)
    · intro m hm
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ((ha m (Ioc_subset_Ioc_right hu' hm)).trans hc) (hs i hi m hm)
        (norm_nonneg _) hl.le
    rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (split_le h.positive.le) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide : 14 ≤ 20))
      (show 0 ≤ (N:ℝ)/P by positivity),show 0 ≤ G^20*(N/P) by positivity]
  have ha' : Moment D (C^2) a := by
    intro R hr
    refine (sum_le_sum (g:=fun _ => C^2) (fun n hn => ?_)).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha n (Ioc_subset_Ioc_right hr hn)) _
  refine Eq.trans_le ?_ (combine hf (long h hd hu 0 (sq_nonneg _) hB hab ha' hb))
  exact congrArg (Energy J) (funext fun i =>
    (sum_Ioc_consecutive (fun m => a m • inner N j 0 b (m,i)) (Nat.zero_le _) hu').symm)

def lowerCut (G : ℝ) := ⌊G^11⌋₊

def moved (N j V : ℕ) (G : ℝ) (i : ℕ) :=
  Switch.delta N (lowerCut G) (splitAt G) V (phase (freq (N+1) (j+i)))

private lemma beta_moment (h : Far N J j G P) (hV : 0 < V) :
    Moment N (16*G) (fun k => vaughanTypeIICoeff (R:=ℝ) V k) := by
  intro D hd
  refine (Complement.moment hV D).trans ?_
  have hh : log D + 1 ≤ G := by
    rcases D.eq_zero_or_pos with he|he
    · simpa [he] using h.one
    linarith [Real.log_le_log (Nat.cast_pos.mpr he) (Nat.cast_le.mpr hd : (D:ℝ) ≤ N),h.logs]
  gcongr

/-- The diagonal plus the signed off-diagonal energy of the transferred
blocks. The bound saves a logarithm relative to the final target.
In particular, no separate large-sieve bound at multiplier G^12 V is needed. -/
theorem signed_blocks (h : Far N J j G P) (hV : 0 < V)
    (hs : (log (G^12)+1)^4 ≤ G) :
    ∑ i ∈ range J, (Switch.off (Switch.scales N) (moved N j V G i) +
      ∑ t ∈ Switch.scales N, ‖moved N j V G i t‖^2) ≤ 128000000*(N:ℝ)^2/G^9 := by
  let U := splitAt G
  let C := log U + 1
  have hl := h.positive
  have hc : 0 ≤ C := by unfold C; linarith [Real.log_natCast_nonneg U]
  have hw : G^11 ≤ G^12 := pow_le_pow_right₀ h.one (by decide)
  have he : lowerCut G ≤ splitAt G := Nat.floor_mono hw
  have hC : C^4 ≤ G := by
    refine le_trans (b:=(log (G^12)+1)^4) ?_ hs
    have hu0 : 0 < (U:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr (one_le_pow₀ h.one))
    exact pow_le_pow_left₀ hc (add_le_add_left (Real.log_le_log hu0 (split_le hl.le)) _) 4
  have ha : Moment U (C^2) (fun m => Λ m) := by
    intro D hd
    refine (sum_le_sum (g:=fun _ => C^2) ?_).trans_eq (by simp)
    intro m hm
    have hm' := mem_Ioc.mp hm
    refine pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg ?_ _
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log (Nat.cast_pos.mpr hm'.1) (Nat.cast_le.mpr (hm'.2.trans hd) :
        (m:ℝ) ≤ U)).trans (by unfold C;linarith))
  have hr : (U:ℝ) ≤ G^6*√N := by
    have hh := (pow_le_pow_right₀ h.one (by decide : 12 ≤ 18)).trans
      ((le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 8*J by
        linarith [show (1:ℝ) ≤ J by exact_mod_cast h.band])).trans h.room)
    exact (split_le hl.le).trans (hh.trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ h.one)))
  simp_rw [Switch.expand,moved,Switch.transfer he]
  refine (grouped (one_le_pow₀ h.one) hw h hr V (sq_nonneg _) (by positivity : 0 ≤ 16*G)
    ha (beta_moment h hV)).trans ?_
  change (2*C)^2*(C^2*(16*G)*(2000000*(N:ℝ)^2/G^11)) ≤ _
  field_simp
  nlinarith only [hC]

lemma mangoldt (h : Far N J j G P) (hs : (log (G^12)+1)^4 ≤ G) :
    Energy J (fun i => ft (fun n => Λ n) N (freq (N+1) (j+i))) ≤
      10^11*(N:ℝ)^2/G^8 := by
  let U := splitAt G
  let W := lowerCut G
  let V := ⌊√(N:ℝ)/G^6⌋₊
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have hl := h.positive
  have hp := h.p
  have hroot : G^12 ≤ √(N:ℝ)/G^6 := by
    rw [le_div_iff₀ (by positivity),← pow_add]
    refine le_trans ?_ h.room
    exact le_mul_of_one_le_left (by positivity)
      (by linarith [show (1:ℝ) ≤ J by exact_mod_cast h.band])
  have hv : (V:ℝ) ≤ √N/G^6 := Nat.floor_le (by positivity)
  have hv0 := hv.trans (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ h.one))
  have hv' : V ≤ N := by
    exact_mod_cast hv0.trans (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast h.pos)))
  have huv : U ≤ V := Nat.le_floor ((split_le h.positive.le).trans hroot)
  have hv1 : 0 < V := Nat.floor_pos.mpr ((one_le_pow₀ h.one).trans hroot)
  have hw0 : W ≤ U := Nat.floor_mono (pow_le_pow_right₀ h.one (by decide : 11 ≤ 12))
  have hu' : U ≤ min N (W*V) := by
    have hw1 : 0 < W := Nat.floor_pos.mpr (one_le_pow₀ h.one)
    exact le_min (huv.trans hv') (huv.trans (Nat.le_mul_of_pos_left V hw1))
  have hw : (↑(min N (W*V)):ℝ) ≤ G^6*√N := by
    refine (Nat.cast_le.mpr (min_le_right _ _)).trans ?_
    rw [Nat.cast_mul]
    have hW : (W:ℝ) ≤ G^12 := (Nat.cast_le.mpr hw0).trans (split_le hl.le)
    refine (mul_le_mul hW hv (by positivity) (by positivity)).trans ?_
    field_simp
    exact le_rfl
  have hhead := tiny h (f:=fun i => ∑ n ∈ Ioc 0 (min N W),
      Λ n • phase (freq (N+1) (j+i)) n) (by
    intro i _
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => G) ?_).trans ?_)
    · intro n hn'
      rw [norm_smul,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,phase_norm,mul_one]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (h.log (mem_Ioc.mp hn').1
        ((mem_Ioc.mp hn').2.trans (min_le_left _ _)))
    rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    have h1 := (Nat.cast_le.mpr (min_le_right N W)).trans
      ((Nat.cast_le.mpr hw0).trans (split_le h.positive.le))
    have h2 : G^13 ≤ G^20 := pow_le_pow_right₀ h.one (by decide)
    have h3 := le_mul_of_one_le_right (show 0 ≤ G^20 by positivity) ((one_le_div hp).mpr h.top)
    linarith only [mul_le_mul_of_nonneg_right h1 hl.le,h2,h3,pow_pos hl 13])
  have hlin := typeI h (min_le_left _ _) hw hu'
    (a:=fun m => vaughanVonMangoldtTypeICoeff W V m) (b:=fun _ => 1)
    (C:=G) (B:=1) le_rfl (by norm_num) (by nlinarith [sq_nonneg G])
    (by
      intro m hm
      exact (abs_vaughanVonMangoldtTypeICoeff_le_log W V m).trans
        (h.log (mem_Ioc.mp hm).1 ((mem_Ioc.mp hm).2.trans (min_le_left _ _))))
    (by
      intro D _
      simp)
    (by
      intro i hi m hm
      simp only [inner,one_smul]
      exact (short_sum h hi (mem_Ioc.mp hm).1 (mem_Ioc.mp hm).2 _).trans
        (le_mul_of_one_le_left (by positivity) (by linarith [h.one])))
  have hlog := typeI h (D:=min N V) (min_le_left _ _)
    ((Nat.cast_le.mpr (min_le_right _ _)).trans (hv0.trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.one))))
    (le_min (huv.trans hv') huv) (a:=fun d => (μ d:ℝ)) (b:=fun k => log k)
    (C:=1) (B:=G^2) h.one (sq_nonneg _) (by nlinarith [sq_nonneg G])
    (by
      intro d _
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d))
    (by
      intro D hd
      refine (sum_le_sum (g:=fun _ => G^2) ?_).trans_eq (by simp)
      intro k hk
      exact pow_le_pow_left₀ (Real.log_natCast_nonneg k)
        (h.log (mem_Ioc.mp hk).1 ((mem_Ioc.mp hk).2.trans hd)) 2)
    (by
      intro i hi m hm
      have hm' := mem_Ioc.mp hm
      have ht := Nat.div_pos (hm'.2.trans (huv.trans hv')) hm'.1
      exact (norm_sum_Ioc_log_smul_le (N/m)
        (fun k => phase (freq (N+1) (j+i)) (m*k))
        (fun t _ => short_sum h hi hm'.1 hm'.2 t)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (h.log ht (Nat.div_le_self _ _)) (by norm_num)) (by positivity)))
  have ht : (↑(N/(V+1)):ℝ) ≤ G^6*√N := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hh : √(N:ℝ)/G^6 ≤ ↑(V+1:ℕ) := by push_cast;exact (Nat.lt_floor_add_one _).le
    rw [div_le_iff₀ (by positivity)] at hh
    nlinarith only [Real.mul_self_sqrt hn.le,mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (N:ℝ))]
  have hII := long h (Nat.div_le_self _ _) ht V (a:=fun m => Λ m)
    (b:=fun k => vaughanTypeIICoeff (R:=ℝ) V k)
    (A:=8*G) (B:=16*G) (by positivity) (by positivity) (by exact le_of_eq (by ring)) (by
      intro R hr
      rcases R.eq_zero_or_pos with he|he
      · simp [he]
      have h4 : log 4 + 4 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
      refine (sum_Ioc_vonMangoldt_sq_le he).trans ?_
      calc
        _ ≤ 8 * (R:ℝ) * G := by
          have := Real.log_natCast_nonneg R
          gcongr;exact h.log he (hr.trans (Nat.div_le_self _ _))
        _ = _ := by ring) (beta_moment h hv1)
  have hmove : Energy J (fun i => ∑ t ∈ Switch.scales N, moved N j V G i t) ≤
      128000000*(N:ℝ)^2/G^8 := by
    have hh := signed_blocks h hv1 hs
    simp_rw [Switch.expand] at hh
    exact hh.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ h.one (by decide)))
  have hh := combine (combine (combine hhead hmove) hlin) (combine hlog hII)
  refine Eq.trans_le ?_ (hh.trans ?_)
  · refine congrArg (Energy J) (funext fun i => ?_)
    have hft (α : ℝ) : ft (fun n => Λ n) N α =
        ∑ n ∈ Ioc 0 N, (Λ n:ℂ) * phase α n := by
      rw [ft,show Ioc 0 N = Icc 1 N by ext; simp;omega,
        ← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
      simp [add_comm 1]
    rw [hft]
    simp only [← Complex.real_smul,sum_Ioc_vonMangoldt_smul_eq_vaughan N U V,
      bilinear,inner,one_smul,moved,Switch.sum_delta,Switch.part,U,W,V]
    abel
  field_simp
  nlinarith

end RootBands
end TupleTransfer.MeanSquare
