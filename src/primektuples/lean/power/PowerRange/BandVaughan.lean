import PowerRange.BandDual

/-! Vaughan's identity with the unequal cutoffs floor L^16 and floor √N.
Only Type I terms with multiplier at most floor L^16 use pointwise estimates. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing
set_option linter.unusedSectionVars false
variable [Fact RootBound]

open scoped ArithmeticFunction.Moebius

variable {N J j D m i U V : ℕ} {L P : ℝ}

private lemma count (U D : ℕ) (hd : D ≤ N) (hl : log N + 1 ≤ L) :
    (↑(#(Icc (Nat.log 2 (U+1)) (Nat.log 2 D))):ℝ) ≤ 2*L := by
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

theorem long (h : Far N J j L P) (hd : D ≤ N) (hu : (D:ℝ) ≤ L^16*√N)
    (V : ℕ) {a b : ℕ → ℝ} (ha : ∀ n ∈ Ioc 0 D, |a n| ≤ L) (hb : Moment N L b) :
    ∑ i ∈ range J, ‖bilinear N j V (Ioc (radius L) D) a b i‖^2 ≤
      25600*(N:ℝ)^2/L^7 := by
  let U := radius L
  let s := Icc (Nat.log 2 (U+1)) (Nat.log 2 D)
  let f := fun t => bilinear N j V (dyadicBlock U D t) a b
  have hl := h.positive
  have hc : (#s:ℝ) ≤ 2*L := count U D hd h.logs
  have hf (t) : ∑ i ∈ range J, ‖f t i‖^2 ≤ 6400*(N:ℝ)^2/L^9 := by
    rcases (dyadicBlock U D t).eq_empty_or_nonempty with ht|⟨m,hm⟩
    · simp [f,bilinear,ht];positivity
    let R := min D (2^(t+1)-1)
    have hR : L^16 ≤ R := (Nat.lt_floor_add_one (L^16)).le.trans (by
      have hh : U < R := lt_of_le_of_lt (le_max_left _ _) (mem_Ioc.mp hm).1 |>.trans_le
        (mem_Ioc.mp hm).2
      exact_mod_cast hh)
    have hu' := (Nat.cast_le.mpr (show R ≤ D from min_le_left _ _)).trans hu
    have hs (n) (hn : n ∈ dyadicBlock U D t) : n ∈ Ioc 0 R ∧ R ≤ 2*n := by
      obtain ⟨hl',hr⟩ := mem_Ioc.mp hn
      unfold R
      rw [pow_succ] at hr ⊢
      rw [mem_Ioc];omega
    exact block h hR hu' hs V (fun n hn => ha n (mem_Ioc.mpr
      ⟨(mem_Ioc.mp (hs n hn).1).1,(mem_Ioc.mp (mem_dyadicBlock_iff.mp hn).1).2⟩)) hb
  have he (i) : bilinear N j V (Ioc U D) a b i = ∑ t ∈ s, f t i :=
    sum_Ioc_eq_sum_dyadic U D (fun m => a m • inner N j V b (m,i))
  change ∑ i ∈ range J, ‖bilinear N j V (Ioc U D) a b i‖^2 ≤ _
  simp_rw [he]
  have hi (i) : ‖∑ t ∈ s, f t i‖^2 ≤ (2*L) * ∑ t ∈ s, ‖f t i‖^2 := by
    have hh := cauchy s (fun _ => 1) (fun t => f t i)
    simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [← mul_sum,sum_comm]
  have hh := sum_le_sum (s:=s) (fun t _ => hf t)
  rw [sum_const,nsmul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hc
    (by positivity))) (by positivity)).trans_eq ?_
  field_simp
  ring

lemma Far.p (h : Far N J j L P) : 0 < P :=
  lt_of_lt_of_le (pow_pos h.positive _) h.size

lemma Far.log (h : Far N J j L P) (hm : 0 < m) (hm' : m ≤ N) :
    Real.log m ≤ L := by
  linarith [h.logs,Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hm' : (m:ℝ) ≤ N)]

private lemma short_sum (h : Far N J j L P) (hi : i ∈ range J)
    (hm : 0 < m) (hu : m ≤ radius L) (t : ℕ) :
    ‖∑ k ∈ Ioc 0 t, phase (freq (N+1) (j+i)) (m*k)‖ ≤ N/P := by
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
    refine h.away r ⟨(Nat.cast_le.mpr (hd.trans hu)).trans (radius_le L),i,hi,?_⟩
    change |α - (r:ℝ)| ≤ _
    have he : α - (r:ℝ) = (α*m-z)/m := by unfold r;push_cast;field_simp
    rw [he,abs_div,abs_of_pos hpos]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hm)).trans hh
  have hh : 0 < ‖((α*m:ℝ) : UnitAddCircle)‖ := lt_trans (by positivity) hb
  simp only [phase,Nat.cast_mul,← mul_assoc]
  refine (norm_sum_Ioc_fourierChar_le_minInvDist 0 t (α*m)).trans
    ((minInvDist_le_inv (norm_pos_iff.mp hh)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) hp]
  rw [div_lt_iff₀ (by positivity)] at hb
  linarith [mul_pos hh (Nat.cast_pos.mpr hn)]

def Energy (J : ℕ) (f : ℕ → ℂ) := ∑ i ∈ range J, ‖f i‖^2

lemma combine {f g : ℕ → ℂ} {A B : ℝ} (hf : Energy J f ≤ A) (hg : Energy J g ≤ B) :
    Energy J (fun i => f i + g i) ≤ 2*(A+B) := by
  refine le_trans (b:=2*(Energy J f + Energy J g)) ?_ (by gcongr)
  unfold Energy
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

lemma tiny (h : Far N J j L P) {f : ℕ → ℂ}
    (hf : ∀ i ∈ range J, ‖f i‖ ≤ 4*L^18*(N/P)) :
    Energy J f ≤ 16*(N:ℝ)^2/L^7 := by
  have hl := h.positive
  have hp := h.p
  refine (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hu : L^27 ≤ P := (pow_le_pow_right₀ h.one (by decide : 27 ≤ 64)).trans h.size
  have hh := mul_le_mul h.width hu (by positivity) hp.le
  field_simp
  nlinarith only [hh]

def IsShort (N J j : ℕ) (L P : ℝ) (b : ℕ → ℝ) :=
  ∀ i ∈ range J, ∀ m ∈ Ioc 0 (radius L),
    ‖inner N j 0 b (m,i)‖ ≤ 2*L*(N/P)

lemma typeI (h : Far N J j L P) (hd : D ≤ N) (hu : (D:ℝ) ≤ L^16*√N)
    (hu' : radius L ≤ D) {a b : ℕ → ℝ} (ha : ∀ n ∈ Ioc 0 D, |a n| ≤ L)
    (hb : Moment N L b) (hs : IsShort N J j L P b) :
    Energy J (bilinear N j 0 (Ioc 0 D) a b) ≤ 2*(16*(N:ℝ)^2/L^7 + 25600*(N:ℝ)^2/L^7) := by
  have hl := h.positive
  have hp := h.p
  have hf : Energy J (bilinear N j 0 (Ioc 0 (radius L)) a b) ≤ 16*(N:ℝ)^2/L^7 := by
    apply tiny h
    intro i hi
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => L*(2*L*(N/P))) ?_).trans ?_)
    · intro m hm
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (ha m (Ioc_subset_Ioc_right hu' hm)) (hs i hi m hm)
        (norm_nonneg _) hl.le
    rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (radius_le L) (by positivity)).trans ?_
    linarith only [show 0 ≤ L^18*(N/P) by positivity]
  refine Eq.trans_le ?_ (combine hf (long h hd hu 0 ha hb))
  exact congrArg (Energy J) (funext fun i =>
    (sum_Ioc_consecutive (fun m => a m • inner N j 0 b (m,i)) (Nat.zero_le _) hu').symm)

lemma mangoldt (h : Far N J j L P) :
    Energy J (fun i => ft (fun n => Λ n) N (freq (N+1) (j+i))) ≤
      10^6*(N:ℝ)^2/L^7 := by
  let U := radius L
  let V := ⌊√(N:ℝ)⌋₊
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have hl := h.positive
  have hp := h.p
  have hroot : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h.pos)
  have hv : (V:ℝ) ≤ √N := Nat.floor_le (by positivity)
  have hv' : V ≤ N := by
    exact_mod_cast hv.trans (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast h.pos)))
  have huv : U ≤ V := by
    apply Nat.le_floor
    refine (radius_le L).trans ?_
    have hh := h.room
    have hh' : 1 ≤ 8*(J:ℝ) := by linarith [show (1:ℝ) ≤ J by exact_mod_cast h.band]
    exact (pow_le_pow_right₀ h.one (by decide : 16 ≤ 32)).trans
      ((le_mul_of_one_le_left (by positivity) hh').trans hh)
  have hv1 : 0 < V := Nat.floor_pos.mpr hroot
  have hu' : U ≤ min N (U*V) := le_min (huv.trans hv') (Nat.le_mul_of_pos_right _ hv1)
  have hw : (↑(min N (U*V)):ℝ) ≤ L^16*√N := by
    refine (Nat.cast_le.mpr (min_le_right _ _)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul (radius_le L) hv (by positivity) (by positivity)
  have hhead := tiny h (f:=fun i => ∑ n ∈ Ioc 0 (min N U),
      Λ n • phase (freq (N+1) (j+i)) n) (by
    intro i _
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => L) ?_).trans ?_)
    · intro n hn'
      rw [norm_smul,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,phase_norm,mul_one]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (h.log (mem_Ioc.mp hn').1
        ((mem_Ioc.mp hn').2.trans (min_le_left _ _)))
    rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    have h1 := (Nat.cast_le.mpr (min_le_right N U)).trans (radius_le L)
    have h2 : L^17 ≤ L^18 := pow_le_pow_right₀ h.one (by decide)
    have h3 := le_mul_of_one_le_right (show 0 ≤ L^18 by positivity) ((one_le_div hp).mpr h.top)
    linarith only [mul_le_mul_of_nonneg_right h1 hl.le,h2,h3,pow_pos hl 17])
  have hlin := typeI h (min_le_left _ _) hw hu'
    (a:=fun m => vaughanVonMangoldtTypeICoeff U V m) (b:=fun _ => 1)
    (by
      intro m hm
      exact (abs_vaughanVonMangoldtTypeICoeff_le_log U V m).trans
        (h.log (mem_Ioc.mp hm).1 ((mem_Ioc.mp hm).2.trans (min_le_left _ _))))
    (by
      intro D _
      simpa using le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) D) (one_le_pow₀ (n:=3) h.one))
    (by
      intro i hi m hm
      simp only [inner,one_smul]
      exact (short_sum h hi (mem_Ioc.mp hm).1 (mem_Ioc.mp hm).2 _).trans
        (le_mul_of_one_le_left (by positivity) (by linarith [h.one])))
  have hlog := typeI h (D:=min N V) (min_le_left _ _)
    ((Nat.cast_le.mpr (min_le_right _ _)).trans (hv.trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.one))))
    (le_min (huv.trans hv') huv) (a:=fun d => (μ d:ℝ)) (b:=fun k => log k)
    (by
      intro d _
      rw [← Int.cast_abs]
      exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d) :
        (↑|μ d| : ℝ) ≤ 1) h.one)
    (by
      intro D hd
      refine (sum_le_sum (g:=fun _ => L^3) ?_).trans_eq (by simp)
      intro k hk
      exact (pow_le_pow_left₀ (Real.log_natCast_nonneg k)
        (h.log (mem_Ioc.mp hk).1 ((mem_Ioc.mp hk).2.trans hd)) 2).trans
          (pow_le_pow_right₀ h.one (by decide)))
    (by
      intro i hi m hm
      have hm' := mem_Ioc.mp hm
      have ht := Nat.div_pos (hm'.2.trans (huv.trans hv')) hm'.1
      exact (norm_sum_Ioc_log_smul_le (N/m)
        (fun k => phase (freq (N+1) (j+i)) (m*k))
        (fun t _ => short_sum h hi hm'.1 hm'.2 t)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (h.log ht (Nat.div_le_self _ _)) (by norm_num)) (by positivity)))
  have ht : (↑(N/(V+1)):ℝ) ≤ L^16*√N := by
    refine Nat.cast_div_le.trans (le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ h.one)))
    rw [div_le_iff₀ (by positivity)]
    have hh : √(N:ℝ) ≤ ↑(V+1:ℕ) := by push_cast;exact (Nat.lt_floor_add_one _).le
    exact (Real.mul_self_sqrt hn.le).symm.trans_le (mul_le_mul_of_nonneg_left hh (by positivity))
  have hII := long h (Nat.div_le_self _ _) ht V (a:=fun m => Λ m)
    (b:=fun k => vaughanTypeIICoeff (R:=ℝ) V k) (by
      intro m hm
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (h.log (mem_Ioc.mp hm).1 ((mem_Ioc.mp hm).2.trans (Nat.div_le_self _ _)))) (by
      intro D hd
      refine (sum_Ioc_vaughanTypeIICoeff_sq_le V D).trans ?_
      have hh : log D + 1 ≤ L := by
        rcases D.eq_zero_or_pos with he|he
        · simpa [he] using h.one
        linarith [Real.log_le_log (Nat.cast_pos.mpr he) (Nat.cast_le.mpr hd : (D:ℝ) ≤ N),h.logs]
      have := Real.log_natCast_nonneg D
      gcongr)
  have hh := combine (combine (combine hhead hlin) hlog) hII
  refine Eq.trans_le ?_ (hh.trans ?_)
  · refine congrArg (Energy J) (funext fun i => ?_)
    rw [ft,← sum_one (fun n => (Λ n:ℂ)*phase (freq (N+1) (j+i)) n) N,
      show Icc 1 N = Ioc 0 N by ext; simp;omega]
    simp only [← Complex.real_smul,sum_Ioc_vonMangoldt_smul_eq_vaughan N U V,
      bilinear,inner,one_smul,U,V]
  field_simp
  nlinarith

theorem far_energy (h : Far N J j L P) :
    localEnergy (N+1) N J j (residual L) ≤ (N:ℝ)^2/(4*L^4) := by
  let α := fun i => freq (N+1) (j+i)
  let err := fun i => ft (residual L) N (α i) - ft (fun n => Λ n) N (α i)
  have hl := h.positive
  have hp := h.p
  have hn := h.pos
  have hs : √(N:ℝ) ≤ N/√P := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.top) (by positivity)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have he (i) (hi : i ∈ range J) : ‖err i‖ ≤ 4*L*(N/√P) := by
    have hh := (powers_error hn (α i)).trans
      (show 2*√(N:ℝ)*log N ≤ 2*(N/√P)*L by
        have := Real.log_natCast_nonneg N
        gcongr;linarith [h.logs])
    have hm : ‖ft (model (radius L)) N (α i)‖ ≤ N/√P :=
      model_off hn h.size h.one h.away hi
    unfold err residual
    rw [ft_sub,sub_right_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith only [hh,hm,le_mul_of_one_le_left (show 0 ≤ (N:ℝ)/√P by positivity) h.one,
      show 0 ≤ (N:ℝ)/√P by positivity]
  have hb : Energy J err ≤ 16*(N:ℝ)^2/L^7 := by
    refine (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (he i hi) 2)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_pow,div_pow,sq_sqrt hp.le]
    have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide : 9 ≤ 16))
      (Nat.cast_nonneg J)).trans h.width
    field_simp
    nlinarith only [hh]
  have hv := combine hb (mangoldt h)
  simp only [err,α,sub_add_cancel] at hv
  refine hv.trans ?_
  have hh : (10:ℝ)^10 ≤ L^3 := h.big.trans (le_self_pow₀ h.one (by decide))
  field_simp
  nlinarith

end RootBands
end TupleTransfer.MeanSquare
