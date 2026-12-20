import PowerRange.BandRows

/-! A finite large sieve with a different upper summation limit in
each row. Intersections of the supports are still intervals. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing
set_option linter.unusedSectionVars false
variable [Fact RootBound]

variable {ι : Type*}

lemma cauchy (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ x ∈ s, a x * b x‖^2 ≤ (∑ x ∈ s, ‖a x‖^2) * ∑ x ∈ s, ‖b x‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

private lemma schur (s : Finset ι) (t : Finset ℕ) (v : ι → ℕ → ℂ)
    (A : ι → ι → ℝ) (B : ℝ) (hs : ∀ x y, A x y = A y x)
    (ha : ∀ x ∈ s, ∀ y ∈ s, ‖∑ k ∈ t, v x k * conj (v y k)‖ ≤ A x y)
    (hb : ∀ x ∈ s, ∑ y ∈ s, A x y ≤ B) (w : ι → ℂ) :
    ∑ k ∈ t, ‖∑ x ∈ s, w x * v x k‖^2 ≤ (∑ x ∈ s, ‖w x‖^2) * B := by
  let f := fun x y => ‖w x‖^2 * A x y
  have he : ∑ k ∈ t, ‖∑ x ∈ s, w x * v x k‖^2 =
      ∑ x ∈ s, ∑ y ∈ s, (w x * conj (w y) * ∑ k ∈ t, v x k * conj (v y k)).re := by
    have hh (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    simp_rw [hh,map_sum,map_mul,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun k _ => congrArg Complex.re (by ring)
  have he' : ∑ x ∈ s, ∑ y ∈ s, f x y ≤ (∑ x ∈ s, ‖w x‖^2) * B := by
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    unfold f
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hb x hx) (sq_nonneg _)
  rw [he]
  refine le_trans (b:=∑ x ∈ s, ∑ y ∈ s, (f x y + f y x)/2) ?_ ?_
  · refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_conj]
    refine (mul_le_mul_of_nonneg_left (ha x hx y hy) (by positivity)).trans ?_
    unfold f
    rw [hs y x]
    have hn := (norm_nonneg _).trans (ha x hx y hy)
    linarith only [mul_nonneg (sq_nonneg (‖w x‖ - ‖w y‖)) hn]
  simp_rw [← sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun x y => f y x)]
  linarith

theorem dual (s : Finset ι) (t : Finset ℕ) (v : ι → ℕ → ℂ)
    (A : ι → ι → ℝ) (B : ℝ) (hs : ∀ x y, A x y = A y x)
    (ha : ∀ x ∈ s, ∀ y ∈ s, ‖∑ k ∈ t, v x k * conj (v y k)‖ ≤ A x y)
    (hb : ∀ x ∈ s, ∑ y ∈ s, A x y ≤ B) (b : ℕ → ℂ) (hB : 0 ≤ B) :
    ∑ x ∈ s, ‖∑ k ∈ t, b k * v x k‖^2 ≤ (∑ k ∈ t, ‖b k‖^2) * B := by
  let u := fun x => ∑ k ∈ t, b k * v x k
  let w := fun x => conj (u x)
  let E := ∑ x ∈ s, ‖u x‖^2
  have he : (E:ℂ) = ∑ k ∈ t, b k * ∑ x ∈ s, w x * v x k := by
    unfold E
    rw [Complex.ofReal_sum]
    simp_rw [mul_sum]
    rw [sum_comm (s:=t)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    change (∑ k ∈ t, b k * v x k) * w x = _
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have hn : 0 ≤ E := by unfold E;positivity
  rcases hn.eq_or_lt with h0|hp
  · change E ≤ _
    rw [← h0];positivity
  have hu := schur s t v A B hs ha hb w
  simp only [w,Complex.norm_conj] at hu
  change E ≤ _
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    E * E = ‖(E:ℂ)‖^2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,sq]
    _ ≤ _ := by
      rw [he]
      exact (cauchy t b (fun k => ∑ x ∈ s, w x * v x k)).trans
        ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by unfold E;ring))

variable {N J j R D : ℕ} {K L P : ℝ}

def inner (N j V : ℕ) (b : ℕ → ℝ) (x : ℕ × ℕ) :=
  ∑ k ∈ Ioc V (N/x.1), b k • phase (freq (N+1) (j+x.2)) (x.1*k)

lemma inner_bound (h : Far N J j L P) {S : Finset ℕ}
    (hr : L^16 ≤ R) (hu : (R:ℝ) ≤ L^16*√N)
    (hs : ∀ n ∈ S, n ∈ Ioc 0 R ∧ R ≤ 2*n)
    (hk : K*(R:ℝ) = N) (hd : (D:ℝ) ≤ 2*K) (hc : ∀ n ∈ S, N/n ≤ D)
    (V : ℕ) (b : ℕ → ℝ) :
    ∑ x ∈ S ×ˢ range J, ‖inner N j V b x‖^2 ≤
      (∑ k ∈ Ioc 0 D, b k ^ 2) * (3200*N/L^14) := by
  let v (x : ℕ × ℕ) (k : ℕ) :=
    if k ∈ Ioc V (N/x.1) then phase (point N j x) k else (0:ℂ)
  let A (x y : ℕ × ℕ) := minInvDist (2*K) (point N j x - point N j y)
  have he (x) (hx : x ∈ S ×ˢ range J) :
      inner N j V b x = ∑ k ∈ Ioc 0 D, (b k : ℂ)*v x k := by
    have hh := hc x.1 (mem_product.mp hx).1
    simp only [v,mul_ite,mul_zero,← sum_filter]
    refine sum_congr (ext fun k => by simp only [mem_filter,mem_Ioc];omega) fun k _ => ?_
    simp only [point,Complex.real_smul,phase,Nat.cast_mul,mul_assoc]
  have ha (x) (hx : x ∈ S ×ˢ range J) (y) (_hy : y ∈ S ×ˢ range J) :
      ‖∑ k ∈ Ioc 0 D, v x k * conj (v y k)‖ ≤ A x y := by
    let W := min (N/x.1) (N/y.1)
    have hw := (min_le_left (N/x.1) (N/y.1)).trans (hc x.1 (mem_product.mp hx).1)
    have he' : ∑ k ∈ Ioc 0 D, v x k * conj (v y k) =
        ∑ k ∈ Ioc V W, phase (point N j x - point N j y) k := by
      have hh k : v x k * conj (v y k) =
          if k ∈ Ioc V W then phase (point N j x - point N j y) k else 0 := by
        have hmem : k ∈ Ioc V W ↔ k ∈ Ioc V (N/x.1) ∧ k ∈ Ioc V (N/y.1) := by
          simp only [W,mem_Ioc,le_min_iff];tauto
        simp only [v,hmem,← Complex.star_def]
        by_cases hx' : k ∈ Ioc V (N/x.1)
        · by_cases hy' : k ∈ Ioc V (N/y.1)
          · simp only [hx',hy',if_true,and_self,phase,e,Circle.star_addChar,← Circle.coe_mul,
              ← Real.fourierChar.map_add_eq_mul,add_mul,neg_mul,sub_eq_add_neg]
          · simp [hy']
        · simp [hx']
      simp_rw [hh]
      rw [← sum_filter]
      refine sum_congr (ext fun k => ?_) fun k _ => rfl
      simp only [mem_filter,mem_Ioc,W];omega
    rw [he']
    exact (norm_sum_Ioc_fourierChar_le_minInvDist V W _).trans
      (minInvDist_mono_left ((Nat.cast_le.mpr ((Nat.sub_le W V).trans hw)).trans hd) _)
  have hsym (x y) : A x y = A y x := by unfold A;rw [← minInvDist_neg,neg_sub]
  rw [sum_congr rfl (fun x hx => congrArg (fun z : ℂ => ‖z‖^2) (he x hx))]
  have hh := dual _ _ _ _ _ hsym ha (fun _ hx => rows h hr hu hs hk hx)
    (fun k => (b k : ℂ)) (by positivity)
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh

def bilinear (N j V : ℕ) (S : Finset ℕ) (a b : ℕ → ℝ) (i : ℕ) :=
  ∑ m ∈ S, a m • inner N j V b (m,i)

def Moment (N : ℕ) (L : ℝ) (b : ℕ → ℝ) :=
  ∀ D ≤ N, (∑ k ∈ Ioc 0 D, b k ^ 2) ≤ D*L^3

theorem block (h : Far N J j L P) {S : Finset ℕ}
    (hr : L^16 ≤ R) (hu : (R:ℝ) ≤ L^16*√N)
    (hs : ∀ n ∈ S, n ∈ Ioc 0 R ∧ R ≤ 2*n)
    (V : ℕ) {a b : ℕ → ℝ} (ha : ∀ n ∈ S, |a n| ≤ L) (hb : Moment N L b) :
    ∑ i ∈ range J, ‖bilinear N j V S a b i‖^2 ≤ 6400*(N:ℝ)^2/L^9 := by
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have hl := h.positive
  have hr' : (0:ℝ) < R := lt_of_lt_of_le (by positivity) hr
  let K := (N:ℝ)/R
  let D := min N ⌊2*K⌋₊
  have hk : K*R = N := div_mul_cancel₀ _ hr'.ne'
  have hk' : 0 < K := by unfold K;positivity
  have hd : (D:ℝ) ≤ 2*K := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hc (n) (hn' : n ∈ S) : N/n ≤ D := by
    have ht := hs n hn'
    have hp : (0:ℝ) < n := by exact_mod_cast (mem_Ioc.mp ht.1).1
    refine le_min (Nat.div_le_self _ _) (Nat.le_floor (Nat.cast_div_le.trans ?_))
    rw [div_le_iff₀ hp,← hk]
    linarith only [mul_le_mul_of_nonneg_left (show (R:ℝ) ≤ 2*n by exact_mod_cast ht.2) hk'.le]
  have hv := inner_bound h hr hu hs hk hd hc V b
  rw [sum_product,sum_comm] at hv
  have hu' : ∑ m ∈ S, ‖(a m : ℂ)‖^2 ≤ R*L^2 := by
    refine (sum_le_sum (g:=fun _ => L^2) fun m hm => ?_).trans ?_
    · rw [Complex.norm_real,Real.norm_eq_abs]
      gcongr;exact ha m hm
    rw [sum_const,nsmul_eq_mul]
    have hh := card_le_card (show S ⊆ Ioc 0 R from fun _ hm => (hs _ hm).1)
    simp only [Nat.card_Ioc,Nat.sub_zero] at hh
    gcongr
  unfold bilinear
  simp only [Complex.real_smul]
  refine (sum_le_sum fun i _ => (cauchy S (fun m => (a m:ℂ))
    (fun m => inner N j V b (m,i))).trans
      (mul_le_mul_of_nonneg_right hu' (by positivity))).trans ?_
  rw [← mul_sum]
  have hh := (hb D (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  refine (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hh
    (by positivity))) (by positivity)).trans_eq ?_
  rw [← hk];field_simp;ring

end RootBands
end TupleTransfer.MeanSquare
