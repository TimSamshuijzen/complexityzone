import PowerRange.BandRows

/-! A translated rectangle gives two geometric sums before any absolute
values. In particular its kernel is summable along each progression. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing

variable {ι κ : Type*}

lemma cauchy (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ x ∈ s, a x * b x‖^2 ≤ (∑ x ∈ s, ‖a x‖^2) * ∑ x ∈ s, ‖b x‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- Schur's estimate with coefficients absorbed into the vectors.
The cost of a pair is charged symmetrically to the two masses. -/
lemma gram_energy (s : Finset ι) (t : Finset κ) (v : ι → κ → ℂ)
    (b : ι → ℝ) (A : ι → ι → ℝ) (B : ℝ) (hs : ∀ x y, A x y = A y x)
    (hn : ∀ x, 0 ≤ b x)
    (ha : ∀ x ∈ s, ∀ y ∈ s, ‖∑ k ∈ t, v x k * conj (v y k)‖ ≤ (b x + b y) * A x y)
    (hb : ∀ x ∈ s, ∑ y ∈ s, A x y ≤ B) :
    ∑ k ∈ t, ‖∑ x ∈ s, v x k‖^2 ≤ (∑ x ∈ s, b x) * (2*B) := by
  let f := fun x y => b x * A x y
  have he : ∑ k ∈ t, ‖∑ x ∈ s, v x k‖^2 =
      ∑ x ∈ s, ∑ y ∈ s, (∑ k ∈ t, v x k * conj (v y k)).re := by
    have hh (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    simp_rw [hh,map_sum,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  have he' : ∑ x ∈ s, ∑ y ∈ s, f x y ≤ (∑ x ∈ s, b x) * B := by
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    unfold f
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hb x hx) (hn x)
  rw [he]
  refine le_trans (b:=∑ x ∈ s, ∑ y ∈ s, (f x y + f y x)) ?_ ?_
  · refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    exact ((Complex.re_le_norm _).trans (ha x hx y hy)).trans_eq (by
      unfold f;rw [hs y x,add_mul])
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun x y => f y x)]
  linarith

private lemma square_partial (J : ℕ) :
    ∑ i ∈ Icc 1 J, ((i:ℝ)⁻¹)^2 ≤ 2 := by
  have aux (n : ℕ) : ∑ i ∈ Icc 1 n, ((i:ℝ)⁻¹)^2 ≤ 2-2/((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),
        sum_insert (by simp),Nat.cast_succ]
      have h : (((n:ℝ)+1)⁻¹)^2 ≤ 2/(n+1)-2/(n+1+1) := by
        field_simp
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      push_cast
      linarith
  exact (aux J).trans (sub_le_self _ (by positivity))

lemma square_offset {J c : ℕ} (hc : c ∈ range J) :
    ∑ i ∈ range J, ((offset i c)⁻¹)^2 ≤ 2*2 := by
  have aux (s : Finset ℕ) (u : ℕ → ℕ) (hu : Set.InjOn u (s : Set ℕ))
      (hs : ∀ i ∈ s, u i ∈ Icc 1 J) (he : ∀ i ∈ s, offset i c = u i) :
      ∑ i ∈ s, ((offset i c)⁻¹)^2 ≤ 2 := by
    have hh := square_partial J
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => ((i:ℝ)⁻¹)^2)
      (show s.image u ⊆ Icc 1 J from image_subset_iff.mpr hs) (fun i _ _ => by positivity)
    rw [sum_image hu] at h
    exact (sum_congr rfl fun i hi => congrArg (fun x : ℝ => (x⁻¹)^2) (he i hi)).trans_le (h.trans hh)
  have hc' := mem_range.mp hc
  rw [← sum_filter_add_sum_filter_not (range J) (· ≤ c),two_mul]
  apply add_le_add
  · refine aux _ (fun i => c-i+1) ?_ ?_ ?_
    · intro a ha b hb hab
      dsimp only at hab
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · simp;omega
    intro i hi
    have h := (mem_filter.mp hi).2
    rw [offset,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
      Nat.cast_add,Nat.cast_one,Nat.cast_sub h,add_comm]
  refine aux _ (fun i => i-c+1) ?_ ?_ ?_
  · intro a ha b hb hab
    dsimp only at hab
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  · simp;omega
  intro i hi
  have h := (lt_of_not_ge (mem_filter.mp hi).2).le
  rw [offset,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
    Nat.cast_add,Nat.cast_one,Nat.cast_sub h,add_comm]

variable {N J j n H D : ℕ} {K : ℝ}

/-- The two sums factor with their phases intact. -/
lemma rectangle (a b : ℝ) (u v : ℂ) (H D : ℕ) :
    ‖∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 D,
      (u * phase a (h+k)) * conj (v * phase b (h+k))‖ ≤
      ‖u‖ * ‖v‖ * minInvDist H (a-b) * minInvDist D (a-b) := by
  have eq (h k : ℕ) : (u * phase a (h+k)) * conj (v * phase b (h+k)) =
      u * conj v * phase (a-b) h * phase (a-b) k := by
    rw [mul_assoc (u * conj v),← phase_add,map_mul]
    have he : phase a (h+k) * conj (phase b (h+k)) = phase (a-b) (h+k) := by
      simp only [← Complex.star_def,phase,e,Circle.star_addChar,← Circle.coe_mul,
        ← Real.fourierChar.map_add_eq_mul,add_mul,neg_mul,sub_eq_add_neg]
    rw [← he];ring
  simp_rw [eq,← mul_sum]
  rw [← sum_mul,← mul_sum,norm_mul,norm_mul,norm_mul,Complex.norm_conj]
  have aux (d : ℕ) : ‖∑ k ∈ Ioc 0 d, phase (a-b) k‖ ≤ minInvDist d (a-b) := by
    simpa only [Nat.sub_zero,phase,e] using norm_sum_Ioc_fourierChar_le_minInvDist 0 d (a-b)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (aux H) (by positivity)) (aux D)
    (norm_nonneg _) (mul_nonneg (by positivity) (minInvDist_nonneg (by positivity) _))

lemma shift_sum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (D H : ℕ) {h : ℕ} (hh : h ≤ H) :
    ∑ k ∈ Ioc 0 D, f (H+k) ≤ ∑ k ∈ Ioc 0 (D+H), f (h+k) := by
  let g := fun k : ℕ => H+k-h
  have hs : (Ioc 0 D).image g ⊆ Ioc 0 (D+H) := by
    apply image_subset_iff.mpr
    intro k hk
    simp only [mem_Ioc,g] at *;omega
  have hi : Set.InjOn g (Ioc 0 D : Finset ℕ) := by
    intro a _ b _ he
    unfold g at he;omega
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun k => f (h+k)) hs (fun k _ _ => hf _)
  rw [sum_image hi] at he
  exact le_trans (le_of_eq (sum_congr rfl fun k _ => congrArg f (by unfold g;omega))) he

lemma unshift (w : ℂ) (a : ℝ) (H k : ℕ) :
    w / phase a H * phase a (H+k) = w * phase a k := by
  have hp : phase a H ≠ 0 := norm_pos_iff.mp (by simp)
  rw [phase_add,← mul_assoc,div_mul_cancel₀ _ hp]

/-- Retain all frequency phases belonging to the same multiplier.
The bound is independent of the number of frequencies. -/
theorem progression (j : ℕ) (hk : 1 ≤ K) (hj : 2*(J:ℝ) ≤ K)
    (hu : (n:ℝ)*K ≤ N+1) (hl : (N:ℝ)+1 ≤ 4*K*n)
    (hd : (D:ℝ) ≤ 4*K) (w : ℕ → ℂ) :
    ∑ k ∈ Ioc 0 D, ‖∑ i ∈ range J, w i * phase (point N j (n,i)) k‖^2 ≤
      (∑ i ∈ range J, ‖w i‖^2) * (800*K) := by
  have hk' : 0 < K := by linarith
  let B := ⌈K⌉₊
  have hb : K ≤ B := Nat.le_ceil K
  have hb' : (B:ℝ) ≤ 2*K := by linarith [show (B:ℝ) < K+1 from Nat.ceil_lt_add_one hk'.le]
  let a i := point N j (n,i)
  let v (i : ℕ) (x : ℕ × ℕ) := (w i / phase (a i) B) * phase (a i) (x.1+x.2)
  let A (i l : ℕ) := (10*K)^2 * ((offset l i)⁻¹)^2
  let t := Ioc 0 B ×ˢ Ioc 0 (D+B)
  have sym (i l) : A i l = A l i := by unfold A offset;rw [abs_sub_comm]
  have row i (hi : i ∈ range J) : ∑ l ∈ range J, A i l ≤ 400*K^2 := by
    unfold A
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (square_offset hi) (sq_nonneg _)).trans_eq (by ring)
  have gram i (hi : i ∈ range J) l (hl' : l ∈ range J) :
      ‖∑ x ∈ t, v i x * conj (v l x)‖ ≤ (‖w i‖^2+‖w l‖^2) * A i l := by
    let d := a i - a l
    have ker (L : ℕ) (hL : (L:ℝ) ≤ 6*K) : minInvDist L d ≤ 10*K * (offset l i)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by unfold offset; positivity)]
      have hs : |(l:ℝ)-i| ≤ 4*K*‖(d : UnitAddCircle)‖ := by
        rw [abs_sub_comm];exact (step j hk' hj hu hl hi hl').1
      unfold offset
      linarith only [(minInvDist_le _ d).trans hL,
        mul_le_mul_of_nonneg_left hs (minInvDist_nonneg (Nat.cast_nonneg L) d),
        mul_le_mul_of_nonneg_left (kernel_mul (Nat.cast_nonneg L) d) hk'.le]
    unfold t v
    rw [sum_product]
    refine (rectangle (a i) (a l) _ _ B (D+B)).trans ?_
    simp only [norm_div,phase_norm,div_one]
    rw [mul_assoc]
    have hn : ‖w i‖ * ‖w l‖ ≤ ‖w i‖^2 + ‖w l‖^2 := by nlinarith [sq_nonneg (‖w i‖-‖w l‖)]
    unfold A
    rw [← mul_pow, sq (10*K*_)]
    exact mul_le_mul hn (mul_le_mul (ker B (by linarith)) (ker (D+B) (by push_cast;linarith))
      (minInvDist_nonneg (by positivity) _) (by unfold offset;positivity))
      (mul_nonneg (minInvDist_nonneg (by positivity) _) (minInvDist_nonneg (by positivity) _))
      (by positivity)
  have he := gram_energy (range J) t v (fun i => ‖w i‖^2) A _ sym (fun _ => sq_nonneg _) gram row
  let f k := ‖∑ i ∈ range J, w i / phase (a i) B * phase (a i) k‖^2
  unfold t v at he
  rw [sum_product] at he
  have hh := (sum_le_sum (s:=Ioc 0 B) fun h hh =>
    shift_sum f (fun _ => sq_nonneg _) D B (mem_Ioc.mp hh).2).trans he
  rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at hh
  simp only [f,unshift] at hh
  apply (mul_le_mul_iff_right₀ hk').mp
  exact ((mul_le_mul_of_nonneg_right hb (by positivity)).trans hh).trans_eq (by ring)

end RootBands
end TupleTransfer.MeanSquare
