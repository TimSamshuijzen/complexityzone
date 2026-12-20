import MeanSquare.EndpointCancellation

/-! Local spacing for the product frequencies (j+i)m/(N+1).
First sum along a progression in i, then use a single Dirichlet
approximation to sum the widened kernel over the multiplier m. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing
set_option linter.unusedSectionVars false
variable [Fact RootBound]

variable {N J j R i m n : ℕ} {K L T P : ℝ}

def point (N j : ℕ) (x : ℕ × ℕ) : ℝ := freq (N+1) (j+x.2) * x.1

private lemma kernel_mul (_h : 0 ≤ K) (z : ℝ) :
    minInvDist K z * ‖(z : UnitAddCircle)‖ ≤ 1 := by
  by_cases hz : (z : UnitAddCircle) = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have ha := (le_div_iff₀ (by positivity)).mp (minInvDist_le_inv (H:=K) hz)
  linarith [mul_nonneg (minInvDist_nonneg _h z) hp.le]

private lemma step (j : ℕ) (hk : 0 < K) (hj : 2*(J:ℝ) ≤ K)
    (hu : (n:ℝ)*K ≤ N+1) (hl : (N:ℝ)+1 ≤ 4*K*n)
    {c : ℕ} (hi : i ∈ range J) (hc : c ∈ range J) :
    |(i:ℝ)-c| ≤ 4*K*‖((point N j (n,i)-point N j (n,c) : ℝ) : UnitAddCircle)‖ ∧
    ‖((point N j (n,i)-point N j (n,c) : ℝ) : UnitAddCircle)‖ * K ≤ J := by
  have hg := gap_le hi hc
  unfold offset at hg
  have he : |point N j (n,i)-point N j (n,c)| =
      |(i:ℝ)-c| * n / ((N:ℝ)+1) := by
    simp only [point,← sub_mul,abs_mul,grid_dist,Nat.cast_add,Nat.cast_one,
      Nat.abs_cast,div_mul_eq_mul_div]
  have hb : |point N j (n,i)-point N j (n,c)| * K ≤ J := by
    rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    gcongr;linarith
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by
    rw [abs_one];apply (mul_le_mul_iff_left₀ hk).mp;linarith)]
  refine ⟨?_,hb⟩
  rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg ((i:ℝ)-c))]

private lemma line (j : ℕ) (hk : 0 < K) (hj : 2*(J:ℝ) ≤ K)
    (hu : (n:ℝ)*K ≤ N+1) (hl : (N:ℝ)+1 ≤ 4*K*n)
    (hi : i ∈ range J) (ht : 8*(J:ℝ)*T = K) (hT : 0 < T)
    (hlog : 1 + log J ≤ L) (hL : 1 ≤ L) (m : ℕ) :
    ∑ l ∈ range J, minInvDist (2*K) (point N j (m,i) - point N j (n,l)) ≤
      32*K*L/T * minInvDist T (freq (N+1) (j+i) * ((m:ℝ)-n)) := by
  let d := fun l => point N j (m,i) - point N j (n,l)
  let a := fun l => minInvDist (2*K) (d l)
  have ha l : 0 ≤ a l := minInvDist_nonneg (by positivity) _
  have hb l : a l * ‖(d l : UnitAddCircle)‖ ≤ 1 := kernel_mul (by positivity) _
  have hd l c (hl' : l ∈ range J) (hc : c ∈ range J) :
      |(l:ℝ)-c| ≤ 4*K*(‖(d l : UnitAddCircle)‖ + ‖(d c : UnitAddCircle)‖) := by
    refine (step j hk hj hu hl hl' hc).1.trans ?_
    rw [show point N j (n,l)-point N j (n,c) = d c - d l by unfold d;ring,
      AddCircle.coe_sub,add_comm]
    gcongr
    exact norm_sub_le _ _
  obtain ⟨c,hc,hmin⟩ := exists_min_image (range J) (fun l => ‖(d l : UnitAddCircle)‖) ⟨i,hi⟩
  have hs : ∑ l ∈ range J, a l ≤ 20*K*L := by
    refine (sum_le_sum (g:=fun l => 10*K * (offset l c)⁻¹) ?_).trans ?_
    · intro l hl'
      rw [← div_eq_mul_inv,le_div_iff₀ (by unfold offset; positivity)]
      have hh : |(l:ℝ)-c| ≤ 8*K*‖(d l : UnitAddCircle)‖ := by
        linarith only [hd l c hl' hc,mul_le_mul_of_nonneg_left (hmin l hl') hk.le]
      have h1 : a l ≤ 2*K := minInvDist_le _ _
      unfold offset
      linarith only [h1,mul_le_mul_of_nonneg_left hh (ha l),mul_le_mul_of_nonneg_left (hb l) hk.le]
    rw [← mul_sum]
    have hh := (harmonic_offset hc).trans (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2))
    linarith only [mul_le_mul_of_nonneg_left hh hk.le]
  rw [mul_sub]
  change ∑ l ∈ range J, a l ≤ 32*K*L/T * minInvDist T (d i)
  have hL' := zero_lt_one.trans_le hL
  have ht' : ∑ l ∈ range J, a l ≤ 32*K*L/T * T := by
    rw [div_mul_cancel₀ _ hT.ne']
    linarith [show 0 ≤ K*L by positivity]
  rw [minInvDist_def]
  split
  · exact ht'
  next hn =>
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ht' ?_
    have h1 (l) (hl' : l ∈ range J) :
        a l * ‖(d i : UnitAddCircle)‖ * K ≤ K + a l * J := by
      have hh : ‖(d i : UnitAddCircle)‖ * K ≤ ‖(d l : UnitAddCircle)‖ * K + J := by
        have h := (step j hk hj hu hl hl' hi).2
        rw [show d i = d l + (point N j (n,l)-point N j (n,i)) by unfold d;ring,AddCircle.coe_add]
        linarith only [h,mul_le_mul_of_nonneg_right
          (norm_add_le (d l : UnitAddCircle)
            ((point N j (n,l)-point N j (n,i) : ℝ) : UnitAddCircle)) hk.le]
      linarith only [mul_le_mul_of_nonneg_left hh (ha l),mul_le_mul_of_nonneg_right (hb l) hk.le]
    have hh := sum_le_sum h1
    rw [← sum_mul,← sum_mul,sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul] at hh
    have hp := norm_pos_iff.mpr hn
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),le_div_iff₀ hT]
    apply (mul_le_mul_iff_left₀ hk).mp
    have h2 := mul_le_mul_of_nonneg_right (hh.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg J)))) hT.le
    linarith only [h2,congrArg (· * K) ht,congrArg (· * (K*L)) ht,
      mul_le_mul_of_nonneg_left hL (sq_nonneg K),sq_nonneg K]

-- Real height version of the difference estimate in Vaughan/ExponentialSums.
private theorem sum_Ioc_minInvDist_diff_le {R₀ : ℝ} (hR : 0 ≤ R₀) (V K₀ k₁ : ℕ) (hk₁ : k₁ ∈ Ioc V K₀) (α : ℝ) :
    ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) ≤
      R₀ + 2 * ∑ h ∈ Ioc 0 K₀, minInvDist R₀ (α * h) := by
  have hk₁_mem := Finset.mem_Ioc.mp hk₁
  have hmap : ∀ (s : Finset ℕ) (g : ℕ → ℕ), Set.InjOn g (s : Set ℕ) → s.image g ⊆ Ioc 0 K₀ →
      (∀ k₂ ∈ s, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) = minInvDist R₀ (α * (g k₂ : ℝ))) →
      ∑ k₂ ∈ s, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) ≤ ∑ h ∈ Ioc 0 K₀, minInvDist R₀ (α * h) :=
    fun s g hinj hsub heq => (Finset.sum_congr rfl heq).trans_le
      ((Finset.sum_image (f := fun h : ℕ => minInvDist R₀ (α * (h : ℝ))) hinj).symm ▸
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => minInvDist_nonneg
          hR _)
  have hlo := hmap ((Ioc V K₀).filter (· < k₁)) (fun k₂ => k₁ - k₂)
    (fun _ hx _ hy hxy => by
      dsimp only at hxy
      have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega)
    (Finset.image_subset_iff.mpr fun k₂ hk₂ =>
      Finset.mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp hk₂).2,
        (Nat.sub_le k₁ k₂).trans hk₁_mem.2⟩)
    fun k₂ hk₂ => by rw [Nat.cast_sub (Finset.mem_filter.mp hk₂).2.le]
  have hhi := hmap ((Ioc V K₀).filter (k₁ < ·)) (fun k₂ => k₂ - k₁)
    (fun _ hx _ hy hxy => by
      dsimp only at hxy
      have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega)
    (Finset.image_subset_iff.mpr fun k₂ hk₂ =>
      Finset.mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp hk₂).2,
        (Nat.sub_le k₂ k₁).trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk₂).1).2⟩)
    fun k₂ hk₂ => by rw [← minInvDist_neg (R₀ : ℝ), ← mul_neg, neg_sub,
      Nat.cast_sub (Finset.mem_filter.mp hk₂).2.le]
  have hdiag : ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) =
      minInvDist R₀ (α * ((k₁ : ℝ) - k₁)) + (∑ k₂ ∈ (Ioc V K₀).filter (· < k₁),
        minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) + ∑ k₂ ∈ (Ioc V K₀).filter (k₁ < ·),
        minInvDist R₀ (α * ((k₁ : ℝ) - k₂))) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ a b =>
      lt_asymm (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2),
      show (Ioc V K₀).filter (· < k₁) ∪ (Ioc V K₀).filter (k₁ < ·) = (Ioc V K₀).erase k₁ from
        Finset.ext fun k₂ => by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioc]; omega]
    exact (Finset.add_sum_erase (Ioc V K₀) _ hk₁).symm
  linarith [hdiag, minInvDist_le R₀ (α * ((k₁ : ℝ) - k₁))]

private lemma terms {q : ℕ} (hL : 1 ≤ L) (hr : L^16 ≤ R) (ht : L^16 ≤ T)
    (hq : L^16 ≤ q) (hu : (q:ℝ)*L^16 ≤ 8*R*T) (hl : log q + 1 ≤ L) :
    T + 2 * (4 * (↑(R/q) + 1:ℝ) * (T + q * (log q + 1))) ≤
      100*R*T*L/L^16 := by
  have hp := zero_lt_one.trans_le hL
  have hQ : 0 < (q:ℝ) := lt_of_lt_of_le (by positivity) hq
  have hT : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hd : (↑(R/q):ℝ)*q ≤ R := by exact_mod_cast Nat.div_mul_le_self R q
  have ha : (↑(R/q):ℝ)*L^16 ≤ R := le_trans (by gcongr) hd
  have hb : (↑(R/q):ℝ) * q * L^16 ≤ R*T := by gcongr
  have hc : L^16 * T ≤ R*T := by gcongr
  have he : T + 2 * (4 * (↑(R/q) + 1:ℝ) * (T + q * (log q + 1))) ≤
      T + 2 * (4 * (↑(R/q) + 1:ℝ) * (T + q * L)) := by gcongr
  refine he.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right ha hT.le,hc,
    mul_le_mul_of_nonneg_right hb hp.le,mul_le_mul_of_nonneg_right hu hp.le,
    le_mul_of_one_le_right (show 0 ≤ R*T by positivity) hL,show 0 ≤ R*T by positivity]

structure Far (N J j : ℕ) (L P : ℝ) : Prop where
  pos : 0 < N
  band : 0 < J
  big : 10^10 ≤ L
  logs : log N + 1 ≤ L
  size : L^64 ≤ P
  width : L^16*J ≤ P
  room : 8*(J:ℝ)*L^32 ≤ √N
  top : P ≤ N
  away : ∀ r, ¬near (N+1) N J j (L^16) P r

lemma Far.one (h : Far N J j L P) : 1 ≤ L := by linarith [h.big]
lemma Far.positive (h : Far N J j L P) : 0 < L := zero_lt_one.trans_le h.one
lemma Far.cap (h : Far N J j L P) : (J:ℝ) ≤ N :=
  ((le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h.one)).trans h.width).trans h.top

set_option maxHeartbeats 600000 in
theorem rows (h : Far N J j L P) {S : Finset ℕ}
    (hr : L^16 ≤ R) (hu : (R:ℝ) ≤ L^16*√N)
    (hs : ∀ n ∈ S, n ∈ Ioc 0 R ∧ R ≤ 2*n)
    (hk : K*(R:ℝ) = N) {x : ℕ × ℕ} (hx : x ∈ S ×ˢ range J) :
    ∑ y ∈ S ×ˢ range J, minInvDist (2*K) (point N j x - point N j y) ≤
      3200*N/L^14 := by
  obtain ⟨m,i⟩ := x
  obtain ⟨hm,hi⟩ := mem_product.mp hx
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have hj : (0:ℝ) < J := by exact_mod_cast h.band
  have hl := h.positive
  have hr' : (0:ℝ) < R := lt_of_lt_of_le (by positivity) hr
  have hk' : 0 < K := (mul_pos_iff_of_pos_right hr').mp (by rwa [hk])
  let T := K/(8*J)
  have ht : 8*(J:ℝ)*T = K := by unfold T;field_simp
  have hT : L^16 ≤ T := by
    apply (le_div_iff₀ (by positivity : 0 < 8*(J:ℝ))).mpr
    apply (mul_le_mul_iff_left₀ hr').mp
    calc
      _ ≤ L^16*(8*J)*(L^16*√N) := by gcongr
      _ = 8*(J:ℝ)*L^32 * √N := by ring
      _ ≤ √N * √N := by gcongr;exact h.room
      _ = _ := by rw [Real.mul_self_sqrt hn.le,hk]
  have h1 := (one_le_pow₀ h.one).trans hT
  have ht' := zero_lt_one.trans_le h1
  let α := freq (N+1) (j+i)
  have hd : 0 < L^16*J := by positivity
  obtain ⟨r,ha,hb,hc⟩ := approximation α hd (h.width.trans h.top)
  have hq : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hlow : L^16 ≤ r.den := by
    by_contra! h'
    exact h.away r ⟨h'.le,i,hi,((le_mul_of_one_le_right (abs_nonneg _) hq).trans hc).trans
      (div_le_div_of_nonneg_right h.width hn.le)⟩
  have htop : (r.den:ℝ)*L^16 ≤ 8*R*T := by
    apply (mul_le_mul_iff_left₀ hj).mp
    rw [mul_assoc]
    refine ((le_div_iff₀ hd).mp hb).trans_eq ?_
    rw [← hk,← ht];ring
  have hlog : log r.den + 1 ≤ L := by
    have hu' := hb.trans (div_le_self hn.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one) (by exact_mod_cast h.band)))
    exact (add_le_add_left (Real.log_le_log (by linarith : 0 < (r.den:ℝ)) hu') _).trans h.logs
  have hcop : Int.gcd r.num r.den = 1 := by simpa [Int.gcd] using r.reduced
  rw [Rat.cast_def] at ha
  have hsum := (sum_Ioc_minInvDist_diff_le ht'.le 0 R m (hs m hm).1 α).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_Ioc_minInvDist_const_le R ht'.le r.den_pos hcop ha) (by norm_num : (0:ℝ) ≤ 2))).trans
      (terms h.one hr hT hlow htop hlog))
  rw [sum_product]
  have hlogJ : 1 + log J ≤ L := by linarith [Real.log_le_log hj h.cap,h.logs]
  have hline (n) (hn' : n ∈ S) := line j hk'
    (show 2*(J:ℝ) ≤ K by nlinarith)
    (show (n:ℝ)*K ≤ N+1 by
      have hh : (n:ℝ) ≤ R := by exact_mod_cast (mem_Ioc.mp (hs n hn').1).2
      linarith [mul_le_mul_of_nonneg_right hh hk'.le])
    (show (N:ℝ)+1 ≤ 4*K*n by
      have hh : (R:ℝ) ≤ 2*n := by exact_mod_cast (hs n hn').2
      linarith [mul_le_mul_of_nonneg_left hh hk'.le,show (1:ℝ) ≤ N by exact_mod_cast h.pos])
    hi ht ht' hlogJ h.one m
  refine (sum_le_sum hline).trans ?_
  rw [← mul_sum]
  have he := (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ Ioc 0 R from fun n h' => (hs n h').1)
    (fun n _ _ => minInvDist_nonneg ht'.le (α*((m:ℝ)-n)))).trans hsum
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 32*K*L/T)).trans_eq ?_
  rw [← hk];field_simp;norm_num
end RootBands
end TupleTransfer.MeanSquare
