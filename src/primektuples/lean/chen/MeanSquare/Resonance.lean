import MeanSquare.Arcs
import MeanSquare.Parseval

/-! Distinct squarefree products cannot both have large transforms
anywhere in one sufficiently narrow band, even at different grid points. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {N M J q : ℕ} {K : ℝ} {s t : Finset ℕ}

lemma term_rational (hs : Good s) (hq : 0 < q) (hn : ¬s ⊆ q.primeFactors)
    (a : ℤ) (n : ℕ) :
    ‖ft (term s) n (a/q)‖ ≤ 4*q*D s := by
  have hb (f : ℕ → ℝ) (hf : Per q f) (hg : ∀ i, |f i| ≤ 1) :
      |∑ i ∈ range n, term s (i+1)*f (i+1)| ≤ 2*q*D s := by
    have hu : Per (q*D s) (fun i => term s i * f i) :=
      fun _ _ he => congrArg₂ (· * ·) (term_per s (he.of_dvd (dvd_mul_left _ _)))
        (hf (he.of_dvd (dvd_mul_right _ _)))
    have he := period_error (Nat.mul_pos hq hs.pos) hu
      (fun i => by rw [abs_mul]; exact mul_le_one₀ (hs.bound i) (abs_nonneg _) (hg i)) n
    rwa [term_mean_zero hs hn hq hf,zero_div,mul_zero,sub_zero,Nat.cast_mul,← mul_assoc] at he
  have hp := rational_per hq a
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [show (4:ℝ)*q*D s = 2*q*D s + 2*q*D s by ring]
  simp only [ft,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  exact add_le_add (hb _ (fun _ _ h => congrArg Complex.re (hp h))
      (fun i => (Complex.abs_re_le_norm _).trans_eq (phase_norm _ _)))
    (hb _ (fun _ _ h => congrArg Complex.im (hp h))
      (fun i => (Complex.abs_im_le_norm _).trans_eq (phase_norm _ _)))

private lemma near_term (hN : 0 < N) (hk : 2 ≤ K) (hn : K^132 ≤ N)
    (hs : s ∈ family (radius K)) (ht : t ∈ family (radius K)) (hd : ¬s ⊆ t)
    {α : ℝ} {a : ℤ} (ha : |α - (a:ℝ)/D t| ≤ 2*(K^48/N)) :
    ‖ft (term s) N α‖ ≤ N/K^32 := by
  obtain ⟨hs',hsd⟩ := mem_family.mp hs
  obtain ⟨ht',htd⟩ := mem_family.mp ht
  have hp : 0 < K := by linarith
  have h1 : 1 ≤ K := by linarith
  have hb : (4:ℝ)*D t*D s ≤ 4*K^32 := by
    have hu := (Nat.cast_le.mpr hsd).trans (radius_le K)
    have hv := (Nat.cast_le.mpr htd).trans (radius_le K)
    rw [show K^32 = K^16*K^16 from pow_add _ 16 16,← mul_assoc]
    gcongr
  have he := ft_abel (N:=N) (β:=α-(a:ℝ)/D t) (show 0 ≤ 4*K^32 by positivity)
    (fun n _ => (term_rational hs' ht'.pos (by rw [ht'.factors];exact hd) a n).trans hb)
  rw [add_sub_cancel] at he
  have h2 : (68:ℝ) ≤ K^20 :=
    (show (68:ℝ) ≤ 2^20 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hk 20)
  refine he.trans ?_
  calc
    _ ≤ 4*K^32 + N*(8*(2*(K^48/N))*(4*K^32)) := by gcongr
    _ = 4*K^32 + 64*K^80 := by field_simp;ring
    _ ≤ 68*K^80 := by linarith only [pow_le_pow_right₀ h1 (by decide : 32 ≤ 80)]
    _ ≤ K^20*K^80 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by rw [le_div_iff₀ (by positivity),← pow_add,← pow_add];exact hn

def Resonates (M N J j : ℕ) (K : ℝ) (s : Finset ℕ) : Prop :=
  ∃ i ∈ range J, (N:ℝ)/K^32 < ‖ft (term s) N (freq M (j+i))‖

private lemma close_grid (hN : 0 < N) (hm : N ≤ M) (hj : (J:ℝ) ≤ K^7) (hk : 1 ≤ K)
    (j : ℕ) {u v : ℕ} (hu : u ∈ range J) (hv : v ∈ range J) :
    |freq M (j+u) - freq M (j+v)| ≤ K^48/N := by
  have hM : 0 < M := hN.trans_le hm
  have hh : |(u:ℝ)-v| ≤ J := by
    have h1 : (u:ℝ) ≤ J := Nat.cast_le.mpr (mem_range.mp hu).le
    have h2 : (v:ℝ) ≤ J := Nat.cast_le.mpr (mem_range.mp hv).le
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) u,Nat.cast_nonneg (α:=ℝ) v]
  unfold freq
  rw [← sub_div,Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub,abs_div,
    abs_of_pos (by positivity : 0 < (M:ℝ))]
  have hi := hh.trans (hj.trans (pow_le_pow_right₀ hk (by decide : 7 ≤ 48)))
  gcongr

private lemma resonance_subset (hN : 0 < N) (hm : N ≤ M) (hj : (J:ℝ) ≤ K^7)
    (hk : 2 ≤ K) (hn : K^132 ≤ N) (hs : s ∈ family (radius K))
    (ht : t ∈ family (radius K)) {j : ℕ}
    (hu : Resonates M N J j K s) (hv : Resonates M N J j K t) : s ⊆ t := by
  obtain ⟨u,hu,hu'⟩ := hu
  obtain ⟨v,hv,hv'⟩ := hv
  have h1 : 1 ≤ K := by linarith
  have he : ‖((freq M (j+v)*D t:ℝ) : UnitAddCircle)‖ ≤ K^48/N :=
    le_of_not_gt fun h => (minor_term_at hN h1 ht h).not_gt hv'
  rw [UnitAddCircle.norm_eq] at he
  let a := round (freq M (j+v)*D t)
  have hd : (1:ℝ) ≤ D t := by exact_mod_cast (mem_family.mp ht).1.pos
  have hp : (0:ℝ) < D t := by linarith
  have ha : |freq M (j+v) - (a:ℝ)/D t| ≤ K^48/N := by
    rw [← mul_div_cancel_right₀ (freq M (j+v)) hp.ne',← sub_div,abs_div,abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) hd).trans he
  by_contra h
  apply hu'.not_ge (near_term hN hk hn hs ht h (a:=a) ?_)
  rw [two_mul]
  exact (abs_sub_le _ (freq M (j+v)) _).trans (add_le_add (close_grid hN hm hj h1 j hu hv) ha)

theorem resonance_unique (hN : 0 < N) (hm : N ≤ M) (hj : (J:ℝ) ≤ K^7)
    (hk : 2 ≤ K) (hn : K^132 ≤ N) (hs : s ∈ family (radius K))
    (ht : t ∈ family (radius K)) {j : ℕ}
    (hu : Resonates M N J j K s) (hv : Resonates M N J j K t) : s = t :=
  Subset.antisymm (resonance_subset hN hm hj hk hn hs ht hu hv)
    (resonance_subset hN hm hj hk hn ht hs hv hu)

end TupleTransfer.MeanSquare
