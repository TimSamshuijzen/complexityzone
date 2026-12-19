import MeanSquare.LocalEnergy
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A whole band has at most one nearby rational of small denominator.
Choose a different Dirichlet approximation scale at each grid point. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Spacing

variable {N M J j : ℕ} {P Q : ℝ}

def near (M N J j : ℕ) (Q P : ℝ) (r : ℚ) : Prop :=
  (r.den:ℝ) ≤ Q ∧ ∃ i ∈ range J, |freq M (j+i) - r| ≤ P / N

def offset (i c : ℕ) : ℝ := 1 + |(i:ℝ)-c|

lemma grid_dist (M j i c : ℕ) :
    |freq M (j+i)-freq M (j+c)| = |(i:ℝ)-c|/M := by
  simp only [freq,Nat.cast_add,← sub_div,add_sub_add_left_eq_sub,abs_div,
    abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M)]

lemma gap_le {i c : ℕ} (hi : i ∈ range J) (hc : c ∈ range J) : offset i c ≤ J := by
  have ha : (i:ℝ)+1 ≤ J := by exact_mod_cast mem_range.mp hi
  have hb : (c:ℝ)+1 ≤ J := by exact_mod_cast mem_range.mp hc
  unfold offset
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) c]

lemma rat_gap {r s : ℚ} (h : r ≠ s) :
    1 ≤ |(r:ℝ)-s| *r.den*s.den := by
  let z : ℤ := r.num*s.den-s.num*r.den
  have hr : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hs : (0:ℝ) < s.den := by exact_mod_cast s.den_pos
  have he : (z:ℝ) = ((r:ℝ)-s)*r.den*s.den := by
    unfold z
    push_cast
    rw [Rat.cast_def,Rat.cast_def]
    field_simp
  have hz : z ≠ 0 := by
    have hu : (r:ℝ) ≠ s := by exact_mod_cast h
    apply Int.cast_ne_zero (α:=ℝ) |>.mp
    rw [he]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu) hr.ne') hs.ne'
  have ha : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rwa [he,abs_mul,abs_mul,abs_of_pos hr,abs_of_pos hs] at ha

theorem unique (hN : 0 < N) (hm : N ≤ M) (hj : (J:ℝ) ≤ P) (hs : 3*P^3 < N)
    {r s : ℚ} (hr : near M N J j P P r) (ht : near M N J j P P s) : r = s := by
  obtain ⟨hr,i,hi,hu⟩ := hr
  obtain ⟨ht,c,hc,hv⟩ := ht
  have hp := (Nat.cast_nonneg J).trans hj
  have h1 : |freq M (j+i)-freq M (j+c)| ≤ P/N := by
    rw [grid_dist]
    have h2 := (gap_le hi hc).trans hj
    unfold offset at h2
    have h3 : |(i:ℝ)-c| ≤ P := by linarith
    gcongr
  rw [abs_sub_comm] at hu
  have h2 : |(r:ℝ)-s| ≤ 3*(P/N) := by
    linarith only [hu,hv,h1,abs_sub_le (r:ℝ) (freq M (j+i)) s,
      abs_sub_le (freq M (j+i)) (freq M (j+c)) s]
  by_contra hn
  apply (rat_gap hn).not_gt
  calc
    _ ≤ 3*(P/N)*P*P := by gcongr
    _ = 3*P^3/N := by ring
    _ < 1 := (div_lt_one (by positivity)).mpr hs

lemma approximation (α : ℝ) (hD : 0 < Q) (hN : Q ≤ N) :
    ∃ r : ℚ, |α-r| ≤ 1/(r.den:ℝ)^2 ∧ (r.den:ℝ) ≤ N/Q ∧ |α-r| *r.den ≤ Q/N := by
  let T := ⌊N/Q⌋₊
  have ht : 0 < T := Nat.floor_pos.mpr ((one_le_div hD).mpr hN)
  obtain ⟨r,hr,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le α ht
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hu : (r.den:ℝ) ≤ T := by exact_mod_cast hq
  refine ⟨r,hr.trans ?_,hu.trans (Nat.floor_le (by positivity)),?_⟩
  · rw [sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  have hn := hD.trans_le hN
  refine (mul_le_mul_of_nonneg_right hr hd.le).trans ?_
  have hP : (N:ℝ)/Q < (T:ℝ)+1 := Nat.lt_floor_add_one _
  rw [show 1/(((T:ℝ)+1)*r.den)*r.den = 1/((T:ℝ)+1) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_lt_iff₀ hD] at hP
  linarith only [hP]

/-- Away from small denominators every point has an approximation
whose denominator and complementary size both grow with the distance
to one common center c. -/
theorem separated (hN : 0 < N) (hm : N ≤ M) (hM : M ≤ 2*N)
    (hj : 0 < J) (hq : 1 ≤ Q) (hp : Q*J ≤ P) (hs : 3*P^3 < N) (hn : P ≤ N)
    (ho : ∀ r, ¬near M N J j Q P r) :
    ∃ c ∈ range J, ∀ i ∈ range J, ∃ r : ℚ,
      |freq M (j+i)-r| ≤ 1/(r.den:ℝ)^2 ∧
      Q*offset i c/8 ≤ r.den ∧ (r.den:ℝ) ≤ N/(Q*offset i c/8) := by
  have hJ : (J:ℝ) ≤ P := (le_mul_of_one_le_left (Nat.cast_nonneg _) hq).trans hp
  have hc : ∃ c ∈ range J, ∀ r, near M N J j P P r →
      ∀ i ∈ range J, |freq M (j+c)-r| ≤ |freq M (j+i)-r| := by
    by_cases h : ∃ r, near M N J j P P r
    · obtain ⟨r,hr⟩ := h
      obtain ⟨c,hc,hu⟩ := exists_min_image (range J) (fun i => |freq M (j+i)-r|)
        (nonempty_range_iff.mpr hj.ne')
      refine ⟨c,hc,fun s ht => ?_⟩
      rw [unique hN hm hJ hs ht hr];exact hu
    push Not at h
    exact ⟨0,mem_range.mpr hj,fun r hr => (h r hr).elim⟩
  obtain ⟨c,hc,hu⟩ := hc
  refine ⟨c,hc,?_⟩
  intro i hi
  let D := Q*offset i c/8
  have hq' := zero_lt_one.trans_le hq
  have hd : 0 < D := by unfold D offset;positivity
  have he : D ≤ P := by
    have h := (mul_le_mul_of_nonneg_left (gap_le hi hc) hq'.le).trans hp
    unfold D;linarith [Nat.cast_nonneg (α:=ℝ) J]
  obtain ⟨r,ha,hb,hr⟩ := approximation (freq M (j+i)) hd (he.trans hn)
  refine ⟨r,ha,?_,hb⟩
  by_contra! h
  have hd1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have h2 : |freq M (j+i)-r| ≤ P/N :=
    ((le_mul_of_one_le_right (abs_nonneg _) hd1).trans hr).trans
      (div_le_div_of_nonneg_right he (by positivity))
  have h3 : Q < r.den := lt_of_not_ge (fun H => ho r ⟨H,i,hi,h2⟩)
  have h4 := hu r ⟨h.le.trans he,i,hi,h2⟩ i hi
  have h5 : |freq M (j+i)-freq M (j+c)| ≤ 2*|freq M (j+i)-r| := by
    rw [abs_sub_comm] at h4
    linarith only [h4,abs_sub_le (freq M (j+i)) r (freq M (j+c))]
  rw [grid_dist,div_le_iff₀ (by exact_mod_cast (hN.trans_le hm) : 0 < (M:ℝ))] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_left
    (show (M:ℝ) ≤ 2*N by exact_mod_cast hM) (by positivity))
  rw [le_div_iff₀ (by positivity : 0 < (N:ℝ))] at hr
  unfold D offset at hr
  unfold offset at h
  linarith only [h,h3,hr,mul_le_mul_of_nonneg_left h6 hq'.le,
    mul_le_mul_of_nonneg_right h3.le (show 0 ≤ |freq M (j+i)-r| *(N:ℝ) by positivity)]

end Spacing

end TupleTransfer.MeanSquare
