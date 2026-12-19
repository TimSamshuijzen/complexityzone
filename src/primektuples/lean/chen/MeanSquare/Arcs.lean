import MeanSquare.Fourier
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
Major and minor arcs. Dirichlet approximation, with denominator at most
N / L⁴⁸ for the chosen scale L, is only needed on the minor arcs.
-/

open Cslib.NumberTheory.VaughanIdentity
open scoped ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {N q : ℕ} {α : ℝ}

def MajorAt (N : ℕ) (L : ℝ) (α : ℝ) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ radius L ∧ ∃ a : ℤ, |α*q-a| ≤ L^48/N

lemma major_bound_at {L : ℝ} (hn : 0 < N) (hl : 1 ≤ L) (hb : L^132 ≤ N)
    (ht : AccurateAt N L) (hm : MajorAt N L α) :
    ‖ft (residual L) N α‖ ≤ 54*(N/L^4) := by
  obtain ⟨q,hq,hu,a,ha⟩ := hm
  let β := α - (a:ℝ)/q
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have he : |β| ≤ L^48/N := by
    have hβ : β = (α*q-a)/q := by unfold β; field_simp
    rw [hβ,abs_div,abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans ha
  have h : 0 < L := by linarith
  have hh : L^48 ≤ N/L^84 := by
    rw [le_div_iff₀ (by positivity),← pow_add]; exact hb
  have h1 : (N:ℝ)/L^84 ≤ N/L^4 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ hl (by decide)
  have h2 : (N:ℝ)/L^36 ≤ N/L^4 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ hl (by decide)
  have hu' := ft_abel (N:=N) (β:=β) (by positivity)
    (fun t h => (small_rational_at ht h hq hu a).trans
      (show _ ≤ 6*(N/L^84) by linarith only [hh]))
  rw [show (a:ℝ)/q+β = α by unfold β; ring] at hu'
  refine hu'.trans ?_
  calc
    _ ≤ 6*(N/L^84) + N*(8*(L^48/N)*(6*(N/L^84))) := by gcongr
    _ = 6*(N/L^84) + 48*(N/L^36) := by field_simp; ring
    _ ≤ _ := by linarith only [h1,h2]

lemma period_ft {f : ℕ → ℝ} (hf : Per q f) (hb : ∀ i, |f i| ≤ 1) (N : ℕ) (α : ℝ) :
    ‖phase α q - 1‖ * ‖ft f N α‖ ≤ 2*q := by
  let F := fun i : ℕ => (f (i+1):ℂ)*phase α (i+1)
  have hu (t : ℕ) : ‖∑ i ∈ range q, F (t+i)‖ ≤ q := by
    refine (norm_sum_le _ _).trans ?_
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,phase_norm,mul_one]
    exact (sum_le_sum (fun i (_ : i ∈ range q) => hb (t+i+1))).trans (by simp)
  have h := sum_range_add F q N
  rw [add_comm q N,sum_range_add] at h
  have he : (phase α q-1)*ft f N α =
      ∑ i ∈ range q, F (N+i) - ∑ i ∈ range q, F (0+i) := by
    have ht : phase α q * ft f N α = ∑ i ∈ range N, F (q+i) := by
      rw [ft,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold F
      rw [add_assoc,phase_add α q,hf (show q+(i+1) ≡ i+1 [MOD q] by simp [Nat.ModEq])]
      ring
    rw [sub_mul,ht,one_mul]
    simp only [zero_add]
    change _ - ∑ i ∈ range N, F i = _
    linear_combination -h
  rw [← norm_mul,he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hu _) (hu _))

lemma minor_term_at {L : ℝ} {s : Finset ℕ} (hn : 0 < N) (hl : 1 ≤ L)
    (hs : s ∈ family (radius L)) (ht : L^48/N < ‖((α*D s:ℝ) : UnitAddCircle)‖) :
    ‖ft (term s) N α‖ ≤ N/L^32 := by
  have h : 0 < L := by linarith
  obtain ⟨hg,hd⟩ := mem_family.mp hs
  have hu := two_mul_norm_unitAddCircle_le_abs_sin (α*D s)
  have hx : 2*(L^48/N) ≤ ‖phase α (D s) - 1‖ := by
    rw [phase,e_step]
    linarith [norm_nonneg ((α*D s:ℝ):UnitAddCircle)]
  have he := (mul_le_mul_of_nonneg_right hx (norm_nonneg (ft (term s) N α))).trans
    (period_ft (term_per s) hg.bound N α)
  have hle := (Nat.cast_le.mpr hd).trans (radius_le L)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(L^48/N) by positivity)).mp
  rw [show 2*(L^48/N)*(N/L^32) = 2*L^16 by field_simp]
  linarith only [he,hle]

lemma minor_model_at {L : ℝ} (hn : 0 < N) (hl : 1 ≤ L) (hm : ¬ MajorAt N L α) :
    ‖ft (model (radius L)) N α‖ ≤ N/L^4 := by
  have h : 0 < L := by linarith
  have hb (s) (hs : s ∈ family (radius L)) :
      ‖ft (term s) N α‖ ≤ N/L^32 := by
    obtain ⟨hg,hd⟩ := mem_family.mp hs
    have ht : L^48/N < ‖((α*D s:ℝ) : UnitAddCircle)‖ := by
      rw [UnitAddCircle.norm_eq]
      exact lt_of_not_ge (fun he => hm ⟨D s,hg.pos,hd,_,he⟩)
    exact minor_term_at hn hl hs ht
  have he : ft (model (radius L)) N α = ∑ s ∈ family (radius L), ft (term s) N α := by
    simp only [ft,model,Complex.ofReal_sum,sum_mul]
    rw [sum_comm]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ L^16 * (N/L^32) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_family _)).trans (radius_le _))
        (by positivity)
    _ = N/L^16 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by decide))

lemma minor_rat_at {L : ℝ} (hn : 0 < N) (hl : 1 ≤ L) (hN : L^48 ≤ N) (hm : ¬ MajorAt N L α) :
    ∃ r : ℚ, |α - r| ≤ 1 / (r.den:ℝ)^2 ∧
      L^16 ≤ (r.den:ℝ) ∧ (r.den:ℝ) ≤ N/L^48 := by
  let P := ⌊N/L^48⌋₊
  have ht : 0 < L := by linarith
  have hp : 0 < P := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hN)
  obtain ⟨r,hr,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le α hp
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hu : (r.den:ℝ) ≤ P := by exact_mod_cast hq
  refine ⟨r,hr.trans ?_,?_,hu.trans (Nat.floor_le (by positivity))⟩
  · rw [sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  by_contra! h
  apply hm
  refine ⟨r.den,r.den_pos,Nat.le_floor h.le,r.num,?_⟩
  have he : α*r.den-r.num = (α-(r:ℝ))*r.den := by
    rw [Rat.cast_def]; field_simp
  rw [he,abs_mul,abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_right hr hd.le).trans ?_
  have hP : (N:ℝ)/L^48 < (P:ℝ)+1 := Nat.lt_floor_add_one _
  rw [show 1/(((P:ℝ)+1)*r.den)*r.den = 1/((P:ℝ)+1) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hP
  linarith only [hP]

abbrev Major (N : ℕ) (α : ℝ) := MajorAt N (log N) α

lemma major_bound (hn : 0 < N) (hl : 1 ≤ log N) (hb : (log N)^132 ≤ N)
    (ht : Accurate N) (hm : Major N α) :
    ‖ft (err N) N α‖ ≤ 54*(N/(log N)^4) :=
  major_bound_at hn hl hb ht hm

lemma minor_model (hn : 0 < N) (hl : 1 ≤ log N) (hm : ¬ Major N α) :
    ‖ft (model (cutoff N)) N α‖ ≤ N/(log N)^4 :=
  minor_model_at hn hl hm

lemma minor_rat (hn : 0 < N) (hl : 1 ≤ log N) (hN : (log N)^48 ≤ N) (hm : ¬ Major N α) :
    ∃ r : ℚ, |α - r| ≤ 1 / (r.den:ℝ)^2 ∧
      (log N)^16 ≤ (r.den:ℝ) ∧ (r.den:ℝ) ≤ N/(log N)^48 :=
  minor_rat_at hn hl hN hm

end TupleTransfer.MeanSquare
