import TupleTransfer.DepthScale

/-!
# One-prime change in the depth variable

The two estimates required in the induction are a small relative jump
and a bound on how much depth is lost on passing to a deleted class.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {S δ C t s a d e : ℝ} {n : ℕ}

namespace Setup

variable (P : Setup H S δ C)

def w (i : ℕ) (u : ℝ) := sizeAt H C P.B i u

theorem w_pos (i : ℕ) (h : P.B < log t) : 0 < P.w i t :=
  mul_pos (rho_pos P.adm _) (div_pos (pow_pos (sub_pos.mpr h) _) P.cp)

theorem w_step (hn : P.N ≤ n) (ht : P.B < log t) :
    P.w (n+1) t ≤ P.w n t ∧ P.w n t ≤ S * P.w (n+1) t := by
  have hp := (div_pos (pow_pos (sub_pos.mpr ht) H.card) P.cp).le
  unfold w sizeAt
  rw [← mul_assoc S]
  exact ⟨mul_le_mul_of_nonneg_right (rho_antitone H (prm_lt_succ n).le) hp,
    mul_le_mul_of_nonneg_right (P.jump n hn) hp⟩

theorem child (hn : P.N ≤ n) (ht : 0 < t) (hb : P.B < log t)
    (ha : 1 < a) (hw : a^H.card ≤ P.w (n+1) t) :
    P.B < log (t / prm (n+1)) ∧ (a-1)^H.card ≤ P.w n (t / prm (n+1)) ∧
      P.w n t ≤ P.w n (t / prm (n+1)) * (a / (a-1))^H.card := by
  let p := (prm (n+1):ℝ)
  let L := log t - P.B
  have hp : 0 < p := Nat.cast_pos.mpr (prm_pos _)
  have hl : 0 < L := sub_pos.mpr hb
  have hd : 0 < dens H n := rho_pos P.adm _
  have hx := hw.trans (P.w_step hn hb).1
  have ha0 : 0 < a := by linarith
  have hu : a * log p ≤ L := by
    have hu := mul_le_mul_of_nonneg_left (P.next n hn) (pow_nonneg ha0.le H.card)
    rw [w,sizeAt,← mul_div_assoc,le_div_iff₀ P.cp] at hx
    apply le_of_pow_le_pow_left₀ P.dim.ne' hl.le
    apply le_of_mul_le_mul_left _ hd
    rw [mul_pow,mul_left_comm]
    exact hu.trans hx
  have hL : 0 < L - log p := by
    nlinarith [log_pos (show 1 < p by unfold p; exact_mod_cast (prm_succ_prime n).one_lt)]
  have he : log (t / prm (n+1)) - P.B = L - log p := by
    rw [log_div ht.ne' hp.ne']; unfold L p; ring
  have hh : P.w n t ≤ P.w n (t / prm (n+1)) * (a / (a-1))^H.card := by
    rw [w,w,sizeAt,sizeAt,he,mul_assoc,div_mul_eq_mul_div,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply div_le_div_of_nonneg_right _ P.cp.le
    apply pow_le_pow_left₀ hl.le
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < a - 1)]
    linarith
  refine ⟨sub_pos.mp (he.symm ▸ hL),?_,hh⟩
  apply le_of_mul_le_mul_right _ (pow_pos (div_pos ha0 (sub_pos.mpr ha)) H.card)
  rw [← mul_pow,mul_div_cancel₀ _ (sub_pos.mpr ha).ne']
  exact hx.trans hh

/-- Uniform signed error bound at all depths at least a. -/
def Bound (n : ℕ) (s a d : ℝ) : Prop :=
  ∀ {Q : ℕ}, 0 < Q → Nat.Coprime Q (primorial (prm n)) →
    ∀ (c : ZMod Q) (x : ℕ), 0 < (x:ℝ)/Q → P.B < log ((x:ℝ)/Q) →
    a^H.card ≤ P.w n ((x:ℝ)/Q) → s * rel H n Q c x ≤ d

theorem Bound.weaken {P : Setup H S δ C} (h : P.Bound n s a d)
    (hle : d ≤ e) : P.Bound n s a e :=
  fun hQ hc c x ht hb hw => (h hQ hc c x ht hb hw).trans hle

theorem bottom (n : ℕ) (a : ℝ) : P.Bound n (-1) a 1 := by
  intro Q _ _ c x ht _ _
  linarith [rel_ge (n := n) P.adm c ht]

end Setup

end
end TupleTransfer.Lower
