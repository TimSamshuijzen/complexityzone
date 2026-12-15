import TupleTransfer.Band

/-!
# Starting the recursion at arbitrarily large depths

A fourth-power envelope supplies the boundary condition at the top
of a finite grid. The factor three comes from the tangent inequality
for the fourth power. No boundary estimate is assumed at infinity.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {S δ C s b d e : ℝ} {n : ℕ}

namespace Setup

variable {P : Setup H S δ C}

private theorem fourth {u v L : ℝ} (hv : 0 < v) (hu : v ≤ u) (hL : 0 ≤ L)
    (he : e * u^4 ≤ L)
    (hstep : (d + 3*L/u^4)*v ≤ (e + 3*L/u^4)*u) : d * v^4 ≤ L := by
  have hp := hv.trans_le hu
  have ht := mul_le_mul_of_nonneg_right hstep (pow_pos hp 4).le
  have hx : 3*L/u^4 * u^4 = 3*L := div_mul_cancel₀ _ (pow_pos hp _).ne'
  have hy : d*v*u^4 ≤ L*(4*u-3*v) := by
    linarith only [ht,mul_le_mul_of_nonneg_right he hp.le,congrArg (· * u) hx,
      congrArg (· * v) hx]
  have hz : (4*u-3*v)*v^3 ≤ u^4 := by
    have hh := mul_nonneg (sq_nonneg (u-v)) (show 0 ≤ u^2 + 2*u*v + 3*v^2 by positivity)
    linarith only [hh]
  apply le_of_mul_le_mul_right _ (pow_pos hp 4)
  linarith only [mul_le_mul_of_nonneg_right hy (pow_pos hv 3).le,
    mul_le_mul_of_nonneg_left hz hL]

def Tail (P : Setup H S δ C) (n : ℕ) (b L : ℝ) :=
  ∀ {Q : ℕ}, 0 < Q → Nat.Coprime Q (primorial (prm n)) →
    ∀ (c : ZMod Q) (x : ℕ), 0 < (x:ℝ)/Q → P.B < log ((x:ℝ)/Q) →
    b^H.card ≤ P.w n ((x:ℝ)/Q) →
    |rel H n Q c x| * P.w n ((x:ℝ)/Q)^4 ≤ L

theorem tail_base {L : ℝ} (hL : δ ≤ L) : P.Tail P.N b L := by
  intro Q hQ hc c x ht hb _
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (abs_nonneg _)).trans ((P.initial hQ hc c x ht hb).trans hL)

theorem tail_bound (hb0 : 0 ≤ b) (hs : s = 1 ∨ s = -1) (he : 0 ≤ e)
    (h : P.Tail n b (e * (b^H.card)^4)) : P.Bound n s b e := by
  intro Q hQ hc c x ht hb hw
  have hv := (h hQ hc c x ht hb hw).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg hb0 _) hw 4) he)
  have he' := abs_le.mp (le_of_mul_le_mul_right hv (pow_pos (P.w_pos n hb) 4))
  rcases hs with rfl | rfl <;> linarith

theorem tail_step (hn : P.N ≤ n) (hb : 1 < b) (he : 0 < e)
    (hed : e ≤ d) (hcost : d * ((b/(b-1))^H.card)^4 ≤ 3*e)
    (hu : P.Bound n 1 (b-1) d) (hl : P.Bound n (-1) (b-1) d)
    (h : P.Tail n b (e * (b^H.card)^4)) :
    P.Tail (n+1) b (e * (b^H.card)^4) := by
  intro Q hQ hc c x ht ht' hw
  let u := P.w n ((x:ℝ)/Q)
  let v := P.w (n+1) ((x:ℝ)/Q)
  let L := e * (b^H.card)^4
  have hv := P.w_pos (n+1) ht'
  have huv := (P.w_step hn ht').1
  have hc' := (Nat.coprime_mul_iff_right.mp (primorial_prm_succ n ▸ hc :
    Nat.Coprime Q (primorial (prm n) * prm (n+1)))).1
  have hold := h hQ hc' c x ht ht' (hw.trans huv)
  obtain ⟨h₁,h₂,h₃⟩ := P.child hn ht ht' hb hw
  have hh : (x:ℝ)/Q/prm (n+1) = (x:ℝ)/(Q * prm (n+1):ℕ) := by rw [div_div,Nat.cast_mul]
  have hp := div_pos ht (Nat.cast_pos.mpr (prm_pos (n+1)))
  rw [hh] at h₁ h₂ h₃ hp
  have hd := he.trans_le hed
  have hb' : 0 < b := by linarith
  have hk (c' : ZMod (Q * prm (n+1))) :
      |rel H n (Q * prm (n+1)) c' x| ≤ 3*L/u^4 := by
    let y := P.w n ((x:ℝ)/(Q * prm (n+1):ℕ))
    have hy : 0 < y := P.w_pos n h₁
    have hQ' := Nat.mul_pos hQ (prm_pos (n+1))
    have hcop := Nat.coprime_mul_iff_left.mpr ⟨hc',coprime_prm_succ_primorial n⟩
    have ha : |rel H n (Q * prm (n+1)) c' x| * y^4 ≤ d * (b^H.card)^4 := by
      by_cases hg : b^H.card ≤ y
      · exact (h hQ' hcop c' x hp h₁ hg).trans (mul_le_mul_of_nonneg_right hed (by positivity))
      have h₄ := hu hQ' hcop c' x hp h₁ h₂
      have h₅ := hl hQ' hcop c' x hp h₁ h₂
      exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩)
        (pow_le_pow_left₀ hy.le (not_le.mp hg).le _) (by positivity) hd.le
    rw [le_div_iff₀ (pow_pos (P.w_pos n ht') 4)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (P.w_pos n ht').le h₃ 4) (abs_nonneg _)).trans ?_
    rw [mul_pow,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hcost (sq_nonneg ((b^H.card)^2))]
  have one (s : ℝ) (hs : s = 1 ∨ s = -1) :
      s * rel H (n+1) Q c x * v^4 ≤ L := by
    have hk' (c' : ZMod (Q * prm (n+1))) :
        -s * rel H n (Q * prm (n+1)) c' x ≤ 3*L/u^4 := by
      rcases hs with rfl | rfl <;> linarith [(abs_le.mp (hk c')).1,(abs_le.mp (hk c')).2]
    have hle : s * rel H n Q c x ≤ |rel H n Q c x| := by
      rcases hs with rfl | rfl <;> simp [le_abs_self,neg_le_abs]
    exact fourth hv huv (by unfold L; positivity)
      ((mul_le_mul_of_nonneg_right hle (by positivity)).trans hold)
      (signed_step P.adm hc c ht ht' P.cp hk')
  rcases le_total 0 (rel H (n+1) Q c x) with hpos|hneg
  · rw [abs_of_nonneg hpos]
    simpa only [one_mul] using one 1 (Or.inl rfl)
  rw [abs_of_nonpos hneg]
  simpa only [neg_one_mul] using one (-1) (Or.inr rfl)

end Setup

end
end TupleTransfer.Lower
