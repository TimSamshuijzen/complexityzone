import TupleTransfer.DepthStep

/-!
# A pair of adjacent depths

If the error in direction s is bounded by e at b and the opposite
error by f at a-1 then d is sufficient at a whenever
(d+f) a^k ≥ S (e+f) b^k. The factor S pays for crossing b at a prime.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {S δ C s a b d e f : ℝ}

namespace Setup

variable {P : Setup H S δ C} {N : ℕ}

def Through (P : Setup H S δ C) (N : ℕ) (s a d : ℝ) :=
  ∀ i, P.N ≤ i → i ≤ N → P.Bound i s a d

theorem descend_aux (hs : s = 1 ∨ s = -1) (ha : 1 < a ∨ (s = 1 ∧ f = 1))
    (he : δ ≤ e) (hf : 0 ≤ f) (hed : e ≤ d)
    (hcost : S * (e+f) * b^H.card ≤ (d+f) * a^H.card)
    (hbig : P.Through N s b e)
    (hk : ∀ i, P.N ≤ i → i < N → P.Bound i (-s) (a-1) f) :
    P.Through N s a d := by
  have he0 := P.dp.le.trans he
  have hef := add_nonneg he0 hf
  have hS : 0 < S := zero_lt_one.trans P.sp
  have hsf := le_mul_of_one_le_left hef P.sp.le
  have hband (i : ℕ) (hi : P.N ≤ i) (hi' : i ≤ N) :
      ∀ {Q : ℕ}, 0 < Q → Nat.Coprime Q (primorial (prm i)) →
      ∀ (c : ZMod Q) (x : ℕ), 0 < (x:ℝ)/Q → P.B < log ((x:ℝ)/Q) →
      a^H.card ≤ P.w i ((x:ℝ)/Q) → P.w i ((x:ℝ)/Q) < b^H.card →
      (s * rel H i Q c x + f) * P.w i ((x:ℝ)/Q) ≤ S * (e+f) * b^H.card := by
    induction i, hi using Nat.le_induction with
    | base =>
      intro Q hQ hc c x ht hb _ hw
      have h := P.initial hQ hc c x ht hb
      have hv : |rel H P.N Q c x| ≤ e :=
        (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right
          (by positivity))).trans (h.trans he)
      have hr : s * rel H P.N Q c x ≤ e := by
        rcases hs with rfl | rfl <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2]
      exact mul_le_mul ((add_le_add_right hr f).trans hsf) hw.le
        (P.w_pos _ hb).le (mul_nonneg hS.le hef)
    | succ i hi ih =>
      intro Q hQ hc c x ht hb hw hu
      obtain ⟨hl,hh⟩ := P.w_step hi hb
      obtain ⟨hc',-⟩ := Nat.coprime_mul_iff_right.mp (primorial_prm_succ i ▸ hc :
        Nat.Coprime Q (primorial (prm i) * prm (i+1)))
      have hh' : (x:ℝ)/Q/prm (i+1) = (x:ℝ)/(Q * prm (i+1):ℕ) := by
        rw [div_div,Nat.cast_mul]
      have hp := div_pos ht (Nat.cast_pos.mpr (prm_pos (i+1)))
      rw [hh'] at hp
      have hk' (c' : ZMod (Q * prm (i+1))) : -s * rel H i (Q * prm (i+1)) c' x ≤ f := by
        rcases ha with ha | ⟨rfl,rfl⟩
        · obtain ⟨h₁,h₂,-⟩ := P.child hi ht hb ha hw
          rw [hh'] at h₁ h₂
          exact hk i hi hi' (Nat.mul_pos hQ (prm_pos (i+1)))
            (Nat.coprime_mul_iff_left.mpr ⟨hc',coprime_prm_succ_primorial i⟩) c' x hp h₁ h₂
        linarith only [rel_ge (n := i) P.adm c' hp]
      refine (signed_step P.adm hc c ht hb P.cp hk').trans ?_
      by_cases hg : b^H.card ≤ P.w i ((x:ℝ)/Q)
      · have hv := hbig i hi (by omega) hQ hc' c x ht hb hg
        have hle := hh.trans (mul_le_mul_of_nonneg_left hu.le hS.le)
        refine (mul_le_mul (add_le_add_right hv f) hle (P.w_pos i hb).le hef).trans_eq ?_
        ring
      exact ih (by omega) hQ hc' c x ht hb (hw.trans hl) (not_le.mp hg)
  intro i hi hi' Q hQ hc c x ht hb hw
  by_cases hg : b^H.card ≤ P.w i ((x:ℝ)/Q)
  · exact (hbig i hi hi' hQ hc c x ht hb hg).trans hed
  have h := hband i hi hi' hQ hc c x ht hb hw (not_le.mp hg)
  have hc' := hcost.trans (mul_le_mul_of_nonneg_left hw
    (add_nonneg (he0.trans hed) hf))
  exact le_of_add_le_add_right (le_of_mul_le_mul_right (h.trans hc') (P.w_pos i hb))

theorem descend (hs : s = 1 ∨ s = -1) (ha : 1 < a)
    (he : δ ≤ e) (hf : 0 ≤ f) (hed : e ≤ d)
    (hcost : S * (e+f) * b^H.card ≤ (d+f) * a^H.card)
    (hbig : P.Through N s b e)
    (hk : ∀ i, P.N ≤ i → i < N → P.Bound i (-s) (a-1) f) :
    P.Through N s a d := by
  exact descend_aux hs (Or.inl ha) he hf hed hcost hbig hk

end Setup

end
end TupleTransfer.Lower
