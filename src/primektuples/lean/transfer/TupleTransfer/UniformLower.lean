import TupleTransfer.LowerTransfer

/-!
# A positive lower bound at a fixed power in every dimension

The single band [6k,6k+1] suffices to start the fourth-power tail.
This gives a nonzero fraction for every exponent below 1/(6k+1).
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {d : ℝ}

variable {α : ℝ} {z : ℕ → ℕ}

def edge (H : Finset ℕ) := 6 * (H.card:ℝ) + 1

theorem edge_gt (hd : 0 < H.card) : 1 < edge H := by
  unfold edge
  linarith [Nat.cast_pos (α := ℝ) |>.mpr hd]

theorem edge_ratio (hd : 0 < H.card) :
    (edge H / (edge H - 1))^H.card ≤ 6/5 := by
  let b := edge H
  have hb : 1 < b := edge_gt hd
  have hp : 0 < b := by linarith
  have hv : (H.card:ℝ)/b ≤ 1/6 := by
    rw [div_le_div_iff₀ hp (by norm_num)]
    unfold b edge
    linarith
  have h : 5/6 ≤ ((b-1)/b)^H.card := by
    rw [sub_div,div_self hp.ne',sub_eq_add_neg]
    have hl := one_add_mul_le_pow (a := -(1/b)) (by
      linarith [(div_le_self (by norm_num : (0:ℝ) ≤ 1) hb.le)]) H.card
    rw [mul_neg,← mul_div_assoc,mul_one] at hl
    linarith
  rw [← inv_div,inv_pow]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 5/6) h).trans (by norm_num)

theorem general_tail (P : Setup H (101/100) 1 C) :
    ∀ n ≥ P.N, P.Tail n (edge H) (1 * (edge H ^ H.card)^4) := by
  let b := edge H
  have hdim : (1:ℝ) ≤ H.card := by exact_mod_cast P.dim
  have ha : 1 < b-1 := by unfold b edge; linarith
  have hb : 1 < b := edge_gt P.dim
  have he := edge_ratio P.dim
  have hs : (101:ℝ)/100*(1+1)*b^H.card ≤ (36/25+1)*(b-1)^H.card := by
    rw [div_pow,div_le_iff₀ (pow_pos (sub_pos.mpr hb) _)] at he
    unfold b at *
    linarith [pow_pos (sub_pos.mpr hb) H.card]
  have ht : (36:ℝ)/25 * ((b/(b-1))^H.card)^4 ≤ 3*1 := by
    have hu := pow_le_pow_left₀ (pow_nonneg (div_pos (by linarith : 0 < b)
      (sub_pos.mpr hb)).le H.card) he 4
    linarith
  have hL : (1:ℝ) ≤ 1 * (b^H.card)^4 := by
    rw [one_mul]; exact one_le_pow₀ (one_le_pow₀ hb.le)
  intro n hn
  refine (Setup.bootstrap (P := P) (State := fun i => P.Bound i 1 (b-1) (36/25))
    hb zero_lt_one hL (by norm_num) ht (fun _ h => h)
    (fun i _ => Setup.Bound.weaken (P.bottom i _) (by norm_num)) ?_ n hn).2
  intro m hm _ hu _
  exact Setup.descend (Or.inl rfl) ha le_rfl zero_le_one (by norm_num) hs hu
    (fun i _ _ => P.bottom i _) m hm le_rfl

/-- At every exponent below 1/(6k+1), the count is eventually at
least any fixed fraction strictly below 1-((6k+1)α)^(4k) of its model. -/
theorem fixed_pattern_lower (ha : Admissible H) (hd : 0 < H.card)
    (hz : LogDepth z α) (hα : 0 < α) (he : edge H * α < 1)
    (hc : d < 1 - ((edge H * α)^H.card)^4) :
    ∀ᶠ x : ℕ in atTop, d * ((x+1:ℝ) * rho H (z x)) ≤ roughCount H (z x) x := by
  have hp := zero_lt_one.trans (edge_gt hd)
  have he' : edge H < 1/α := (lt_div_iff₀ hα).mpr he
  have ht : Tendsto (fun u : ℝ => 1 - ((edge H / u)^H.card)^4) (𝓝 (1/α))
      (𝓝 (1 - ((edge H * α)^H.card)^4)) := by
    have h : ContinuousAt (fun u : ℝ => 1 - ((edge H / u)^H.card)^4) (1/α) := by
      fun_prop (disch := positivity)
    simpa only [one_div, div_inv_eq_mul] using h.tendsto
  have hi : ∀ᶠ a : ℝ in 𝓝[<] (1/α), edge H < a ∧ d < 1 - ((edge H / a)^H.card)^4 :=
    eventually_nhdsWithin_of_eventually_nhds ((eventually_gt_nhds he').and (ht.eventually_const_lt hc))
  obtain ⟨a,⟨ha',h₁⟩,h₂⟩ := (hi.and
    (show ∀ᶠ a : ℝ in 𝓝[<] (1/α), a < 1/α from self_mem_nhdsWithin)).exists
  have hap := hp.trans ha'
  obtain ⟨C,hC,hC'⟩ := choose_scale ha hd hα hap ((lt_div_iff₀ hα).mp h₂)
  obtain ⟨P⟩ := setup_exists ha hd (by norm_num : (1:ℝ) < 101/100) zero_lt_one hC
  have he'' (i : ℕ) (hi : P.N ≤ i) : P.Bound i (-1) a (1-d) := by
    intro Q hQ hcop c x hx hb hw
    have h := general_tail P i hi hQ hcop c x hx hb ((pow_le_pow_left₀ hp.le ha'.le _).trans hw)
    rw [one_mul] at h
    rw [div_pow,div_pow] at h₁
    have hh := (div_lt_iff₀ (pow_pos (pow_pos hap H.card) 4)).mp
      (show (edge H^H.card)^4 / (a^H.card)^4 < 1-d by linarith)
    have hpos : 0 ≤ 1-d := by linarith [show 0 ≤ (edge H^H.card)^4 / (a^H.card)^4 by positivity]
    have hv := h.trans (hh.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hw 4) hpos))
    have hr := le_of_mul_le_mul_right hv (pow_pos (P.w_pos i hb) 4)
    linarith [(abs_le.mp hr).1]
  simpa only [sub_sub_cancel] using count_lower P hz hα hC' he''

end
end TupleTransfer.Lower
