import TupleTransfer.Bootstrap

/-!
# Passing from residue classes to all starts

Every positive lower fraction at depth a gives a survivor bound at
every logarithmic cutoff exponent strictly below 1/a. The offsets
are fixed and the cutoff need not be monotone.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {S δ C a d e : ℝ}

variable {α : ℝ} {z : ℕ → ℕ}

theorem main_pos (ha : Admissible H) (hα : 0 < α) : 0 < mainTerm H α :=
  mul_pos (singularSeries_pos ha) (by positivity)

theorem choose_scale (ha : Admissible H) (hd : 0 < H.card)
    (hα : 0 < α) (ha' : 0 < a) (hh : a * α < 1) :
    ∃ C, mainTerm H 1 < C ∧ a^H.card < mainTerm H α / C := by
  have hp := at_one_pos ha
  have h : mainTerm H 1 * a^H.card < mainTerm H α := by
    rw [mainTerm,mainTerm,div_one,mul_assoc,← mul_pow]
    apply mul_lt_mul_of_pos_left _ (singularSeries_pos ha)
    apply pow_lt_pow_left₀ _ (by positivity) hd.ne'
    rw [lt_div_iff₀ hα,mul_assoc]
    exact mul_lt_of_lt_one_right (exp_pos _) hh
  obtain ⟨C,hC,hC'⟩ := exists_between ((lt_div_iff₀ (pow_pos ha' _)).mpr h)
  exact ⟨C,hC,(lt_div_iff₀ (hp.trans hC)).mpr
    (by rw [mul_comm]; exact (lt_div_iff₀ (pow_pos ha' _)).mp hC')⟩

theorem dens_cut (H : Finset ℕ) (z : ℕ) : dens H (Depth.cutoff z) = rho H z := by
  simp only [dens,rho,cutoff_primorial]

theorem cut_grows (hz : LogDepth z α) (hα : 0 < α) :
    Tendsto (fun x => Depth.cutoff (z x)) atTop atTop :=
  cutoff_grows.comp (hz.grows hα)

theorem size_lower (P : Setup H S δ C) (hz : LogDepth z α) (hα : 0 < α)
    (ha : a^H.card < mainTerm H α / C) :
    ∀ᶠ x in atTop, P.N ≤ Depth.cutoff (z x) ∧ P.B < log (x+1:ℝ) ∧
      a^H.card ≤ P.w (Depth.cutoff (z x)) (x+1:ℝ) := by
  have h := (Mertens.log_grows.const_div_atTop P.B).const_sub 1
  rw [sub_zero] at h
  have ht := ((depth_density H hz hα).mul (h.pow H.card)).div_const C
  rw [one_pow,mul_one] at ht
  filter_upwards [(cut_grows hz hα).eventually (eventually_ge_atTop P.N),
    Mertens.log_grows.eventually_gt_atTop P.B,ht.eventually_const_le ha,
    eventually_gt_atTop 1] with x hn hb hx hx'
  have hl := log_pos (by exact_mod_cast hx' : (1:ℝ) < x)
  have he := log_le_log (by positivity : (0:ℝ) < x) (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  refine ⟨hn,hb.trans_le he,hx.trans ?_⟩
  simp only [Setup.w,sizeAt,dens_cut,Pi.mul_apply,← mul_div_assoc,mul_assoc,← mul_pow]
  rw [mul_sub, mul_one,mul_div_cancel₀ _ hl.ne']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hb.le) (sub_le_sub_right he P.B) _) (rho_nonneg _ _)) P.cp.le

theorem count_lower (P : Setup H S δ C) (hz : LogDepth z α) (hα : 0 < α)
    (ha : a^H.card < mainTerm H α / C)
    (h : ∀ i ≥ P.N, P.Bound i (-1) a d) :
    ∀ᶠ x : ℕ in atTop, (1-d) * ((x+1:ℝ)*rho H (z x)) ≤ roughCount H (z x) x := by
  filter_upwards [size_lower P hz hα ha] with x hx
  let i := Depth.cutoff (z x)
  have hb := h i hx.1 (by decide : 0 < 1) (Nat.coprime_one_left _)
    (0:ZMod 1) (x+1) (by positivity) (by simpa using hx.2.1) (by simpa using hx.2.2)
  have he := rel_eq (n := i) P.adm (0:ZMod 1)
    (by positivity : (0:ℝ) < ↑(x+1:ℕ)/↑(1:ℕ))
  have hh := mul_le_mul_of_nonneg_right hb (mul_pos
    (by positivity : (0:ℝ) < ↑(x+1:ℕ)/↑(1:ℕ)) (show 0 < dens H i from rho_pos P.adm _)).le
  rw [mul_assoc,he,classCount_one] at hh
  simp only [i,dens_cut,cutoff_primorial,Nat.cast_one,div_one,Nat.cast_add] at hh
  unfold roughCount sifted
  linarith only [hh]

theorem scaled_lower (P : Setup H S δ C) (hz : LogDepth z α) (hα : 0 < α)
    (ha : a^H.card < mainTerm H α / C)
    (h : ∀ i ≥ P.N, P.Bound i (-1) a d)
    (he : e < (1-d)*mainTerm H α) :
    ∀ᶠ x in atTop, e < scaledRough H z x := by
  have ht := (plus_one_density H hz hα).const_mul (1-d)
  filter_upwards [count_lower P hz hα ha h,ht.eventually_const_lt he] with x hx hx'
  rw [scaledRough]
  exact hx'.trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hx (scale_nonneg _ _))

end
end TupleTransfer.Lower
