import TupleTransfer.HitCeiling

/-!
# Use the actual length available in a deletion class

Up to x^β the progressions are at least x^(1-β) long. Apply the
two-dimensional certificate at the fixed initial cutoff, before
any intermediate prime has deleted a start in this class.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

variable {β S C r v : ℝ}

theorem length_lower (P : Setup H S δ C) (hz : LogDepth z α) (hα : 0 < α)
    (hr : 0 < r) (ha : (v/r)^H.card < mainTerm H α / C) :
    ∀ᶠ x in atTop, P.N ≤ Depth.cutoff (z x) ∧ ∀ t : ℝ, r * log x ≤ log t →
      P.B < log t ∧ v^H.card ≤ P.w (Depth.cutoff (z x)) t := by
  have ha' : v^H.card < mainTerm H α * r^H.card / C := by
    rw [div_pow] at ha
    rw [mul_div_right_comm]
    exact (div_lt_iff₀ (pow_pos hr _)).mp ha
  have h := (Mertens.log_grows.const_div_atTop P.B).const_sub r
  rw [sub_zero] at h
  have ht := ((depth_density H hz hα).mul (h.pow H.card)).div_const C
  filter_upwards [(cut_grows hz hα).eventually (eventually_ge_atTop P.N),
    (Mertens.log_grows.const_mul_atTop hr).eventually_gt_atTop P.B,
    ht.eventually_const_le ha', Mertens.log_grows.eventually_gt_atTop 0] with x hn hb hx hl
  refine ⟨hn,fun t he => ⟨hb.trans_le he,hx.trans ?_⟩⟩
  simp only [Setup.w,sizeAt,dens_cut,Pi.mul_apply,← mul_div_assoc,mul_assoc,← mul_pow]
  rw [mul_sub,mul_div_cancel₀ _ hl.ne',mul_comm (log x) r]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hb.le) (sub_le_sub_right he P.B) _) (rho_nonneg _ _)) P.cp.le

def rowBound (H : Finset ℕ) (x u y : ℕ) (c : ℝ) :=
  ∀ i ∈ stages u y, ∀ h : ℕ, (trial i:ℝ) * (hits H x i h).card ≤ c * expectedStarts H x u

theorem length_rows (P : Setup H S δ C) (hz : LogDepth z α) (hα : 0 < α)
    (hβ : β < 1) (ha : (v/(1-β))^H.card < mainTerm H α / C)
    (hc : ∀ i ≥ P.N, P.Bound i 1 v d) :
    ∀ᶠ x in atTop, rowBound H x (z x) (powerCut (fun _ => β) x) (1+d) := by
  filter_upwards [length_lower P hz hα (sub_pos.mpr hβ) ha,eventually_gt_atTop 0]
    with x hlen hx
  intro i hi h
  let j := Depth.cutoff (z x)
  let p := trial i
  have hp : 0 < p := prm_pos _
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hi' : j ≤ i := (mem_Ico.mp hi).1
  have hq : (p:ℝ) ≤ (x:ℝ)^β := by
    have hu := prm_strictMono.monotone (show i+1 ≤ Depth.cutoff (powerCut (fun _ => β) x) from
      (mem_Ico.mp hi).2)
    rcases Depth.cutoff_le (powerCut (fun _ => β) x) with he|he
    · exact (Nat.cast_le.mpr (hu.trans he)).trans (Nat.floor_le (by positivity))
    have := (mem_Ico.mp hi).2
    omega
  have hg : p.Coprime (primorial (prm j)) := by
    rw [(prm_succ_prime i).coprime_iff_not_dvd,prime_dvd_primorial_iff (prm_succ_prime i)]
    exact not_le.mpr (prm_strictMono (Nat.lt_succ_of_le hi'))
  have hx' : (0:ℝ) < x := Nat.cast_pos.mpr hx
  have hl : (1-β) * log x ≤ log ((↑(x+1:ℕ):ℝ)/p) := by
    have hm := log_le_log hp' hq
    rw [log_rpow hx'] at hm
    rw [Nat.cast_add,Nat.cast_one,log_div (by positivity) hp'.ne']
    linarith only [hm,log_le_log hx' (le_add_of_nonneg_right zero_le_one)]
  let c := -(h : ZMod p)
  have he : (hits H x i h).card ≤ classCount H j p c (x+1) := by
    refine card_le_card fun m hm => ?_
    obtain ⟨hm,hc,hd⟩ := mem_hits.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr hm),eq_neg_of_add_eq_zero_left ?_,?_⟩
    · rw [← Nat.cast_add,ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact hd
    exact fun g h' => coprime_primorial_iff.mpr fun r hr hv =>
      coprime_primorial_iff.mp (hc g h') r hr (hv.trans (prm_strictMono.monotone hi'))
  have ht : 0 < (↑(x+1:ℕ):ℝ)/p := by positivity
  obtain ⟨hb,hw⟩ := hlen.2 _ hl
  have hh := hc j hlen.1 hp hg c (x+1) ht hb hw
  rw [one_mul] at hh
  have hv := mul_le_mul_of_nonneg_right hh (mul_pos ht (show 0 < dens H j from rho_pos P.adm _)).le
  rw [rel_eq P.adm c ht] at hv
  refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr he).trans
    (sub_le_iff_le_add.mp hv)) hp'.le).trans_eq ?_
  rw [show dens H j = rho H (z x) from dens_cut _ _,expectedStarts]
  push_cast
  field_simp
  ring

end
end TupleTransfer.Lower.Collision
