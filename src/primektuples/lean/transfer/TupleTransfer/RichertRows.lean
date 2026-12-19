import TupleTransfer.AlmostPairs
import TupleTransfer.PairRows

/-!
# Richert weights on a fixed sifted set

The progression estimate here counts every hit, including those after
the first one. Both the count and the weight refer to the initial sieve.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Richert
open Collision Grid
noncomputable section

variable {H : Finset ℕ} {u v x p h : ℕ} {a b c : ℝ}

def band (u v : ℕ) := (v+1).primesBelow \ (u+1).primesBelow

theorem mem_band : p ∈ band u v ↔ p.Prime ∧ u < p ∧ p ≤ v := by
  simp only [band,mem_sdiff,Nat.mem_primesBelow,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hv,hp⟩,hu⟩
    exact ⟨hp,lt_of_not_ge (fun h => hu ⟨h,hp⟩),hv⟩
  · rintro ⟨hp,hu,hv⟩
    exact ⟨⟨hv,hp⟩,fun h => (not_le_of_gt hu) h.1⟩

theorem weighted_depth {z : ℕ → ℕ} (hz : LogDepth z a) (ha : 0 < a) :
    Tendsto (fun x : ℕ => Mertens.weighted (z x)/log x) atTop (𝓝 a) := by
  have he : Tendsto (fun x : ℕ => Mertens.err (z x)/log x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (Mertens.log_grows.const_div_atTop (2+Mertens.allowance))
    filter_upwards [(hz.grows ha).eventually Mertens.err_bound] with x hx
    rw [Function.comp_apply,abs_div,abs_of_nonneg (log_natCast_nonneg x)]
    exact div_le_div_of_nonneg_right hx (log_natCast_nonneg x)
  unfold LogDepth at hz
  simpa only [Mertens.err,sub_div,sub_add_cancel,zero_add] using he.add hz

/-! The starting depth and the upper endpoint of the weights can vary
with the dimension. The two-offset estimates below use the original table. -/
namespace Weights

variable {α β v₀ e S δ C : ℝ} {z : ℕ → ℕ}

def fee (b : ℝ) (x p : ℕ) := b - log p / log x
def row (H : Finset ℕ) (u x h p : ℕ) := (sifted H u x).filter (fun n => p ∣ n+h)
def charge (b : ℝ) (x m : ℕ) (I : Finset ℕ) := ∑ p ∈ I, if p ∣ m then fee b x p else 0
def total (H : Finset ℕ) (u : ℕ) (b : ℝ) (x h : ℕ) (I : Finset ℕ) :=
  ∑ n ∈ sifted H u x, charge b x (n+h) I

theorem rows (P : Setup H S δ C) (hz : LogDepth z α) (hα : 0 < α)
    (hb : b < 1) (hs : (v₀/(1-b))^H.card < mainTerm H α / C)
    (hbound : ∀ i ≥ P.N, P.Bound i 1 v₀ e) (hc : 1 + e ≤ c) :
    ∀ᶠ x in atTop, ∀ p ∈ band (z x) (atExponent b x), ∀ h,
      (p:ℝ) * (row H (z x) x h p).card ≤ c * expectedStarts H x (z x) := by
  have ha := P.adm
  filter_upwards [length_lower P hz hα (sub_pos.mpr hb) hs,eventually_gt_atTop 0]
    with x hlen hx
  intro p hmem h
  obtain ⟨hpr,hlo,hhi⟩ := mem_band.mp hmem
  let i := Depth.cutoff (z x)
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have hq : (p:ℝ) ≤ (x:ℝ)^b :=
    (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
  have hg : p.Coprime (primorial (prm i)) := by
    rw [cutoff_primorial,hpr.coprime_iff_not_dvd,prime_dvd_primorial_iff hpr]
    exact not_le.mpr hlo
  have hx' : (0:ℝ) < x := Nat.cast_pos.mpr hx
  have hl : (1-b) * log x ≤ log ((↑(x+1:ℕ):ℝ)/p) := by
    have hm := log_le_log hp' hq
    rw [log_rpow hx'] at hm
    rw [Nat.cast_add,Nat.cast_one,log_div (by positivity) hp'.ne']
    linarith only [hm,log_le_log hx' (le_add_of_nonneg_right zero_le_one)]
  let r := -(h : ZMod p)
  have hs : (row H (z x) x h p).card ≤ classCount H i p r (x+1) := by
    refine card_le_card fun m hm => ?_
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨hm,hm'⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hm,eq_neg_of_add_eq_zero_left ?_,?_⟩
    · rw [← Nat.cast_add,ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact hd
    · simpa only [i,cutoff_primorial] using hm'
  have ht : 0 < (↑(x+1:ℕ):ℝ)/p := by positivity
  obtain ⟨hl',hw⟩ := hlen.2 _ hl
  have hh := hbound i hlen.1 hpr.pos hg r (x+1) ht hl' hw
  rw [one_mul] at hh
  have hd := mul_le_mul_of_nonneg_right hh (mul_pos ht (show 0 < dens H i from rho_pos ha _)).le
  rw [rel_eq ha r ht] at hd
  refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hs).trans
    (sub_le_iff_le_add.mp hd)) hp'.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (rho_nonneg _ _)))
  rw [show dens H i = rho H (z x) from dens_cut _ _,expectedStarts]
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem fee_nn (hx : 1 < x) (hp : p.Prime) (hu : p ≤ atExponent b x) :
    0 ≤ fee b x p := by
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hh := log_le_log (Nat.cast_pos.mpr hp.pos : (0:ℝ) < p)
    ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity : (0:ℝ) ≤ (x:ℝ)^b)))
  rw [log_rpow (by positivity)] at hh
  exact sub_nonneg.mpr ((div_le_iff₀ (log_pos hx')).mpr hh)

def price (b : ℝ) (x u v : ℕ) :=
  b * (Mertens.mass v - Mertens.mass u) -
    (Mertens.weighted v - Mertens.weighted u) / log x

theorem price_eq (b : ℝ) (hu : u ≤ v) (x : ℕ) :
    price b x u v = ∑ p ∈ band u v, fee b x p * Mertens.weight p := by
  have hs : (u+1).primesBelow ⊆ (v+1).primesBelow := by
    intro p hp
    obtain ⟨hl,hp⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,hp⟩
  simp only [price,Mertens.mass,Mertens.weighted,← sum_sdiff_eq_sub hs,band,fee,
    mul_sum,sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem price_limit (β : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x => price β x (atExponent a x) (atExponent b x)) atTop
      (𝓝 (β * log (b/a) - (b-a))) := by
  have hu := atExponent_depth ha
  have hv := atExponent_depth hb
  obtain ⟨k,hk⟩ := Mertens.mass_limit_exists
  have hh := (hk.comp (hv.grows hb)).sub (hk.comp (hu.grows ha))
  have hl := (show Tendsto (fun x : ℕ => log (atExponent b x) / log x) atTop (𝓝 b)
    from hv).div hu ha.ne'
  have ht := ((hh.add (hl.log (by positivity))).const_mul β).sub
    ((weighted_depth hv hb).sub (weighted_depth hu ha))
  rw [sub_self,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [(hu.grows ha).eventually (eventually_gt_atTop 1),
    (hv.grows hb).eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with x hx hy hz
  have hp (n : ℕ) (hn : 1 < n) := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  simp only [Function.comp_apply,Pi.div_apply,Pi.sub_apply,Pi.add_apply,price]
  rw [div_div_div_cancel_right₀ (hp x hz).ne',log_div (hp _ hy).ne' (hp _ hx).ne']
  ring

end Weights

def base := atExponent (1/8)
def fee (x p : ℕ) := 3/8 - log p / log x
def row (H : Finset ℕ) (x h p : ℕ) := (sifted H (base x) x).filter (fun n => p ∣ n+h)
def charge (x m : ℕ) (I : Finset ℕ) := ∑ p ∈ I, if p ∣ m then fee x p else 0
def total (H : Finset ℕ) (x h : ℕ) (I : Finset ℕ) :=
  ∑ n ∈ sifted H (base x) x, charge x (n+h) I

theorem base_depth : LogDepth base (1/8) := atExponent_depth (by norm_num)

theorem rows (ha : Admissible H) (hk : H.card = 2) (hb : b < 1)
    {j : ℕ} (hj : 120 ≤ j) (hj' : j ≤ 840) (he : height 60 j * (1/8) < 1-b)
    (hc : 1 + (PairTable.hi j : ℝ)/10000000000 ≤ c) :
    ∀ᶠ x in atTop, ∀ p ∈ band (base x) (atExponent b x), ∀ h,
      (p:ℝ) * (row H x h p).card ≤ c * expectedStarts H x (base x) := by
  have hp := height_lt (by decide : 0 < 60) (by omega : 2*60 ≤ j)
  have hr := sub_pos.mpr hb
  have hv : height 60 j / (1-b) * (1/8) < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr,one_mul]
    exact he
  obtain ⟨C,hC,hC'⟩ := choose_scale ha (by omega) (by norm_num)
    (div_pos (zero_lt_one.trans hp) hr) hv
  obtain ⟨P⟩ := setup_exists ha (by omega) (slack_lt (by decide : 0 < 10000000000))
    (by positivity : (0:ℝ) < 1/↑(10000000000:ℕ)) hC
  have hc' : Certificate H.card 60 10000000000 840 20000 32000 PairTable.lo PairTable.hi :=
    by rw [hk]; exact PairTable.certificate
  exact Weights.rows P base_depth (by norm_num) hb hC'
    (fun i hi => (hc'.proves P i hi j hj hj').1) hc

theorem fee_nn (hx : 1 < x) (hp : p.Prime) (hu : p ≤ atExponent (3/8) x) :
    0 ≤ fee x p :=
  Weights.fee_nn hx hp hu

def price (x u v : ℕ) :=
  3/8 * (Mertens.mass v - Mertens.mass u) -
    (Mertens.weighted v - Mertens.weighted u) / log x

theorem price_eq (hu : u ≤ v) (x : ℕ) :
    price x u v = ∑ p ∈ band u v, fee x p * Mertens.weight p :=
  Weights.price_eq (3/8) hu x

theorem price_limit (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x => price x (atExponent a x) (atExponent b x)) atTop
      (𝓝 (3/8 * log (b/a) - (b-a))) :=
  Weights.price_limit (3/8) ha hb

end
end TupleTransfer.Lower.Richert
