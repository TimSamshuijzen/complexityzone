import BitstringSieve.FactorBands

/-!
Count composite pairs surviving (possibly different) cutoffs. The analytic
input is BoxLevel, an UNSIFTED congruence estimate for integer lattice points.
See QUADRATIC.md for its derivation from the modular hyperbola estimate.
-/
open Finset Real
namespace BitstringSieve.Quad
open Depth
noncomputable section

def doubles (P z w : ℕ) : Finset ℕ :=
  (range (P^2)).filter fun a =>
    2 ≤ a ∧ a+2 < P^2 ∧ ¬a.Prime ∧ ¬(a+2).Prime ∧
    Nat.Coprime a (primorial z) ∧ Nat.Coprime (a+2) (primorial w)

def rectangle (P C q : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico C (2*C)) ×ˢ (Icc 1 (P^2 / C))).filter fun x => q ∣ x.1 * x.2 + 2

def value (x : ℕ × ℕ) := (x.1 * x.2) * (x.1 * x.2 + 2)

def volume (P C q : ℕ) : ℝ :=
  (C : ℝ) * (↑(P^2 / C : ℕ) : ℝ) * ((q : ℝ) - 1) / (q : ℝ)^2

/-- Only divisibility counts on rectangles, with no primality test on either coordinate. -/
def BoxLevel (P z w m : ℕ) : Prop :=
  ∀ C, z ≤ C → C < P → ∀ q, w ≤ q → q < P → q.Prime →
    Level (rectangle P C q) value (volume P C q) (prm m)

def starts (P C q m : ℕ) : Finset ℕ :=
  if C < P then (sift (rectangle P C q) value m ∅).image fun x => x.1 * x.2
  else ∅

theorem starts_le {P z w m C q B : ℕ} (h : BoxLevel P z w m)
    (hc : z ≤ C) (hw : w ≤ B) (hB : 0 < B) (hq : q ∈ primeBand P B) :
    ((starts P C q m).card : ℝ) ≤ sieveCost * ((P : ℝ)^2 / B) * density m := by
  obtain ⟨hb, hp, hu⟩ := mem_filter.mp hq
  have hcost : 0 ≤ sieveCost := by unfold sieveCost; positivity
  have hv : 0 ≤ volume P C q := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.pos
    unfold volume
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hq1)) (sq_nonneg _)
  have hlo := (mem_Ico.mp hb).1
  unfold starts
  split_ifs with hC
  · have hs := sift_upper hv (h C hc hC q (hw.trans hlo) hu hp)
    refine (Nat.cast_le.mpr card_image_le).trans (hs.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (density_pos _).le
    apply mul_le_mul_of_nonneg_left _ hcost
    have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hp.pos
    have hv' : (C : ℝ) * (↑(P^2 / C : ℕ) : ℝ) ≤ (P : ℝ)^2 := by
      exact_mod_cast Nat.mul_div_le (P^2) C
    refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) (Nat.cast_pos.mpr hB)
      (Nat.cast_le.mpr hlo))
    rw [volume, pow_two (q : ℝ), ← div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ hq0).mpr ?_) hq0.le
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hv' hq0.le)
  · rw [card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hcost (by positivity)) (density_pos _).le

def band (P C B m : ℕ) := (primeBand P B).biUnion fun q => starts P C q m

theorem band_le {P z w m C B : ℕ} (h : BoxLevel P z w m)
    (hc : z ≤ C) (hw : w ≤ B) (hm : prm m ≤ w) :
    ((band P C B m).card : ℝ) * (log (prm m))^2 ≤
      10 * sieveCost * (P : ℝ)^2 * rho {0,2} (prm m) := by
  have hb := hm.trans hw
  have hb₀ := (prm_pos m).trans_le hb
  have ht := sum_le_sum (s := primeBand P B) (fun q hq => starts_le h hc hw hb₀ hq)
  rw [← Nat.cast_sum, sum_const, nsmul_eq_mul] at ht
  have hcnt : ((band P C B m).card : ℝ) ≤ _ := (Nat.cast_le.mpr card_biUnion_le).trans ht
  have hcost : 0 ≤ sieveCost := by unfold sieveCost; positivity
  have hs := mul_le_mul (primeBand_bound P B m hb) (single_log m)
    (mul_nonneg (rho_nonneg _ _) (log_prm_nonneg m)) (by positivity)
  have hpos : (0 : ℝ) < B := Nat.cast_pos.mpr hb₀
  refine (mul_le_mul_of_nonneg_right hcnt (sq_nonneg _)).trans ?_
  calc
    _ = (((primeBand P B).card : ℝ) * log (prm m) * (rho {0} (prm m) * log (prm m))) *
        (sieveCost * ((P : ℝ)^2 / B) * rho {0,2} (prm m)) := by rw [density]; ring
    _ ≤ (10 * (B : ℝ) * 1) * (sieveCost * ((P : ℝ)^2 / B) * rho {0,2} (prm m)) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg (by positivity) (rho_nonneg _ _))
    _ = _ := by field_simp; ring

theorem least {P x z : ℕ} (hx : 2 ≤ x) (hu : x < P^2) (hc : ¬x.Prime)
    (hz : Nat.Coprime x (primorial z)) :
    z < x.minFac ∧ x.minFac < P ∧ x.minFac.Prime := by
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hc
  refine ⟨lt_of_not_ge fun h => coprime_primorial_iff.mp hz _ hp h (Nat.minFac_dvd x), ?_, hp⟩
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_left h 2).trans hsq)) hu

theorem doubles_cover {P z w m J K : ℕ} (hz : prm m ≤ z) (hw : prm m ≤ w)
    (hj : P ≤ factor z J) (hk : P ≤ factor w K) :
    doubles P z w ⊆ (range J).biUnion fun i =>
      (range K).biUnion fun j => band P (factor z i) (factor w j) m := by
  intro a ha
  obtain ⟨_,h₂,hu,hl,hr,hc,hd⟩ := mem_filter.mp ha
  have haP : a < P^2 := by omega
  obtain ⟨h₁, h₁', hp⟩ := least h₂ haP hl hc
  obtain ⟨h₃, h₃', hq⟩ := least (by omega : 2 ≤ a+2) hu hr hd
  obtain ⟨i, hi, hci⟩ := cover h₁.le (h₁'.trans_le hj)
  obtain ⟨j, hj', hqj⟩ := cover h₃.le (h₃'.trans_le hk)
  refine mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨j, hj', mem_biUnion.mpr
    ⟨(a+2).minFac, mem_filter.mpr ⟨hqj,hq,h₃'⟩, ?_⟩⟩⟩
  have hC := (mem_Ico.mp hci).1
  rw [starts, if_pos (hC.trans_lt h₁')]
  obtain ⟨d,hd'⟩ := Nat.minFac_dvd a
  refine mem_image.mpr ⟨(a.minFac, d), ?_, hd'.symm⟩
  have hpos : 0 < factor z i := Nat.mul_pos ((prm_pos m).trans_le hz) (by positivity)
  have hlo : 1 ≤ d := by
    by_contra! h
    have : d = 0 := by omega
    rw [this, mul_zero] at hd'
    omega
  have hup : d ≤ P^2 / factor z i := by
    rw [Nat.le_div_iff_mul_le hpos, mul_comm]
    exact (Nat.mul_le_mul_right d hC).trans (hd'.symm.le.trans haP.le)
  have hcop {x y : ℕ} (hy : prm m ≤ y) (hx : Nat.Coprime x (primorial y)) :
      Nat.Coprime x (primorial (prm m)) :=
    coprime_primorial_iff.mpr fun p hp hle => coprime_primorial_iff.mp hx p hp (hle.trans hy)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hci, mem_Icc.mpr ⟨hlo,hup⟩⟩,
    ?_⟩, by simp, ?_⟩
  · change (a+2).minFac ∣ a.minFac * d + 2
    rw [← hd']
    exact Nat.minFac_dvd _
  · change Nat.Coprime ((a.minFac * d) * (a.minFac * d + 2)) _
    rw [← hd']
    exact Nat.coprime_mul_iff_left.mpr ⟨hcop hz hc, hcop hw hd⟩

/-- Each of the J times K factor bands costs the same upper bound. -/
theorem doubles_bound {P z w m J K : ℕ} (h : BoxLevel P z w m)
    (hz : prm m ≤ z) (hw : prm m ≤ w) (hj : P ≤ factor z J) (hk : P ≤ factor w K) :
    ((doubles P z w).card : ℝ) * (log (prm m))^2 ≤
      J * (K * (10 * sieveCost * (P : ℝ)^2 * rho {0,2} (prm m))) := by
  let T i j := band P (factor z i) (factor w j) m
  have hh : (doubles P z w).card ≤ ∑ i ∈ range J, ∑ j ∈ range K, (T i j).card := by
    refine (card_le_card (doubles_cover hz hw hj hk)).trans (card_biUnion_le.trans ?_)
    exact sum_le_sum fun _ _ => card_biUnion_le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (sq_nonneg _)).trans ?_
  simp only [Nat.cast_sum, sum_mul]
  have h₀ (b i : ℕ) : b ≤ factor b i := Nat.le_mul_of_pos_right _ (by positivity)
  have he := sum_le_sum (s := range J) fun i _ =>
    sum_le_sum (s := range K) fun j _ => band_le h (h₀ z i) (h₀ w j) hw
  simpa only [sum_const, card_range, nsmul_eq_mul] using he

end
end BitstringSieve.Quad
