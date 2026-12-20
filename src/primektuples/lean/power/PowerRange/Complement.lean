import MeanSquare.Vaughan.ExponentialSums
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A short complementary-divisor estimate for Vaughan's Type II coefficient.
Pair divisors at the least prime of n before taking absolute values. After
removing the common factor of a pair, their two residual factors lie in the
same short multiplicative interval and have no smaller prime divisor. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ArithmeticFunction.Moebius
open Finset Real
noncomputable section
namespace TupleTransfer.MeanSquare.RootBands.Complement

variable {n p V K w : ℕ}

def strip (V n : ℕ) :=
  ((n.divisors.filter (· ≤ V)).filter (fun d => ¬n.minFac ∣ d)).filter
    (fun d => V < n.minFac*d)

lemma mem_strip {d : ℕ} : d ∈ strip V n ↔
    d ∣ n ∧ n ≠ 0 ∧ d ≤ V ∧ ¬n.minFac ∣ d ∧ V < n.minFac*d := by
  simp only [strip,mem_filter,Nat.mem_divisors];tauto

private lemma mobius_flip (hp : p.Prime) {d : ℕ} (hd : ¬p ∣ d) :
    (μ (p*d):ℝ) = -(μ d:ℝ) := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one,ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring

/-- Only divisors d with V < p*d and d ≤ V remain. Their complementary
divisors n/(p*d) are strictly below n/V, but at least n/(p*V). -/
theorem signed_strip (V : ℕ) (hn : n ≠ 1) :
    vaughanTypeIICoeff (R:=ℝ) V n = -∑ d ∈ strip V n, (μ d:ℝ) := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn
  let s := n.divisors.filter (· ≤ V)
  let t := s.filter (fun d => ¬p ∣ d)
  have he : ∑ d ∈ t with p*d ≤ V, -(μ d:ℝ) = ∑ d ∈ s with p ∣ d, (μ d:ℝ) := by
    refine sum_bij_ne_zero (fun d _ _ => p*d) ?_ ?_ ?_ ?_
    · intro d hd _
      obtain ⟨hd,hv⟩ := mem_filter.mp hd
      obtain ⟨hd,hpd⟩ := mem_filter.mp hd
      obtain ⟨hdiv,hn'⟩ := Nat.mem_divisors.mp (mem_filter.mp hd).1
      have h := (hp.coprime_iff_not_dvd.mpr hpd).mul_dvd_of_dvd_of_dvd
        (Nat.minFac_dvd n) hdiv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h,hn'⟩,hv⟩,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp.pos
    · intro b hb hne
      obtain ⟨hb,hd⟩ := mem_filter.mp hb
      obtain ⟨hdv,hv⟩ := mem_filter.mp hb
      obtain ⟨hdv,hn'⟩ := Nat.mem_divisors.mp hdv
      obtain ⟨d,rfl⟩ := hd
      have hpd : ¬ p ∣ d := by
        intro hpd
        have hsq : ¬ Squarefree (p*d) := fun h =>
          Nat.squarefree_iff_prime_squarefree.mp h p hp (mul_dvd_mul_left _ hpd)
        exact hne (by rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq,Int.cast_zero])
      have hd' : d ∣ n := dvd_trans (dvd_mul_left _ _) hdv
      have hs : d ∈ s := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd',hn'⟩,
        (Nat.le_mul_of_pos_left d hp.pos).trans hv⟩
      rw [mobius_flip hp hpd] at hne
      exact ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hpd⟩,hv⟩,hne,rfl⟩
    · intro d hd _
      exact (mobius_flip hp (mem_filter.mp (mem_filter.mp hd).1).2).symm
  rw [vaughanTypeIICoeff_apply_of_ne_one V hn]
  change -(∑ d ∈ s, (μ d:ℝ)) = _
  rw [← sum_filter_add_sum_filter_not s (fun d => p ∣ d),← he,sum_neg_distrib]
  change -(-_ + ∑ d ∈ t, (μ d:ℝ)) = _
  rw [← sum_filter_add_sum_filter_not t (fun d => p*d ≤ V),neg_add_cancel_left]
  simp only [strip,t,s,p,not_le]

def rough (p u : ℕ) : Prop := ∀ k ∈ Icc 1 (p-1), u.Coprime k

open scoped Classical in
def box (V K w : ℕ) : Finset ℕ :=
  (Ioc 0 K).filter (fun u => V < w*u ∧ w*u ≤ w.minFac*V ∧ rough w.minFac u)

lemma mem_box {u : ℕ} : u ∈ box V K w ↔
    u ∈ Ioc 0 K ∧ V < w*u ∧ w*u ≤ w.minFac*V ∧ rough w.minFac u := by
  classical
  exact mem_filter

private lemma harmonic_window {a : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) :
    ∑ i ∈ Icc a (p^2*a), (i:ℝ)⁻¹ ≤ 4*log p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have h1 := harmonic_le_one_add_log (p^2*a)
  have h2 := log_add_one_le_harmonic (a-1)
  rw [harmonic_eq_sum_Icc] at h1 h2
  rw [Nat.sub_add_cancel ha] at h2
  push_cast at h1 h2
  rw [Real.log_mul (by positivity) ha'.ne',Real.log_pow] at h1
  norm_num only [Nat.cast_ofNat] at h1
  have hh : a-1 ≤ p^2*a :=
    (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ (by
      have : 0 < p := by omega
      positivity))
  have hs := sum_Ioc_consecutive (fun i : ℕ => (i:ℝ)⁻¹) (Nat.zero_le (a-1)) hh
  simp only [← Icc_succ_left_eq_Ioc,Order.succ_eq_add_one,Nat.zero_add,Nat.sub_add_cancel ha] at hs
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hp'
  linarith only [h1,h2,hs,hl,Real.log_two_gt_d9]

/-- Multiplication by every k < p gives disjoint translates. They
all lie in a window of ratio at most p². -/
theorem box_mass (V K w : ℕ) :
    ∑ u ∈ box V K w, (u:ℝ)⁻¹ ≤ 4 := by
  rcases (box V K w).eq_empty_or_nonempty with h|h
  · simp [h]
  let p := w.minFac
  let a := (box V K w).min' h
  have ha : a ∈ box V K w := min'_mem _ _
  obtain ⟨ha',h1,h2,_⟩ := mem_box.mp ha
  have hw : 0 < w := by
    by_contra! hh
    have : w = 0 := by omega
    simp [this] at h1
  have hp : 2 ≤ p := by
    by_contra! hh
    have hh' : w.minFac ≤ 1 := Nat.le_of_lt_succ hh
    exact h1.not_ge (h2.trans (by simpa using Nat.mul_le_mul_right V hh'))
  have ha0 := (mem_Ioc.mp ha').1
  let S := box V K w ×ˢ Icc 1 (p-1)
  let f : ℕ × ℕ → ℕ := fun x => x.1*x.2
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    rintro ⟨u,i⟩ hi ⟨v,j⟩ hj he
    obtain ⟨hu,hi⟩ := mem_product.mp hi
    obtain ⟨hv,hj⟩ := mem_product.mp hj
    change u*i = v*j at he
    have hu' := mem_box.mp hu
    have hv' := mem_box.mp hv
    have hd : u ∣ v := (hu'.2.2.2 j hj).dvd_of_dvd_mul_right (he ▸ dvd_mul_right u i)
    have hd' : v ∣ u := (hv'.2.2.2 i hi).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right v j)
    obtain rfl := Nat.dvd_antisymm hd hd'
    have hpos : 0 < u := (mem_Ioc.mp hu'.1).1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hpos he)
  have hsub : S.image f ⊆ Icc a (p^2*a) := by
    refine image_subset_iff.mpr ?_
    rintro ⟨u,i⟩ hi
    obtain ⟨hu,hi⟩ := mem_product.mp hi
    have hi' := mem_Icc.mp hi
    have ha' : a ≤ u := min'_le _ _ hu
    have hu' : w*u ≤ p*V := (mem_box.mp hu).2.2.1
    have hu'' : u ≤ p*a := by
      apply (Nat.mul_le_mul_left_iff hw).mp
      exact (hu'.trans (Nat.mul_le_mul_left _ h1.le)).trans_eq (by ring)
    refine mem_Icc.mpr ⟨ha'.trans (Nat.le_mul_of_pos_right _ hi'.1),?_⟩
    change u*i ≤ _
    exact (Nat.mul_le_mul hu'' (hi'.2.trans (Nat.sub_le p 1))).trans_eq (by ring)
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => (i:ℝ)⁻¹) hsub
    (fun _ _ _ => by positivity)
  rw [sum_image hinj,sum_product] at he
  simp only [f,Nat.cast_mul,mul_inv,← mul_sum,← sum_mul] at he
  have ht := log_add_one_le_harmonic (p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),harmonic_eq_sum_Icc] at ht
  push_cast at ht
  have hp' := Real.log_pos (by exact_mod_cast (show 1 < p by omega) : (1:ℝ) < p)
  apply (mul_le_mul_iff_left₀ hp').mp
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (he.trans (harmonic_window ha0 hp))

/- If d,e are in the strip, put g = gcd(d,e) and w = p*g.
Writing u = d/g and v = e/g, the common multiple w*u*v divides n.
Thus the two complementary divisors are v and u times the same integer. -/
abbrev Index := Σ _ : ℕ, ℕ × ℕ

def triples (V K : ℕ) : Finset Index :=
  (Ioc 0 K).sigma (fun w => box V K w ×ˢ box V K w)

def modulus (z : Index) := z.1 * (z.2.1 * z.2.2)

private def encode (n : ℕ) (x : ℕ × ℕ) : Index :=
  let g := x.1.gcd x.2
  ⟨n.minFac*g, (x.1/g,x.2/g)⟩

private lemma recover (x : ℕ × ℕ) :
    let z := encode n x
    (z.1*z.2.1,z.1*z.2.2) = (n.minFac*x.1,n.minFac*x.2) := by
  simp only [encode,mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

private lemma encoded_mem (hn : n ∈ Ioc 0 K) (hn' : n ≠ 1)
    {d e : ℕ} (hd : d ∈ strip V n) (he : e ∈ strip V n) :
    encode n (d,e) ∈ (triples V K).filter (fun z => modulus z ∣ n) := by
  obtain ⟨hn0,hnK⟩ := mem_Ioc.mp hn
  let p := n.minFac
  let g := d.gcd e
  let w := p*g
  let u := d/g
  let v := e/g
  have hp : p.Prime := Nat.minFac_prime hn'
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e
    (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨(mem_strip.mp hd).1,hn0.ne'⟩))
  have hdg : g ∣ d := Nat.gcd_dvd_left _ _
  have heg : g ∣ e := Nat.gcd_dvd_right _ _
  have hu : g*u = d := Nat.mul_div_cancel' hdg
  have hv : g*v = e := Nat.mul_div_cancel' heg
  have hdiv {b} (hb : b ∈ strip V n) : p*b ∣ n := by
    have hh := mem_strip.mp hb
    exact (hp.coprime_iff_not_dvd.mpr hh.2.2.2.1).mul_dvd_of_dvd_of_dvd
      (Nat.minFac_dvd n) hh.1
  have hwu : w*u ∣ n := by rw [show w*u = p*d by unfold w;rw [mul_assoc,hu]];exact hdiv hd
  have hwv : w*v ∣ n := by rw [show w*v = p*e by unfold w;rw [mul_assoc,hv]];exact hdiv he
  have hw : w ∣ n := dvd_trans (dvd_mul_right _ _) hwu
  have hw' : 0 < w := Nat.mul_pos hp.pos hg
  have hw2 : 2 ≤ w := hp.two_le.trans (Nat.le_mul_of_pos_right _ hg)
  have heq : w.minFac = p := by
    refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)) ?_
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : w ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd _) hw)
  have hbox {b z} (hb : b ∈ strip V n) (hz : g*z = b) (hwz : w*z ∣ n) :
      z ∈ box V K w := by
    have hdv : z ∣ n := dvd_trans (dvd_mul_left _ _) hwz
    have ht := mem_strip.mp hb
    rw [mem_box,heq,show w*z = p*b by unfold w;rw [mul_assoc,hz]]
    refine ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hdv,hn0.ne'⟩),
      (Nat.le_of_dvd hn0 hdv).trans hnK⟩,ht.2.2.2.2,Nat.mul_le_mul_left p ht.2.2.1,?_⟩
    intro k hk
    have hk' := mem_Icc.mp hk
    have hkp : k < p := by have := hp.pos;omega
    exact (Nat.coprime_of_lt_minFac (by omega : k ≠ 0) hkp).of_dvd_left hdv
  change (⟨w,(u,v)⟩ : Index) ∈ _
  refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_Ioc.mpr
    ⟨hw',(Nat.le_of_dvd hn0 hw).trans hnK⟩,mem_product.mpr ⟨hbox hd hu hwu,hbox he hv hwv⟩⟩,?_⟩
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  exact (Nat.dvd_div_iff_mul_dvd hw).mp (hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_div_of_mul_dvd hwu) (Nat.dvd_div_of_mul_dvd hwv))

private lemma count_at (hV : 0 < V) (hn : n ∈ Ioc 0 K) :
    (vaughanTypeIICoeff (R:=ℝ) V n)^2 ≤
      ∑ z ∈ triples V K, if modulus z ∣ n then (1:ℝ) else 0 := by
  by_cases hn' : n = 1
  · subst n
    rw [vaughanTypeIICoeff_eq_zero_of_le (show 1 ≤ V from hV),sq,zero_mul]
    exact sum_nonneg fun _ _ => by split <;> norm_num
  have hinj : Function.Injective (encode n) := by
    intro x y he
    have hh := (recover (n:=n) x).symm.trans
      ((congrArg (fun z : Index => (z.1*z.2.1,z.1*z.2.2)) he).trans (recover y))
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.minFac_pos _) (congrArg Prod.fst hh))
      (Nat.eq_of_mul_eq_mul_left (Nat.minFac_pos _) (congrArg Prod.snd hh))
  have hc := card_le_card_of_injOn (s:=strip V n ×ˢ strip V n)
    (t:=(triples V K).filter (fun z => modulus z ∣ n)) (encode n)
    (fun x hx => encoded_mem hn hn' (mem_product.mp hx).1 (mem_product.mp hx).2) hinj.injOn
  have ha : |∑ d ∈ strip V n, (μ d:ℝ)| ≤ #(strip V n) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp))
    intro d _
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  rw [signed_strip V hn',neg_sq,← sq_abs,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [card_product] at hc
  exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (by rw [sq];exact_mod_cast hc)

private lemma multiples (K d : ℕ) :
    (∑ n ∈ Ioc 0 K, if d ∣ n then (1:ℝ) else 0) ≤ K * (d:ℝ)⁻¹ := by
  rw [← Icc_succ_left_eq_Ioc,← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one,Nat.zero_add,Nat.add_sub_cancel]
  simp_rw [add_comm 1]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.card_multiples,← div_eq_mul_inv]
  exact Nat.cast_div_le

/-- At fixed w the double reciprocal sum of the two residual
complementary factors costs at most 16. -/
private lemma reciprocal (V K : ℕ) :
    ∑ z ∈ triples V K, (modulus z:ℝ)⁻¹ ≤ 16*(log K+1) := by
  unfold triples
  rw [sum_sigma]
  refine (sum_le_sum (g:=fun w : ℕ => 16*(w:ℝ)⁻¹) ?_).trans ?_
  · intro w _
    rw [sum_product]
    simp only [modulus,Nat.cast_mul,mul_inv,← mul_sum,← sum_mul]
    have h := pow_le_pow_left₀ (show 0 ≤ ∑ u ∈ box V K w, (u:ℝ)⁻¹ by positivity)
      (box_mass V K w) 2
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (w:ℝ)⁻¹ by positivity)]
  rw [← mul_sum,← Icc_succ_left_eq_Ioc]
  have hh := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  rw [add_comm (log K)]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

/-- A single logarithm suffices for the Type II moment, uniformly
over the summation limit K and every positive Vaughan cutoff V. -/
theorem moment (hV : 0 < V) (K : ℕ) :
    ∑ n ∈ Ioc 0 K, (vaughanTypeIICoeff (R:=ℝ) V n)^2 ≤
      K * (16 * (log K + 1)) := by
  refine (sum_le_sum fun _ hn => count_at hV hn).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun z _ => multiples K (modulus z)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (reciprocal V K) (by positivity)

end TupleTransfer.MeanSquare.RootBands.Complement
