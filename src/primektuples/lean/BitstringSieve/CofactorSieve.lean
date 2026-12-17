import BitstringSieve.AdjacentRecovery

/-!
The binary weight below the fifth root. Two trial pairs on opposite
members give a linear correction with all tested products at most X.
The analytic supply of these pairs is discussed in COFACTOR_SIEVE.md.
-/

open Finset BitstringSieve.OvertoneLedger BitstringSieve.JointSieve
  BitstringSieve.OrderedTrials BitstringSieve.CompanionCounts

namespace BitstringSieve.CofactorSieve

variable {u X m t p q : ℕ}

/-- This permits both the fifth-root sample and the lower cutoffs of
the two-prescribed-prime estimate. -/
def sifted (u m : ℕ) : Prop :=
  1 < m ∧ Squarefree m ∧ m < (u+1)^7 ∧ ∀ p ∈ m.primeFactors, u < p

theorem include_old (hm : eligible u m) : sifted u m :=
  ⟨hm.1,hm.2.1,hm.2.2.1.trans_le (Nat.pow_le_pow_right (by omega) (by decide)),hm.2.2.2⟩

theorem factor_count (hm : sifted u m) :
    1 ≤ m.primeFactors.card ∧ m.primeFactors.card ≤ 6 := by
  obtain ⟨hl,hs,hh,hp⟩ := hm
  have he := Nat.prod_primeFactors_of_squarefree hs
  constructor
  · by_contra! h
    rw [card_eq_zero.mp (by omega : m.primeFactors.card = 0), prod_empty] at he
    omega
  by_contra! h
  apply (not_le.mpr hh)
  calc
    _ ≤ (u+1)^m.primeFactors.card := Nat.pow_le_pow_right (by omega) h
    _ = ∏ _p ∈ m.primeFactors, (u+1) := (prod_const _).symm
    _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod' hp
    _ = m := he

/-- All factors other than an omitted large prime are trials. -/
theorem trial_range (hm : sifted u m) :
    (trials m).card ≤ m.primeFactors.card ∧
    m.primeFactors.card ≤ (trials m).card + 1 ∧
    (5 ≤ m.primeFactors.card → (trials m).card = m.primeFactors.card) := by
  refine ⟨card_filter_le _ _,?_⟩
  by_cases h : ∀ p ∈ m.primeFactors, p*p ≤ m
  · simp [trials,filter_eq_self.mpr h]
  push_neg at h
  obtain ⟨p,hp,hbig⟩ := h
  let R := m.primeFactors.erase p
  have hc : R.card = m.primeFactors.card-1 := card_erase_of_mem hp
  have he : p * (∏ q ∈ R, q) = m := by
    rw [show R = m.primeFactors.erase p from rfl, mul_prod_erase _ (fun q : ℕ => q) hp,
        Nat.prod_primeFactors_of_squarefree hm.2.1]
  have lt : (∏ q ∈ R, q) < p := by
    apply lt_of_not_ge
    intro h'
    exact (not_le.mpr hbig) ((Nat.mul_le_mul_left p h').trans_eq he)
  constructor
  · have hs : R ⊆ trials m := by
      intro q hq
      have hq' := mem_of_mem_erase hq
      have hl := (Nat.prime_of_mem_primeFactors hq').pos
      have hr : 0 < ∏ q ∈ R, q :=
        prod_pos fun r h => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase h)).pos
      have hh := Nat.le_of_dvd hr (dvd_prod_of_mem (fun z : ℕ => z) hq)
      exact mem_filter.mpr ⟨hq',(Nat.mul_le_mul (hh.trans lt.le) hh).trans_eq he⟩
    have := card_le_card hs
    omega
  · intro h
    have hlow : (u+1)^4 ≤ ∏ q ∈ R, q := by
      calc
        _ ≤ (u+1)^R.card := Nat.pow_le_pow_right (by omega) (by omega)
        _ = ∏ _q ∈ R, (u+1) := (prod_const _).symm
        _ ≤ ∏ q ∈ R, q := prod_le_prod' fun q hq => hm.2.2.2 q (mem_of_mem_erase hq)
    exfalso
    apply (not_le.mpr hm.2.2.1)
    calc
      _ ≤ (u+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = (u+1)^4 * (u+1)^4 := pow_add (u+1) 4 4
      _ ≤ p * (∏ q ∈ R, q) := Nat.mul_le_mul (hlow.trans lt.le) hlow
      _ = m := he

theorem semi_trial (hs : Squarefree m) (hc : m.primeFactors.card = 2) :
    (trials m).card = 1 := by
  obtain ⟨p,q,hne,he⟩ := card_eq_two.mp hc
  have hp := (Nat.prime_of_mem_primeFactors (show p ∈ m.primeFactors by simp [he])).pos
  have hq := (Nat.prime_of_mem_primeFactors (show q ∈ m.primeFactors by simp [he])).pos
  have hl := Nat.prod_primeFactors_of_squarefree hs
  rw [he, prod_insert (by simpa using hne), prod_singleton] at hl
  unfold trials
  rw [he, ← hl]
  rcases lt_or_gt_of_ne hne with h|h
  · have h₁ := Nat.mul_lt_mul_of_pos_left h hp
    have h₂ := Nat.mul_lt_mul_of_pos_right h hq
    rw [show ({q} : Finset ℕ) = insert q ∅ from rfl, filter_insert, filter_insert]
    simp [h₁.le, not_le.mpr h₂]
  · have h₁ := Nat.mul_lt_mul_of_pos_left h hp
    have h₂ := Nat.mul_lt_mul_of_pos_right h hq
    rw [show ({q} : Finset ℕ) = insert q ∅ from rfl, filter_insert, filter_insert]
    simp [h₂.le, not_le.mpr h₁]

def roster : List Row :=
  [⟨0,0,0,1⟩, ⟨1,1,0,0⟩, ⟨2,3,1,0⟩, ⟨3,3,1,0⟩,
   ⟨3,7,6,0⟩, ⟨4,7,6,0⟩, ⟨5,15,25,0⟩, ⟨6,31,90,0⟩]

theorem classify (hm : sifted u m) : row m m ∈ roster := by
  have hs := hm.2.1
  obtain ⟨lo,hi⟩ := factor_count hm
  obtain ⟨ha,hb,hc⟩ := trial_range hm
  have hd := semi_trial hs
  have he : m.primeFactors.card = 1 → (trials m).card = 0 := by
    intro h
    have hp := (prime_iff_single hs).mpr h
    have hh := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    rw [mul_one] at hh
    simp [trials,hp.primeFactors,filter_singleton,not_le.mpr hh]
  have eq : hits m m = (trials m).card := rfl
  simp only [row,eq,tau_eq hs,tau3_eq hs,primeBit,prime_iff_single hs]
  interval_cases m.primeFactors.card <;> interval_cases (trials m).card <;>
    first | decide | omega

def below (t : ℕ) := (edges (trials t)).filter fun z => (z.1*z.2)^2 < t
def aboveRoot (t : ℕ) := (edges (trials t)).filter fun z => t < (z.1*z.2)^2

/-- Independent orientation. The extra divisor test is a*b*c*d. -/
def shortPairs (X m t : ℕ) :=
  ((below m) ×ˢ (aboveRoot t)).filter fun z =>
    (z.1.1*z.1.2)*(z.2.1*z.2.2) ≤ X

def bonus (X m t : ℕ) := (shortPairs X m t).card + (shortPairs X t m).card

theorem pair_test {a b c d : ℕ} (h : ((a,b),(c,d)) ∈ shortPairs X m t) :
    a*b ∣ m ∧ c*d ∣ t ∧ a*b*(c*d) ≤ X := by
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp h).1
  exact ⟨(edge_divisor (mem_filter.mp hl).1).2.2.2,
    (edge_divisor (mem_filter.mp hr).1).2.2.2,(mem_filter.mp h).2⟩

/-- If two trials cross the square root, every prime divisor is a trial. -/
theorem all_trials (h : (p,q) ∈ aboveRoot t) : trials t = t.primeFactors := by
  obtain ⟨hz,hh⟩ := mem_filter.mp h
  change t < (p*q)^2 at hh
  obtain ⟨hp,hq,_,hd⟩ := edge_divisor hz
  let e := t / (p*q)
  have he : p*q*e = t := Nat.mul_div_cancel' hd
  have he' : e < p*q := by
    by_contra! hle
    rw [sq] at hh
    exact (not_le.mpr hh) ((Nat.mul_le_mul_left _ hle).trans_eq he)
  have hpos := (Nat.mem_primeFactors.mp (mem_filter.mp (mem_edges.mp hz).1).1).2.2
  have ep : 0 < e := Nat.pos_of_ne_zero (fun hn => hpos (by rw [← he,hn,mul_zero]))
  apply filter_eq_self.mpr
  intro r hr
  have hdiv := Nat.dvd_of_mem_primeFactors hr
  rw [← he] at hdiv
  rcases (Nat.prime_of_mem_primeFactors hr).dvd_mul.mp hdiv with hleft|hright
  · rcases (Nat.prime_of_mem_primeFactors hr).dvd_mul.mp hleft with hp'|hq'
    · rw [← (hp.dvd_iff_eq (Nat.prime_of_mem_primeFactors hr).ne_one).mp hp']
      exact (mem_filter.mp (mem_edges.mp hz).1).2
    · rw [← (hq.dvd_iff_eq (Nat.prime_of_mem_primeFactors hr).ne_one).mp hq']
      exact (mem_filter.mp (mem_edges.mp hz).2.1).2
  · have hl := Nat.le_of_dvd ep hright
    exact (Nat.mul_le_mul (hl.trans he'.le) hl).trans_eq he

theorem high_empty (hm : sifted u m) (h : (trials m).card ≤ 2) :
    aboveRoot m = ∅ := by
  ext ⟨p,q⟩
  simp only [not_mem_empty,iff_false]
  intro hz
  have he := all_trials hz
  have h₁ : 2 ≤ (trials m).card := by
    obtain ⟨hp,hq,hpq⟩ := mem_edges.mp (mem_filter.mp hz).1
    exact one_lt_card.mpr ⟨p,hp,q,hq,hpq.ne⟩
  have hc : m.primeFactors.card = 2 := by rw [← he]; omega
  have := semi_trial hm.2.1 hc
  omega

theorem pair_population (m : ℕ) :
    (below m).card + (aboveRoot m).card ≤ (edges (trials m)).card := by
  have h : Disjoint (below m) (aboveRoot m) := by
    refine disjoint_left.mpr fun z hl hr => ?_
    exact (not_le.mpr (mem_filter.mp hl).2) (mem_filter.mp hr).2.le
  rw [← card_union_of_disjoint h]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem rect (X m t : ℕ) :
    (shortPairs X m t).card ≤ (below m).card * (aboveRoot t).card :=
  (card_filter_le _ _).trans_eq (card_product _ _)

theorem bonus_cap (X m t : ℕ) :
    bonus X m t ≤ (edges (trials m)).card * (edges (trials t)).card := by
  apply (Nat.add_le_add (rect X m t) (rect X t m)).trans
  apply le_trans _ (Nat.mul_le_mul (pair_population m) (pair_population t))
  rw [add_mul,mul_add,mul_add]
  rw [mul_comm (below t).card (aboveRoot m).card]
  omega

def edgeSlots (x : Row) : ℤ := x.i*(x.i-1)/2

theorem slots (m : ℕ) : edgeSlots (row m m) = (edges (trials m)).card := by
  change (↑(trials m).card * ((trials m).card - (1:ℤ))) / 2 = _
  rw [← edge_count]
  omega

set_option maxHeartbeats 1500000 in
theorem wide_table :
    ∀ x ∈ roster, ∀ y ∈ roster,
      9 * binaryWeight x y + 2 * (if x.i ≤ 2 ∧ y.i ≤ 2 then 0
        else edgeSlots x * edgeSlots y) ≤ 27 * (x.prime * y.prime) := by
  decide

theorem wide_bound (hm : sifted u m) (ht : sifted u t) :
    9 * binaryWeight (row m m) (row t t) + 2 * (bonus X m t : ℤ) ≤
      27 * (primeBit m * primeBit t) := by
  have h := wide_table _ (classify hm) _ (classify ht)
  refine le_trans (b := 9 * binaryWeight (row m m) (row t t) + _) ?_ h
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by decide)
  split
  · rename_i h
    change ((trials m).card : ℤ) ≤ 2 ∧ ((trials t).card : ℤ) ≤ 2 at h
    simp [bonus,shortPairs,high_empty hm (by omega),high_empty ht (by omega)]
  · rw [slots,slots]
    exact_mod_cast bonus_cap X m t

def leading (t : ℕ) :=
  (aboveRoot t).filter fun z => z.2 < t / (z.1*z.2)

def shortSplits (X m t : ℕ) :=
  ((below m) ×ˢ (leading t)).filter fun z =>
    (z.1.1*z.1.2)*(z.2.1*z.2.2) ≤ X

def splitBonus (X m t : ℕ) := (shortSplits X m t).card + (shortSplits X t m).card

theorem sub_bonus (X m t : ℕ) : splitBonus X m t ≤ bonus X m t := by
  have hh (m t : ℕ) : shortSplits X m t ⊆ shortPairs X m t := by
    intro z hz
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hl,(mem_filter.mp hr).1⟩,(mem_filter.mp hz).2⟩
  exact Nat.add_le_add (card_le_card (hh m t)) (card_le_card (hh t m))

private theorem sorted_three (R : Finset ℕ) (h : R.card = 3) :
    ∃ c d e, c < d ∧ d < e ∧ R = {c,d,e} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp h
  have perm (a b c : ℕ) (hab : a < b) (hbc : b < c)
      (hp : ({x,y,z} : Finset ℕ) = {a,b,c}) :
      ∃ c d e, c < d ∧ d < e ∧ ({x,y,z} : Finset ℕ) = {c,d,e} :=
    ⟨a,b,c,hab,hbc,hp⟩
  rcases lt_or_gt_of_ne hxy with h|h
  · rcases lt_or_gt_of_ne hyz with l|l
    · exact perm x y z h l rfl
    rcases lt_or_gt_of_ne hxz with k|k
    · exact perm x z y k l (by ext; simp; tauto)
    · exact perm z x y k h (by ext; simp; tauto)
  · rcases lt_or_gt_of_ne hxz with l|l
    · exact perm y x z h l (by ext; simp; tauto)
    rcases lt_or_gt_of_ne hyz with k|k
    · exact perm y z x k l (by ext; simp; tauto)
    · exact perm z y x k h (by ext; simp; tauto)

/-- On a balanced triple every trial pair crosses the square root,
and only the first two trials can start an ordered split. -/
theorem balanced (hs : Squarefree t) (ha : trials t = t.primeFactors)
    (ht : (trials t).card = 3) : below t = ∅ ∧ (leading t).card ≤ 1 := by
  obtain ⟨c,d,e,hcd,hde,h⟩ := sorted_three _ ht
  have hce := hcd.trans hde
  have hc := (Nat.prime_of_mem_primeFactors
    (show c ∈ t.primeFactors by rw [← ha,h]; simp)).pos
  have hd := hc.trans hcd
  have he := hd.trans hde
  have he' := (mem_filter.mp (show e ∈ trials t by simp [h])).2
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  rw [← ha,h] at hprod
  simp only [prod_insert (show c ∉ ({d,e} : Finset ℕ) by simp [hcd.ne,hce.ne]),
    prod_insert (show d ∉ ({e} : Finset ℕ) by simpa using hde.ne),prod_singleton,
    ← mul_assoc] at hprod
  have hle : e ≤ c*d := le_of_not_gt fun h' =>
    (not_lt.mpr he') (hprod.symm.trans_lt (Nat.mul_lt_mul_of_pos_right h' he))
  constructor
  · ext ⟨a,b⟩
    simp only [not_mem_empty,iff_false]
    intro hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    have low : c*d ≤ a*b := by
      rw [h,triangle hcd hde] at h₁
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h₁
      exact Nat.mul_le_mul (by omega) (by omega)
    exact (not_le.mpr h₂) (by
      change t ≤ (a*b)^2
      rw [sq]
      exact hprod.symm.trans_le (Nat.mul_le_mul low (hle.trans low)))
  · suffices hh : leading t ⊆ {(c,d)} from (card_le_card hh).trans (by simp)
    rintro ⟨a,b⟩ hz
    obtain ⟨hl,hh⟩ := mem_filter.mp hz
    have hed := (mem_filter.mp hl).1
    rw [h,triangle hcd hde] at hed
    simp only [mem_insert,mem_singleton] at hed
    change b < t / (a*b) at hh
    rcases hed with hp|hp|hp
    · exact mem_singleton.mpr hp
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      rw [show t = a*b*d by rw [← hprod]; ring,Nat.mul_div_cancel_left _ (Nat.mul_pos hc he)] at hh
      omega
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      rw [show t = a*b*c by rw [← hprod]; ring,Nat.mul_div_cancel_left _ (Nat.mul_pos hd he)] at hh
      omega

theorem three_cap (hm : sifted u m) (hi : (row m m).i = 3) (ha : (row m m).a = 3) :
    splitBonus X m t ≤ (edges (trials t)).card := by
  change ((trials m).card : ℤ) = 3 at hi
  change (tau m - 2) / 2 = 3 at ha
  rw [tau_eq hm.2.1] at ha
  obtain ⟨hl,hh⟩ := factor_count hm
  have hc : m.primeFactors.card = 3 := by
    interval_cases m.primeFactors.card <;> norm_num at ha ⊢
  have he : trials m = m.primeFactors :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  obtain ⟨h₁,h₂⟩ := balanced hm.2.1 he (by omega)
  have hz : (shortSplits X m t).card = 0 := by simp [shortSplits,h₁]
  rw [splitBonus,hz,zero_add]
  calc
    _ ≤ (below t).card * (leading m).card :=
      (card_filter_le _ _).trans_eq (card_product _ _)
    _ ≤ (edges (trials t)).card * 1 := Nat.mul_le_mul (card_filter_le _ _) h₂
    _ = _ := mul_one _

def splitCap (x y : Row) : ℤ :=
  if x.i ≤ 2 ∧ y.i ≤ 2 then 0
  else if x.i = 3 ∧ x.a = 3 then edgeSlots y
  else if y.i = 3 ∧ y.a = 3 then edgeSlots x
  else edgeSlots x * edgeSlots y

set_option maxHeartbeats 1500000 in
theorem split_table :
    ∀ x ∈ roster, ∀ y ∈ roster,
      3 * binaryWeight x y + 2 * splitCap x y ≤ 9 * (x.prime * y.prime) := by
  decide

theorem split_cap (hm : sifted u m) (ht : sifted u t) :
    (splitBonus X m t : ℤ) ≤ splitCap (row m m) (row t t) := by
  unfold splitCap
  split
  · rename_i h
    change ((trials m).card : ℤ) ≤ 2 ∧ ((trials t).card : ℤ) ≤ 2 at h
    simp [splitBonus,shortSplits,leading,high_empty hm (by omega),high_empty ht (by omega)]
  split
  · rename_i h
    rw [slots]
    exact_mod_cast three_cap (X := X) (t := t) hm h.1 h.2
  split
  · rename_i h
    rw [slots,show splitBonus X m t = splitBonus X t m by unfold splitBonus; omega]
    exact_mod_cast three_cap (X := X) (t := m) ht h.1 h.2
  · rw [slots,slots]
    exact_mod_cast (sub_bonus X m t).trans (bonus_cap X m t)

theorem split_bound (hm : sifted u m) (ht : sifted u t) :
    3 * binaryWeight (row m m) (row t t) + 2 * (splitBonus X m t : ℤ) ≤
      9 * (primeBit m * primeBit t) := by
  have h := split_table _ (classify hm) _ (classify ht)
  refine le_trans (b := 3 * binaryWeight (row m m) (row t t) + _) ?_ h
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by decide)
  exact split_cap hm ht

/-- This bound uses the unmodified binary weight before the long
products are replaced by short tests. -/
theorem local_gain {S : Finset ℕ} {g : ℕ}
    (h : ∀ n ∈ S, sifted u n ∧ sifted u (n+g)) :
    3 * localTotal S g + 2 * ∑ n ∈ S, (splitBonus X n (n+g) : ℤ) ≤ 9 * pairs S g := by
  rw [localTotal,pairs,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun n hn => split_bound (h n hn).1 (h n hn).2

set_option maxHeartbeats 600000 in
theorem original_table :
    ∀ x ∈ EmptyGroups.types, ∀ y ∈ EmptyGroups.types,
      binaryWeight x y + splitCap x y ≤ 3 * (x.prime * y.prime) := by
  decide

theorem original_gain {S : Finset ℕ} {g : ℕ}
    (h : ∀ n ∈ S, eligible u n ∧ eligible u (n+g)) :
    ∑ n ∈ S, (splitBonus X n (n+g) : ℤ) ≤ EmptyGroups.totalCredit S g := by
  have hl : localTotal S g + ∑ n ∈ S, (splitBonus X n (n+g) : ℤ) ≤ 3 * pairs S g := by
    rw [localTotal,pairs,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hl,hr⟩ := h n hn
    refine le_trans ?_ (original_table _ (EmptyGroups.five hl) _ (EmptyGroups.five hr))
    exact add_le_add_left (split_cap (include_old hl) (include_old hr)) _
  have hid := EmptyGroups.credit_identity S g h
  omega

def corrected (X m t : ℕ) : ℤ :=
  9 * shortWeight X m t + 2 * (max (bonus X m t) (3*splitBonus X m t) : ℕ)

theorem corrected_bound (hm : sifted u m) (ht : sifted u t) (hl : m ≤ X) (hr : t ≤ X) :
    corrected X m t ≤ 27 * (primeBit m * primeBit t) := by
  have := short_le hl hr hm.2.1 ht.2.1
  have := wide_bound (X := X) hm ht
  have := split_bound (X := X) hm ht
  unfold corrected
  omega

def total (S : Finset ℕ) (g X : ℕ) : ℤ := ∑ m ∈ S, corrected X m (m+g)

theorem total_bound {S : Finset ℕ} {g : ℕ}
    (h : ∀ m ∈ S, sifted u m ∧ sifted u (m+g) ∧ m+g ≤ X) :
    total S g X ≤ 27 * pairs S g := by
  rw [total,pairs,mul_sum]
  exact sum_le_sum fun n hn =>
    corrected_bound (h n hn).1 (h n hn).2.1
      ((Nat.le_add_right n g).trans (h n hn).2.2) (h n hn).2.2

theorem improvement {S : Finset ℕ} {g : ℕ} :
    9 * shortTotal S g X + 6 * ∑ m ∈ S, (splitBonus X m (m+g) : ℤ) ≤ total S g X := by
  rw [shortTotal,total,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => by unfold corrected; omega

theorem ordered_test {a b c d : ℕ} (h : ((a,b),(c,d)) ∈ shortSplits X m t) :
    a*b ∣ m ∧ c*d ∣ t ∧ a*b*(c*d) ≤ X := by
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp h).1
  exact pair_test (a := a) (b := b) (c := c) (d := d) (X := X) (m := m) (t := t)
    (mem_filter.mpr ⟨mem_product.mpr ⟨hl,(mem_filter.mp hr).1⟩,(mem_filter.mp h).2⟩)

/-- The prime p goes in the distribution theorem. The factor e is
recovered by division, and the short sum need not test its primality. -/
theorem witness {a b e : ℕ} (ha : a ∈ trials m) (hb : b ∈ trials m)
    (hp : p ∈ trials t) (hq : q ∈ trials t) (hab : a < b) (hqp : q < p)
    (hprod : t = q*p*e) (ht : t ≤ X) (hpe : p < e) (he : e < q*p)
    (hm : (a*b)^2 < m) (hs : a*b ≤ e) :
    ((a,b),(q,p)) ∈ shortSplits X m t := by
  have hpq := Nat.mul_pos
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  have hl : (a,b) ∈ below m := mem_filter.mpr ⟨mem_edges.mpr ⟨ha,hb,hab⟩,hm⟩
  have hh : t < (q*p)^2 := by rw [hprod,sq]; exact Nat.mul_lt_mul_of_pos_left he hpq
  have hr : (q,p) ∈ leading t := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edges.mpr ⟨hq,hp,hqp⟩,hh⟩,?_⟩
    change p < t/(q*p)
    rwa [hprod,Nat.mul_div_cancel_left _ hpq]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,?_⟩
  change a*b*(q*p) ≤ X
  rw [mul_comm (a*b)]
  exact (Nat.mul_le_mul_left _ hs).trans (hprod.ge.trans ht)

def linear (S : Finset ℕ) (g X : ℕ) :=
  3 * shortTotal S g X + 2 * ∑ m ∈ S, (splitBonus X m (m+g) : ℤ)

theorem linear_bound {S : Finset ℕ} {g : ℕ}
    (h : ∀ m ∈ S, sifted u m ∧ sifted u (m+g) ∧ m+g ≤ X) :
    linear S g X ≤ 9 * pairs S g := by
  have := total_bound h
  have := improvement (S := S) (X := X) (g := g)
  unfold linear
  omega

theorem supply {g : ℕ} (A : ℕ → Finset ℕ) (endpt : ℕ → ℕ)
    (h : ∀ u, ∀ n ∈ A u, sifted u n ∧ sifted u (n+g) ∧ n+g ≤ endpt u)
    (hpos : ∀ b : ℕ, ∃ u ≥ b, 0 < total (A u) g (endpt u)) :
    ∀ b : ℕ, ∃ p > b, p.Prime ∧ (p+g).Prime := by
  intro b
  obtain ⟨u,hu,ht⟩ := hpos b
  have hp : 0 < pairs (A u) g := by linarith only [ht,total_bound (h u)]
  by_contra hn
  apply hp.ne'
  unfold pairs
  apply sum_eq_zero
  intro p hmem
  by_cases h₁ : p.Prime
  · have hh : u < p := (h u p hmem).1.2.2.2 p (by simp [h₁.primeFactors])
    have h₂ : ¬ (p+g).Prime := fun he => hn ⟨p,hu.trans_lt hh,h₁,he⟩
    simp [primeBit,h₂]
  simp [primeBit,h₁]

/-- At the lower cutoff two prime tests fit together in the first
modulus, leaving a sieve level strictly above twice the cutoff. -/
theorem window {A B P β θ : ℝ} (ha : A+B < P) (hβ : 3/20 ≤ β)
    (hθ : 2*β < θ) (hl : θ < 5/8-P) :
    0 < θ-1/4 ∧ 2*β < θ ∧
    ∃ ε : ℝ, 0 < ε ∧ A+B ≤ P-ε ∧ 2*P+1/4+2*(θ-1/4) ≤ 1-15*ε ∧
      2*P+5/4+2*(θ-1/4) ≤ 2-40*ε := by
  refine ⟨by linarith, hθ, min (P-A-B) ((5/8-P-θ)/20), ?_⟩
  rcases le_total (P-A-B) ((5/8-P-θ)/20) with h|h
  · rw [min_eq_left h]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [min_eq_right h]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cutoff_limit {A B P β θ : ℝ} (ha : β < A) (hb : β < B)
    (hp : A+B < P) (hθ : 2*β < θ) (hl : θ < 5/8-P) : β < 5/32 := by linarith

theorem constant_check :
    (1:ℚ)/20000 < 4*(40/7)*(40/13)*(80/13)^2*(40/13)*(400/49)*(1/10)*(1/40)^4/48 := by
  norm_num

section Strip

/-- Count trial pairs up to Y on one side only when the four-trial
member on the other has at most one such small trial. -/
def lowTrials (Y m : ℕ) := (trials m).filter fun a => a ≤ Y
def tag (Y m t : ℕ) : ℕ :=
  if (row t t).i = 4 ∧ (lowTrials Y t).card ≤ 1 then
    (edges (lowTrials Y m)).card else 0
def bothTags (Y m t : ℕ) := tag Y m t + tag Y t m

theorem no_pair {A : Finset ℕ} (h : A.card ≤ 1) : edges A = ∅ := by
  ext ⟨p,q⟩
  simp only [not_mem_empty,iff_false]
  intro hz
  obtain ⟨hp,hq,hl⟩ := mem_edges.mp hz
  exact hl.ne (card_le_one.mp h _ hp _ hq)

set_option maxHeartbeats 600000 in
theorem four_price :
    ∀ x ∈ EmptyGroups.types, ∀ y ∈ EmptyGroups.types, y.i = 4 →
      binaryWeight x y + 6 * edgeSlots x = 3 * (x.prime * y.prime) := by
  decide

theorem tag_price {Y : ℕ} (hm : eligible u m) (ht : eligible u t)
    (hg : (row t t).i = 4 ∧ (lowTrials Y t).card ≤ 1) :
    binaryWeight (row m m) (row t t) + 6 * (bothTags Y m t : ℤ)
      ≤ 3 * (primeBit m * primeBit t) := by
  have he := four_price _ (EmptyGroups.five hm) _ (EmptyGroups.five ht) hg.1
  rw [slots] at he
  have hsub : edges (lowTrials Y m) ⊆ edges (trials m) := by
    rintro ⟨p,q⟩ hz
    obtain ⟨hp,hq,hl⟩ := mem_edges.mp hz
    exact mem_edges.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hq).1,hl⟩
  have hle := card_le_card hsub
  have h : bothTags Y m t = (edges (lowTrials Y m)).card := by
    simp [bothTags,tag,hg,no_pair hg.2]
  rw [h]
  refine le_trans ?_ he.le
  omega

theorem tag_bound (Y : ℕ) (hm : eligible u m) (ht : eligible u t) :
    binaryWeight (row m m) (row t t) + 6 * (bothTags Y m t : ℤ)
      ≤ 3 * (primeBit m * primeBit t) := by
  by_cases hg : (row t t).i = 4 ∧ (lowTrials Y t).card ≤ 1
  · exact tag_price hm ht hg
  by_cases hg' : (row m m).i = 4 ∧ (lowTrials Y m).card ≤ 1
  · have h := tag_price ht hm hg'
    rw [show binaryWeight (row m m) (row t t) = binaryWeight (row t t) (row m m) by
          unfold binaryWeight; ring, show bothTags Y m t = bothTags Y t m by
          unfold bothTags; omega, mul_comm (primeBit m)]
    exact h
  simp only [bothTags,tag,if_neg hg,if_neg hg',add_zero,Nat.cast_zero,mul_zero]
  exact binary_table _ (local_classify hm) _ (local_classify ht)

/-- Transfer from a larger cofactor sample. Only positions on starts
discarded from the small-prime strip have to be subtracted. -/
theorem strip_transfer {A B : Finset ℕ} {Y g : ℕ} (w : ℕ → ℕ)
    (hsub : B ⊆ A) (h : ∀ n ∈ B, eligible u n ∧ eligible u (n+g))
    (hw : ∀ n ∈ B, w n ≤ bothTags Y n (n+g)) :
    6 * (∑ n ∈ A, (w n : ℤ)) ≤
      EmptyGroups.totalCredit B g + 6 * (∑ n ∈ A \ B, (w n : ℤ)) := by
  have hl : localTotal B g + 6 * (∑ n ∈ B, (w n : ℤ)) ≤ 3 * pairs B g := by
    rw [localTotal,pairs,mul_sum,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun n hn => ?_
    have he := tag_bound Y (h n hn).1 (h n hn).2
    have := hw n hn
    omega
  have hid := EmptyGroups.credit_identity B g h
  rw [← sum_sdiff hsub]
  linarith only [hid,hl]

/-- The second marked prime is absorbed into the second modulus
along with the first factor of the sieve weight. -/
theorem strip_window {A B P ρ θ : ℝ} (ha : A < 1/4) (hb : B < P)
    (hr : 1/5 < A) (hz : 1/10 ≤ ρ) (ht : 2*ρ < θ) (hl : θ < 5/8-P-A) :
    0 < 1/4-A ∧ 0 < θ-(1/4-A) ∧
    ∃ ε : ℝ, 0 < ε ∧ B ≤ P-ε ∧
      2*P+1/4+2*(θ-(1/4-A)) ≤ 1-15*ε ∧
      2*P+5/4+2*(θ-(1/4-A)) ≤ 2-40*ε := by
  refine ⟨by linarith, by linarith, min (P-B) ((5/8-P-A-θ)/20), ?_⟩
  rcases le_total (P-B) ((5/8-P-A-θ)/20) with h|h
  · rw [min_eq_left h]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [min_eq_right h]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem strip_constant :
    (1:ℚ)/40000 < 6*4*(40/9)*8*(40/9)^3*(3375/64)*(1/1200)*(1/40)^4/48 := by
  norm_num

end Strip

end BitstringSieve.CofactorSieve
