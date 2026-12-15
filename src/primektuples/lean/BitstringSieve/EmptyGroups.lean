import BitstringSieve.CompanionCounts

/-!
Empty cofactor groups and the simultaneous estimate for the old score.
All charges count ordered intersections. See EMPTY_GROUPS.md for the
interpretation of the two residuals and the asymptotic estimates.
-/

open BitstringSieve.OvertoneLedger hiding marked score
open Finset BitstringSieve.JointSieve
  BitstringSieve.OrderedTrials BitstringSieve.CompanionCounts

namespace BitstringSieve.EmptyGroups

variable {a b c d e m t X u : ℕ}

/-- A mark requires a trial above the cube root, so three trials
marking the same row would already have product above the endpoint. -/
theorem mark_cube (ht : t ≤ X) (h : flag X a t b = 1) : X < a^3 := by
  unfold flag at h
  split at h
  · rename_i hyp
    have hab : b < a := by
      by_contra! hle
      exact (not_le.mpr hyp.2.1) (Nat.mul_le_mul hle ht)
    exact hyp.2.2.trans_le ((Nat.mul_le_mul_left a
      (Nat.mul_self_le_mul_self hab.le)).trans_eq (by ring))
  · contradiction

theorem two_marks (hm : m ≤ X) (ht : t ≤ X) : marked X m t b ≤ 2 := by
  let s := (trials m).filter fun a => b ∈ trials t ∧ b*X < a*t ∧ X < a*(b*b)
  have he : marked X m t b = s.card := by simp [marked,flag,s]
  rw [he]
  apply le_of_not_gt
  intro h
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := two_lt_card.mp h
  have large' (z : ℕ) (hz : z ∈ s) : X < z^3 :=
    mark_cube ht (b := b) (if_pos (mem_filter.mp hz).2)
  have hsub : ({p,q,r} : Finset ℕ) ⊆ m.primeFactors := by
    have hf : s ⊆ m.primeFactors := fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).1
    exact fun z hz => hf (by
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption)
  have hd := (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
  simp [hpq,hpr,hqr] at hd
  have hm' := (Nat.mem_primeFactors.mp (hsub (show p ∈ _ by simp))).2.2
  have hh := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm') hd).trans hm
  have hmin : X < (min p (min q r))^3 := by
    rcases le_total q r with h|h <;> simp only [min_eq_left h,min_eq_right h]
    · rcases le_total p q with l|l <;> simp only [min_eq_left l,min_eq_right l]
      · exact large' p hp
      · exact large' q hq
    · rcases le_total p r with l|l <;> simp only [min_eq_left l,min_eq_right l]
      · exact large' p hp
      · exact large' r hr
  apply (not_le.mpr hmin)
  refine le_trans ?_ hh
  rw [show ∀ z : ℕ, z^3 = z*(z*z) by intro z; ring]
  exact Nat.mul_le_mul (min_le_left _ _) (Nat.mul_le_mul
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)))

section Groups

variable {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (w g : ι → ℕ) (key : ι → κ)

def emptyMass := grouped S w g key (fun W T _ => if T = 0 then W else 0)
def mixedMass := grouped S w g key (fun _ T N => T*(N-T))

/-- The factor 2 counts marks, before multiplying by their weight 3. -/
theorem group_bounds (hw : ∀ i ∈ S, w i ≤ 2) (hg : ∀ i ∈ S, g i ≤ 1) :
    emptyMass S w g key + ceilSum S w g key ≤ ∑ i ∈ S, w i ∧
    (∑ i ∈ S, w i) ≤ emptyMass S w g key + (∑ i ∈ S, w i * g i) +
      2 * mixedMass S w g key := by
  have hf (f : ι → ℕ) := sum_fiberwise_of_maps_to
    (s := S) (t := S.image key) (g := key) (fun _ hi => mem_image_of_mem key hi) f
  rw [← hf w,← hf (fun i => w i * g i)]
  unfold emptyMass mixedMass ceilSum grouped
  simp only [mul_sum,← sum_add_distrib]
  constructor
  · refine sum_le_sum fun j _ => ?_
    dsimp only [high]
    split <;> omega
  refine sum_le_sum fun j _ => ?_
  let V := S.filter fun i => key i = j
  have aux : (∑ i ∈ V, (w i + 2*g i)) ≤ ∑ i ∈ V, (w i * g i + 2) := by
    refine sum_le_sum fun i hi => ?_
    have := hw i (mem_filter.mp hi).1
    have := hg i (mem_filter.mp hi).1
    interval_cases g i <;> simp
    omega
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at aux
  let G := ∑ i ∈ V, g i
  change (∑ i ∈ V, w i) ≤ (if G = 0 then ∑ i ∈ V, w i else 0) +
    (∑ i ∈ V, w i*g i) + 2 * (G*(V.card-G))
  split
  · omega
  · rename_i h
    have := Nat.mul_le_mul_right (V.card-G) (show 1 ≤ G by omega)
    simp only [one_mul] at this
    unfold G at *
    omega

end Groups

/-- Only recovery with a composite remainder is potentially wasted. -/
def falseRecovery (X a t : ℕ) :=
  ∑ z ∈ small X a t, if (t / (z.1*z.2)).Prime then 0 else extra X a t z.1 z.2

def compositeLong (X a t : ℕ) :=
  (large X a t).filter fun z => ¬ (t / (z.1*z.2)).Prime

def waste (X a t : ℕ) := falseRecovery X a t +
  2 * ((composites X a t).card - (compositeLong X a t).card)

theorem no_prime (h : ∀ z ∈ large X a t, ¬ (t / (z.1*z.2)).Prime) :
    retained X a t = 0 ∧ recovery X a t = falseRecovery X a t := by
  constructor
  · refine sum_eq_zero fun b _ => ?_
    unfold flag companion
    split
    · rename_i hf
      split
      · rename_i hg
        obtain ⟨hb,⟨⟨p,q⟩,hpq,_,he⟩⟩ := hg
        have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp hb).1
        change t / (p*q) = b at he
        have ht : t = b*(p*q) := by
          rw [← he,mul_comm,Nat.mul_div_cancel' (edge_divisor hpq).2.2.2]
        exact False.elim (h (p,q) (mem_filter.mpr ⟨hpq,(switch_test ht hp.pos).mpr hf.2.1⟩)
          (by change (t / (p*q)).Prime; rwa [he]))
      · simp
    · simp
  refine sum_congr rfl ?_
  rintro ⟨c,d⟩ hz
  dsimp only
  split
  · rename_i hp
    let e := t / (c*d)
    have hprod : c*d*e = t := Nat.mul_div_cancel' (edge_divisor (mem_filter.mp hz).1).2.2.2
    have hc := (edge_divisor (mem_filter.mp hz).1).1
    obtain ⟨_,hd,hcd⟩ := mem_edges.mp (mem_filter.mp hz).1
    unfold extra
    dsimp only
    split
    · rename_i he
      have hde : d < e := he.1
      have ht : t = c*(d*e) := hprod.symm.trans (by ring)
      have hdv : e ∣ t := ⟨c*d,by rw [← hprod]; ring⟩
      have het : e ∈ trials t := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp,hdv, (Nat.mem_primeFactors.mp (mem_filter.mp hd).1).2.2⟩,he.2⟩
      have hn : ¬ c*X < a*t := by
        intro hl
        have hl' : (d,e) ∈ large X a t := mem_filter.mpr
          ⟨mem_edges.mpr ⟨hd,het,hde⟩,(switch_test ht hc.pos).mpr hl⟩
        apply h _ hl'
        change (t / (d*e)).Prime
        have hd' := hc.pos.trans hcd
        rw [ht,Nat.mul_div_cancel _ (Nat.mul_pos hd' (hd'.trans hde))]
        exact hc
      have hn' : ¬ d*X < a*t := fun hh => hn ((Nat.mul_le_mul_right _ hcd.le).trans_lt hh)
      simp [hn,hn']
    · rfl
  · rfl

private theorem on_trials (X a t : ℕ) :
    retained X a t = ∑ b ∈ trials t, mark X a t b * companion t b := by
  have he : (divisors t).filter (fun b => b ∈ trials t) = trials t := by
    ext b
    simp only [mem_filter]
    exact ⟨And.right, fun hb => ⟨trial_divisor hb,hb⟩⟩
  conv_rhs => rw [← he,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  unfold flag mark
  split_ifs <;> simp_all

set_option maxHeartbeats 800000 in
theorem exact_triangle (hc : 0 < c) (hcd : c < d) (hde : d < e)
    (hprod : t = c*d*e) (he : e*e ≤ t) (ht : trials t = {c,d,e}) :
    retained X a t + recovery X a t = 2 * (large X a t).card ∧
    falseRecovery X a t = 0 ∧ compositeLong X a t = ∅ := by
  have hd := hc.trans hcd
  have he' := hd.trans hde
  have hce := hcd.trans hde
  have qe : t / (c*d) = e := by
    rw [hprod,Nat.mul_div_cancel_left _ (Nat.mul_pos hc hd)]
  have qd : t / (c*e) = d := by
    rw [show t = c*e*d by rw [hprod]; ring,Nat.mul_div_cancel_left _ (Nat.mul_pos hc he')]
  have qc : t / (d*e) = c := by
    rw [show t = d*e*c by rw [hprod]; ring,Nat.mul_div_cancel_left _ (Nat.mul_pos hd he')]
  have prime (f : ℕ) (hf : f ∈ trials t) :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp hf).1
  have hp (z : ℕ × ℕ) (hz : z ∈ edges (trials t)) : (t / (z.1*z.2)).Prime := by
    apply prime
    rw [ht,triangle hcd hde] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simp [ht,qe,qd,qc]
  refine ⟨?_,sum_eq_zero (fun z hz => if_pos (hp z (mem_filter.mp hz).1)),?_⟩
  · have gc : companion t c = 0 := by
      apply if_neg
      rintro ⟨_,⟨⟨p,q⟩,hpq,hl,_⟩⟩
      have hh := (mem_edges.mp hpq).1
      simp only [ht,mem_insert,mem_singleton] at hh
      change p < c at hl
      omega
    have gd : companion t d = 1 := if_pos ⟨by simp [ht],⟨(c,e),
      mem_edges.mpr ⟨by simp [ht],by simp [ht],hce⟩,hcd,qd⟩⟩
    have ge : companion t e = 1 := if_pos ⟨by simp [ht],⟨(c,d),
      mem_edges.mpr ⟨by simp [ht],by simp [ht],hcd⟩,hce,qe⟩⟩
    have hr : retained X a t = mark X a t d + mark X a t e := by
      simp [on_trials,ht,sum_insert,hcd.ne,hde.ne,hce.ne,gc,gd,ge]
    have hr' : recovery X a t =
        if a*(c*d) ≤ X then (if c*X < a*t then 2 else 0) +
          (if d*X < a*t then 2 else 0) - mark X a t d else 0 := by
      rw [recovery,small,sum_filter,ht,triangle hcd hde]
      simp [sum_insert,hcd.ne,hde.ne,hce.ne,extra,qe,qd,qc,he,hde,not_lt.mpr hde.le,
        not_lt.mpr hce.le]
    have hl : (large X a t).card = (if X < a*(c*d) then 1 else 0) +
        ((if X < a*(c*e) then 1 else 0) + (if X < a*(d*e) then 1 else 0)) := by
      rw [large,ht,triangle hcd hde]
      have hh := sum_boole (α := ℕ) (fun z : ℕ × ℕ => X < a*(z.1*z.2))
        ({(c,d),(c,e),(d,e)} : Finset (ℕ × ℕ))
      simp only [Nat.cast_id] at hh
      rw [← hh]
      simp [-sum_boole,sum_insert,hcd.ne,hde.ne,hce.ne]
    have h₁ : X < a*(c*d) ↔ e*X < a*t := switch_test (hprod.trans (by ring)) he'
    have h₂ : X < a*(c*e) ↔ d*X < a*t := switch_test (hprod.trans (by ring)) hd
    have h₃ : X < a*(d*e) ↔ c*X < a*t := switch_test (hprod.trans (by ring)) hc
    have := Nat.mul_le_mul_left a (Nat.mul_le_mul_right d hcd.le)
    have := Nat.mul_le_mul_left a (Nat.mul_le_mul_left c hde.le)
    have := Nat.mul_le_mul_left a (Nat.mul_le_mul_right e hcd.le)
    have := Nat.mul_le_mul_left a (Nat.mul_le_mul_right e hde.le)
    rw [hr,hr',hl]
    simp only [mark,← h₁,← h₂,← h₃]
    split_ifs <;> omega
  · exact filter_false_of_mem (fun z hz => not_not.mpr (hp z (mem_filter.mp hz).1))

theorem exact_cost (ha : a*a ≤ X) (ht : t ≤ X) (hs : Squarefree t) :
    retained X a t + recovery X a t + 2 * (composites X a t).card =
      2 * (large X a t).card + waste X a t := by
  unfold waste
  by_cases h : ∀ z ∈ large X a t, ¬ (t / (z.1*z.2)).Prime
  · have he : compositeLong X a t = large X a t := filter_eq_self.mpr h
    obtain ⟨h₁,h₂⟩ := no_prime h
    have := composite_bound ha ht h
    rw [he,h₁,h₂]
    omega
  push_neg at h
  obtain ⟨⟨p,q⟩,hp,hq⟩ := h
  obtain ⟨c,d,e,hc,hcd,hde,hprod,he,htr⟩ := prime_shape ha ht hs hp hq
  obtain ⟨h₁,h₂,h₃⟩ := exact_triangle (X := X) (a := a) hc hcd hde hprod he htr
  rw [h₁,h₂,h₃,card_empty]
  omega

def residue (X m t : ℕ) := ∑ a ∈ trials m, waste X a t

theorem charge (hm : m ≤ X) (ht : t ≤ X) (hs : Squarefree t) :
    rest X m t + 3 * ∑ b ∈ divisors t, marked X m t b * companion t b =
      longCost X m t + residue X m t := by
  unfold rest marked longCost residue
  simp_rw [sum_mul]
  rw [sum_comm (s := divisors t), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have h := exact_cost ((mem_filter.mp ha).2.trans hm) ht hs
  unfold retained at h
  simp_rw [mul_assoc, ← mul_sum] at h
  omega

variable (S : Finset ℕ) (D X : ℕ) (M T : ℕ → ℕ)

def gain := 3 * emptyMass (rows S T)
  (fun z => marked X (M z.1) (T z.1) z.2) (fun z => companion (T z.1) z.2) (label D T)
def penalty := 6 * mixedMass (rows S T)
  (fun _ => 0) (fun z => companion (T z.1) z.2) (label D T)

theorem one_side (h : ∀ n ∈ S, M n ≤ X ∧ T n ≤ X ∧ Squarefree (T n)) :
    let H := ∑ n ∈ S, original X (M n) (T n)
    let V := ∑ n ∈ S, (longCost X (M n) (T n) + residue X (M n) (T n))
    gain S D X M T + filtered S D X M T ≤ H ∧
    gain S D X M T + V ≤ H ∧ H ≤ gain S D X M T + V + penalty S D T := by
  let w := fun z : Entry => marked X (M z.1) (T z.1) z.2
  let f := fun z : Entry => companion (T z.1) z.2
  let A := rows S T
  have hw : ∀ z ∈ A, w z ≤ 2 := fun z hz =>
    two_marks (h z.1 (mem_sigma.mp hz).1).1 (h z.1 (mem_sigma.mp hz).1).2.1
  have hf : ∀ z ∈ A, f z ≤ 1 := fun _ _ => companion_bound _ _
  have hb := group_bounds A w f (label D T) hw hf
  have hh := (regroup A w f (label D T) (fun z hz => (hw z hz).trans (by decide)) hf).2.1
  have old : (∑ n ∈ S, original X (M n) (T n)) =
      (∑ n ∈ S, rest X (M n) (T n)) + 3 * ∑ z ∈ A, w z := by
    rw [show A = S.sigma (fun n => divisors (T n)) from rfl,sum_sigma,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun n _ => cost_identity _ _ _
  have keep : (∑ n ∈ S, (longCost X (M n) (T n) + residue X (M n) (T n))) =
      (∑ n ∈ S, rest X (M n) (T n)) + 3 * ∑ z ∈ A, w z * f z := by
    rw [show A = S.sigma (fun n => divisors (T n)) from rfl,sum_sigma,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun n hn =>
      (charge (h n hn).1 (h n hn).2.1 (h n hn).2.2).symm
  dsimp only
  rw [old,keep]
  change 3 * emptyMass A w f (label D T) + ((∑ n ∈ S, rest X (M n) (T n)) +
    3 * ceilSum A w f (label D T)) ≤ _ ∧ 3 * emptyMass A w f (label D T) + _ ≤ _ ∧
    _ ≤ 3 * emptyMass A w f (label D T) + _ + 6 * mixedMass A w f (label D T)
  omega

variable (g : ℕ)

def emptyGain := gain S D X id (fun n => n+g) + gain S D X (fun n => n+g) id
def errorBudget := penalty S D (fun n => n+g) + penalty S D id
def residual := ∑ n ∈ S, (residue X n (n+g) + residue X (n+g) n)

/-- Both inequalities concern the same sample and the same old score. -/
theorem joint (h : ∀ n ∈ S, n+g ≤ X ∧ Squarefree n ∧ Squarefree (n+g)) :
    let Y := shortTotal S g X + (emptyGain S D X g : ℤ)
    Y + (residual S X g : ℤ) ≤ localTotal S g ∧
    localTotal S g ≤ Y + (residual S X g : ℤ) + (errorBudget S D g : ℤ) ∧
    Y ≤ score S D X g := by
  have h₁ := one_side S D X id (fun n => n+g) (fun n hn =>
    ⟨(Nat.le_add_right n g).trans (h n hn).1,(h n hn).1,(h n hn).2.2⟩)
  have h₂ := one_side S D X (fun n => n+g) id (fun n hn =>
    ⟨(h n hn).1,(Nat.le_add_right n g).trans (h n hn).1,(h n hn).2.1⟩)
  have he : base S X g = localTotal S g +
      ((∑ n ∈ S, longCost X n (n+g) : ℕ) : ℤ) + ((∑ n ∈ S, longCost X (n+g) n : ℕ) : ℤ) := by
    unfold base shortTotal localTotal
    simp only [Nat.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => row_identity X n (n+g)
  unfold score emptyGain errorBudget residual
  unfold base at *
  simp only [id_eq,sum_add_distrib] at *
  omega

theorem mark_lower (h : ∀ n ∈ S, n+g ≤ X ∧ Squarefree n ∧ Squarefree (n+g)) :
    localTotal S g - shortTotal S g X - (residual S X g : ℤ) - (errorBudget S D g : ℤ) ≤
      (emptyGain S D X g : ℤ) := by
  have := joint S D X g h
  omega

theorem old_score (h : ∀ n ∈ S, n+g ≤ X ∧ Squarefree n ∧ Squarefree (n+g)) :
    localTotal S g - (residual S X g : ℤ) - (emptyGain S D X g : ℤ) -
      (errorBudget S D g : ℤ) ≤ shortTotal S g X ∧
    shortTotal S g X ≤ localTotal S g - (residual S X g : ℤ) - (emptyGain S D X g : ℤ) := by
  have := joint S D X g h
  omega


/-- Use the direct interval to replace the long cost in the gain estimate.
An upper bound for the total residue can be supplied independently. -/
theorem short_certificate {R : ℕ}
    (h : ∀ n ∈ S, eligible u n ∧ eligible u (n+g) ∧ n+g ≤ X)
    (hr : residual S X g ≤ R) :
    let T := fun n => n+g
    base S X g - (upperCost S D X id T : ℤ) - (upperCost S D X T id : ℤ) -
      (R : ℤ) - (errorBudget S D g : ℤ) ≤ shortTotal S g X + (emptyGain S D X g : ℤ) := by
  let T := fun n : ℕ => n+g
  have hh := joint S D X g (fun n hn =>
    ⟨(h n hn).2.2,(h n hn).1.2.1,(h n hn).2.1.2.1⟩)
  have hl := (interval S D X id T (u := u) fun n hn =>
    ⟨(h n hn).1,(Nat.le_add_right n g).trans (h n hn).2.2,(h n hn).2.2⟩).2
  have hu := (interval S D X T id (u := u) fun n hn =>
    ⟨(h n hn).2.1,(h n hn).2.2,(Nat.le_add_right n g).trans (h n hn).2.2⟩).2
  have he : base S X g = localTotal S g +
      ((∑ n ∈ S, longCost X n (n+g) : ℕ) : ℤ) + ((∑ n ∈ S, longCost X (n+g) n : ℕ) : ℤ) := by
    unfold base shortTotal localTotal
    simp only [Nat.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => row_identity X n (n+g)
  dsimp only [T,id] at *
  omega

/-- The five types for the actual per-member trial cutoff. -/
def types : List Row :=
  [⟨0,0,0,1⟩, ⟨1,1,0,0⟩, ⟨2,3,1,0⟩, ⟨3,3,1,0⟩, ⟨4,7,6,0⟩]

theorem five (hm : eligible u m) : row m m ∈ types := by
  by_cases hp : m.Prime
  · have hh : hits m m = 0 := by
      have hh := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      rw [mul_one] at hh
      simp [hits,hp.primeFactors,filter_singleton,not_le.mpr hh]
    simp only [row,hh,tau_eq hm.2.1,tau3_eq hm.2.1,primeBit,if_pos hp,
      hp.primeFactors,card_singleton]
    decide
  by_cases hs : m.primeFactors.card = 2
  · rw [semiprime_row hm hs]
    decide
  obtain ⟨lo,hi⟩ := few hm
  obtain ⟨ha,hb⟩ := hits_bounds hm (le_refl m)
  have he := four_hits hm
  rw [prime_iff_single hm.2.1] at hp
  simp only [row, tau_eq hm.2.1, tau3_eq hm.2.1, primeBit, prime_iff_single hm.2.1]
  interval_cases m.primeFactors.card <;> interval_cases hits m m <;> first | decide | omega

def splits (x : Row) : ℤ := if x.i = 3 then 1 else if x.i = 4 then 3 else 0
def fourth (x : Row) : ℤ := if x.i = 4 then 1 else 0

/-- Each directed term is a product of two single-member statistics. -/
def credit (x y : Row) : ℤ :=
  (if y.i = 2 then 2 * (x.prime + splits x) else 0) +
  (if y.i = 3 then 6 * splits x else 0) + 18 * fourth x * fourth y

set_option maxHeartbeats 800000 in
theorem credit_table :
    ∀ x ∈ types, ∀ y ∈ types,
      binaryWeight x y + (credit x y + credit y x) = 3 * (x.prime * y.prime) := by
  decide

def totalCredit := ∑ n ∈ S,
  (credit (row n n) (row (n+g) (n+g)) + credit (row (n+g) (n+g)) (row n n))

theorem credit_identity (h : ∀ n ∈ S, eligible u n ∧ eligible u (n+g)) :
    localTotal S g + totalCredit S g = 3 * pairs S g := by
  rw [localTotal,totalCredit,pairs,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun n hn => credit_table _ (five (h n hn).1) _ (five (h n hn).2)

/-- Any certified lower estimate of the negative cells can be added
to the entire previous score, including its filtered variant. -/
theorem restored {E : ℤ} (h : ∀ n ∈ S, eligible u n ∧ eligible u (n+g) ∧ n+g ≤ X)
    (he : E ≤ totalCredit S g) :
    shortTotal S g X + (emptyGain S D X g : ℤ) + E ≤ score S D X g + E ∧
    score S D X g + E ≤ 3 * pairs S g ∧
    3 * pairs S g ≤ shortTotal S g X + (emptyGain S D X g : ℤ) + E +
      (residual S X g : ℤ) + (errorBudget S D g : ℤ) + (totalCredit S g - E) := by
  have := joint S D X g (fun n hn =>
    ⟨(h n hn).2.2,(h n hn).1.2.1,(h n hn).2.1.2.1⟩)
  have := (score_bounds S D X h).2
  have := credit_identity S g (u := u) (fun n hn => ⟨(h n hn).1,(h n hn).2.1⟩)
  omega


/-- The prime indicator needed on the left of the D column is also
a signed sum of the four short statistics. -/
theorem prime_formula :
    ∀ x ∈ types, x.prime = 1 - x.i + (x.a - x.i) + 2*splits x - 6*fourth x := by
  decide

/-- A common inequality for the auxiliary columns with different caps. -/
theorem margins {ι : Type*} (A : Finset ι) (w g' : ι → ℕ) {b : ℕ}
    (hw : ∀ i ∈ A, w i ≤ b) (hg : ∀ i ∈ A, g' i ≤ 1) :
    let W := ∑ i ∈ A, w i
    let G := ∑ i ∈ A, g' i
    let J := ∑ i ∈ A, w i * g' i
    W - b*(A.card-G) ≤ J ∧ J ≤ min W (b*G) ∧
      min W (b*G) ≤ W - b*(A.card-G) + b*G*(A.card-G) := by
  have hG : (∑ i ∈ A, g' i) ≤ A.card := by
    simpa using sum_le_sum (s := A) (g := fun _ => 1) hg
  refine ⟨?_,?_,?_⟩
  · have aux : (∑ i ∈ A, (w i + b*g' i)) ≤ ∑ i ∈ A, (w i*g' i + b) := by
      refine sum_le_sum fun i hi => ?_
      have := hw i hi
      have := hg i hi
      interval_cases g' i <;> simp [*]
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
      mul_comm A.card] at aux
    rw [Nat.mul_sub]
    omega
  · dsimp only
    refine le_min (sum_le_sum fun i hi => ?_) ?_
    · exact (Nat.mul_le_mul_left (w i) (hg i hi)).trans (by simp)
    rw [mul_sum]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hw i hi)
  · dsimp only
    by_cases h : (∑ i ∈ A, g' i) = A.card
    · simp [h]
    have := Nat.mul_le_mul_left (b * ∑ i ∈ A, g' i)
      (show 1 ≤ A.card - ∑ i ∈ A, g' i by omega)
    rw [mul_one] at this
    omega

end BitstringSieve.EmptyGroups
