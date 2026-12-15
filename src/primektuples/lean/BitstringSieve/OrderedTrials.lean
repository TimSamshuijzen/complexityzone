import BitstringSieve.JointSieve

/-!
The large part of the mixed third moment can be bounded entirely by
smaller products. See ORDERED_TRIALS.md. All trial primes use the local
cutoff, so a semiprime has just one trial.
-/

open Finset BitstringSieve.OvertoneLedger BitstringSieve.JointSieve
namespace BitstringSieve.OrderedTrials

variable {a c d e p q t m u X : ℕ}

def trials (t : ℕ) := t.primeFactors.filter (fun f => f*f ≤ t)
def edges (s : Finset ℕ) := (s ×ˢ s).filter fun z => z.1 < z.2
def large (X a t : ℕ) :=
  (edges (trials t)).filter fun z => X < a*(z.1*z.2)
def small (X a t : ℕ) :=
  (edges (trials t)).filter fun z => a*(z.1*z.2) ≤ X

/-- Only the divisor f is tested here. f² is used for a size comparison. -/
def mark (X a t f : ℕ) : ℕ :=
  if f*X < a*t ∧ X < a*(f*f) then 3 else 0

def marks (X a t : ℕ) := ∑ f ∈ trials t, mark X a t f

/-- The extra cost on the two smallest primes when their product with a
is short. The third factor is obtained by division without a prime test. -/
def extra (X a t c d : ℕ) : ℕ :=
  let e := t / (c*d)
  if d < e ∧ e*e ≤ t then
    (if c*X < a*t then 2 else 0) + (if d*X < a*t then 2 else 0)
      - mark X a t d
  else 0

def recovery (X a t : ℕ) :=
  ∑ z ∈ small X a t, extra X a t z.1 z.2

def composites (X a t : ℕ) :=
  t.divisors.filter fun f => 1 < f ∧ ¬ f.Prime ∧ f*f ≤ t ∧ f*X < a*t

def cap (X a t : ℕ) :=
  marks X a t + recovery X a t + 2 * (composites X a t).card

theorem mem_edges {s : Finset ℕ} : (p,q) ∈ edges s ↔ p ∈ s ∧ q ∈ s ∧ p < q := by
  simp [edges,and_assoc]

theorem test_product (ha : a*a ≤ X) (ht : t ≤ X) {f : ℕ} (hf : f*f ≤ t) :
    a*f ≤ X := by
  rw [← Nat.mul_self_le_mul_self_iff]
  calc
    _ = a*a*(f*f) := by ring
    _ ≤ _ := Nat.mul_le_mul ha (hf.trans ht)

theorem edge_divisor (h : (p,q) ∈ edges (trials t)) :
    p.Prime ∧ q.Prime ∧ p < q ∧ p*q ∣ t := by
  obtain ⟨hp,hq,hlt⟩ := mem_edges.mp h
  have hp' := (mem_filter.mp hp).1
  have hq' := (mem_filter.mp hq).1
  have h₁ := Nat.prime_of_mem_primeFactors hp'
  have h₂ := Nat.prime_of_mem_primeFactors hq'
  have hc := (Nat.coprime_primes h₁ h₂).mpr hlt.ne
  exact ⟨h₁,h₂,hlt,hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')
    (Nat.dvd_of_mem_primeFactors hq')⟩

/-- Each long pair leaves a nontrivial smaller divisor, with strict order. -/
theorem leftover (ha : a*a ≤ X) (ht : t ≤ X) (h : (p,q) ∈ large X a t) :
    let f := t / (p*q)
    1 < f ∧ f*f < t ∧ f*X < a*t ∧ f < a := by
  obtain ⟨hm,hx⟩ := mem_filter.mp h
  change X < a*(p*q) at hx
  obtain ⟨hp,hq,hlt,hd⟩ := edge_divisor hm
  let f := t / (p*q)
  have he : (p*q)*f = t := Nat.mul_div_cancel' hd
  have hq2 := (mem_filter.mp (mem_edges.mp hm).2.1).2
  have hf : 1 < f := by
    have hl := (Nat.mul_lt_mul_of_pos_right hlt hq.pos).trans_le hq2
    apply lt_of_not_ge
    intro hle
    exact (not_le.mpr hl) (he.symm.trans_le (by simpa using Nat.mul_le_mul_left (p*q) hle))
  have hs : f < p*q := by
    apply lt_of_not_ge
    intro hh
    exact (not_le.mpr hx) (test_product ha ht ((Nat.mul_le_mul_left (p*q) hh).trans_eq he))
  have hw := (switch_test (show t = f*(p*q) by rw [mul_comm,he])
    (by omega : 0 < f)).mp hx
  have hw' : f < a := by
    apply lt_of_not_ge
    intro h'
    exact (not_le.mpr hw) (Nat.mul_le_mul h' ht)
  exact ⟨hf,(Nat.mul_lt_mul_of_pos_right hs (by omega : 0 < f)).trans_eq he,hw,hw'⟩

theorem pair_unique {r s : ℕ} (h : (p,q) ∈ edges (trials t))
    (h' : (r,s) ∈ edges (trials t)) (he : p*q = r*s) : (p,q) = (r,s) := by
  obtain ⟨hp,hq,hl,_⟩ := edge_divisor h
  obtain ⟨hr,hs,hl',_⟩ := edge_divisor h'
  have hpr : p = r := by
    have h₁ := hp.dvd_mul.mp (show p ∣ r*s by rw [← he]; exact dvd_mul_right _ _)
    have h₂ := hr.dvd_mul.mp (show r ∣ p*q by rw [he]; exact dvd_mul_right _ _)
    rw [Nat.dvd_prime hr, Nat.dvd_prime hs] at h₁
    rw [Nat.dvd_prime hp, Nat.dvd_prime hq] at h₂
    have := hp.one_lt
    have := hr.one_lt
    omega
  subst r
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he)

theorem inject_leftover (ha : a*a ≤ X) (ht : t ≤ X) {s : Finset ℕ}
    (h : ∀ z ∈ large X a t, t / (z.1*z.2) ∈ s) :
    (large X a t).card ≤ s.card := by
  refine card_le_card_of_injOn (fun z => t / (z.1*z.2)) h ?_
  · rintro ⟨p,q⟩ h ⟨r,s⟩ h' he
    change t / (p*q) = t / (r*s) at he
    have hd := (mem_filter.mp h).1
    have hd' := (mem_filter.mp h').1
    have h₁ := Nat.mul_div_cancel' (edge_divisor hd).2.2.2
    have h₂ := Nat.mul_div_cancel' (edge_divisor hd').2.2.2
    have hf := (leftover ha ht h).1
    rw [← he] at h₂
    exact pair_unique hd hd' (Nat.eq_of_mul_eq_mul_right (by omega : 0 < t / (p*q))
      (h₁.trans h₂.symm))

def above (X a t : ℕ) := (trials t).filter fun f => f*X < a*t

theorem in_union (ha : a*a ≤ X) (ht : t ≤ X) (h : (p,q) ∈ large X a t) :
    t / (p*q) ∈ above X a t ∪ composites X a t := by
  obtain ⟨hl,hs,hw,_⟩ := leftover ha ht h
  have hd := (edge_divisor (mem_filter.mp h).1).2.2.2
  have hp : t ≠ 0 := by omega
  have dv : t / (p*q) ∣ t := ⟨p*q,by rw [mul_comm,Nat.mul_div_cancel' hd]⟩
  by_cases hf : (t / (p*q)).Prime
  · exact mem_union_left _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hf,dv,hp⟩,hs.le⟩,hw⟩)
  · exact mem_union_right _ (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dv,hp⟩,hl,hf,hs.le,hw⟩)

theorem composite_bound (ha : a*a ≤ X) (ht : t ≤ X)
    (hc : ∀ z ∈ large X a t, ¬ (t / (z.1*z.2)).Prime) :
    (large X a t).card ≤ (composites X a t).card := by
  refine inject_leftover ha ht ?_
  rintro ⟨p,q⟩ h
  rcases mem_union.mp (in_union ha ht h) with hp|hp
  · exact False.elim (hc _ h
      (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1))
  · exact hp

/-- A prime complement forces exactly three trial primes, all below the
local cutoff. No estimate for a fourth prime is required. -/
theorem prime_shape (ha : a*a ≤ X) (ht : t ≤ X) (hs : Squarefree t)
    (h : (p,q) ∈ large X a t) (hf : (t / (p*q)).Prime) :
    ∃ c d e : ℕ, 0 < c ∧ c < d ∧ d < e ∧ t = c*d*e ∧ e*e ≤ t ∧
      trials t = {c,d,e} := by
  let f := t / (p*q)
  obtain ⟨hl,he,_,_⟩ := leftover ha ht h
  have hm := (mem_filter.mp h).1
  obtain ⟨hp,hq,hlt,hd⟩ := edge_divisor hm
  have hq2 := (mem_filter.mp (mem_edges.mp hm).2.1).2
  have ht' : p*q*f = t := Nat.mul_div_cancel' hd
  have hpf : p ≠ f := by
    intro heq
    have hu := hs p ⟨q,by rw [← ht',← heq]; ring⟩
    exact hp.not_isUnit hu
  have hqf : q ≠ f := by
    intro heq
    have hu := hs q ⟨p,by rw [← ht',← heq]; ring⟩
    exact hq.not_isUnit hu
  have hset : trials t = {p,q,f} := by
    have hfac : t.primeFactors = {p,q,f} := by
      conv_lhs => rw [← ht']
      have hf' : f.Prime := hf
      rw [Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hf'.ne_zero,
        Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,
        hq.primeFactors,hf'.primeFactors]
      ext
      simp [or_assoc]
    have hp2 := (Nat.mul_self_le_mul_self hlt.le).trans hq2
    unfold trials
    rw [hfac]
    apply filter_eq_self.mpr
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact hp2
    · exact hq2
    · exact he.le
  rcases lt_or_gt_of_ne hqf with h₁|h₁
  · exact ⟨p,q,f,hp.pos,hlt,h₁,ht'.symm,he.le,hset⟩
  rcases lt_or_gt_of_ne hpf with h₂|h₂
  · refine ⟨p,f,q,hp.pos,h₂,h₁,?_,hq2,?_⟩
    · exact ht'.symm.trans (by ring)
    · rw [hset]; ext; simp [or_comm]
  refine ⟨f,p,q,lt_trans Nat.zero_lt_one hl,h₂,hlt,?_,hq2,?_⟩
  · exact ht'.symm.trans (by ring)
  · rw [hset]; ext; simp only [mem_insert,mem_singleton]; tauto

theorem triangle (hcd : c < d) (hde : d < e) :
    edges {c,d,e} = {(c,d),(c,e),(d,e)} := by
  ext ⟨x,y⟩
  simp only [mem_edges,mem_insert,mem_singleton,Prod.mk.injEq]
  omega

/-- Only one position of the ordered triangle can need a correction.
If the two smallest multiply past the threshold then the two largest
each receive a mark, covering all six orders. -/
theorem triangle_bound (hc : 0 < c) (hcd : c < d) (hde : d < e)
    (hprod : t = c*d*e) (he : e*e ≤ t) (ht : trials t = {c,d,e}) :
    2 * (large X a t).card ≤ marks X a t + recovery X a t := by
  have hd := hc.trans hcd
  have he' := hd.trans hde
  have hce := hcd.trans hde
  have h₁ : X < a*(c*d) ↔ e*X < a*t :=
    switch_test (hprod.trans (by ring)) he'
  have h₂ : X < a*(c*e) ↔ d*X < a*t :=
    switch_test (hprod.trans (by ring)) hd
  have h₃ : X < a*(d*e) ↔ c*X < a*t :=
    switch_test (hprod.trans (by ring)) hc
  have h₄ := Nat.mul_le_mul_left a (Nat.mul_le_mul_right d hcd.le)
  have h₅ := Nat.mul_le_mul_left a (Nat.mul_le_mul_left c hde.le)
  have h₆ := Nat.mul_le_mul_left a (Nat.mul_le_mul_right e hcd.le)
  have h₇ := Nat.mul_le_mul_left a (Nat.mul_le_mul_right e hde.le)
  have hm : marks X a t = mark X a t c + (mark X a t d + mark X a t e) := by
    simp [marks,ht,sum_insert,hcd.ne,hde.ne,hce.ne]
  have hl : (large X a t).card = (if X < a*(c*d) then 1 else 0) +
      ((if X < a*(c*e) then 1 else 0) + (if X < a*(d*e) then 1 else 0)) := by
    rw [large,ht,triangle hcd hde]
    have hh := sum_boole (α := ℕ) (fun z : ℕ × ℕ => X < a*(z.1*z.2))
      ({(c,d),(c,e),(d,e)} : Finset (ℕ × ℕ))
    simp only [Nat.cast_id] at hh
    rw [← hh]
    simp [-sum_boole,sum_insert,hcd.ne,hde.ne,hce.ne]
  rw [hl,hm]
  by_cases hh : X < a*(c*d)
  · have hm₁ : mark X a t d = 3 :=
      if_pos ⟨h₂.mp (hh.trans_le h₅),hh.trans_le h₄⟩
    have hx := (hh.trans_le h₅).trans_le h₆
    have hm₂ : mark X a t e = 3 := if_pos ⟨h₁.mp hh,hx.trans_le h₇⟩
    rw [hm₁,hm₂]
    split_ifs <;> omega
  have hz : (c,d) ∈ small X a t :=
    mem_filter.mpr ⟨by rw [ht,triangle hcd hde]; simp,le_of_not_gt hh⟩
  have hr : extra X a t c d ≤ recovery X a t :=
    single_le_sum (f := fun z : ℕ × ℕ => extra X a t z.1 z.2)
      (fun _ _ => Nat.zero_le _) hz
  have heq : t / (c*d) = e := by
    rw [hprod,Nat.mul_div_cancel_left _ (Nat.mul_pos hc hd)]
  simp only [extra,heq,hde,he,and_self,if_true,← h₂,← h₃] at hr
  rw [if_neg hh]
  split_ifs at hr ⊢ <;> omega

/-- For one prime a on the first member, count both orders of the
other two trial primes. No term in cap asks for a product above X. -/
theorem long_bound (ha : a*a ≤ X) (ht : t ≤ X) (hs : Squarefree t) :
    2 * (large X a t).card ≤ cap X a t := by
  by_cases h : ∀ z ∈ large X a t, ¬ (t / (z.1*z.2)).Prime
  · have := composite_bound ha ht h
    unfold cap
    omega
  push_neg at h
  obtain ⟨⟨p,q⟩,hp,hq⟩ := h
  obtain ⟨c,d,e,hc,hcd,hde,hprod,he,htr⟩ := prime_shape ha ht hs hp hq
  have := triangle_bound (X := X) (a := a) hc hcd hde hprod he htr
  unfold cap
  omega

theorem edge_count (s : Finset ℕ) :
    2 * ((edges s).card : ℤ) = s.card * ((s.card : ℤ) - 1) := by
  let f (x y : ℕ) : ℤ := if x < y then 1 else 0
  have he : ((edges s).card : ℤ) = ∑ x ∈ s, ∑ y ∈ s, f x y := by
    unfold edges
    rw [← sum_boole, sum_product]
  rw [he,two_mul]
  -- Rewrite one copy in the opposite order.
  have he' : (∑ x ∈ s, ∑ y ∈ s, f y x) = ∑ x ∈ s, ∑ y ∈ s, f x y := sum_comm
  conv_lhs => lhs; rw [← he']
  rw [← sum_add_distrib]
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, ((1 : ℤ) - if x = y then 1 else 0) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      unfold f
      split_ifs <;> omega
    _ = ∑ _x ∈ s, ((s.card : ℤ) - 1) := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_sub_distrib]
      simp [hx]
    _ = _ := by simp; ring

theorem partition (X a t : ℕ) :
    (small X a t).card + (large X a t).card = (edges (trials t)).card := by
  have hd : Disjoint (small X a t) (large X a t) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact (not_le.mpr (mem_filter.mp hz').2) (mem_filter.mp hz).2
  rw [← card_union_of_disjoint hd]
  apply congrArg Finset.card
  ext z
  simp only [small,large,mem_union,mem_filter,← and_or_left]
  exact and_iff_left (le_or_gt _ _)

def upper (X m t : ℕ) : ℤ :=
  ∑ a ∈ trials m, (2 * ((small X a t).card : ℤ) + (cap X a t : ℤ))

def longCost (X m t : ℕ) : ℕ :=
  ∑ a ∈ trials m, 2 * (large X a t).card

theorem ordered_bound (hm : m ≤ X) (ht : t ≤ X) (hs : Squarefree t) :
    longCost X m t ≤ ∑ a ∈ trials m, cap X a t :=
  sum_le_sum fun _ h => long_bound ((mem_filter.mp h).2.trans hm) ht hs

theorem mixed_bound (hm : m ≤ X) (ht : t ≤ X) (hs : Squarefree t) :
    (row m m).i * ((row t t).i * ((row t t).i - 1)) ≤ upper X m t := by
  change ((trials m).card : ℤ) * ((trials t).card * (((trials t).card : ℤ) - 1)) ≤ _
  rw [← edge_count, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  have hb := long_bound ((mem_filter.mp ha).2.trans hm) ht hs
  have hc := partition X a t
  omega

/-- The non-mixed terms of the local test and the new upper estimate
are written out to avoid any subtraction of a large-product count. -/
def shortWeight (X m t : ℕ) : ℤ :=
  let x := row m m
  let y := row t t
  3 - 2 * (x.i + y.i) + x.i * (x.i - 1) + y.i * (y.i - 1)
    - x.a - y.a - x.a * y.a + 2 * (x.a * y.i + y.a * x.i)
    - upper X m t - upper X t m

theorem short_le (hm : m ≤ X) (ht : t ≤ X) (hs : Squarefree m) (hs' : Squarefree t) :
    shortWeight X m t ≤ binaryWeight (row m m) (row t t) := by
  unfold shortWeight binaryWeight
  dsimp only
  linarith only [mixed_bound hm ht hs', mixed_bound ht hm hs]

def shortTotal (A : Finset ℕ) (g X : ℕ) : ℤ :=
  ∑ n ∈ A, shortWeight X n (n+g)

theorem lower_bound {A : Finset ℕ} {g : ℕ}
    (h : ∀ n ∈ A, eligible u n ∧ eligible u (n+g) ∧ n+g ≤ X) :
    shortTotal A g X ≤ 3 * pairs A g := by
  refine le_trans ?_ (local_bound (u := u) fun n hn =>
    ⟨(h n hn).1,(h n hn).2.1⟩)
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hl,hr,hx⟩ := h n hn
  exact short_le (by omega) hx hl.2.1 hr.2.1

theorem supply {g : ℕ} (A : ℕ → Finset ℕ) (endpt : ℕ → ℕ)
    (h : ∀ u, ∀ n ∈ A u, eligible u n ∧ eligible u (n+g) ∧ n+g ≤ endpt u)
    (hpos : ∀ b : ℕ, ∃ u ≥ b, 0 < shortTotal (A u) g (endpt u)) :
    ∀ b : ℕ, ∃ p > b, p.Prime ∧ (p+g).Prime := by
  refine local_supply A (fun u n hn => ⟨(h u n hn).1,(h u n hn).2.1⟩) ?_
  intro b
  obtain ⟨u,hu,ht⟩ := hpos b
  refine ⟨u,hu,lt_of_lt_of_le ht ?_⟩
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hl,hr,hx⟩ := h u n hn
  exact short_le (by omega) hx hl.2.1 hr.2.1

/-- The order on the two trial primes prevents paying for both directions. -/
theorem exclusion (hm : m ≤ X) (ht : t ≤ X) {f : ℕ}
    (h : f*X < a*t) : ¬ a*X < f*m := by
  exact not_lt.mpr ((Nat.mul_le_mul_left f hm).trans
    (h.le.trans (Nat.mul_le_mul_left a ht)))

theorem reflected (hm : m ≤ X) (ht : t ≤ X) :
    (∑ a ∈ trials m, (above X a t).card) +
    (∑ f ∈ trials t, (above X f m).card) ≤
    (trials m).card * (trials t).card := by
  let b (a f t : ℕ) : ℕ := if f*X < a*t then 1 else 0
  have hb (a t : ℕ) : (above X a t).card = ∑ f ∈ trials t, b a f t := by
    simp [above,b]
  simp_rw [hb]
  rw [sum_comm (s := trials t) (t := trials m), ← sum_add_distrib]
  calc
    _ ≤ ∑ _a ∈ trials m, ∑ _f ∈ trials t, (1 : ℕ) := by
      refine sum_le_sum fun a _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun f _ => ?_
      have hx := exclusion (a := a) (f := f) hm ht
      unfold b
      split_ifs <;> omega
    _ = _ := by simp

theorem directed (hm : m ≤ X) (ht : t ≤ X) :
    longCost X m t ≤ 2 * ((∑ a ∈ trials m, (above X a t).card) +
      (∑ a ∈ trials m, (composites X a t).card)) := by
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a ha => Nat.mul_le_mul_left 2 ?_
  have h := (mem_filter.mp ha).2.trans hm
  exact (inject_leftover h ht (s := above X a t ∪ composites X a t)
    (fun z hz => in_union h ht hz)).trans (card_union_le _ _)

theorem both_orders (hm : m ≤ X) (ht : t ≤ X) :
    longCost X m t + longCost X t m ≤
      2 * ((trials m).card * (trials t).card +
        (∑ a ∈ trials m, (composites X a t).card) +
        (∑ a ∈ trials t, (composites X a m).card)) := by
  have := reflected hm ht
  have := directed hm ht
  have := directed ht hm
  omega

end BitstringSieve.OrderedTrials
