import BitstringSieve.EmptyGroups

/-!
Short counts on the two members of a fixed-gap pair.
See ADJACENT_RECOVERY.md for the distribution argument.
-/

open Finset BitstringSieve.OvertoneLedger BitstringSieve.JointSieve
  BitstringSieve.OrderedTrials BitstringSieve.CompanionCounts BitstringSieve.EmptyGroups

namespace BitstringSieve.AdjacentRecovery

variable {X a b c d e p q m t u D : ℕ}

def four (t : ℕ) : ℕ := if t.primeFactors.card = 4 then 1 else 0

def anchored (X a t c : ℕ) :=
  (small X a t).filter fun z => z.1 = c

def rowCost (X m t c : ℕ) :=
  ∑ a ∈ trials m, ∑ z ∈ anchored X a t c, extra X a t z.1 z.2

/-- Count a position once, even if its composite remainder admits
more than one description. The positions here are proof diagnostics. -/
def forced (X a t c : ℕ) :=
  (anchored X a t c).filter fun z =>
    let e := t / (z.1*z.2)
    four t = 1 ∧ z.2 < e ∧ e*e ≤ t ∧ z.1*X < a*t ∧ a ≤ z.2

def witnesses (X m t c : ℕ) :=
  ∑ a ∈ trials m, (forced X a t c).card

theorem row_cap (hm : eligible u m) (ht : eligible u t) : rowCost X m t c ≤ 48 := by
  have hp (a : ℕ) : (anchored X a t c).card ≤ 3 := by
    by_cases hc : c ∈ trials t
    · have h : (anchored X a t c).card ≤ ((trials t).erase c).card := by
        apply card_le_card_of_injOn Prod.snd
        · rintro ⟨r,s⟩ hrs
          obtain ⟨hz,he⟩ := mem_filter.mp hrs
          obtain ⟨_,hs,hr⟩ := mem_edges.mp (mem_filter.mp hz).1
          change r = c at he
          exact mem_erase.mpr ⟨he ▸ hr.ne', hs⟩
        · rintro ⟨r,s⟩ hr ⟨v,w⟩ hv he
          exact Prod.ext ((mem_filter.mp hr).2.trans (mem_filter.mp hv).2.symm) he
      rw [card_erase_of_mem hc] at h
      have := trial_count ht
      omega
    · have hempty : anchored X a t c = ∅ := by
        ext ⟨r,s⟩
        simp only [not_mem_empty,iff_false]
        intro hz
        obtain ⟨hl,he⟩ := mem_filter.mp hz
        change r = c at he
        exact hc (he ▸ (mem_edges.mp (mem_filter.mp hl).1).1)
      simp [hempty]
  calc
    _ ≤ ∑ _a ∈ trials m, 12 := by
      refine sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ _z ∈ anchored X i t c, 4 := by
          refine sum_le_sum fun z _ => ?_
          unfold extra
          dsimp only
          split_ifs <;> omega
        _ ≤ 12 := by rw [sum_const,smul_eq_mul]; have := hp i; omega
    _ ≤ 48 := by rw [sum_const,smul_eq_mul]; have := trial_count hm; omega

theorem force_two (ht : t ≤ X) :
    2 * witnesses X m t c ≤ rowCost X m t c * four t := by
  rw [witnesses,rowCost,mul_sum,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [show 2 * (forced X a t c).card = ∑ _z ∈ forced X a t c, 2 by simp [mul_comm],
      forced,sum_filter,sum_mul]
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i h
    obtain ⟨hg,h₁,h₂,h₃,h₄⟩ := h
    have hh : ¬ z.2*X < a*t := not_lt.mpr (Nat.mul_le_mul h₄ ht)
    simp [extra,mark,h₁,h₂,h₃,hg,hh]
  · exact Nat.zero_le _

/-- An arithmetic witness for recovery at c,d. The other primes p,q
are the two factors of the smaller composite remainder. -/
theorem four_primes (hc : c.Prime) (hd : d.Prime) (hp : p.Prime) (hq : q.Prime)
    (hcd : c ≠ d) (hcp : c ≠ p) (hcq : c ≠ q) (hdp : d ≠ p)
    (hdq : d ≠ q) (hpq : p ≠ q) (h : t = c*d*(p*q)) : four t = 1 := by
  rw [four, h,Nat.primeFactors_mul (mul_ne_zero hc.ne_zero hd.ne_zero)
    (mul_ne_zero hp.ne_zero hq.ne_zero),Nat.primeFactors_mul hc.ne_zero hd.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hc.primeFactors,hd.primeFactors,
    hp.primeFactors,hq.primeFactors]
  have he : ({c} ∪ {d}) ∪ ({p} ∪ {q} : Finset ℕ) = {c,d,p,q} := by
    ext z
    simp [or_assoc]
  rw [he]
  simp [hcd,hcp,hcq,hdp,hdq,hpq]

theorem hit (hc : c ∈ trials t) (hd : d ∈ trials t) (hprod : t = c*d*e)
    (hg : four t = 1) (hca : c < a) (had : a ≤ d) (hde : d < e)
    (he : e < c*d) (ht : t ≤ X) (h : c*X < a*t) :
    (c,d) ∈ forced X a t c := by
  have hpos := (Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1).pos
  have hh : 0 < c*d := Nat.mul_pos hpos ((hpos.trans hca).trans_le had)
  have short : a*(c*d) ≤ X :=
    (Nat.mul_le_mul_right _ (had.trans hde.le)).trans
      ((mul_comm e (c*d)).le.trans (hprod.ge.trans ht))
  have hs : (c,d) ∈ anchored X a t c := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_edges.mpr ⟨hc,hd,hca.trans_le had⟩,short⟩,rfl⟩
  have eq : t / (c*d) = e := by rw [hprod,Nat.mul_div_cancel_left _ hh]
  refine mem_filter.mpr ⟨hs,?_⟩
  dsimp only
  rw [eq]
  exact ⟨hg,hde,(Nat.mul_le_mul_right e he.le).trans_eq hprod.symm,h,had⟩

theorem four_composite (hg : four t = 1) (hz : (c,d) ∈ edges (trials t)) :
    ¬ (t / (c*d)).Prime := by
  intro hp
  obtain ⟨hc,hd,_,hdv⟩ := edge_divisor hz
  have he := Nat.mul_div_cancel' hdv
  have hl : t.primeFactors.card ≤ 3 := by
    conv_lhs => rw [← he]
    rw [Nat.primeFactors_mul (mul_ne_zero hc.ne_zero hd.ne_zero) hp.ne_zero,
      Nat.primeFactors_mul hc.ne_zero hd.ne_zero,hc.primeFactors,hd.primeFactors,hp.primeFactors]
    simpa using (card_le_three (a := c) (b := d) (c := t / (c*d)))
  unfold four at hg
  split at hg <;> omega

theorem full_recovery (X m t : ℕ) :
    (∑ c ∈ divisors t, rowCost X m t c * four t) ≤ ∑ a ∈ trials m, falseRecovery X a t := by
  by_cases hg : four t = 1
  · simp only [rowCost,hg,mul_one]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    have hf := sum_fiberwise_of_maps_to (s := small X a t) (t := divisors t)
      (g := Prod.fst) (by
        rintro ⟨c,d⟩ h
        exact trial_divisor (mem_edges.mp (mem_filter.mp h).1).1)
      (fun z => extra X a t z.1 z.2)
    unfold anchored
    rw [hf]
    refine sum_le_sum ?_
    rintro ⟨c,d⟩ hz
    dsimp only
    rw [if_neg (four_composite hg (mem_filter.mp hz).1)]
  · have he : four t = 0 := by unfold four at *; split_ifs at * <;> omega
    simp [he]

section Groups
variable {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (w g : ι → ℕ) (key : ι → κ)

def lower (cap : ℕ) := grouped S w g key (fun A G N => A-cap*(N-G))

/-- The lower sum loses at most one capacity per mixed unordered pair. -/
theorem squeeze {cap : ℕ} (hw : ∀ i ∈ S, w i ≤ cap) (hg : ∀ i ∈ S, g i ≤ 1) :
    lower S w g key cap ≤ ∑ i ∈ S, w i * g i ∧
    (∑ i ∈ S, w i * g i) ≤ lower S w g key cap + cap * mixedMass S w g key := by
  have hf := sum_fiberwise_of_maps_to (s := S) (t := S.image key) (g := key)
    (fun _ hi => mem_image_of_mem key hi) (fun i => w i * g i)
  have he (j : κ) := margins (S.filter fun i => key i = j) w g
    (fun i hi => hw i (mem_filter.mp hi).1) (fun i hi => hg i (mem_filter.mp hi).1)
  rw [← hf]
  unfold lower mixedMass grouped
  rw [mul_sum,← sum_add_distrib]
  refine ⟨sum_le_sum fun j _ => (he j).1, sum_le_sum fun j _ => ?_⟩
  simpa only [mul_assoc] using (he j).2.1.trans (he j).2.2

end Groups

variable (S : Finset ℕ) (D X : ℕ) (M T : ℕ → ℕ)

def recoveryColumn (z : Entry) := rowCost X (M z.1) (T z.1) z.2
def gate (z : Entry) := four (T z.1)
def certified := lower (rows S T) (recoveryColumn X M T) (gate T) (label D T) 48
def cross := mixedMass (rows S T) (recoveryColumn X M T) (gate T) (label D T)
def supplyCount := ∑ z ∈ rows S T, witnesses X (M z.1) (T z.1) z.2

theorem grouped_recovery (h : ∀ i ∈ S, eligible u (M i) ∧ eligible u (T i) ∧ T i ≤ X) :
    2 * supplyCount S X M T ≤ certified S D X M T + 48 * cross S D X M T ∧
    certified S D X M T ≤ ∑ i ∈ S, ∑ a ∈ trials (M i), falseRecovery X a (T i) := by
  have he := squeeze (rows S T) (recoveryColumn X M T) (gate T) (label D T) (cap := 48)
    (fun z hz => row_cap (h z.1 (mem_sigma.mp hz).1).1 (h z.1 (mem_sigma.mp hz).1).2.1)
    (fun z _ => by unfold gate four; split <;> decide)
  constructor
  · apply le_trans _ he.2
    rw [supplyCount,mul_sum]
    exact sum_le_sum fun z hz => force_two (h z.1 (mem_sigma.mp hz).1).2.2
  · apply le_trans he.1
    simp only [rows,sum_sigma,recoveryColumn,gate]
    exact sum_le_sum fun i _ => full_recovery X (M i) (T i)

section Matching

variable {W k l i j : ℕ}

/-- The two members move by the same amount. Sharing a trial of
the opposite member forces the cofactor difference to be a multiple
of that trial, even for the reverse orientation. -/
theorem cofactor_unique (hab : Nat.Coprime a b) (hi : a ∣ i) (hj : a ∣ j)
    (hs : i + b*l = j + b*k) (hW : 0 < W) (hwa : W ≤ a)
    (he : k/W = l/W) : k = l ∧ i = j := by
  obtain ⟨h₁,h₂⟩ := same_interval hW he
  have h₃ : k ≤ l := by
    by_contra! h
    have hd : a ∣ b*(k-l) := by
      rw [Nat.mul_sub,show b*k - b*l = i - j by omega]
      exact Nat.dvd_sub hi hj
    have := Nat.le_of_dvd (show 0 < k-l by omega) (hab.dvd_of_dvd_mul_left hd)
    omega
  have h₄ : l ≤ k := by
    by_contra! h
    have hd : a ∣ b*(l-k) := by
      rw [Nat.mul_sub,show b*l - b*k = j - i by omega]
      exact Nat.dvd_sub hj hi
    have := Nat.le_of_dvd (show 0 < l-k by omega) (hab.dvd_of_dvd_mul_left hd)
    omega
  have : k = l := by omega
  subst l
  exact ⟨rfl,Nat.add_right_cancel hs⟩

/-- At gap two the cofactors also agree modulo six for each
orientation and fixed key when 2 and 3 have been sieved. -/
theorem spaced_unique (hab : Nat.Coprime a b) (hi : a ∣ i) (hj : a ∣ j)
    (hs : i + b*l = j + b*k) (hW : 0 < W) (hwa : W ≤ 6*a)
    (hr : k%6 = l%6) (h6 : Nat.Coprime 6 a)
    (he : k/W = l/W) : k = l ∧ i = j := by
  obtain ⟨h₁,h₂⟩ := same_interval hW he
  have h₃ : k ≤ l := by
    by_contra! h
    have hd : a ∣ b*(k-l) := by
      rw [Nat.mul_sub,show b*k - b*l = i - j by omega]
      exact Nat.dvd_sub hi hj
    have hmod : 6 ∣ k-l := by omega
    have := Nat.le_of_dvd (show 0 < k-l by omega)
      (h6.mul_dvd_of_dvd_of_dvd hmod (hab.dvd_of_dvd_mul_left hd))
    omega
  have h₄ : l ≤ k := by
    by_contra! h
    have hd : a ∣ b*(l-k) := by
      rw [Nat.mul_sub,show b*l - b*k = j - i by omega]
      exact Nat.dvd_sub hj hi
    have hmod : 6 ∣ l-k := by omega
    have := Nat.le_of_dvd (show 0 < l-k by omega)
      (h6.mul_dvd_of_dvd_of_dvd hmod (hab.dvd_of_dvd_mul_left hd))
    omega
  have : k = l := by omega
  subst l
  exact ⟨rfl,Nat.add_right_cancel hs⟩

theorem twin_coprime (ha : a.Prime) (hb : b.Prime) (ha' : 2 < a)
    (hm : a ∣ m) (ht : b ∣ t) (h : m+2 = t ∨ t+2 = m) : Nat.Coprime a b := by
  apply (Nat.coprime_primes ha hb).mpr
  rintro rfl
  have hd : a ∣ 2 := by
    rcases h with rfl|rfl
    · exact (Nat.dvd_add_iff_right hm).mpr ht
    · exact (Nat.dvd_add_iff_right ht).mpr hm
  exact (not_le.mpr ha') (Nat.le_of_dvd (by decide) hd)

/-- Exact aggregation when the two divisibility tests determine a
unique row in the interval. No multiplicity from unrelated starts. -/
theorem match_sums {ι κ : Type*} [DecidableEq κ] (A : Finset ι) (key : ι → κ)
    (w g : ι → ℕ) (hinj : Set.InjOn key A) :
    (∑ j ∈ A.image key, (∑ i ∈ A with key i = j, w i) *
      (∑ i ∈ A with key i = j, g i)) = ∑ i ∈ A, w i * g i := by
  rw [sum_image hinj]
  refine sum_congr rfl fun i hi => ?_
  have h : (A.filter fun x => key x = key i) = {i} := by
    ext x
    simp only [mem_filter,mem_singleton]
    exact ⟨fun hx => hinj hx.1 hi hx.2, by rintro rfl; exact ⟨hi,rfl⟩⟩
  simp [h]

end Matching

/-! Each test at a trial uses its number of larger small partners,
the total number of small partners, and its number of anchored splits.
The last column is only needed on two cube-root keys. -/

structure Degrees where
  up : ℕ
  degree : ℕ
  split : ℕ
  deriving DecidableEq

def dKey (x : Degrees) : ℤ := if x.up = 1 ∧ x.degree = 1 then 1 else 0
def bKey (x : Degrees) : ℤ := if x.split > 0 ∧ x.degree = 0 then 1 else 0
def fKey (x : Degrees) : ℤ := if 2 ≤ x.up ∧ x.up = x.degree then 1 else 0

def signatures : List (Row × List Degrees) :=
  [(⟨0,0,0,1⟩, []),
   (⟨1,1,0,0⟩, [⟨0,0,0⟩]),
   (⟨2,3,1,0⟩, [⟨1,1,0⟩,⟨0,1,0⟩]),
   (⟨3,3,1,0⟩, [⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩]),
   (⟨4,7,6,0⟩, [⟨3,3,0⟩,⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,0⟩]),
   (⟨4,7,6,0⟩, [⟨2,2,1⟩,⟨1,2,1⟩,⟨0,2,1⟩,⟨0,0,0⟩])]

def directed (x y : List Degrees) : ℤ :=
  let twiceD := 2 * (y.map dKey).sum
  let s := (x.map bKey).sum + 3*(x.map fKey).sum
  let prime := 1 - (x.length : ℤ) + (x.map (fun z => (z.up : ℤ))).sum + 2*(x.map bKey).sum
  twiceD*(prime+s) + 6*s*(y.map bKey).sum + 18*(x.map fKey).sum*(y.map fKey).sum

set_option maxHeartbeats 1500000 in
theorem degree_table :
    ∀ x ∈ signatures, ∀ y ∈ signatures, directed x.2 y.2 = credit x.1 y.1 := by
  decide

/-- A row pair in the split test does not exceed the endpoint when
the other key is below the cube root. -/
theorem split_product (h₁ : b^3 ≤ X) (h₂ : p*q ≤ e^2)
    (h₃ : p*q*e ≤ X) : b*(p*q) ≤ X := by
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
  calc
    _ = b^3 * ((p*q)^2 * (p*q)) := by ring
    _ ≤ X * ((p*q)^2 * e^2) := Nat.mul_le_mul h₁ (Nat.mul_le_mul_left _ h₂)
    _ = X * (p*q*e)^2 := by ring
    _ ≤ X * X^2 := Nat.mul_le_mul_left X (Nat.pow_le_pow_left h₃ _)
    _ = X^3 := by ring

/-- The factorability region leaves room for a level above two
fifths. All exponents are real logarithms to base X. -/
theorem distribution_window {a n θ : ℝ} (ha : a < n)
    (_hn : n < 9/40) (hθ : 2/5 < θ) (hl : θ < 5/8 - n) :
    0 < θ-1/4 ∧ 2 < 5*θ ∧
    ∃ ε : ℝ, 0 < ε ∧ a ≤ n-ε ∧ 2*n+1/4+2*(θ-1/4) ≤ 1-15*ε ∧
      2*n+5/4+2*(θ-1/4) ≤ 2-40*ε := by
  refine ⟨by linarith, by linarith, min (n-a) ((5/8-n-θ)/20), ?_⟩
  rcases le_total (n-a) ((5/8-n-θ)/20) with h|h
  · rw [min_eq_left h]
    constructor
    · linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [min_eq_right h]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem numerical_constant :
    (1:ℚ)/10000 < 4*(40/9)^4*(80/17)*(100/9)*(2/15)*(1/40)^5 := by
  norm_num


/-- Any independently recovered credits can use the coarse bounds as
well. In particular this applies to the split column of capacity 3. -/
theorem split_lower {ι κ : Type*} [DecidableEq κ] (A : Finset ι) (key : ι → κ)
    (s g : ι → ℕ) (hs : ∀ i ∈ A, s i ≤ 3) (hg : ∀ i ∈ A, g i ≤ 1) :
    6 * (∑ i ∈ A, s i * g i) ≤
      6 * lower A s g key 3 + 18 * mixedMass A s g key := by
  have := (squeeze A s g key hs hg).2
  omega

/-- A mark forced onto a non-companion row and the original capacity
bound can both be used without adding the same mark twice. -/
theorem protected_marks {w t keep forcedCount : ℕ}
    (hcap : keep ≤ 2*t) (hf : forcedCount + keep ≤ w) :
    max forcedCount (w-2*t) + keep ≤ w := by omega

theorem corrected_score {g : ℕ}
    (h : ∀ n ∈ S, eligible u n ∧ eligible u (n+g) ∧ n+g ≤ X) :
    let Y := shortTotal S g X + (emptyGain S D X g : ℤ) +
      (residual S X g : ℤ) + totalCredit S g
    Y ≤ 3 * pairs S g ∧ 3 * pairs S g ≤ Y + (errorBudget S D g : ℤ) := by
  have := joint S D X g (fun n hn =>
    ⟨(h n hn).2.2,(h n hn).1.2.1,(h n hn).2.1.2.1⟩)
  have := credit_identity S g (u := u) (fun n hn => ⟨(h n hn).1,(h n hn).2.1⟩)
  omega

end BitstringSieve.AdjacentRecovery
