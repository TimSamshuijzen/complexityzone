import BitstringSieve.OrderedTrials

/-!
Two short counts on the same cofactor intervals. A trial on one member
is never required together with a pair of trial primes on the other.
See COMPANION_COUNTS.md for the distribution argument.
-/

open Finset BitstringSieve.OvertoneLedger BitstringSieve.JointSieve
  BitstringSieve.OrderedTrials

namespace BitstringSieve.CompanionCounts

section Cells

variable {ι : Type*} (S : Finset ι) (w g : ι → ℕ)

/-- Left mass, number of witnesses and population are separate inputs. -/
def high (A G : ℕ) := min A (4*G)
def low (A G N : ℕ) := A - 4*(N-G)

/-- A finite interval for a sum of products, using only two sums. -/
theorem cell_bounds (hw : ∀ i ∈ S, w i ≤ 4) (hg : ∀ i ∈ S, g i ≤ 1) :
    low (∑ i ∈ S, w i) (∑ i ∈ S, g i) S.card ≤ ∑ i ∈ S, w i * g i ∧
    (∑ i ∈ S, w i * g i) ≤ high (∑ i ∈ S, w i) (∑ i ∈ S, g i) := by
  constructor
  · have h : (∑ i ∈ S, (w i + 4*g i)) ≤ ∑ i ∈ S, (w i * g i + 4) := by
      refine sum_le_sum fun i hi => ?_
      have := hw i hi
      have := hg i hi
      interval_cases g i <;> simp
      omega
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at h
    unfold low
    omega
  · refine le_min (sum_le_sum fun i hi => ?_) ?_
    · exact (Nat.mul_le_mul_left (w i) (hg i hi)).trans (by simp)
    rw [mul_sum]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hw i hi)

/-- A gap in a cell requires two distinct rows, one of each kind. -/
theorem width {A G N : ℕ} (hG : G ≤ N) :
    high A G ≤ low A G N + 4*G*(N-G) := by
  unfold high low
  by_cases h : G = 0
  · simp [h]
  by_cases he : G = N
  · simp [he]
  have hmul := Nat.mul_le_mul_left (4*G) (show 1 ≤ N-G by omega)
  omega

variable {κ : Type*} [DecidableEq κ] (key : ι → κ)

def grouped (F : ℕ → ℕ → ℕ → ℕ) :=
  ∑ j ∈ S.image key,
    let T := S.filter fun i => key i = j
    F (∑ i ∈ T, w i) (∑ i ∈ T, g i) T.card

def ceilSum := grouped S w g key (fun A G _ => high A G)
def floorSum := grouped S w g key low

theorem regroup (hw : ∀ i ∈ S, w i ≤ 4) (hg : ∀ i ∈ S, g i ≤ 1) :
    floorSum S w g key ≤ ∑ i ∈ S, w i * g i ∧
    (∑ i ∈ S, w i * g i) ≤ ceilSum S w g key ∧
    ceilSum S w g key ≤ ∑ i ∈ S, w i := by
  have hf (f : ι → ℕ) := sum_fiberwise_of_maps_to
    (s := S) (t := S.image key) (g := key) (fun _ hi => mem_image_of_mem key hi) f
  have h (j : κ) := cell_bounds (S.filter fun i => key i = j) w g
    (fun i hi => hw i (mem_filter.mp hi).1) (fun i hi => hg i (mem_filter.mp hi).1)
  rw [← hf (fun i => w i * g i), ← hf w]
  exact ⟨sum_le_sum fun j _ => (h j).1, sum_le_sum fun j _ => (h j).2,
         sum_le_sum fun _ _ => min_le_left _ _⟩

/-- Count ordered pairs of different rows with the same label. -/
def collisions := grouped S (fun _ => 0) (fun _ => 0) key (fun _ _ N => N*(N-1))

theorem gap (hg : ∀ i ∈ S, g i ≤ 1) :
    ceilSum S w g key ≤ floorSum S w g key + 2 * collisions S key := by
  unfold ceilSum floorSum collisions grouped
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  let T := S.filter fun i => key i = j
  let G := ∑ i ∈ T, g i
  have hG : G ≤ T.card := by
    calc
      _ ≤ ∑ _i ∈ T, 1 := sum_le_sum fun i hi => hg i (mem_filter.mp hi).1
      _ = T.card := by simp
  have h : 4*G*(T.card-G) ≤ 2*(T.card*(T.card-1)) := by
    rcases lt_or_ge T.card 2 with hh|hh
    · interval_cases T.card <;> interval_cases G <;> decide
    have hm : 4*G*(T.card-G) ≤ T.card*T.card := by
      have he := Nat.sub_add_cancel hG
      have hsq := congrArg (fun x : ℕ => x*x) he
      dsimp only at hsq
      have aux (x y : ℕ) : 4*x*y ≤ (y+x)*(y+x) := by
        rcases le_total x y with h|h
        · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
        · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
      exact (aux _ _).trans_eq hsq
    refine hm.trans ?_
    have he : T.card ≤ 2*(T.card-1) := by omega
    nlinarith [Nat.mul_le_mul_left T.card he]
  exact (width hG).trans (Nat.add_le_add_left h _)

theorem same_interval {D k l : ℕ} (hD : 0 < D) (h : k / D = l / D) :
    k < l + D ∧ l < k + D := by
  have hk := Nat.lt_div_mul_add (a := k) hD
  have hl := Nat.lt_div_mul_add (a := l) hD
  have hk' := Nat.div_mul_le_self k D
  have hl' := Nat.div_mul_le_self l D
  rw [h] at hk hk'
  omega

end Cells

variable {a b t m u X c d e : ℕ}

/-- The two columns of the direct estimate. All divisor tests in the
first column are at most a*b, those in the second at most p*q. -/
def divisors (t : ℕ) := t.divisors.filter fun b => 1 < b ∧ b*b ≤ t

def left (X m t b : ℕ) :=
  ((trials m).filter fun a => b*X < a*t).card

def right (t b : ℕ) : ℕ :=
  if ∃ z ∈ edges (trials t), t / (z.1*z.2) = b then 1 else 0

theorem trial_count (hm : eligible u m) : (trials m).card ≤ 4 :=
  (card_filter_le _ _).trans (few hm).2

theorem left_bound (hm : eligible u m) : left X m t b ≤ 4 :=
  (card_filter_le _ _).trans (trial_count hm)

theorem right_bound (t b : ℕ) : right t b ≤ 1 := by
  unfold right
  split <;> decide

theorem left_product (hm : m ≤ X) (ht : t ≤ X) (ha : a ∈ trials m)
    (hb : b ∈ divisors t) : a*b ≤ X :=
  test_product ((mem_filter.mp ha).2.trans hm) ht (mem_filter.mp hb).2.2

theorem right_product {p q : ℕ} (ht : t ≤ X) (ht' : 0 < t)
    (h : (p,q) ∈ edges (trials t)) : p*q ≤ X :=
  (Nat.le_of_dvd ht' (edge_divisor h).2.2.2).trans ht

theorem switch_count (ha : a*a ≤ X) (ht : t ≤ X) :
    (large X a t).card =
      ∑ b ∈ divisors t, (if b*X < a*t then 1 else 0) * right t b := by
  let s := (divisors t).filter fun b => b*X < a*t
  have hs : (∑ b ∈ divisors t, (if b*X < a*t then 1 else 0) * right t b)
      = (s.filter fun b => ∃ z ∈ edges (trials t), t / (z.1*z.2) = b).card := by
    simp only [s, right, ite_mul, one_mul, zero_mul, ← sum_filter]
    simp
  rw [hs]
  refine card_bij (fun z _ => t / (z.1*z.2)) ?_ ?_ ?_
  · rintro ⟨p,q⟩ h
    obtain ⟨hl,hh,hw,_⟩ := leftover ha ht h
    have hz := (mem_filter.mp h).1
    have hd := (edge_divisor hz).2.2.2
    have hd' : t / (p*q) ∣ t := ⟨p*q,by rw [mul_comm,Nat.mul_div_cancel' hd]⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd',by omega⟩,hl,hh.le⟩,hw⟩,⟨(p,q),hz,rfl⟩⟩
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
  · intro b hb
    obtain ⟨hs',⟨⟨p,q⟩,hz,hb'⟩⟩ := mem_filter.mp hb
    obtain ⟨hl,hw⟩ := mem_filter.mp hs'
    have h₁ := (mem_filter.mp hl).2.1
    have hd := Nat.mul_div_cancel' (edge_divisor hz).2.2.2
    change t / (p*q) = b at hb'
    rw [hb'] at hd
    exact ⟨(p,q), mem_filter.mpr ⟨hz,
      (switch_test (show t = b*(p*q) by rw [mul_comm,hd]) (by omega : 0 < b)).mpr hw⟩,hb'⟩

theorem direct_identity (hm : m ≤ X) (ht : t ≤ X) :
    longCost X m t = 2 * ∑ b ∈ divisors t, left X m t b * right t b := by
  rw [longCost,← mul_sum]
  congr 1
  unfold left
  have he (b : ℕ) : ((trials m).filter fun a => b*X < a*t).card =
      ∑ a ∈ trials m, if b*X < a*t then 1 else 0 := by simp
  simp_rw [he,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a ha => switch_count ((mem_filter.mp ha).2.trans hm) ht

/-- For a mark at b it suffices to retain b when the other two primes
include a smaller one. This column is formed on t alone. -/
def companion (t b : ℕ) : ℕ :=
  if b ∈ trials t ∧ ∃ z ∈ edges (trials t), z.1 < b ∧ t / (z.1*z.2) = b
    then 1 else 0

def flag (X a t b : ℕ) : ℕ :=
  if b ∈ trials t ∧ b*X < a*t ∧ X < a*(b*b) then 1 else 0

def marked (X m t b : ℕ) := ∑ a ∈ trials m, flag X a t b
def retained (X a t : ℕ) :=
  ∑ b ∈ divisors t, 3 * flag X a t b * companion t b

theorem marked_bound (hm : eligible u m) : marked X m t b ≤ 4 := by
  calc
    _ ≤ ∑ _a ∈ trials m, 1 := by
      exact sum_le_sum fun a _ => by unfold flag; split <;> decide
    _ ≤ 4 := by simpa using trial_count hm

theorem companion_bound (t b : ℕ) : companion t b ≤ 1 := by
  unfold companion
  split <;> decide

theorem isolated (h : (trials t).card ≤ 1) : companion t b = 0 := by
  unfold companion
  apply if_neg
  rintro ⟨_,⟨p,q⟩,hpq,_⟩
  obtain ⟨hp,hq,hl⟩ := mem_edges.mp hpq
  exact hl.ne (card_le_one.mp h _ hp _ hq)

theorem semiprime_zero (ht : eligible u t) (h : t.primeFactors.card = 2) :
    companion t b = 0 := by
  have he := congrArg Row.i (semiprime_row ht h)
  change ((trials t).card : ℤ) = 1 at he
  exact isolated (by omega)

theorem trial_divisor (hb : b ∈ trials t) : b ∈ divisors t := by
  obtain ⟨hh,hb'⟩ := mem_filter.mp hb
  obtain ⟨hp,hd,ht⟩ := Nat.mem_primeFactors.mp hh
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,ht⟩,hp.one_lt,hb'⟩

theorem all_marks (X a t : ℕ) :
    3 * (∑ b ∈ divisors t, flag X a t b) = marks X a t := by
  rw [mul_sum]
  have h : (divisors t).filter (fun b => b ∈ trials t) = trials t := by
    ext b
    simp only [mem_filter]
    exact ⟨And.right, fun hb => ⟨trial_divisor hb,hb⟩⟩
  unfold marks
  conv_rhs => rw [← h, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  unfold flag mark
  split_ifs <;> simp_all

theorem top_two (hcd : c < d) (hde : d < e) (hprod : t = c*d*e)
    (ht : trials t = {c,d,e}) (hc : 0 < c) :
    mark X a t d + mark X a t e ≤ retained X a t := by
  have hd := hc.trans hcd
  have he := hd.trans hde
  have hd' : d ∈ trials t := by simp [ht]
  have he' : e ∈ trials t := by simp [ht]
  have gd : companion t d = 1 := by
    apply if_pos
    refine ⟨hd',⟨c,e⟩,mem_edges.mpr ⟨by simp [ht],he',hcd.trans hde⟩,hcd,?_⟩
    change t / (c*e) = d
    rw [show t = c*e*d by rw [hprod]; ring,Nat.mul_div_cancel_left _ (Nat.mul_pos hc he)]
  have ge : companion t e = 1 := by
    apply if_pos
    refine ⟨he',⟨c,d⟩,mem_edges.mpr ⟨by simp [ht],hd',hcd⟩,hcd.trans hde,?_⟩
    change t / (c*d) = e
    rw [hprod,Nat.mul_div_cancel_left _ (Nat.mul_pos hc hd)]
  have hsub : ({d,e} : Finset ℕ) ⊆ divisors t := by
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact trial_divisor hd'
    · exact trial_divisor he'
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun b => 3 * flag X a t b * companion t b) hsub (fun _ _ _ => Nat.zero_le _))
  simp only [sum_insert (show d ∉ ({e} : Finset ℕ) by simpa using hde.ne),
    sum_singleton,gd,ge,flag,mark,hd',he',true_and,mul_one]
  split_ifs <;> decide

/-- Only the middle and largest factors are needed, even when all three
factors are marked. The recovery sum accounts for partial hits. -/
theorem filtered_bound (ha : a*a ≤ X) (ht : t ≤ X) (hs : Squarefree t) :
    2 * (large X a t).card ≤
    retained X a t + recovery X a t + 2 * (composites X a t).card := by
  by_cases h : ∀ z ∈ large X a t, ¬ (t / (z.1*z.2)).Prime
  · have := composite_bound ha ht h
    omega
  push_neg at h
  obtain ⟨⟨p,q⟩,hp,hq⟩ := h
  obtain ⟨c,d,e,hc,hcd,hde,hprod,he,htr⟩ := prime_shape ha ht hs hp hq
  have htop := top_two (X := X) (a := a) hcd hde hprod htr hc
  by_cases hh : X < a*(c*d)
  · have hce := hcd.trans hde
    have hd := hc.trans hcd
    have h₁ := hh.trans_le (Nat.mul_le_mul_left a (Nat.mul_le_mul_left c hde.le))
    have md : mark X a t d = 3 :=
      if_pos ⟨(switch_test (hprod.trans (by ring : c*d*e = d*(c*e))) hd).mp h₁,
        hh.trans_le (Nat.mul_le_mul_left a (Nat.mul_le_mul_right d hcd.le))⟩
    have me : mark X a t e = 3 :=
      if_pos ⟨(switch_test (hprod.trans (by ring : c*d*e = e*(c*d))) (hd.trans hde)).mp hh,
        hh.trans_le (Nat.mul_le_mul_left a (Nat.mul_le_mul hce.le hde.le))⟩
    have hcard : (large X a t).card ≤ 3 := by
      unfold large
      refine (card_filter_le _ _).trans ?_
      rw [htr,triangle hcd hde]
      exact card_le_three
    omega
  have mc : mark X a t c = 0 :=
    if_neg fun h => hh (h.2.trans_le (Nat.mul_le_mul_left a (Nat.mul_le_mul_left c hcd.le)))
  have hb := triangle_bound (X := X) (a := a) hc hcd hde hprod he htr
  have hm : marks X a t = mark X a t d + mark X a t e := by
    simp [marks,htr,sum_insert,hcd.ne,hde.ne,(hcd.trans hde).ne,mc]
  omega

/-- The non-mark terms are already short. -/
def rest (X m t : ℕ) :=
  ∑ a ∈ trials m, (recovery X a t + 2 * (composites X a t).card)

theorem filtered_identity (hm : m ≤ X) (ht : t ≤ X) (hs : Squarefree t) :
    longCost X m t ≤ rest X m t +
      3 * ∑ b ∈ divisors t, marked X m t b * companion t b := by
  unfold rest marked longCost
  simp_rw [sum_mul]
  rw [sum_comm (s := divisors t), mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have h := filtered_bound ((mem_filter.mp ha).2.trans hm) ht hs
  unfold retained at h
  simp_rw [mul_assoc, ← mul_sum] at h
  omega

theorem cost_identity (X m t : ℕ) :
    (∑ a ∈ trials m, cap X a t) =
      rest X m t + 3 * ∑ b ∈ divisors t, marked X m t b := by
  simp only [rest,marked,cap,sum_add_distrib]
  rw [sum_comm (s := divisors t),mul_sum]
  simp_rw [all_marks]
  omega

/-- Build disjoint groups separately for the two orientations. -/
abbrev Entry := (Σ _ : ℕ, ℕ)
def rows (S : Finset ℕ) (T : ℕ → ℕ) : Finset Entry :=
  S.sigma fun n => divisors (T n)
def label (D : ℕ) (T : ℕ → ℕ) (z : Entry) :=
  (z.2, (T z.1 / z.2) / D)

variable (S : Finset ℕ) (D X : ℕ) (M T : ℕ → ℕ)

def lowerCost := 2 * floorSum (rows S T)
  (fun z => left X (M z.1) (T z.1) z.2) (fun z => right (T z.1) z.2) (label D T)
def upperCost := 2 * ceilSum (rows S T)
  (fun z => left X (M z.1) (T z.1) z.2) (fun z => right (T z.1) z.2) (label D T)
def filtered := (∑ n ∈ S, rest X (M n) (T n)) + 3 * ceilSum (rows S T)
  (fun z => marked X (M z.1) (T z.1) z.2) (fun z => companion (T z.1) z.2) (label D T)

theorem interval (hm : ∀ n ∈ S, eligible u (M n) ∧ M n ≤ X ∧ T n ≤ X) :
    lowerCost S D X M T ≤ ∑ n ∈ S, longCost X (M n) (T n) ∧
    (∑ n ∈ S, longCost X (M n) (T n)) ≤ upperCost S D X M T := by
  have h := regroup (rows S T) (fun z => left X (M z.1) (T z.1) z.2)
    (fun z => right (T z.1) z.2) (label D T)
    (fun z hz => left_bound (hm z.1 (mem_sigma.mp hz).1).1)
    (fun _ _ => right_bound _ _)
  have he : (∑ n ∈ S, longCost X (M n) (T n)) =
      2 * ∑ z ∈ rows S T, left X (M z.1) (T z.1) z.2 * right (T z.1) z.2 := by
    rw [rows,sum_sigma,mul_sum]
    exact sum_congr rfl fun n hn => direct_identity (hm n hn).2.1 (hm n hn).2.2
  rw [he]
  exact ⟨Nat.mul_le_mul_left _ h.1,Nat.mul_le_mul_left _ h.2.1⟩

theorem filtered_interval
    (hm : ∀ n ∈ S, eligible u (M n) ∧ M n ≤ X ∧ T n ≤ X ∧ Squarefree (T n)) :
    (∑ n ∈ S, longCost X (M n) (T n)) ≤ filtered S D X M T ∧
    filtered S D X M T ≤ ∑ n ∈ S, ∑ a ∈ trials (M n), cap X a (T n) := by
  have h := regroup (rows S T) (fun z => marked X (M z.1) (T z.1) z.2)
    (fun z => companion (T z.1) z.2) (label D T)
    (fun z hz => marked_bound (hm z.1 (mem_sigma.mp hz).1).1)
    (fun _ _ => companion_bound _ _)
  unfold filtered
  constructor
  · refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h.2.1) _)
    rw [rows,sum_sigma,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨_,hl,hr,hs⟩ := hm n hn
    exact filtered_identity hl hr hs
  · refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h.2.2) _) ?_
    rw [rows,sum_sigma,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => (cost_identity _ _ _).symm.le

def original (m t : ℕ) := ∑ a ∈ trials m, cap X a t

theorem upper_identity (m t : ℕ) :
    upper X m t + (longCost X m t : ℤ) =
    (row m m).i * ((row t t).i * ((row t t).i - 1)) + (original X m t : ℤ) := by
  change _ = ((trials m).card : ℤ) *
    ((trials t).card * (((trials t).card : ℤ) - 1)) + _
  rw [← edge_count, ← nsmul_eq_mul, ← sum_const,upper,longCost,original]
  push_cast
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h := partition X a t
  omega

/-- Add back the previous upper estimates to obtain the score before
the long subtraction. The right side is used only in the proof. -/
theorem row_identity (m t : ℕ) :
    shortWeight X m t + (original X m t : ℤ) + (original X t m : ℤ) =
      binaryWeight (row m m) (row t t) +
        (longCost X m t : ℤ) + (longCost X t m : ℤ) := by
  unfold shortWeight binaryWeight
  dsimp only
  linarith only [upper_identity X m t,upper_identity X t m]

def base (g : ℕ) :=
  shortTotal S g X +
    ((∑ n ∈ S, original X n (n+g) : ℕ) : ℤ) + ((∑ n ∈ S, original X (n+g) n : ℕ) : ℤ)

def score (g : ℕ) : ℤ :=
  let T := fun n => n+g
  base S X g -
    (min (filtered S D X id T + filtered S D X T id)
      (upperCost S D X id T + upperCost S D X T id) : ℕ)

/-- Any interval width works, including widths deliberately much larger
than the mean spacing of eligible rows. -/
theorem score_bounds {g : ℕ}
    (h : ∀ n ∈ S, eligible u n ∧ eligible u (n+g) ∧ n+g ≤ X) :
    shortTotal S g X ≤ score S D X g ∧ score S D X g ≤ localTotal S g := by
  let T := fun n : ℕ => n+g
  have hf : ∀ n ∈ S, eligible u (id n) ∧ id n ≤ X ∧ T n ≤ X ∧ Squarefree (T n) := by
    intro n hn
    obtain ⟨hl,hr,hx⟩ := h n hn
    exact ⟨hl,(Nat.le_add_right n g).trans hx,hx,hr.2.1⟩
  have hr : ∀ n ∈ S, eligible u (T n) ∧ T n ≤ X ∧ id n ≤ X ∧ Squarefree (id n) := by
    intro n hn
    obtain ⟨hl,hr,hx⟩ := h n hn
    exact ⟨hr,hx,(Nat.le_add_right n g).trans hx,hl.2.1⟩
  have h₁ := filtered_interval S D X id T hf
  have h₂ := filtered_interval S D X T id hr
  have h₃ := (interval S D X id T (u := u) fun n hn =>
    ⟨(hf n hn).1,(hf n hn).2.1,(hf n hn).2.2.1⟩).2
  have h₄ := (interval S D X T id (u := u) fun n hn =>
    ⟨(hr n hn).1,(hr n hn).2.1,(hr n hn).2.2.1⟩).2
  have he : base S X g = localTotal S g +
      ((∑ n ∈ S, longCost X n (n+g) : ℕ) : ℤ) + ((∑ n ∈ S, longCost X (n+g) n : ℕ) : ℤ) := by
    unfold base shortTotal localTotal
    simp only [Nat.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => row_identity X n (n+g)
  have hup := (min_le_left _ (upperCost S D X id T + upperCost S D X T id)).trans
    (Nat.add_le_add h₁.2 h₂.2)
  have hlo := le_min (Nat.add_le_add h₁.1 h₂.1) (Nat.add_le_add h₃ h₄)
  unfold score
  dsimp only [T,id] at *
  constructor
  · unfold base original
    omega
  · omega

theorem lower_bound {g : ℕ}
    (h : ∀ n ∈ S, eligible u n ∧ eligible u (n+g) ∧ n+g ≤ X) :
    score S D X g ≤ 3 * pairs S g :=
  (score_bounds S D X h).2.trans
    (local_bound (u := u) (fun n hn => ⟨(h n hn).1,(h n hn).2.1⟩))

theorem supply {g : ℕ} (A : ℕ → Finset ℕ) (W endpt : ℕ → ℕ)
    (h : ∀ u, ∀ n ∈ A u, eligible u n ∧ eligible u (n+g) ∧ n+g ≤ endpt u)
    (hpos : ∀ b : ℕ, ∃ u ≥ b, 0 < score (A u) (W u) (endpt u) g) :
    ∀ b : ℕ, ∃ p > b, p.Prime ∧ (p+g).Prime := by
  refine local_supply A (fun u n hn => ⟨(h u n hn).1,(h u n hn).2.1⟩) ?_
  intro b
  obtain ⟨u,hu,ht⟩ := hpos b
  exact ⟨u,hu,ht.trans_le (score_bounds (A u) (W u) (endpt u) (h u)).2⟩

theorem interval_gap :
    upperCost S D X M T ≤ lowerCost S D X M T +
      4 * collisions (rows S T) (label D T) := by
  have h := gap (rows S T) (fun z => left X (M z.1) (T z.1) z.2)
    (fun z => right (T z.1) z.2) (label D T) (fun _ _ => right_bound _ _)
  unfold upperCost lowerCost
  omega

end BitstringSieve.CompanionCounts
