import BitstringSieve.MixedSlope

/-!
The coordinates are log sizes of the distinct prime-power blocks of b.
A subset of the coordinates is a unitary divisor of b. Using a real
offset t makes complement symmetry and the boundary of the support
visible in a recursion. At t = 0 divide by the total log size.
-/
open Finset
namespace BitstringSieve.Mixed.Complement
noncomputable section

def diff (x : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) :=
  ∑ u ∈ s.powerset, (-1 : ℝ)^u.card *
    max (t + (∑ i ∈ s, x i) - 2 * ∑ i ∈ u, x i) 0

variable {x : ℕ → ℝ} {s : Finset ℕ} {i j k l : ℕ}

theorem diff_empty (x : ℕ → ℝ) (t : ℝ) : diff x ∅ t = max t 0 := by
  simp [diff]

theorem diff_insert (hi : i ∉ s) (x : ℕ → ℝ) (t : ℝ) :
    diff x (insert i s) t = diff x s (t + x i) - diff x s (t - x i) := by
  unfold diff
  rw [sum_powerset_insert hi, sum_insert hi, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun u _ => by rw [add_assoc]
  · refine sum_congr rfl fun u hu => ?_
    have h : i ∉ u := fun h => hi (mem_powerset.mp hu h)
    rw [card_insert_of_not_mem h, pow_succ, sum_insert h,
      show t + (x i + ∑ j ∈ s, x j) - 2 * (x i + ∑ j ∈ u, x j) =
        t - x i + (∑ j ∈ s, x j) - 2 * ∑ j ∈ u, x j by ring]
    ring

theorem single (x : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    diff x {i} t = max (t + x i) 0 - max (t - x i) 0 := by
  rw [show ({i} : Finset ℕ) = insert i ∅ from rfl, diff_insert (by simp : i ∉ (∅ : Finset ℕ)),
    diff_empty, diff_empty]

theorem prime_power (hi : 0 < x i) : diff x {i} 0 / x i = 1 := by
  rw [single, zero_add, zero_sub, max_eq_left hi.le, max_eq_right (by linarith : -x i ≤ 0),
    sub_zero, div_self hi.ne']

/-- The two-block difference is an even trapezoid. -/
theorem two_symm (hij : i ≠ j) (x : ℕ → ℝ) (t : ℝ) :
    diff x {i,j} (-t) = diff x {i,j} t := by
  have he (r : ℝ) : max (-r) 0 = max r 0 - r := by
    rcases le_total r 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, zero_sub]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_self]
  simp only [diff_insert (show i ∉ ({j} : Finset ℕ) by simp [hij]), single]
  rw [show -t + x i + x j = -(t - x i - x j) by ring,
      show -t + x i - x j = -(t - x i + x j) by ring,
      show -t - x i + x j = -(t + x i - x j) by ring,
      show -t - x i - x j = -(t + x i + x j) by ring,
      he, he, he, he]
  ring

theorem two_shape (hij : i ≠ j) (hi : 0 ≤ x i) (hij' : x i ≤ x j)
    {t : ℝ} (ht : 0 ≤ t) :
    diff x {i,j} t = min (2*x i) (max (x i + x j - t) 0) := by
  rw [diff_insert (show i ∉ ({j} : Finset ℕ) by simp [hij]), single, single,
    max_eq_left (by linarith : 0 ≤ t + x i + x j),
    max_eq_left (by linarith : 0 ≤ t - x i + x j)]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem two (hij : i ≠ j) (hi : 0 ≤ x i) (hij' : x i ≤ x j) :
    diff x {i,j} 0 = 2*x i := by
  rw [two_shape hij hi hij' le_rfl, sub_zero, max_eq_left (by linarith : 0 ≤ x i + x j),
    min_eq_left (by linarith)]

theorem reflection (hs : 2 ≤ s.card) (x : ℕ → ℝ) (t : ℝ) :
    diff x s (-t) = (-1 : ℝ)^s.card * diff x s t := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi] at hs ⊢
    by_cases h : 2 ≤ s.card
    · rw [diff_insert hi, diff_insert hi,
        show -t + x i = -(t - x i) by ring, show -t - x i = -(t + x i) by ring,
        ih h, ih h, pow_succ]
      ring
    · obtain ⟨j,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
      simpa using two_symm (show i ≠ j by simpa using hi) x t

theorem odd_zero (hs : 2 ≤ s.card) (ho : Odd s.card) (x : ℕ → ℝ) :
    diff x s 0 = 0 := by
  have h := reflection hs x 0
  rw [neg_zero, ho.neg_one_pow, neg_one_mul] at h
  linarith

/-- Two outer differences evaluate the slope change of the trapezoid.
i,j,k,l are ordered by increasing log size. -/
theorem four (hij : i ≠ j) (hk : k ∉ ({i,j} : Finset ℕ))
    (hl : l ∉ ({k,i,j} : Finset ℕ)) (hi : 0 ≤ x i) (h₁ : x i ≤ x j)
    (h₂ : x j ≤ x k) (h₃ : x k ≤ x l) :
    diff x {l,k,i,j} 0 =
      -2 * min (2*x i) (max (x i + x j + x k - x l) 0) := by
  rw [diff_insert hl, zero_add, zero_sub, diff_insert hk, diff_insert hk,
    show -x l + x k = -(x l - x k) by ring,
    show -x l - x k = -(x l + x k) by ring, two_symm hij, two_symm hij,
    two_shape hij hi h₁ (by linarith : 0 ≤ x l + x k),
    two_shape hij hi h₁ (by linarith : 0 ≤ x l - x k),
    max_eq_right (by linarith : x i + x j - (x l + x k) ≤ 0),
    min_eq_right (by linarith : 0 ≤ 2*x i),
    show x i + x j - (x l - x k) = x i + x j + x k - x l by ring]
  ring

/-- No factor block exceeding the product of all others can occur
in a nonzero term with at least three blocks. -/
theorem far_left (hs : ∀ i ∈ s, 0 ≤ x i) {t : ℝ} (ht : t + ∑ j ∈ s, x j ≤ 0) :
    diff x s t = 0 := by
  refine sum_eq_zero fun u hu => ?_
  have h : 0 ≤ ∑ j ∈ u, x j := sum_nonneg fun j hj => hs j (mem_powerset.mp hu hj)
  rw [max_eq_right (by linarith : t + (∑ j ∈ s, x j) - 2 * ∑ j ∈ u, x j ≤ 0), mul_zero]

theorem dominant (hi : i ∉ s) (hs : 2 ≤ s.card) (hx : ∀ j ∈ s, 0 ≤ x j)
    (ht : (∑ j ∈ s, x j) ≤ x i) : diff x (insert i s) 0 = 0 := by
  have hn := far_left hx (show -x i + ∑ j ∈ s, x j ≤ 0 by linarith)
  have he := reflection hs x (x i)
  rw [hn] at he
  have hp := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (by norm_num))
  rw [diff_insert hi, zero_add, zero_sub, hn, hp, sub_zero]

/-- At every endpoint the only nonzero terms come from one block
or an even number of blocks. -/
theorem sum_split (T : Finset ℕ) (blocks : ℕ → Finset ℕ) (x : ℕ → ℕ → ℝ)
    (w : ℕ → ℝ) :
    (∑ b ∈ T, w b * diff (x b) (blocks b) 0) =
      (∑ b ∈ T with (blocks b).card = 1, w b * diff (x b) (blocks b) 0) +
      (∑ b ∈ T with Even (blocks b).card, w b * diff (x b) (blocks b) 0) := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : (blocks b).card = 1
  · rw [if_pos h, if_neg (by simp [h]), add_zero]
  rw [if_neg h, zero_add]
  split_ifs with he
  · rfl
  · have ho := Nat.not_even_iff_odd.mp he
    have hc : 2 ≤ (blocks b).card := by obtain ⟨k,hk⟩ := ho; omega
    rw [odd_zero hc ho, mul_zero]

def blockLog (b p : ℕ) := (b.factorization p : ℝ) * Real.log p

def score (b : ℕ) :=
  (1 / Real.log b) * diff (blockLog b) b.primeFactors 0

theorem block_sum (b : ℕ) : ∑ p ∈ b.primeFactors, blockLog b p = Real.log b :=
  (Real.log_nat_eq_sum_factorization b).symm

theorem score_power {b : ℕ} (hb : 1 < b) (hp : b.primeFactors.card = 1) : score b = 1 := by
  obtain ⟨p,hp⟩ := card_eq_one.mp hp
  have he := block_sum b
  rw [hp, sum_singleton] at he
  have ht := Real.log_pos (by exact_mod_cast hb : (1:ℝ) < b)
  rw [score, hp, ← he, one_div, inv_mul_eq_div]
  exact prime_power (ht.trans_eq he.symm)

def total (N h : ℕ) (α : ℝ) :=
  ∑ a ∈ trials N h α, score (partner h a)

def evenPart (N h : ℕ) (α : ℝ) :=
  ∑ a ∈ trials N h α with Even (partner h a).primeFactors.card, score (partner h a)

def higher (N h : ℕ) (α : ℝ) :=
  ((trials N h α).filter fun a =>
    (partner h a).primeFactors.card = 1 ∧ ¬(partner h a).Prime).card

theorem higher_bound (N h : ℕ) (α : ℝ) : (higher N h α : ℝ) ≤ 20 * prm N := by
  refine le_trans ?_ (powers_bound N)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (partner h)
  · intro a ha
    obtain ⟨ht,hc,hp⟩ := mem_filter.mp ha
    obtain ⟨_,_,n,hN,hw,_⟩ := mem_trials.mp ht
    have hh := (member_range (show 2-h ≤ 2 by omega) (mem_Ico.mp hN).1 hw).2
    exact mem_powers (isPrimePow_iff_card_primeFactors_eq_one.mpr hc) hp
      (hh.trans_le (Nat.pow_le_pow_left (prm_strictMono.monotone (mem_Ico.mp hN).2) 2))
  · intro a _ b _ he
    exact Nat.add_right_cancel he

/-- The measured mixed count is the total minus the even contribution
and a unit correction for each higher prime power. -/
theorem total_identity (N h : ℕ) (α : ℝ) :
    total N h α = ((pairs N h α).card : ℝ) + higher N h α + evenPart N h α := by
  let T := trials N h α
  let A := T.filter fun a => (partner h a).primeFactors.card = 1
  have h₁ : total N h α = (∑ a ∈ A, score (partner h a)) + evenPart N h α :=
    sum_split T (fun a => (partner h a).primeFactors) (fun a => blockLog (partner h a))
      (fun a => 1 / Real.log (partner h a))
  have h₂ : (∑ a ∈ A, score (partner h a)) = (A.card : ℝ) := by
    refine (sum_congr rfl (g := fun _ => (1:ℝ)) ?_).trans (by simp)
    intro a ha
    obtain ⟨ht,hp⟩ := mem_filter.mp ha
    have := (mem_trials.mp ht).1
    exact score_power (by unfold partner; omega) hp
  have hp : (A.filter fun a => (partner h a).Prime) = pairs N h α := by
    ext a
    simp only [A, T, mem_filter, mem_pairs]
    by_cases hprime : (partner h a).Prime
    · have h₀ := isPrimePow_iff_card_primeFactors_eq_one.mp
        ((isPrimePow_nat_iff _).mpr ⟨_,1,hprime,by decide,pow_one _⟩)
      simp [hprime, h₀]
    · simp [hprime]
  have hc := filter_card_add_filter_neg_card_eq_card (s := A) (fun a => (partner h a).Prime)
  rw [hp] at hc
  rw [h₁, h₂, ← hc, Nat.cast_add]
  unfold A
  rw [filter_filter]
  rfl

open Filter
open scoped Topology

/-- The gap-two first moment is an analytic input. Given this and a
scale large enough to absorb higher powers, the desired prime count
is equivalent to a statement about even block counts alone. -/
theorem prime_iff_even {h : ℕ} {α scale : ℕ → ℝ} {c : ℝ}
    (hpos : ∀ᶠ N in atTop, 0 < scale N)
    (hp : Tendsto (fun N => (prm N : ℝ) / scale N) atTop (𝓝 0))
    (ht : Tendsto (fun N => total N h (α N) / scale N) atTop (𝓝 (2*c))) :
    Tendsto (fun N => ((pairs N h (α N)).card : ℝ) / scale N) atTop (𝓝 c) ↔
      Tendsto (fun N => evenPart N h (α N) / scale N) atTop (𝓝 c) := by
  have hh : Tendsto (fun N => (higher N h (α N) : ℝ) / scale N) atTop (𝓝 0) := by
    have hu := hp.const_mul 20
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hpos] with N hn using div_nonneg (Nat.cast_nonneg _) hn.le
    · filter_upwards [hpos] with N hn
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (higher_bound N h (α N)) hn.le
  constructor <;> intro hc
  · have he := (ht.sub hh).sub hc
    rw [sub_zero, show 2*c-c = c by ring] at he
    refine he.congr' (Eventually.of_forall fun N => ?_)
    dsimp
    rw [total_identity]
    ring
  · have hm := (ht.sub hh).sub hc
    rw [sub_zero, show 2*c-c = c by ring] at hm
    refine hm.congr' (Eventually.of_forall fun N => ?_)
    dsimp
    rw [total_identity]
    ring

end
end BitstringSieve.Mixed.Complement
