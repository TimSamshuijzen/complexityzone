import BitstringSieve.SwitchedSemiprimes

/-!
Empty divisor intervals on the fifth-root sample.
See ABSENT_DIVISORS.md for the distribution estimates, proved on paper.
-/

open Finset
namespace BitstringSieve.AbsentDivisors

variable {X k m a b e : ℕ}

/-- On the binary side count only smaller divisors above X^(2/5)
whose product with the two marked primes is long. -/
def choices (X k m : ℕ) : Finset ℕ :=
  m.divisors.filter fun a => X^2 < a^5 ∧ X < a*k ∧ a^2 < m

theorem mem_choices :
    a ∈ choices X k m ↔ a ∣ m ∧ X^2 < a^5 ∧ X < a*k ∧ a^2 < m := by
  simp only [choices, mem_filter, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,by have := h.2.2.2; omega⟩,h.2⟩

theorem empty_below_root (hm : m ≤ X) (hk : k^2 ≤ X) : choices X k m = ∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨_,_,hl,hs⟩ := mem_choices.mp ha
  have hh : (a*k)^2 ≤ X^2 := by
    rw [mul_pow,sq X]
    exact Nat.mul_le_mul (hs.le.trans hm) hk
  exact (not_le.mpr (Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0))) hh

/-- Below X^(3/5) the length test already forces the lower cutoff. -/
theorem automatic_cut (hk : k^5 ≤ X^3) (hl : X < a*k) : X^2 < a^5 := by
  by_contra! h
  have ht := Nat.pow_lt_pow_left hl (by decide : 5 ≠ 0)
  rw [mul_pow] at ht
  have hh := Nat.mul_le_mul h hk
  rw [← pow_add] at hh
  exact (not_le.mpr ht) hh

theorem band_iff (hk : k^5 ≤ X^3) :
    a ∈ choices X k m ↔ ∃ b : ℕ, m = a*b ∧ a < b ∧ X < a*k := by
  rw [mem_choices]
  constructor
  · rintro ⟨⟨b,rfl⟩,_,hl,hs⟩
    have ha := Nat.pos_of_mul_pos_right (by omega : 0 < a*k)
    rw [sq] at hs
    exact ⟨b,rfl,(Nat.mul_lt_mul_left ha).mp hs,hl⟩
  · rintro ⟨b,rfl,hab,hl⟩
    have ha := Nat.pos_of_mul_pos_right (by omega : 0 < a*k)
    exact ⟨dvd_mul_right a b,automatic_cut hk hl,hl,by rw [sq]; exact (Nat.mul_lt_mul_left ha).mpr hab⟩

/-- Both coordinates in the modular hyperbola are strictly smaller than k. -/
theorem rectangle (h : a ∈ choices X k (a*b)) (hm : a*b ≤ X) : a < b ∧ b < k := by
  obtain ⟨_,_,hl,hs⟩ := mem_choices.mp h
  have ha := Nat.pos_of_mul_pos_right (by omega : 0 < a*k)
  rw [sq] at hs
  exact ⟨(Nat.mul_lt_mul_left ha).mp hs,(Nat.mul_lt_mul_left ha).mp (hm.trans_lt hl)⟩

/-- Fixing k turns an extra test on e into one on the modulus k*s. -/
theorem lifted {i j s : ℕ} (hk : 0 < k) (h : a*b+i = k*e+j) :
    s ∣ e ↔ a*b+i ≡ j [MOD k*s] :=
  SwitchedSemiprimes.lift_test hk h

theorem rough_tests {p u : ℕ} (hp : p.Prime) (hu : p ≤ u)
    (hm : OvertoneLedger.eligible u (a*b)) (ht : OvertoneLedger.eligible u (k*e)) :
    ¬p ∣ a*b ∧ ¬p ∣ e := by
  constructor
  · intro h
    exact (not_lt.mpr hu) (hm.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,h,hm.2.1.ne_zero⟩))
  · intro h
    exact (not_lt.mpr hu) (ht.2.2.2 p (Nat.mem_primeFactors.mpr
      ⟨hp,dvd_mul_of_dvd_right h k,ht.2.1.ne_zero⟩))

variable {ι : Type*} (T : Finset ι) (K M : ι → ℕ)

/-- T may use a separate index for each split even when the member repeats. -/
def absent (X : ℕ) := (T.filter fun i => choices X (K i) (M i) = ∅).card
def hits (X : ℕ) := ∑ i ∈ T, (choices X (K i) (M i)).card
def extra (X : ℕ) := ∑ i ∈ T, ((choices X (K i) (M i)).card - 1)

theorem accounting : T.card + extra T K M X = absent T K M X + hits T K M X := by
  unfold absent hits extra
  have hone : T.card = ∑ _i ∈ T, (1 : ℕ) := by simp
  rw [card_filter, hone, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp [h]
  · have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    omega

/-- An upper bound for the number of divisors, with multiplicity,
gives a lower bound for the number of empty intervals. -/
theorem lower (lo hi : ℝ) (hl : lo ≤ T.card) (hu : (hits T K M X : ℝ) ≤ hi) :
    lo - hi ≤ (absent T K M X : ℝ) := by
  have he : (T.card : ℝ) + extra T K M X = absent T K M X + (hits T K M X : ℝ) := by
    exact_mod_cast accounting (X := X) T K M
  linarith only [he,hl,hu,Nat.cast_nonneg (α := ℝ) (extra T K M X)]

theorem band_replacement [DecidableEq ι] (A : Finset ι) (h : A ⊆ T) :
    hits T K M X = hits A K M X + hits (T \ A) K M X := by
  classical
  simpa only [hits, add_comm] using
    (sum_sdiff h (f := fun i => (choices X (K i) (M i)).card)).symm

theorem fraction {r : ℝ} (h : (hits T K M X : ℝ) ≤ r*T.card) :
    (1-r)*(T.card : ℝ) ≤ absent T K M X := by
  linarith only [lower T K M _ _ (le_refl _) h]

noncomputable section

/-- States 0,1,2 encode neither test, p dividing ab, and p dividing e only.
At two the last state has probability zero. -/
def law (α β : ℝ) (s : Fin 3) : ℝ :=
  if s = 0 then 1-α-β else if s = 1 then α else β

/-- State evaluations of the three local functions, with the factor at zero
equal to the squared norm. Index 1 only tests ab. -/
def basis (α β : ℝ) (i s : Fin 3) : ℝ :=
  if i = 0 then 1 else if i = 1 then
    (if s = 1 then -1 else α/(1-α))
  else if s = 1 then 0 else if s = 2 then -1/(1-α) else β/((1-α)*(1-α-β))

set_option maxHeartbeats 600000 in
theorem local_orthogonal {α β : ℝ} (ha : 0 < 1-α) (hb : 0 < 1-α-β) (i j : Fin 3) :
    ∑ s, law α β s * basis α β i s * basis α β j s =
      if i = j then basis α β i 0 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,law,basis,(show (2 : Fin 3) ≠ 0 by decide),
      (show (2 : Fin 3) ≠ 1 by decide),
      (show (1 : Fin 3) ≠ 2 by decide),
      (show (0 : Fin 3) ≠ 2 by decide),
      (show (0 : Fin 3) ≠ 1 by decide),
      (show (1 : Fin 3) ≠ 0 by decide)] <;>
    (try field_simp) <;> ring

theorem density {p : ℝ} (hp : 0 < p) :
    1 - (2/p-1/p^2) - (1-1/p)/p = (1-1/p)*(1-2/p) := by
  field_simp
  ring

theorem total_weight {α β : ℝ} (ha : 0 < 1-α) (hb : 0 < 1-α-β) :
    ∑ i, basis α β i 0 = 1/(1-α-β) := by
  simp [Fin.sum_univ_three,basis,(show (2 : Fin 3) ≠ 0 by decide),
      (show (2 : Fin 3) ≠ 1 by decide),
      (show (1 : Fin 3) ≠ 2 by decide),
      (show (0 : Fin 3) ≠ 2 by decide),
      (show (0 : Fin 3) ≠ 1 by decide),
      (show (1 : Fin 3) ≠ 0 by decide)]
  field_simp

variable {P : Type*} [Fintype P] [DecidableEq P]
  (α β : P → ℝ)

def tensor (i s : P → Fin 3) : ℝ := ∏ p, basis (α p) (β p) (i p) (s p)

theorem tensor_orthogonal (ha : ∀ p, 0 < 1-α p) (hb : ∀ p, 0 < 1-α p-β p)
    (i j : P → Fin 3) :
    ∑ s : P → Fin 3, (∏ p, law (α p) (β p) (s p)) * tensor α β i s * tensor α β j s =
      if i = j then tensor α β i 0 else 0 := by
  simp only [tensor, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : P => Fin 3)
    (fun p s => law (α p) (β p) s * basis (α p) (β p) (i p) s *
      basis (α p) (β p) (j p) s)]
  simp only [local_orthogonal (ha _) (hb _), Fintype.prod_ite_zero, Pi.zero_apply, funext_iff]

variable (I : Finset (P → Fin 3)) (state : ι → P → Fin 3)

def weight : ℝ := ∑ i ∈ I, tensor α β i 0

def moment (i j : P → Fin 3) : ℝ :=
  ∑ t ∈ T, tensor α β i (state t) * tensor α β j (state t)

def remainder (Y : ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, |moment T α β state i j - (if i = j then Y*tensor α β i 0 else 0)|

omit [DecidableEq P] in
/-- A finite square bound with arbitrary support of local basis products.
The remainder can be estimated separately for each pair of products. -/
theorem square_bound (Y : ℝ) :
    ((T.filter fun t => state t = 0).card : ℝ) * (weight α β I)^2 ≤
      Y * weight α β I + remainder T α β I state Y := by
  calc
    _ ≤ ∑ t ∈ T, (∑ i ∈ I, tensor α β i (state t))^2 := by
      rw [← sum_boole, sum_mul]
      refine sum_le_sum fun t _ => ?_
      split_ifs with h
      · simp [weight,h]
      · simp [sq_nonneg]
    _ = ∑ i ∈ I, ∑ j ∈ I, moment T α β state i j := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      unfold moment
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => mul_comm _ _
    _ ≤ _ := by
      unfold weight remainder
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      calc
        _ ≤ ∑ j ∈ I, ((if i = j then Y*tensor α β i 0 else 0) +
              |moment T α β state i j - (if i = j then Y*tensor α β i 0 else 0)|) := by
          refine sum_le_sum fun j _ => ?_
          rw [← sub_le_iff_le_add']
          exact le_abs_self _
        _ = _ := by rw [sum_add_distrib]; simp [hi]

omit [DecidableEq P] in
/-- Each divisor carries its own row index. Covering these rows by sifted
points in rectangles gives a lower bound for the absent count. -/
theorem absence_bound [DecidableEq ι] (U : Finset (Σ _ : ι, ℕ))
    (tag : (Σ _ : ι, ℕ) → P → Fin 3)
    (cover : ∀ i ∈ T, ∀ a ∈ choices X (K i) (M i), (⟨i,a⟩ ∈ U ∧ tag ⟨i,a⟩ = 0))
    (Y lo : ℝ) (hl : lo ≤ T.card) :
    (lo - (absent T K M X : ℝ)) * weight α β I ^ 2 ≤
      Y * weight α β I + remainder U α β I tag Y := by
  have hc : T.sigma (fun i => choices X (K i) (M i)) ⊆ U.filter (fun t => tag t = 0) := by
    rintro ⟨i,a⟩ h
    obtain ⟨hi,ha⟩ := mem_sigma.mp h
    exact mem_filter.mpr (cover i hi a ha)
  have he := card_le_card hc
  rw [card_sigma] at he
  have h := lower (X := X) T K M lo ((U.filter fun t => tag t = 0).card : ℝ) hl
    (by exact_mod_cast he)
  apply le_trans _ (square_bound U α β I tag Y)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [h]

end

end BitstringSieve.AbsentDivisors
