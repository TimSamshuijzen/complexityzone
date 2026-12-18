import BitstringSieve.ThreePrimeIndices

/-!
Finite parts of JOINT_FACTORS.md. The analytic input and the
application to prime weights are discussed in the note.
-/

open Finset
namespace BitstringSieve.JointFactors
noncomputable section

/-- Each disjoint pair of prime supports is counted by freely
choosing the colours of the remaining primes. -/
theorem colour_count {α : Type*} [DecidableEq α] (A B S : Finset α)
    (ha : A ⊆ S) (hab : Disjoint A B) :
    (S.powerset.filter fun R => A ⊆ R ∧ Disjoint R B).card =
      2 ^ (S \ (A ∪ B)).card := by
  rw [← card_powerset]
  symm
  apply card_bij' (fun R _ => A ∪ R) (fun T _ => T \ A)
  · intro R hR
    rw [mem_powerset] at hR
    rw [mem_filter, mem_powerset]
    refine ⟨union_subset ha (hR.trans sdiff_subset), subset_union_left, ?_⟩
    rw [disjoint_left] at hab ⊢
    intro x hx hb
    rcases mem_union.mp hx with hx|hx
    · exact hab hx hb
    · exact (mem_sdiff.mp (hR hx)).2 (mem_union_right _ hb)
  · intro T hT
    obtain ⟨ht, _, hb⟩ := mem_filter.mp hT
    rw [disjoint_left] at hb
    rw [mem_powerset] at ht ⊢
    intro x hx
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨ht hm, ?_⟩
    intro h
    exact (mem_union.mp h).elim hn (hb hm)
  · intro R hR
    rw [mem_powerset] at hR
    ext x
    simp only [mem_sdiff, mem_union]
    have hn : x ∈ R → x ∉ A :=
      fun hx he => (mem_sdiff.mp (hR hx)).2 (mem_union_left _ he)
    tauto
  · intro T hT
    have hh := (mem_filter.mp hT).2.1
    ext x
    simp only [mem_sdiff, mem_union]
    have : x ∈ A → x ∈ T := fun h => hh h
    tauto

theorem colour_weight {α : Type*} [DecidableEq α] (A B S : Finset α)
    (ha : A ⊆ S) (hb : B ⊆ S) (hab : Disjoint A B) :
    2 ^ A.card * 2 ^ B.card *
      (S.powerset.filter fun R => A ⊆ R ∧ Disjoint R B).card =
    S.powerset.card := by
  rw [colour_count A B S ha hab, card_powerset, ← pow_add, ← pow_add,
    card_sdiff (union_subset ha hb), card_union_of_disjoint hab]
  have h := card_le_card (union_subset ha hb)
  rw [card_union_of_disjoint hab] at h
  rw [Nat.add_sub_of_le h]

/-- The inverse of m u₁ u₂ supplies both inverses needed for
the difference of the phases. -/
theorem common_inverse {m u₁ u₂ n v₁ v₂ i : ℤ}
    (hi : n*v₁*v₂ ∣ m*(u₁*u₂)*i-1) :
    n*v₁ ∣ (m*u₁)*(u₂*i)-1 ∧ n*v₂ ∣ (m*u₂)*(u₁*i)-1 := by
  convert ThreePrimeIndices.inverse_restriction hi using 2 <;> ring

theorem joint_phase {n v₁ v₂ : ℝ} (hn : n ≠ 0) (h₁ : v₁ ≠ 0)
    (h₂ : v₂ ≠ 0) (k l i u₁ u₂ : ℝ) :
    k*(u₂*i)/(n*v₁) - l*(u₁*i)/(n*v₂) =
      (k*(u₂*v₂)-l*(u₁*v₁))*i/(n*v₁*v₂) := by
  field_simp
  ring

/-- After dividing both products by their gcd, equal differences
force the first frequencies into one residue class. -/
theorem difference_fibre {k l k' l' a b g : ℤ} (hg : g ≠ 0)
    (hab : IsCoprime a b)
    (he : k*(g*b)-l*(g*a) = k'*(g*b)-l'*(g*a)) : a ∣ k-k' := by
  apply ThreePrimeIndices.difference_fibre (l := l) (l' := l') hab
  apply mul_left_cancel₀ hg
  linear_combination he

/-- Even for composite inside factors the repeated ratios are
counted by ordinary product multiplicities. -/
theorem ratio_count {α : Type*} (S : Finset α) (k w : α → ℕ)
    (T : Finset ℕ) (h : ∀ i ∈ S, ∀ j ∈ S, k i * w j ∈ T) :
    (∑ i ∈ S, ∑ j ∈ S, if k i*w j = k j*w i then 1 else 0 : ℕ) =
    ∑ t ∈ T, ∑ i ∈ S, ∑ j ∈ S,
      if k i*w j = t ∧ k j*w i = t then 1 else 0 := by
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun j hj => ?_
  simp only [ite_and]
  rw [sum_eq_single (k i*w j)]
  · simp [eq_comm]
  · intro b _ hn
    simp [Ne.symm hn]
  · exact fun hn => False.elim (hn (h i hi j hj))

/-- If all available small factors have exponent at most .020,
their partial products cannot jump across the usable interval. -/
theorem first_crossing (xs : List ℝ) (t : ℝ) (hp : 0 < t)
    (hs : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 20/1000)
    (ht : t ≤ xs.sum) :
    ∃ ys zs : List ℝ, xs = ys ++ zs ∧
      t ≤ ys.sum ∧ ys.sum ≤ t + 20/1000 := by
  induction xs using List.reverseRecOn with
  | nil => simp at ht; linarith
  | append_singleton xs x ih =>
    have hh : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 20/1000 :=
      fun y hy => hs y (List.mem_append_left _ hy)
    by_cases h : t ≤ xs.sum
    · obtain ⟨ys, zs, he, hl, hu⟩ := ih hh h
      exact ⟨ys, zs ++ [x], by rw [he, List.append_assoc], hl, hu⟩
    · refine ⟨xs ++ [x], [], by simp, ht, ?_⟩
      simp only [List.sum_append, List.sum_singleton]
      linarith [(hs x (by simp)).2]

/-- The elementary telescoping identity behind the truncated
Heath-Brown expansion, in the convolution ring. -/
theorem truncated_inverse {R : Type*} [CommRing R] (a b : R) (j : ℕ) :
    (a*b)*∑ i ∈ range j, (1-a*b)^i = 1-(1-a*b)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- The factorisation of the two combined indices changes the
spectral cost only through the product of the selected factors. -/
theorem regrouping (m n u v f : ℝ) :
    (u + (2*v+n-m)/2 - n - f)/2 =
      (3*(u+v)-((m+u)+(n+v)))/4 - f/2 := by ring

open ThreePrimeIndices

/-- t is the excess exponent of the selected product over P. -/
theorem frequency_fits (s : Scales) {t : ℝ} (ht : 1325/100000 ≤ t) :
    s.f ≤ s.x + t := by
  linarith [s.sizes.2.2, s.xlo]

theorem dual_fits (s : Scales) {t : ℝ} (ht : 1325/100000 ≤ t)
    (he : 385/1000 ≤ s.e) :
    s.ρ+s.d-s.e ≤ s.x+t := by
  linarith [s.rhi, s.dhi, s.xlo]

theorem repeated_pairs (s : Scales) {t : ℝ} (ht : 1325/100000 ≤ t) :
    s.base - (s.x + t + s.f)/2 < 99995/100000 := by
  unfold Scales.base
  linarith [s.fhi, s.xhi, s.blo, s.dhi, s.ehi, s.rhi]

theorem ramanujan_cost (s : Scales) (hd : 385/1000 ≤ s.d) :
    s.base - (s.x + s.ρ + s.d)/2 < 93/100 := by
  unfold Scales.base
  linarith [s.sizes.2.2, s.xhi, s.blo, s.rhi]

theorem spectral_cost (s : Scales) {t : ℝ} (ht : t ≤ 341/10000) :
    s.base + (s.x-s.d-s.e-s.ρ+3*t)/4 - s.f/2 +
      7/64 * max 0 (s.d+s.ρ-s.x-2*t) < 99995/100000 := by
  unfold Scales.base
  rcases le_total 0 (s.d+s.ρ-s.x-2*t) with h|h
  · rw [max_eq_right h]
    linarith [s.xhi, s.blo, s.dhi, s.ehi, s.fhi, s.rhi]
  · rw [max_eq_left h]
    linarith [s.xhi, s.blo, s.dhi, s.ehi, s.fhi, s.rhi]

/-- Saving from a sparse outer coefficient, e.g. a proper prime power. -/
theorem sparse_cost (s : Scales) :
    s.base - (s.x+s.f)/2 - 9/200 < 97/100 := by
  unfold Scales.base
  linarith [s.sizes.2.2, s.xhi, s.blo, s.rhi]

theorem both_sides_needed :
    (8:ℝ)/1000 < 1325/100000 ∧
    1325/100000 < (8:ℝ)/1000 + 8/1000 ∧
    (8:ℝ)/1000 + 8/1000 < 341/10000 ∧
    1 + (206:ℝ)/2000 - 203/1000 + 213/2000 - 16/2000 < 1 := by norm_num

/-- A direct selection from a pair of genuine large labels cannot
supply the small factor used by this argument. -/
theorem original_gap {x : ℝ} (hx : x ≤ 206/1000) :
    x + 341/10000 < 2*(1929/10000) := by linarith

/-- The first crossing using small pieces outside the isolated
prime leaves no large aggregate of ungrouped small pieces. -/
theorem short_tail (xs : List ℝ)
    (hs : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 20/1000)
    (hn : ∀ ys zs : List ℝ, xs = ys ++ zs →
      ¬ (133/10000 ≤ ys.sum ∧ ys.sum ≤ 34/1000)) :
    xs.sum < 133/10000 := by
  by_contra! h
  obtain ⟨ys,zs,he,h₁,h₂⟩ := first_crossing xs (133/10000) (by norm_num) hs h
  exact hn ys zs he ⟨h₁, by linarith⟩

theorem six_groups {x g h : ℝ} (hx : x ≤ 206/1000)
    (hg : 7877/10000 ≤ g)
    (hh : 5*h < 6*(x+133/10000) - (2*x+g)) :
    h < 233/10000 := by linarith

/-- The diagonal can use the actual product of the two label scales. -/
theorem local_repeated (s : Scales) {t : ℝ} (ht : s.d + s.e - 79075/100000 ≤ t) :
    s.f ≤ s.x + t ∧ s.base - (s.x + t + s.f)/2 < 99995/100000 := by
  unfold Scales.base
  constructor <;> linarith [s.fhi, s.xhi, s.blo, s.bhi, s.rhi]

/-- At the adaptive threshold the aggregate exponent of small
pieces in any surviving six-group block is strictly below .020. -/
theorem local_six_groups {x g h : ℝ} (hx : x ≤ 206/1000)
    (hg : g ≤ 804/1000)
    (hh : 5*h < 6*(x+g-7907/10000) - (2*x+g)) :
    h < 20/1000 := by linarith

end
end BitstringSieve.JointFactors
