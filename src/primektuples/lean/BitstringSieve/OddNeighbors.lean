import BitstringSieve.SameParity
import BitstringSieve.JointSpectrum

/-!
Finite estimates for ODD_NEIGHBORS.md. The distribution estimates,
Euler products and limiting arguments are external to this file.
-/

open Finset
namespace BitstringSieve.OddNeighbors

theorem upper_reserve {a : ℝ} (ha : 3/20 ≤ a) (hb : a ≤ 1/5) :
    (1+a)/2 - a = 2*((1-a)/4) ∧ ((1+a)/2-a)/3 ≤ a ∧ 2*a ≤ (1+a)/2 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem cofactor_sign {j : ℕ} (hj : 1 ≤ j) (hk : j ≤ 3) :
    (Odd (1+j) ↔ j = 2) ∧
    (1 + (-1 : ℤ)^j = if j = 2 then 2 else 0) := by
  interval_cases j <;> norm_num [Nat.odd_iff]

/-- At the target gap the parity proportion follows from a one-sided
bound for the residual integral. -/
theorem proportion {main err odd total : ℝ}
    (hm : 26158/100000 ≤ main) (he : -(26/100) ≤ err)
    (ho : main + err ≤ odd) (hp : 0 < total) (ht : total ≤ 953/1000) :
    16/10000 < odd / total := by
  apply (lt_div_iff₀ hp).mpr
  linarith

theorem vanishing {main err odd total ε : ℝ}
    (hp : 0 < total) (ht : total ≤ 953/1000) (he : 0 ≤ ε)
    (ho : 0 ≤ odd) (hs : odd / total ≤ ε)
    (h : |odd - (main+err)| ≤ ε) : |err + main| ≤ 2*ε := by
  rw [div_le_iff₀ hp] at hs
  rw [abs_le] at *
  constructor <;> linarith [mul_le_mul_of_nonneg_left ht he]

/-- Delete one unmarked slot of length exponent a in the global moment. -/
theorem remove_slot {z m s h x a g u t : ℝ}
    (he : z+m = s+h)
    (hb : z+m ≤ h+(s-x)+max 0 (u+t-2*h-(1-g-a))) :
    x ≤ max 0 (u+t-2*h-1+g+a) := by
  have hh : u+t-2*h-(1-g-a) = u+t-2*h-1+g+a := by ring
  rw [hh] at hb
  linarith

theorem small_slot {a h t m x : ℝ} (ha : 3/20 ≤ a)
    (hh : 0 ≤ h) (ht : t ≤ 458/1000) (hx : x ≤ 0)
    (hm : m ≤ 4*x+max 0 (t-h-4*a)) : m ≤ 0 := by
  rw [max_eq_left (by linarith : t-h-4*a ≤ 0)] at hm
  linarith

/-- Count a single slot locally after using the complementary pair globally. -/
theorem single {a g h u t m x : ℝ} (hg : g ≤ h)
    (hp : 0 < x) (hx : x ≤ max 0 (u+t-2*h-1+g+a))
    (hm : m ≤ x+max 0 (t-h-a)) :
    m ≤ u+t-1+max (a-g) (t-2*g) := by
  have he := le_max_left (a-g) (t-2*g)
  have hf := le_max_right (a-g) (t-2*g)
  rw [max_def] at hx hm
  split_ifs at hx hm <;> linarith

theorem unmarked {a h u t m x : ℝ} (hh : 0 ≤ h)
    (ha : a ≤ 1/3) (ht : 1/3 ≤ t)
    (hp : 0 < x) (hx : x ≤ max 0 (u+t-2*h-1+0+a))
    (hm : m ≤ x+max 0 (t-h-a)) : m ≤ u+2*t-1 := by
  have he := single hh hp hx hm
  rw [max_eq_right (by linarith : a-0 ≤ t-2*0)] at he
  linarith

theorem first_square {a h u t m x : ℝ} (hh : 0 ≤ h)
    (ha : a ≤ 1/5) (ht : 2/5 ≤ t)
    (hp : 0 < x) (hx : x ≤ max 0 (u+t-2*h-1+0+a))
    (hm : m ≤ 2*x+max 0 (t-h-2*a)) : m ≤ 2*u+3*t-2 := by
  rw [max_def] at hx hm
  split_ifs at hx hm <;> linarith

theorem narrow_cube {a b h u t m x : ℝ} (hh : 0 ≤ h)
    (ha : 3*a ≤ b) (ht : t ≤ b)
    (hp : 0 < x) (hx : x ≤ max 0 (u+t-2*h-1+0+a))
    (hm : m ≤ 3*x+max 0 (t-h-3*a)) : m ≤ 3*u+3*t-3+b := by
  rw [max_def] at hx hm
  split_ifs at hx hm <;> linarith

theorem one_mark {a g h u t m x : ℝ} (hg : g ≤ h)
    (hg' : 3/20 ≤ g) (ha : 2*a ≤ 1-g) (ht : t ≤ 458/1000)
    (hp : 0 < x) (hx : x ≤ max 0 (u+t-2*h-1+g+a))
    (hm : m ≤ x+max 0 (t-h-a)) : m ≤ u+t-725/1000 := by
  have he := single hg hp hx hm
  rw [max_def] at he
  split_ifs at he <;> linarith

theorem two_marks {u g h t m : ℝ} (hg : 1/3 ≤ g)
    (hh : g ≤ h) (hu : h ≤ u) (hm : m ≤ t-h) :
    1/3 ≤ u ∧ m ≤ t-1/3 := by constructor <;> linarith

/-- At full width these four alternatives cover zero slot cost,
no marked prime, one marked prime and two marked primes. -/
theorem full_range {m n t u : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (ht : t < 3/7)
    (hm : m ≤ 0 ∨ m ≤ 2*u+3*t-2 ∨ m ≤ u+t-725/1000 ∨
      (1/3 ≤ u ∧ m ≤ t-1/3))
    (hn : n ≤ 0 ∨ n ≤ u+2*t-1 ∨ n ≤ u+t-725/1000 ∨
      (1/3 ≤ u ∧ n ≤ t-1/3)) : m+n < u := by
  rcases hm with hm|hm|hm|⟨_,hm⟩ <;> rcases hn with hn|hn|hn|⟨_,hn⟩ <;> linarith

theorem narrow_range {m n t u b c : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (ht' : 2/5 ≤ t) (ht : t ≤ 458/1000)
    (hbc : 11*t+b+c < 6)
    (hb : 7*t+b < 3725/1000) (hc : 7*t+c < 3725/1000)
    (hm : m ≤ 0 ∨ m ≤ 3*u+3*t-3+b ∨ m ≤ u+t-725/1000 ∨
      (1/3 ≤ u ∧ m ≤ t-1/3))
    (hn : n ≤ 0 ∨ n ≤ 3*u+3*t-3+c ∨ n ≤ u+t-725/1000 ∨
      (1/3 ≤ u ∧ n ≤ t-1/3)) : m+n < u := by
  rcases hm with hm|hm|hm|⟨_,hm⟩ <;> rcases hn with hn|hn|hn|⟨_,hn⟩ <;> linarith

theorem inner_ranges {t b c : ℝ}
    (h : (t = 45/100 ∧ b = 48/100 ∧ c = 54/100) ∨
      (t = 458/1000 ∧ b = 458/1000 ∧ c = 501/1000)) :
    11*t+b+c < 6 ∧ 7*t+b < 3725/1000 ∧ 7*t+c < 3725/1000 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num

/-- When denominators are subpower, measure all losses relative
to log D. Compare the fourth power locally to the complement globally. -/
theorem medium {z m n s r h k x y : ℝ}
    (he : z+m = s+h) (he' : z+n = r+k)
    (h₁ : z+m ≤ h+s-x) (h₂ : z+n ≤ k+r-y)
    (hm : m ≤ 4*x) (hn : n ≤ 4*y) : m+n < 1 := by linarith

theorem disjoint_arcs {q d e x : ℝ} (hq : 0 < q)
    (hd : 0 < d) (he : 0 < e) (hd' : d ≤ q) (he' : e ≤ q)
    (hx : 2*q^2 < x) : q/(d*x)+q/(e*x) < 1/(d*e) := by
  have hx' : 0 < x := by linarith [sq_nonneg q]
  calc
    _ = (q*e+q*d)/(d*e*x) := by
      field_simp
      ring
    _ < x/(d*e*x) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hd' hq.le, mul_le_mul_of_nonneg_left he' hq.le]
    _ = _ := by
      field_simp
      ring

/-- The survivor count of a product of signed local divisor sums. -/
theorem local_survival {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ I, x i = 0 ∨ x i = 1) :
    (∏ i ∈ I, (1-x i)) = if ∀ i ∈ I, x i = 0 then 1 else 0 := by
  classical
  split_ifs with h
  · exact prod_eq_one fun i hi => by rw [h i hi, sub_zero]
  · push_neg at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero hi (by rw [(hx i hi).resolve_left he, sub_self])

theorem event_surplus {j k : ℕ} (hj : j ≤ k) :
    (j:ℝ)-1 ≤ (if 2 ≤ j then (k:ℝ)-1 else 0) := by
  split_ifs with h
  · have hh : (j:ℝ) ≤ k := by exact_mod_cast hj
    linarith
  · have hh : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
    linarith

theorem pair_surplus {j : ℕ} : (j:ℝ)-1 ≤ j*((j:ℝ)-1)/2 := by
  rcases j with _|j
  · norm_num
  · rcases j with _|j
    · norm_num
    · push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- If every contribution outside the event vanishes, a second
moment turns a weighted bound into a count of base points. -/
theorem support_mass {ι : Type*} (I : Finset ι) (s : Finset ι) (w : ι → ℝ)
    (hs : s ⊆ I) (hw : ∀ i ∈ I, i ∉ s → w i = 0) :
    (∑ i ∈ I, w i)^2 ≤ (s.card:ℝ)*∑ i ∈ I, w i^2 := by
  classical
  rw [← sum_subset hs hw]
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg (w i))) (by positivity))

theorem second_moment {mass count moment scale a b : ℝ}
    (hs : 0 < scale) (ha : 0 ≤ a) (hb : 0 < b)
    (hl : a*scale ≤ mass) (hu : moment ≤ b*scale)
    (hc : mass^2 ≤ count*moment) (hn : 0 ≤ count) :
    a^2/b*scale ≤ count := by
  apply le_of_mul_le_mul_right _ (show 0 < b*scale by positivity)
  have he : a^2/b*scale*(b*scale) = (a*scale)^2 := by
    field_simp
    ring
  rw [he]
  exact (pow_le_pow_left₀ (by positivity) hl 2).trans
    (hc.trans (mul_le_mul_of_nonneg_left hu hn))

theorem good_gap {c h x l z g : ℝ}
    (hh : 0 < h)
    (hg : g ≤ h^2*z) (hc : c*x*(h/l)^2 ≤ g) :
    c*x/l^2 ≤ z := by
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  calc
    _ = c*x*(h/l)^2 := by ring
    _ ≤ _ := hc.trans hg

theorem relative_size {a c x l r j : ℝ} (ha : 0 ≤ a)
    (hc : 0 < c)
    (hr : a*x/l^2 ≤ r) (hj : j ≤ c*x/l^2) (hp : 0 < j) :
    a/c ≤ r/j := by
  rw [le_div_iff₀ hp]
  calc
    _ ≤ a/c * (c*x/l^2) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = a*x/l^2 := by rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := hr

end BitstringSieve.OddNeighbors
