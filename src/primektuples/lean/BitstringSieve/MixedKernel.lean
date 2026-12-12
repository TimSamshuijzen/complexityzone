import BitstringSieve.Mixed

/-!
Product model for the divisibility of a partner of a mixed trial.
P is a finite set of primes, s records which primes divide the partner,
and d is the set of prime factors of a squarefree index. The formulas
work for any independent inclusion probabilities g p strictly below one.
-/
open Finset
namespace BitstringSieve.Mixed.Model
noncomputable section

abbrev Index := Finset ℕ
abbrev Family := Finset Index

def odds (g : ℕ → ℝ) (p : ℕ) := g p / (1 - g p)

def mass (P : Index) (g : ℕ → ℝ) (s : Index) :=
  ∏ p ∈ P, if p ∈ s then g p else 1 - g p

def avg (P : Index) (g : ℕ → ℝ) (f : Index → ℝ) :=
  ∑ s ∈ P.powerset, mass P g s * f s

def localHit (d : Index) (p : ℕ) : ℝ := if p ∈ d then -1 else 1

def localMiss (g : ℕ → ℝ) (d : Index) (p : ℕ) : ℝ := if p ∈ d then odds g p else 1

def basis (P : Index) (g : ℕ → ℝ) (d s : Index) :=
  ∏ p ∈ P, if p ∈ s then localHit d p else localMiss g d p

def size (P : Index) (g : ℕ → ℝ) (d : Index) := ∏ p ∈ P, localMiss g d p

def normalizer (P : Index) (g : ℕ → ℝ) (A : Family) :=
  ∑ d ∈ A, size P g d

def root (P : Index) (g : ℕ → ℝ) (A : Family) (s : Index) :=
  (∑ d ∈ A, basis P g d s) / normalizer P g A

def blend (P : Index) (g : ℕ → ℝ) (A B : Family) (a : ℝ) (s : Index) :=
  (1-a) * root P g A s + a * root P g B s

theorem tensor (P : Index) (f k : ℕ → ℝ) :
    (∑ s ∈ P.powerset, ∏ p ∈ P, if p ∈ s then f p else k p) =
      ∏ p ∈ P, (f p + k p) := by
  rw [prod_add]
  refine sum_congr rfl fun s hs => ?_
  rw [← prod_sdiff (mem_powerset.mp hs), mul_comm]
  apply congrArg₂ (· * ·)
  · exact prod_congr rfl fun p hp => if_pos hp
  · exact prod_congr rfl fun p hp => if_neg (mem_sdiff.mp hp).2

variable {P : Index} {g : ℕ → ℝ} {d e : Index} {A B C : Family}

theorem root_rough (s : Index) (hd : ∀ d ∈ A, Disjoint d s)
    (hn : normalizer P g A ≠ 0) : root P g A s = 1 := by
  rw [root, div_eq_iff hn, one_mul, normalizer]
  refine sum_congr rfl fun d he => prod_congr rfl fun p hp => ?_
  by_cases hs : p ∈ s
  · have h : p ∉ d := fun h => disjoint_left.mp (hd d he) h hs
    simp [hs, localHit, localMiss, h]
  · simp [hs]

theorem basis_cross (hg : ∀ p ∈ P, g p < 1) (hd : d ⊆ P) (he : e ⊆ P) :
    avg P g (fun s => basis P g d s * basis P g e s) =
      if d = e then size P g d else 0 := by
  let f := fun p => g p * (localHit d p * localHit e p)
  let k := fun p => (1 - g p) * (localMiss g d p * localMiss g e p)
  have heq : avg P g (fun s => basis P g d s * basis P g e s) =
      ∏ p ∈ P, (f p + k p) := by
    rw [← tensor]
    refine sum_congr rfl fun s hs => ?_
    simp only [mass, basis]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    by_cases h : p ∈ s <;> simp [h, f, k]
  rw [heq]
  split_ifs with h
  · subst e
    refine prod_congr rfl fun p hp => ?_
    have hne := (sub_pos.mpr (hg p hp)).ne'
    by_cases hm : p ∈ d
    · simp [f, k, localHit, localMiss, hm, odds]
      field_simp
      ring
    · simp [f, k, localHit, localMiss, hm]
  · have hdif : ∃ p ∈ P, (p ∈ d ∧ p ∉ e) ∨ (p ∉ d ∧ p ∈ e) := by
      apply Classical.byContradiction
      intro h'
      push_neg at h'
      apply h
      ext p
      constructor
      · exact fun h => (h' p (hd h)).1 h
      · intro h
        by_contra ha
        exact (h' p (he h)).2 ha h
    obtain ⟨p,hp,hm⟩ := hdif
    apply prod_eq_zero hp
    have hne := (sub_pos.mpr (hg p hp)).ne'
    rcases hm with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      simp [f, k, localHit, localMiss, h₁, h₂, odds, hne] <;> field_simp

/-- Two nested families have the same cross moment as the square of
the root for the larger family. -/
theorem root_cross (hg : ∀ p ∈ P, g p < 1) (hB : B ⊆ P.powerset) (hAB : A ⊆ B)
    (hn : normalizer P g A ≠ 0) :
    avg P g (fun s => root P g A s * root P g B s) = 1 / normalizer P g B := by
  have heq : ∀ s, mass P g s * (root P g A s * root P g B s) =
      (∑ d ∈ A, ∑ e ∈ B, mass P g s * (basis P g d s * basis P g e s)) /
        normalizer P g A / normalizer P g B := by
    intro s
    unfold root
    simp_rw [← mul_sum, ← sum_mul]
    ring
  unfold avg
  simp_rw [heq, ← sum_div]
  rw [sum_comm]
  have hsum : ∀ d ∈ A, (∑ s ∈ P.powerset, ∑ e ∈ B,
      mass P g s * (basis P g d s * basis P g e s)) = size P g d := by
    intro d hd
    rw [sum_comm]
    refine (sum_congr rfl (fun e he =>
      basis_cross hg (mem_powerset.mp (hB (hAB hd))) (mem_powerset.mp (hB he)))).trans ?_
    simp [hAB hd]
  rw [sum_congr rfl hsum, show (∑ d ∈ A, size P g d) = normalizer P g A from rfl, div_self hn]

theorem blend_moment (a : ℝ) (f : Index → ℝ) :
    avg P g (fun s => f s * blend P g A B a s) =
      (1-a) * avg P g (fun s => f s * root P g A s) +
        a * avg P g (fun s => f s * root P g B s) := by
  unfold avg blend
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- Each smaller root sees the same first moment, including the
constant root corresponding to the family containing only ∅. -/
theorem blend_cross (hg : ∀ p ∈ P, g p < 1) (hB : B ⊆ P.powerset)
    (hAB : A ⊆ B) (hCA : C ⊆ A) (hn : normalizer P g C ≠ 0) (a : ℝ) :
    avg P g (fun s => root P g C s * blend P g A B a s) =
      (1-a) * (1 / normalizer P g A) + a * (1 / normalizer P g B) := by
  rw [blend_moment, root_cross hg (hAB.trans hB) hCA hn,
    root_cross hg hB (hCA.trans hAB) hn]

theorem blend_mean (hg : ∀ p ∈ P, g p < 1) (hB : B ⊆ P.powerset)
    (hAB : A ⊆ B) (hA : ∅ ∈ A) (a : ℝ) :
    avg P g (blend P g A B a) =
      (1-a) * (1 / normalizer P g A) + a * (1 / normalizer P g B) := by
  have hn : normalizer P g {∅} ≠ 0 := by simp [normalizer, size, localMiss]
  have hr (s : Index) : root P g {∅} s = 1 := root_rough s (by simp) hn
  simpa only [hr, one_mul] using blend_cross hg hB hAB (singleton_subset_iff.mpr hA) hn a

theorem blend_orthogonal (hg : ∀ p ∈ P, g p < 1) (hB : B ⊆ P.powerset)
    (hAB : A ⊆ B) (hCA : C ⊆ A) (hn : normalizer P g C ≠ 0) (hA : ∅ ∈ A) (a : ℝ) :
    avg P g (fun s => blend P g A B a s * (1 - root P g C s)) = 0 := by
  have h := (blend_mean hg hB hAB hA a).trans (blend_cross hg hB hAB hCA hn a).symm
  rw [← sub_eq_zero] at h
  refine Eq.trans ?_ h
  unfold avg
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

theorem blend_square (hg : ∀ p ∈ P, g p < 1) (hB : B ⊆ P.powerset)
    (hAB : A ⊆ B) (hn : normalizer P g A ≠ 0) (hm : normalizer P g B ≠ 0) (a : ℝ) :
    avg P g (fun s => (blend P g A B a s)^2) =
      1 / normalizer P g B + (1-a)^2 * (1 / normalizer P g A - 1 / normalizer P g B) := by
  have h₁ := blend_cross hg hB hAB (Subset.refl A) hn a
  have h₂ : avg P g (fun s => root P g B s * root P g A s) = 1 / normalizer P g B := by
    simpa only [mul_comm] using root_cross hg hB hAB hn
  have h₃ : avg P g (fun s => root P g B s * blend P g A B a s) = 1 / normalizer P g B := by
    rw [blend_moment, h₂, root_cross hg hB (Subset.refl B) hm]
    ring
  calc
    _ = (1-a) * avg P g (fun s => root P g A s * blend P g A B a s) +
          a * avg P g (fun s => root P g B s * blend P g A B a s) := by
      unfold avg
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by unfold blend; ring
    _ = _ := by rw [h₁, h₃]; ring

/-- Adjoining a prime multiplies the tensor by the centered local factor. -/
theorem basis_insert {p : ℕ} (hp : p ∈ P) (hd : p ∉ d) (s : Index) (g : ℕ → ℝ) :
    basis P g (insert p d) s = (if p ∈ s then -1 else odds g p) * basis P g d s := by
  unfold basis
  rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ (fun q =>
    if q ∈ s then localHit d q else localMiss g d q) hp]
  simp only [localHit, localMiss, mem_insert, hd, if_false, true_or, if_true,
    ite_self, one_mul]
  congr 1
  refine prod_congr rfl fun q hq => ?_
  simp [(mem_erase.mp hq).1]

/-- At a hit, indices paired by inserting p cancel. The residual
indices are exactly the ones too large to admit the extra factor. -/
theorem hit_boundary {p : ℕ} (hp : p ∈ P) (hAC : A ⊆ C)
    (hc : ∀ d ∈ C, p ∉ d) {s : Index} (hs : p ∈ s) (g : ℕ → ℝ) :
    (∑ d ∈ C ∪ A.image (insert p), basis P g d s) =
      ∑ d ∈ C \ A, basis P g d s := by
  have hd : Disjoint C (A.image (insert p)) := by
    refine disjoint_left.mpr fun d hd he => ?_
    obtain ⟨e, _, rfl⟩ := mem_image.mp he
    exact hc _ hd (mem_insert_self _ _)
  have hi : Set.InjOn (insert p) (↑A : Set Index) := by
    intro x hx y hy he
    simpa [hc _ (hAC hx), hc _ (hAC hy)] using congrArg (fun t : Index => t.erase p) he
  rw [sum_union hd, sum_image hi]
  have hsum : (∑ d ∈ A, basis P g (insert p d) s) = -∑ d ∈ A, basis P g d s := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [basis_insert hp (hc _ (hAC hd)), if_pos hs, neg_one_mul]
  rw [hsum, ← sum_sdiff hAC, add_neg_cancel_right]

theorem hit_cross {p : ℕ} (hp : p ∈ P) (hg : ∀ q ∈ P, g q < 1)
    (hd : d ⊆ P) (he : e ⊆ P) (h₁ : p ∉ d) (h₂ : p ∉ e) :
    avg P g (fun s => if p ∈ s then basis P g d s * basis P g e s else 0) =
      g p * (if d = e then size P g d else 0) := by
  have hne : insert p d ≠ e := fun h => h₂ (h ▸ mem_insert_self p d)
  have hzero := basis_cross hg (insert_subset hp hd) he
  rw [if_neg hne] at hzero
  rw [← basis_cross hg hd he]
  conv_rhs => rw [← sub_zero (g p * _), ← mul_zero (1 - g p), ← hzero]
  unfold avg
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hng := (sub_pos.mpr (hg p hp)).ne'
  simp only [basis_insert hp h₁]
  by_cases hs : p ∈ s
  · rw [if_pos hs, if_pos hs]
    ring
  · rw [if_neg hs, if_neg hs, odds]
    field_simp
    ring

/-- Exact second moment on the event that the partner is divisible by p. -/
theorem hit_square {p : ℕ} (hp : p ∈ P) (hg : ∀ q ∈ P, g q < 1)
    (hc : ∀ d ∈ C, p ∉ d) (hC : C ⊆ P.powerset) (hAC : A ⊆ C) :
    avg P g (fun s => if p ∈ s then (∑ d ∈ C ∪ A.image (insert p), basis P g d s)^2
      else 0) = g p * normalizer P g (C \ A) := by
  let R := C \ A
  have hh (s : Index) : mass P g s * (if p ∈ s then
      (∑ d ∈ C ∪ A.image (insert p), basis P g d s)^2 else 0) =
      ∑ d ∈ R, ∑ e ∈ R, mass P g s * (if p ∈ s then basis P g d s * basis P g e s else 0) := by
    by_cases hs : p ∈ s
    · simp only [if_pos hs, hit_boundary hp hAC hc hs, sq, ← mul_sum, ← sum_mul, R]
    · simp [hs]
  unfold avg
  simp_rw [hh]
  rw [sum_comm, normalizer, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_sdiff.mp hd).1
  rw [sum_comm]
  have heq : ∀ e ∈ R, avg P g (fun s => if p ∈ s then basis P g d s * basis P g e s else 0) =
      g p * (if d = e then size P g d else 0) := fun e he =>
    hit_cross hp hg (mem_powerset.mp (hC hd')) (mem_powerset.mp (hC (mem_sdiff.mp he).1))
      (hc d hd') (hc e (mem_sdiff.mp he).1)
  exact (sum_congr rfl heq).trans (by rw [← mul_sum]; simp [show d ∈ R from hd])

end
end BitstringSieve.Mixed.Model
