import TupleTransfer.ShiftCore

/-!
# The box average is an arithmetic mean of genuine tuple counts

Index a displacement by each non-anchor offset. If q exceeds all the
offsets then they remain distinct and each displaced pattern has size k.
At every prime dividing q it occupies the original set of residues.
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

noncomputable section

abbrev Displacement (H : Finset ℕ) (a : ℕ) := ↥(H.erase a) → ℕ

def shifts (H : Finset ℕ) (a q b x : ℕ) : Finset (Displacement H a) :=
  Fintype.piFinset (fun _ => range (choices q b x))

def moved (H : Finset ℕ) (a q : ℕ) (t : Displacement H a) (h : ↥(H.erase a)) :=
  h.val + q*t h

def pattern (H : Finset ℕ) (a q : ℕ) (t : Displacement H a) :=
  insert a (univ.image (moved H a q t))

def average (H : Finset ℕ) (a q b x : ℕ) :=
  (∑ t ∈ shifts H a q b x, normalized (pattern H a q t) x) / (shifts H a q b x).card

variable {H : Finset ℕ} {a q b x z : ℕ}

theorem shifts_card (H : Finset ℕ) (a q b x : ℕ) :
    (shifts H a q b x).card = choices q b x ^ (H.erase a).card := by
  simp [shifts,Fintype.card_piFinset,prod_const]

theorem shift_bound (hq : 0 < q) (hb : 0 < b) {t : Displacement H a}
    (ht : t ∈ shifts H a q b x) (h : ↥(H.erase a)) :
    q * t h * b ≤ x := by
  have he := Fintype.mem_piFinset.mp ht h
  rw [mem_range,choices,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity)] at he
  rwa [show q*t h*b = t h*(b*q) by ring]

theorem zero_shift (ha : a ∈ H) (q b x : ℕ) :
    (0 : Displacement H a) ∈ shifts H a q b x ∧ pattern H a q 0 = H := by
  constructor
  · simp [shifts,Fintype.mem_piFinset,choices]
  have he : univ.image (moved H a q 0) = H.erase a := by
    ext y
    simp [moved]
  rw [pattern,he,insert_erase ha]

theorem residues (ha : a ∈ H) (t : Displacement H a) {p : ℕ} (hp : p ∣ q) :
    (pattern H a q t).image (· % p) = H.image (· % p) := by
  have he (h : ↥(H.erase a)) : moved H a q t h % p = h.val % p := by
    change moved H a q t h ≡ h.val [MOD p]
    exact Nat.ModEq.of_dvd hp (by simp [Nat.ModEq,moved])
  ext y
  simp only [pattern,image_insert,mem_insert,image_image,mem_image,mem_univ,true_and,
    Function.comp_apply,he]
  constructor
  · rintro (rfl|⟨h,rfl⟩)
    · exact ⟨a,ha,rfl⟩
    exact ⟨h.val,(mem_erase.mp h.property).2,rfl⟩
  rintro ⟨h,hh,rfl⟩
  by_cases hh' : h = a
  · exact Or.inl (by rw [hh'])
  exact Or.inr ⟨⟨h,mem_erase.mpr ⟨hh',hh⟩⟩,rfl⟩

theorem moved_mod (hq : ∀ h ∈ H, h < q) (t : Displacement H a) (h : ↥(H.erase a)) :
    moved H a q t h % q = h.val := by
  simp [moved,Nat.mod_eq_of_lt (hq _ (mem_erase.mp h.property).2)]

theorem moved_injective (hq : ∀ h ∈ H, h < q) (t : Displacement H a) :
    Function.Injective (moved H a q t) := by
  intro i j hij
  apply Subtype.ext
  rw [← moved_mod hq t i,← moved_mod hq t j,hij]

theorem anchor_separate (ha : a ∈ H) (hq : ∀ h ∈ H, h < q) (t : Displacement H a) :
    a ∉ univ.image (moved H a q t) := by
  intro he
  obtain ⟨h,_,hh⟩ := mem_image.mp he
  have he' := moved_mod hq t h
  rw [hh,Nat.mod_eq_of_lt (hq _ ha)] at he'
  exact (mem_erase.mp h.property).1 he'.symm

theorem pattern_card (ha : a ∈ H) (hq : ∀ h ∈ H, h < q) (t : Displacement H a) :
    (pattern H a q t).card = H.card := by
  rw [pattern,card_insert_eq_ite,if_neg (anchor_separate ha hq t),
    card_image_of_injective _ (moved_injective hq t),card_univ,Fintype.card_coe,
    card_erase_add_one ha]

theorem pattern_admissible (ha : a ∈ H) (hadm : Admissible H) (hz : H.card ≤ z)
    (hq : ∀ h ∈ H, h < primorial z) (t : Displacement H a) :
    Admissible (pattern H a (primorial z) t) := by
  intro p hp
  by_cases h : p ≤ z
  · rw [nu,residues ha t ((prime_dvd_primorial_iff hp).mpr h)]
    exact hadm p hp
  exact (nu_le_card _ p).trans_lt (by rw [pattern_card ha hq]; omega)

theorem window_product (H : Finset ℕ) (a q b x n : ℕ) (hq : 0 < q) :
    (∏ h ∈ H.erase a, ∑ y ∈ window q b x n, primeBit h y) =
      ∑ t ∈ shifts H a q b x, ∏ h : ↥(H.erase a), primeBit (moved H a q t h) n := by
  have he (h : ℕ) : (∑ y ∈ window q b x n, primeBit h y) =
      ∑ j ∈ range (choices q b x), primeBit (h+q*j) n := by
    rw [window,sum_image]
    · apply sum_congr rfl
      intro j _
      rw [primeBit,primeBit,show n + q*j + h = n + (h + q*j) by ring]
    intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hij)
  simp_rw [he]
  rw [← prod_attach,← univ_eq_attach]
  exact prod_univ_sum (fun _ => range (choices q b x))
    (fun h : ↥(H.erase a) => fun j => primeBit (h.val + q*j) n)

theorem average_eq_box (ha : a ∈ H) (hq : ∀ h ∈ H, h < q) (b x : ℕ) :
    average H a q b x = box H a q b x := by
  have hp := Nat.zero_lt_of_lt (hq _ ha)
  have he (t : Displacement H a) (n : ℕ) :
      (∏ h ∈ pattern H a q t, primeBit h n) =
        primeBit a n * ∏ h : ↥(H.erase a), primeBit (moved H a q t h) n := by
    rw [pattern,prod_insert (anchor_separate ha hq t),prod_image (moved_injective hq t).injOn]
  simp only [average,box,normalized,pattern_card ha hq,tuple_count_eq,he,sum_mul,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [score]
  simp only [movingFactor,prod_div_distrib,prod_mul_distrib,prod_const,
    window_product H a q b x n hp,← sum_div,← sum_mul,← mul_sum,
    shifts_card,Nat.cast_pow]
  rw [← card_erase_add_one ha,pow_succ]
  ring

end
end TupleTransfer
