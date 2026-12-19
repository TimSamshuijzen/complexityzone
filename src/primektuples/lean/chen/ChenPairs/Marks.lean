import ChenPairs.Partition
import ChenTheorem.Main.ShiftedKeyInequality

/-! # The two divisor ranges before Chen's inequality (28)

The coordinate is the lower prime p. The upper endpoint of the second
range is the square root of the actual neighbour, not of the sieve scale.
-/

open Chen Finset
open scoped Classical

namespace ChenPairs.Sieve

noncomputable section

def regular (h x : ℕ) := shiftedKeySievedPrimes h x \ shiftedKeyExceptionalPrimes h x

def marks (x n : ℕ) := (midPrimes x).filter (· ∣ n)

/-- A prime divisor above the middle range, no larger than √n. -/
def Band (x n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((1 : ℝ) / 3) < q ∧ q ^ 2 ≤ n ∧ q ∣ n

def pairs (h x : ℕ) := (regular h x).filter (fun p => (p + h).Prime)
def balanced (h x : ℕ) := (regular h x).filter fun p =>
  (marks x (p + h)).card = 0 ∧ Band x (p + h)
def light (h x : ℕ) := (regular h x).filter fun p =>
  (marks x (p + h)).card = 1 ∧ ¬Band x (p + h)
def triples (h x : ℕ) := (regular h x).filter fun p =>
  (marks x (p + h)).card = 1 ∧ Band x (p + h)

variable {h x p : ℕ}

theorem regular_data (hp : p ∈ regular h x) :
    p.Prime ∧ p ≠ 2 ∧ (x : ℝ) ^ (0.9 : ℝ) < p ∧ p + h ≤ x ∧ Squarefree (p + h) := by
  obtain ⟨hs, he⟩ := mem_sdiff.mp hp
  simp only [shiftedKeyExceptionalPrimes, mem_filter, hs, true_and, not_or, not_le, not_lt,
    not_not] at he
  exact ⟨(mem_filter.mp hs).2.1, he⟩

theorem mem_marks (hh : Even h) (hp : p ∈ regular h x) {q : ℕ}
    (hq : q.Prime) (hd : q ∣ p + h) :
    q ∈ marks x (p + h) ↔ (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨hpr, hn, _, hx, _⟩ := regular_data hp
  have hpos := hpr.pos
  have hlow := shiftedKeySieved_primeFactor_gt_threshold hh hn (mem_sdiff.mp hp).1 hq hd
  have hle := (Nat.le_of_dvd (by omega : 0 < p + h) hd).trans hx
  simp only [marks, mem_filter, midPrimes, mem_range, Nat.lt_succ_iff.mpr hle, hq, hlow, hd,
    true_and, and_true]

private theorem large (hp : p ∈ regular h x) :
    (x : ℝ) ^ ((1 : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 3) < ((p + h : ℕ) : ℝ) := by
  obtain ⟨hpr, _, hl, hx, _⟩ := regular_data hp
  have hpos := hpr.pos
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < x)]
  exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 3 + 1 / 3 ≤ 0.9)).trans_lt
    (hl.trans_le (by exact_mod_cast Nat.le_add_right p h))

theorem prime_no_marks (hp : p ∈ regular h x) (ht : (p + h).Prime) :
    (marks x (p + h)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hm, hd⟩ := mem_filter.mp hq
  obtain ⟨hq', _, hu⟩ := (mem_filter.mp hm).2
  have he := (Nat.dvd_prime ht).mp hd |>.resolve_left hq'.ne_one
  have hsq := mul_self_le_mul_self (Nat.cast_nonneg q) hu
  have hh := large hp
  rw [he] at hsq
  have hpos : (1 : ℝ) < ((p + h : ℕ) : ℝ) := by exact_mod_cast ht.one_lt
  nlinarith

theorem prime_no_band {n : ℕ} (ht : n.Prime) : ¬Band x n := by
  rintro ⟨q, hq, _, hs, hd⟩
  have he := (Nat.dvd_prime ht).mp hd |>.resolve_left hq.ne_one
  subst q
  nlinarith [ht.two_le]

/-- Every unmarked regular neighbour is P₂. In the switched branch of
Chen's classification the first factor is itself a middle divisor. -/
theorem unmarked_isP2 (h0 : 0 < h) (hh : Even h) (hp : p ∈ regular h x)
    (hz : (marks x (p + h)).card = 0) : IsP2 (p + h) := by
  by_contra hn
  have hb : p ∈ shiftedKeyRegularBadPrimes h x := by
    obtain ⟨hs, he⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨hs, hn, fun ht => he (mem_filter.mpr ⟨hs, ht⟩)⟩
  have hnone (a : ℕ) (ha : a ∈ midPrimes x) (hd : a ∣ p + h) : False :=
    (card_pos.mpr ⟨a, show a ∈ marks x (p + h) from mem_filter.mpr ⟨ha, hd⟩⟩).ne' hz
  rcases shiftedKeyRegularBadPrimes_classification h0 hh hb with
      ⟨a, _, _, ha, _, hd, _⟩ | ⟨a, b, c, hab, _, he⟩
  · exact hnone a ha hd
  · exact hnone a (chenPairs_fst_mem_midPrimes hab) ⟨b * c, by rw [he, mul_assoc]⟩

theorem unmarked_band_iff (hh : Even h) (hp : p ∈ regular h x)
    (hz : (marks x (p + h)).card = 0) :
    Band x (p + h) ↔ ¬(p + h).Prime := by
  refine ⟨fun hband ht => prime_no_band ht hband, fun hn => ?_⟩
  have hpos := (regular_data hp).1.two_le
  have hq := Nat.minFac_prime (by omega : p + h ≠ 1)
  have hd := Nat.minFac_dvd (p + h)
  refine ⟨_, hq, lt_of_not_ge ?_, Nat.minFac_sq_le_self (by omega) hn, hd⟩
  intro hu
  exact (card_pos.mpr ⟨_, (mem_marks hh hp hq hd).mpr hu⟩).ne' hz

/-- On a regular semiprime the larger factor is always above the cube
root. Only the smaller factor can be a mark. -/
theorem semiprime_marks (hh : Even h) (hp : p ∈ regular h x) {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hlt : q < r) (he : p + h = q * r) :
    (x : ℝ) ^ ((1 : ℝ) / 3) < r ∧
    marks x (p + h) = if (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) then {q} else ∅ := by
  have hr' : (x : ℝ) ^ ((1 : ℝ) / 3) < r := by
    by_contra! hle
    have hl := large hp
    rw [he, Nat.cast_mul] at hl
    exact hl.not_ge (mul_le_mul ((Nat.cast_le.mpr hlt.le).trans hle) hle
      (by positivity) (by positivity))
  refine ⟨hr', ?_⟩
  have hqd : q ∣ p + h := ⟨r, he⟩
  have hrd : r ∣ p + h := ⟨q, he.trans (mul_comm _ _)⟩
  have hsub {d : ℕ} (hd : d ∈ marks x (p + h)) : d = q := by
    obtain ⟨hm, hdv⟩ := mem_filter.mp hd
    have hd' := (mem_filter.mp hm).2.1
    rw [he] at hdv
    rcases hd'.dvd_mul.mp hdv with hdq | hdr
    · exact (Nat.dvd_prime hq).mp hdq |>.resolve_left hd'.ne_one
    · have h := (Nat.dvd_prime hr).mp hdr |>.resolve_left hd'.ne_one
      subst d
      exact (hr'.not_ge ((mem_marks hh hp hr hrd).mp hd)).elim
  ext d
  by_cases hd : d = q
  · subst d
    rw [mem_marks hh hp hq hqd]
    split <;> simp_all only [mem_singleton, notMem_empty]
  · have hn := mt hsub hd
    split <;> simp [hn, hd]

private theorem ordered_of_composite {n : ℕ} (h₂ : IsP2 n) (hn : ¬n.Prime)
    (hs : Squarefree n) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ n = q * r := by
  obtain ⟨q, r, hq, hr, rfl⟩ := h₂.resolve_left hn
  have hne := (Nat.coprime_primes hq hr).mp (Nat.squarefree_mul_iff.mp hs).1
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨q, r, hq, hr, hlt, rfl⟩
  · exact ⟨r, q, hr, hq, hlt, mul_comm _ _⟩

/-- Among one-mark survivors a second, larger divisor up to √(p+h)
detects precisely the cases that need the triple correction. -/
theorem one_mark_band_iff (hh : Even h) (hp : p ∈ regular h x)
    (hk : (marks x (p + h)).card = 1) :
    Band x (p + h) ↔ ¬IsP2 (p + h) := by
  have hn : ¬(p + h).Prime := fun ht => by
    have := prime_no_marks hp ht
    omega
  have hs := (regular_data hp).2.2.2.2
  constructor
  · rintro ⟨s, hs', hsl, hss, hd⟩ h₂
    obtain ⟨q, r, hq, hr, hlt, he⟩ := ordered_of_composite h₂ hn hs
    have hm := (semiprime_marks hh hp hq hr hlt he).2
    rw [hm] at hk
    split at hk <;> rename_i hu
    · rw [he] at hd hss
      rcases hs'.dvd_mul.mp hd with h | h
      · have := (Nat.dvd_prime hq).mp h |>.resolve_left hs'.ne_one
        subst s
        exact hsl.not_ge hu
      · have := (Nat.dvd_prime hr).mp h |>.resolve_left hs'.ne_one
        subst s
        rw [sq] at hss
        exact (Nat.mul_lt_mul_of_pos_right hlt hr.pos).not_ge hss
    · simp at hk
  · intro hn₂
    obtain ⟨q, hqset⟩ := card_eq_one.mp hk
    have hqm : q ∈ marks x (p + h) := hqset.symm ▸ mem_singleton_self _
    obtain ⟨hm, r, he⟩ := mem_filter.mp hqm
    have hq := (mem_filter.mp hm).2.1
    have hr : ¬r.Prime := fun hr => hn₂ (.inr ⟨q, r, hq, hr, he⟩)
    have hr1 : r ≠ 1 := fun he' => hn (by simpa [he, he'] using hq)
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun hz => by
      have := (regular_data hp).1.pos
      rw [hz, mul_zero] at he
      omega
    have hpos := (regular_data hp).1.pos
    have hd := Nat.minFac_dvd r
    have hd' : r.minFac ∣ p + h := hd.trans ⟨q, he.trans (mul_comm _ _)⟩
    refine ⟨_, Nat.minFac_prime hr1, lt_of_not_ge ?_, (Nat.minFac_sq_le_self hr0 hr).trans
      (Nat.le_of_dvd (by omega : 0 < p + h) ⟨q, he.trans (mul_comm _ _)⟩), hd'⟩
    intro hle
    have hmem := (mem_marks hh hp (Nat.minFac_prime hr1) hd').mpr hle
    rw [hqset, mem_singleton] at hmem
    rw [he] at hs
    exact hq.coprime_iff_not_dvd.mp (Nat.squarefree_mul_iff.mp hs).1 (hmem ▸ hd)

theorem balanced_iff (h0 : 0 < h) (hh : Even h) (hp : p ∈ regular h x) :
    p ∈ balanced h x ↔ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧
      p + h = q * r ∧ (x : ℝ) ^ ((1 : ℝ) / 3) < q := by
  constructor
  · intro hb
    obtain ⟨_, hz, hb'⟩ := mem_filter.mp hb
    obtain ⟨q, r, hq, hr, hlt, he⟩ := ordered_of_composite (unmarked_isP2 h0 hh hp hz)
      ((unmarked_band_iff hh hp hz).mp hb') (regular_data hp).2.2.2.2
    refine ⟨q, r, hq, hr, hlt, he, lt_of_not_ge fun hu => ?_⟩
    rw [(semiprime_marks hh hp hq hr hlt he).2, if_pos hu, card_singleton] at hz
    contradiction
  · rintro ⟨q, r, hq, hr, hlt, he, hu⟩
    refine mem_filter.mpr ⟨hp, ?_, q, hq, hu, ?_, ⟨r, he⟩⟩
    · rw [(semiprime_marks hh hp hq hr hlt he).2, if_neg hu.not_ge, card_empty]
    · rw [sq, he]
      exact Nat.mul_le_mul_left q hlt.le

theorem light_iff (hh : Even h) (hp : p ∈ regular h x) :
    p ∈ light h x ↔ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧
      p + h = q * r ∧ q ∈ midPrimes x := by
  constructor
  · intro hl
    obtain ⟨_, hk, hb⟩ := mem_filter.mp hl
    have h₂ := not_not.mp (mt (one_mark_band_iff hh hp hk).mpr hb)
    have hn : ¬(p + h).Prime := fun ht => by
      have := prime_no_marks hp ht
      omega
    obtain ⟨q, r, hq, hr, hlt, he⟩ := ordered_of_composite h₂ hn (regular_data hp).2.2.2.2
    have hm := (semiprime_marks hh hp hq hr hlt he).2
    rw [hm] at hk
    split at hk <;> rename_i hu
    · have hqm := (mem_marks hh hp hq ⟨r, he⟩).mpr hu
      exact ⟨q, r, hq, hr, hlt, he, (mem_filter.mp hqm).1⟩
    · simp at hk
  · rintro ⟨q, r, hq, hr, hlt, he, hm⟩
    have hk : (marks x (p + h)).card = 1 := by
      rw [(semiprime_marks hh hp hq hr hlt he).2, if_pos (mem_filter.mp hm).2.2.2, card_singleton]
    exact mem_filter.mpr ⟨hp, hk, fun hb =>
      (one_mark_band_iff hh hp hk).mp hb (.inr ⟨q, r, hq, hr, he⟩)⟩

end
end ChenPairs.Sieve
