import Multisets.GcdSums
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.NormNum

/-!
# Counting qualifying pairs and their distribution

We first mark upper twin primes, then allow arbitrary sets of primes. In a product with the mandatory row prime
removed, a mark is counted once if it occurs at all. We add the marks one
at a time and split the products according to divisibility by the new mark.
-/

namespace Multisets

variable {r k t j : ℕ} {s : Finset ℕ}

private theorem divisible_card (ht : t ∈ twinEnds r) (k : ℕ) :
    ((cell r (k+2)).filter (fun n => t ∣ n / rowPrime r)).card =
      (cell r (k+1)).card := by
  obtain ⟨hp, _, hle⟩ := mem_twinEnds.mp ht
  have he : (cell r (k+2)).filter (fun n => t ∣ n / rowPrime r) =
      (cell r (k+1)).image (t * ·) := by
    ext x
    simp only [Finset.mem_filter, mem_cell, cell_factor_iff hp hle, Finset.mem_image]
    simp only [eq_comm]
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hp.pos h)]

/-- Count by upper prime instead of by sum. Each contributes the size of
the preceding cell. -/
theorem gcdCount_total (r k : ℕ) :
    ∑ n ∈ cell r (k+2), gcdCount r (k+2) n =
      twinCount (rowPrime r) * (cell r (k+1)).card := by
  calc
    _ = ∑ n ∈ cell r (k+2), ∑ t ∈ twinEnds r,
          if t ∣ n / rowPrime r then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [gcdCount_eq_hits (mem_cell.mp hn), Finset.sum_boole]
        rfl
    _ = ∑ _t ∈ twinEnds r, (cell r (k+1)).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.sum_boole, divisible_card ht]
        rfl
    _ = _ := by simp

/-- Average number of pairs per entry whose gcd lies immediately to the left. -/
noncomputable def gcdMean (r k : ℕ) : ℝ :=
  (↑(∑ n ∈ cell r k, gcdCount r k n) : ℝ) / (cell r k).card

/-- Property 2. The mean is T times (k-1)/(r+k-2). -/
theorem gcdMean_eq (hr : 1 ≤ r) (hk : 2 ≤ k) :
    gcdMean r k = (twinCount (rowPrime r) : ℝ) * ↑(k-1 : ℕ) / ↑(r+k-2 : ℕ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k-2, by omega⟩
  have hc : 0 < (cell r (m+2)).card := by
    rw [cell_card hr (by omega)]
    exact Nat.choose_pos (by omega)
  rw [gcdMean, gcdCount_total]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hc.ne')
    (Nat.cast_ne_zero.mpr (by omega))).mpr
  rw [cell_card hr (by omega), cell_card hr (by omega),
    show r + (m+1) - 2 = r - 1 + m by omega,
    show r + (m+2) - 2 = r - 1 + m + 1 by omega,
    show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega]
  have he : (r-1+m+1) * (r-1+m).choose m = (r-1+m+1).choose (m+1) * (m+1) :=
    Nat.succ_mul_choose_eq _ _
  exact_mod_cast (by
    rw [mul_assoc, mul_assoc, mul_comm _ (r-1+m+1), he, mul_comm _ (m+1)]
    : twinCount (rowPrime r) * (r-1+m).choose m * (r-1+m+1) =
      twinCount (rowPrime r) * (m+1) * (r-1+m+1).choose (m+1))

/-- Available primes, including the row prime itself. -/
noncomputable def rowPrimes (r : ℕ) :=
  (Finset.range (rowPrime r + 1)).filter Nat.Prime

theorem mem_rowPrimes : t ∈ rowPrimes r ↔ t.Prime ∧ t ≤ rowPrime r := by
  simp [rowPrimes, Nat.lt_succ_iff, and_comm]

theorem twinEnds_subset (r : ℕ) : twinEnds r ⊆ rowPrimes r := by
  intro t ht
  obtain ⟨hp, _, hle⟩ := mem_twinEnds.mp ht
  exact mem_rowPrimes.mpr ⟨hp, hle⟩

/-- The layer with j marks, in column k+1 (there are k free factors). -/
private noncomputable def layer (r k : ℕ) (s : Finset ℕ) (j : ℕ) :=
  (cell r (k+1)).filter (fun n => hits r s n = j)

private theorem hits_mul {g : ℕ} (hg : InCell r (k+1) g) (ht : t.Prime)
    (hs : s ⊆ rowPrimes r) (hnot : t ∉ s) : hits r s (t*g) = hits r s g := by
  obtain ⟨hp, y, _, rfl⟩ := cell_product.mp hg
  unfold hits
  rw [mul_left_comm t]
  simp only [Nat.mul_div_cancel_left _ hp.pos]
  congr 1
  ext q
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right (fun hq => ?_)
  have hqp := (mem_rowPrimes.mp (hs hq)).1
  have hne : q ≠ t := fun h => hnot (h ▸ hq)
  rw [hqp.dvd_mul, Nat.prime_dvd_prime_iff_eq hqp ht, or_iff_right hne]

private theorem layer_divisible (hs : s ⊆ rowPrimes r) (ht : t ∈ rowPrimes r)
    (hnot : t ∉ s) (k j : ℕ) :
    ((layer r (k+1) s j).filter (fun n => t ∣ n / rowPrime r)).card =
      (layer r k s j).card := by
  obtain ⟨hp, hle⟩ := mem_rowPrimes.mp ht
  symm
  refine Finset.card_bij (fun g _ => t*g) ?_ (fun _ _ _ _ he => Nat.mul_left_cancel hp.pos he) ?_
  · intro g hg
    obtain ⟨hc, hj⟩ := Finset.mem_filter.mp hg
    have hm := mem_cell.mp hc
    obtain ⟨hn, hd⟩ := (cell_factor_iff hp hle).mpr ⟨g, hm, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_cell.mpr hn,
      (hits_mul hm hp hs hnot).trans hj⟩, hd⟩
  · intro n hn
    obtain ⟨hl, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hc, hj⟩ := Finset.mem_filter.mp hl
    obtain ⟨g, hg, rfl⟩ := (cell_factor_iff hp hle).mp ⟨mem_cell.mp hc, hd⟩
    exact ⟨g, Finset.mem_filter.mpr ⟨mem_cell.mpr hg, (hits_mul hg hp hs hnot).symm.trans hj⟩, rfl⟩

private theorem hits_insert (hnot : t ∉ s) (r n : ℕ) :
    hits r (insert t s) n =
      hits r s n + if t ∣ n / rowPrime r then 1 else 0 := by
  unfold hits
  rw [Finset.filter_insert]
  split <;> simp [hnot]

/-- On adding a mark, divisibility raises the old count by one. Products
divisible by t are counted in the preceding column after dividing by t. -/
private theorem layer_step (hs : s ⊆ rowPrimes r) (ht : t ∈ rowPrimes r)
    (hnot : t ∉ s) (k j : ℕ) :
    (layer r (k+1) (insert t s) j).card + (layer r k s j).card =
      (layer r (k+1) s j).card + if j = 0 then 0 else (layer r k s (j-1)).card := by
  let d := fun n : ℕ => t ∣ n / rowPrime r
  let old := layer r (k+1) s j
  let new := layer r (k+1) (insert t s) j
  have hold := Finset.filter_card_add_filter_neg_card_eq_card (s := old) d
  have hnew := Finset.filter_card_add_filter_neg_card_eq_card (s := new) d
  have hmiss : new.filter (fun n => ¬d n) = old.filter (fun n => ¬d n) := by
    ext x
    simp only [new, old, layer, Finset.mem_filter, hits_insert hnot, d]
    by_cases hd : t ∣ x / rowPrime r <;> simp [hd]
  have hhit : (new.filter d).card =
      if j = 0 then 0 else (layer r k s (j-1)).card := by
    cases j with
    | zero =>
      have he : new.filter d = ∅ := by
        ext x
        simp only [new, layer, Finset.mem_filter, hits_insert hnot, d]
        by_cases hd : t ∣ x / rowPrime r <;> simp [hd]
      simp [he]
    | succ i =>
      have he : new.filter d = (layer r (k+1) s i).filter d := by
        ext x
        simp only [new, layer, Finset.mem_filter, hits_insert hnot, d]
        by_cases hd : t ∣ x / rowPrime r <;> simp [hd]
      rw [he, layer_divisible hs ht hnot]
      simp
  rw [hmiss, hhit] at hnew
  have hprev : (old.filter d).card = (layer r k s j).card := layer_divisible hs ht hnot k j
  change new.card + _ = old.card + _
  omega

private theorem layer_zero (hr : 1 ≤ r) (hs : s ⊆ rowPrimes r) (j : ℕ) :
    (layer r 0 s j).card = if j = 0 then 1 else 0 := by
  have hc : cell r 1 = {rowPrime r} := by
    ext n
    simp [mem_cell, inCell_iff, rowPrime_prime hr]
  have h0 : hits r s (rowPrime r) = 0 := by
    have he : s.filter (fun t => t ∣ rowPrime r / rowPrime r) = ∅ := by
      ext t
      simp [Nat.div_self (rowPrime_prime hr).pos]
      intro h
      exact (mem_rowPrimes.mp (hs h)).1.ne_one
    exact Finset.card_eq_zero.mpr he
  by_cases hj : j = 0
  · simp [layer, hc, Finset.filter_singleton, h0, hj]
  · simp [layer, hc, Finset.filter_singleton, h0, Ne.symm hj, hj]

/-- Use the complementary lower index in the second binomial so that
j > k automatically gives zero without truncated subtraction. -/
private theorem layer_card (hr : 1 ≤ r) (hs : s ⊆ rowPrimes r) (hsize : s.card ≤ r-1) (k j : ℕ) :
    (layer r k s j).card =
      s.card.choose j * (r-1-s.card+k).choose (r-1-s.card+j) := by
  induction s using Finset.induction_on generalizing k j with
  | empty =>
    cases j with
    | zero =>
      have he : layer r k ∅ 0 = cell r (k+1) := by ext; simp [layer, hits]
      rw [he, cell_card hr (by omega), show r+(k+1)-2 = r-1+k by omega]
      simp [Nat.choose_symm_add (a := r-1) (b := k)]
    | succ j =>
      have he : layer r k ∅ (j+1) = ∅ := by ext; simp [layer, hits]
      simp [he]
  | @insert t s hnot ih =>
    obtain ⟨ht, hs'⟩ := Finset.insert_subset_iff.mp hs
    rw [Finset.card_insert_of_not_mem hnot] at hsize
    have hle : s.card ≤ r-1 := by omega
    let d := r-1-(s.card+1)
    have hd : r-1-s.card = d+1 := by unfold d; omega
    rw [Finset.card_insert_of_not_mem hnot]
    cases k with
    | zero =>
      rw [layer_zero hr hs]
      cases j with
      | zero => simp
      | succ j => rw [Nat.choose_eq_zero_of_lt (by omega : r-1-(s.card+1)+0 <
                      r-1-(s.card+1)+(j+1))]; simp
    | succ k =>
      have h := layer_step hs' ht hnot k j
      rw [ih hs' hle k j, ih hs' hle (k+1) j, ih hs' hle k (j-1), hd] at h
      change _ = (s.card+1).choose j * (d+(k+1)).choose (d+j)
      rw [show d+1+k = d+k+1 by omega, show d+1+(k+1) = d+(k+1)+1 by omega,
        show d+1+j = d+j+1 by omega, Nat.choose_succ_succ (d+(k+1)) (d+j),
        mul_add] at h
      cases j with
      | zero =>
        simp only [Nat.choose_zero_right, if_true, one_mul, Nat.add_zero, Nat.succ_eq_add_one, ← Nat.add_assoc] at h ⊢
        omega
      | succ j =>
        rw [if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one,
          show d+1+j = d+(j+1) by omega] at h
        rw [Nat.choose_succ_succ s.card j, add_mul]
        simp only [Nat.succ_eq_add_one, ← Nat.add_assoc] at h ⊢
        omega

/-- Marking all primes strictly below the row prime gives a square of
a binomial coefficient on the diagonal. Repeated factors count only once. -/
theorem diagonal_layer (hr : 1 ≤ r) (hs : s ⊆ rowPrimes r) (hsize : s.card = r-1) (j : ℕ) :
    ((cell r r).filter (fun n => hits r s n = j)).card = ((r-1).choose j)^2 := by
  have h := layer_card hr hs hsize.le (r-1) j
  unfold layer at h
  rw [Nat.sub_add_cancel hr, hsize, Nat.sub_self, zero_add, zero_add] at h
  exact h.trans (sq _).symm

/-- Number of entries in one cell having exactly j qualifying pairs. -/
noncomputable def frequency (r k j : ℕ) : ℕ :=
  ((cell r k).filter (fun n => gcdCount r k n = j)).card

/-- Full distribution. The second binomial is written with its complementary
index. This version also handles all impossible j. -/
theorem frequency_eq (hr : 1 ≤ r) (hk : 2 ≤ k) (j : ℕ) :
    let T := twinCount (rowPrime r)
    frequency r k j = T.choose j * (r-1-T+(k-1)).choose (r-1-T+j) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  have he : frequency r (m+2) j = (layer r (m+1) (twinEnds r) j).card := by
    unfold frequency layer
    congr 1
    apply Finset.filter_congr
    intro x hx
    rw [gcdCount_eq_hits (mem_cell.mp hx)]
  rw [he, layer_card hr (twinEnds_subset r) (by rw [card_twinEnds]; exact twinCount_le hr),
    card_twinEnds]
  rfl

/-- The usual binomial expression when j does not exceed the number of free factors. -/
theorem frequency_choose (hr : 1 ≤ r) (hk : 2 ≤ k) (hj : j ≤ k-1) :
    let T := twinCount (rowPrime r)
    frequency r k j = T.choose j * (r+k-2-T).choose (k-1-j) := by
  have ht := twinCount_le hr
  rw [frequency_eq hr hk]
  dsimp only
  rw [show r+k-2-twinCount (rowPrime r) = r-1-twinCount (rowPrime r)+(k-1) by omega,
    ← Nat.choose_symm (show k-1-j ≤ r-1-twinCount (rowPrime r)+(k-1) by omega),
    show r-1-twinCount (rowPrime r)+(k-1)-(k-1-j) = r-1-twinCount (rowPrime r)+j by omega]

/-- Property 3. On the diagonal the frequencies read the same in both directions. -/
theorem diagonal_symmetry (hr : 2 ≤ r) (hj : j ≤ twinCount (rowPrime r)) :
    frequency r r j = frequency r r (twinCount (rowPrime r) - j) := by
  have ht := twinCount_le (by omega : 1 ≤ r)
  rw [frequency_eq (by omega) hr, frequency_eq (by omega) hr]
  rw [Nat.choose_symm hj]
  congr 1
  let T := twinCount (rowPrime r)
  have he : r-1-T+(r-1) - (r-1-T+j) = r-1-T+(T-j) := by unfold T; omega
  exact he ▸ (Nat.choose_symm (show r-1-T+j ≤ r-1-T+(r-1) by unfold T; omega)).symm

theorem diagonal_mean (hr : 2 ≤ r) :
    gcdMean r r = (twinCount (rowPrime r) : ℝ) / 2 := by
  rw [gcdMean_eq (by omega) hr]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)).mpr
  rw [show r+r-2 = (r-1)*2 by omega, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]

/-- The diagonal means are unbounded exactly when there are infinitely many twins. -/
theorem infinite_twins_iff_mean :
    (setOf TwinStart).Infinite ↔ ∀ B : ℝ, ∃ r, 2 ≤ r ∧ B < gcdMean r r := by
  rw [infinite_twins_iff]
  constructor
  · intro h B
    obtain ⟨N, hN⟩ := exists_nat_gt (B * 2)
    obtain ⟨r, hr, hlt⟩ := h N
    rw [column_two_count hr] at hlt
    have := twinCount_le hr
    have hr2 : 2 ≤ r := by omega
    refine ⟨r, hr2, ?_⟩
    rw [diagonal_mean hr2, lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact hN.trans (Nat.cast_lt.mpr hlt)
  · intro h N
    obtain ⟨r, hr, hlt⟩ := h ((N:ℝ)/2)
    rw [diagonal_mean hr, div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)] at hlt
    exact ⟨r, by omega, by rw [column_two_count (by omega)]; exact Nat.cast_lt.mp hlt⟩

end Multisets
