import TupleTransfer.CollisionPairs

/-!
# Switching from a deleted partner to a surviving partner

Hold the first deleted start fixed. The second start is required
to be far away and have no common prime with the first tuple.
In particular it must survive p. For two deleted starts the common
factor p is instead removed before testing coprimality.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

open scoped Classical

def coprimeTuples (H : Finset ℕ) (n m : ℕ) : Prop :=
  ∀ g ∈ H, ∀ t ∈ H, (n+g).Coprime (m+t)

def replacements (H : Finset ℕ) (x i n : ℕ) (B : ℝ) :=
  (sifted H (prm i) x).filter (fun m => ⌊B⌋₊ < m ∧
    (m + ⌊B⌋₊ < n ∨ n + ⌊B⌋₊ < m) ∧ coprimeTuples H n m)

theorem replacement_survives (hh : h ∈ H) (hn : n ∈ hits H x i h)
    (hm : m ∈ replacements H x i n B) : m ∈ sifted H (trial i) x := by
  obtain ⟨hm,_,_,hc⟩ := mem_filter.mp hm
  refine survives.mpr ⟨hm,fun t ht hd => ?_⟩
  have he := hc h hh t ht
  have hv := Nat.dvd_gcd (mem_hits.mp hn).2.2 hd
  rw [he.gcd_eq_one] at hv
  exact (prm_succ_prime i).one_lt.ne' (Nat.dvd_one.mp hv)

def mixedAt (H : Finset ℕ) (x i h : ℕ) (B : ℝ) : ℝ :=
  ∑ n ∈ bulk H x i h B, ((replacements H x i n B).card:ℝ)

theorem mixed_nn (H : Finset ℕ) (x i h : ℕ) (B : ℝ) : 0 ≤ mixedAt H x i h B :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem mixed_le (hh : h ∈ H) (x i : ℕ) (B : ℝ) :
    mixedAt H x i h B ≤ (hits H x i h).card * alive H x (i+1) := by
  have he (n : ℕ) (hn : n ∈ bulk H x i h B) :
      ((replacements H x i n B).card:ℝ) ≤ alive H x (i+1) :=
    Nat.cast_le.mpr (card_le_card fun _ hm => replacement_survives hh (mem_filter.mp hn).1 hm)
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (alive_nn _ _ _)

def rowRatio (H : Finset ℕ) (x i h : ℕ) (B : ℝ) :=
  cleanAt H x i h B / (mixedAt H x i h B + B * (hits H x i h).card)

def exchange (H : Finset ℕ) (x i : ℕ) (B : ℝ) := ∑ h ∈ H, rowRatio H x i h B

def exchangeSum (H : Finset ℕ) (x u y : ℕ) (B : ℝ) :=
  ∑ i ∈ stages u y, exchange H x i B

theorem row_nn (H : Finset ℕ) (x i h : ℕ) (hb : 0 < B) :
    0 ≤ rowRatio H x i h B :=
  div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (add_nonneg (mixed_nn _ _ _ _ _) (mul_nonneg hb.le (Nat.cast_nonneg _)))

theorem exchange_nn (H : Finset ℕ) (x i : ℕ) (hb : 0 < B) :
    0 ≤ exchange H x i B := sum_nonneg fun _ _ => row_nn H x i _ hb

theorem row_step (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hp : 0 < B) (hb : ((x:ℝ)+1)/u ≤ B) (hh : h ∈ H) :
    ((hits H x i h).card:ℝ) ≤ rowRatio H x i h B * population H x B (i+1) +
      overhead H x u * B / trial i := by
  have hr := pop_pos H x (i+1) hp
  have ht : 0 < (trial i:ℝ) := Nat.cast_pos.mpr (prm_pos _)
  let D := ((hits H x i h).card:ℝ)
  change D ≤ _
  rcases (show 0 ≤ D from Nat.cast_nonneg _).eq_or_lt with hz | hd
  · exact hz.ge.trans (add_nonneg (mul_nonneg (row_nn _ _ _ _ hp) hr.le)
      (div_nonneg (mul_nonneg (overhead_nn H x hu) hp.le) ht.le))
  have hg := add_pos_of_nonneg_of_pos (mixed_nn H x i h B) (mul_pos hp hd)
  have hc : cleanAt H x i h B ≤ rowRatio H x i h B * (D * population H x B (i+1)) := by
    conv_lhs => rw [← div_mul_cancel₀ (cleanAt H x i h B) hg.ne']
    refine mul_le_mul_of_nonneg_left ?_ (row_nn H x i h hp)
    rw [population,mul_add,mul_comm D B]
    exact add_le_add_right (mixed_le hh x i B) _
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul,div_mul_cancel₀ _ ht.ne']
  apply le_of_mul_le_mul_right _ hd
  have hv := clean_bound_at s hi hu hb hh
  unfold D at *
  linarith only [hv,mul_le_mul_of_nonneg_left hc ht.le]

theorem exchange_step (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hp : 0 < B) (hb : ((x:ℝ)+1)/u ≤ B) :
    deleted H x i ≤ exchange H x i B * population H x B (i+1) +
      overhead H x u * B * freq H i := by
  have hh := sum_le_sum (s := H) fun _ hh => row_step s hi hu hp hb hh
  rw [hits_total (s.start.trans (s.primes hi).1) x,sum_add_distrib,← sum_mul,
    sum_const,nsmul_eq_mul] at hh
  rw [s.frequency hi,exchange]
  exact hh.trans_eq (by unfold trial; ring)

end
end TupleTransfer.Lower.Collision
