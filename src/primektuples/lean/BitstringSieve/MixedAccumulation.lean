import BitstringSieve.MixedShortShifts

/-!
Prime-by-prime changes in covariance. We index successive partitions
by natural numbers and distinguish each measured change from the
model change. See ACCUMULATION.md for the analytic inputs.
-/
open Finset Filter
open scoped Topology
namespace BitstringSieve.Mixed.Accumulation
open ShortShifts
noncomputable section

abbrev Cells := Finset (Finset ℕ)

/-- Whole-sample covariance after the i-th refinement. -/
def total (C : ℕ → Cells) (F G : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ s ∈ C i, cov s F G

/-- Sum of increments. Starting index i, number of steps n. -/
def accumulated (v : ℕ → ℝ) (i n : ℕ) : ℝ :=
  ∑ j ∈ range n, (v (i+j+1) - v (i+j))

theorem telescope (v : ℕ → ℝ) (i n : ℕ) :
    accumulated v i n = v (i+n) - v i := by
  unfold accumulated
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.add_succ, Nat.succ_eq_add_one]
    ring

/-- For successive partitions only the two endpoints are needed.
Changing interval boundaries in between is harmless. -/
theorem between (C : ℕ → Cells) (F G : ℕ → ℝ) (i n : ℕ)
    (hi : (C i : Set (Finset ℕ)).PairwiseDisjoint id)
    (hj : (C (i+n) : Set (Finset ℕ)).PairwiseDisjoint id)
    (hu : (C i).biUnion id = (C (i+n)).biUnion id) :
    accumulated (total C F G) i n =
      baseline (C i) F G - baseline (C (i+n)) F G := by
  rw [telescope]
  exact cov_sub_cov _ _ _ _ hi hj hu

/-- The measured sum differs from the predicted change by at most
the two endpoint errors, independently of the number of primes. -/
theorem endpoint_bound (C : ℕ → Cells) (F G : ℕ → ℝ) (i n : ℕ)
    (hi : (C i : Set (Finset ℕ)).PairwiseDisjoint id)
    (hj : (C (i+n) : Set (Finset ℕ)).PairwiseDisjoint id)
    (hu : (C i).biUnion id = (C (i+n)).biUnion id) (u v : ℝ) :
    |accumulated (total C F G) i n - (u-v)| ≤
      |baseline (C i) F G - u| + |baseline (C (i+n)) F G - v| := by
  rw [between C F G i n hi hj hu, sub_sub_sub_comm]
  exact abs_sub _ _

/-- The modeled prime contributions telescope, including the
corrections for the smaller blocks whose base has just been added. -/
theorem sum_model (w b u p : ℕ → ℝ) (i n : ℕ)
    (hp : ∀ j, 2 < p j)
    (hw : ∀ j, w (j+1) = w j * (1 - 1 / (p j-1)^2))
    (hb : ∀ j, b (j+1) = b j + u j / (p j-2)) :
    (∑ j ∈ range n, w (i+j) / (p (i+j)-1)^2 *
      (b (i+j) - p (i+j) * u (i+j))) =
        w i * b i - w (i+n) * b (i+n) := by
  have he : ∀ k, w k / (p k-1)^2 * (b k - p k * u k) =
      -(w (k+1) * b (k+1)) - -(w k * b k) := by
    intro k
    rw [hw, hb, ← prime_step (p k) (w k) (b k) (u k) (hp k)]
    ring
  simp_rw [he]
  have ht := telescope (fun k => -(w k * b k)) i n
  unfold accumulated at ht
  rw [ht]
  ring

theorem singletons (S : Cells) (F G : ℕ → ℝ)
    (hs : ∀ s ∈ S, ∃ b, s = {b}) :
    ∑ s ∈ S, cov s F G = 0 := by
  refine sum_eq_zero fun s h => ?_
  obtain ⟨b, rfl⟩ := hs s h
  simp [cov, avg]

/-- At the singleton endpoint, the remaining increments sum to
the current baseline minus the actual fixed-gap count. -/
theorem terminal (C : ℕ → Cells) (F G : ℕ → ℝ) (i n : ℕ)
    (hi : (C i : Set (Finset ℕ)).PairwiseDisjoint id)
    (hs : ∀ s ∈ C (i+n), ∃ b, s = {b}) :
    accumulated (total C F G) i n =
      baseline (C i) F G - ∑ b ∈ (C i).biUnion id, F b * G b := by
  rw [telescope, decompose (C i) F G hi]
  unfold total
  rw [singletons _ _ _ hs]
  ring

/-- The hypotheses allow a moving starting index and a moving
singleton endpoint. Only the baseline limit is analytic. -/
theorem tail_iff (C : ℕ → ℕ → Cells) (F G : ℕ → ℕ → ℝ)
    (i n : ℕ → ℕ) (Z : ℕ → ℝ) {c : ℝ}
    (hi : ∀ k, (C k (i k) : Set (Finset ℕ)).PairwiseDisjoint id)
    (hs : ∀ k, ∀ s ∈ C k (i k + n k), ∃ b, s = {b})
    (hb : Tendsto (fun k => baseline (C k (i k)) (F k) (G k) / Z k) atTop (𝓝 c)) :
    Tendsto (fun k => (∑ b ∈ (C k (i k)).biUnion id, F k b * G k b) / Z k)
        atTop (𝓝 c) ↔
      Tendsto (fun k => accumulated (total (C k) (F k) (G k)) (i k) (n k) / Z k)
        atTop (𝓝 0) := by
  simp_rw [fun k => terminal (C k) (F k) (G k) (i k) (n k) (hi k) (hs k), sub_div]
  constructor
  · intro h
    simpa using hb.sub h
  · intro h
    simpa using hb.sub h

/-- A comparison computed from actual counts in coarser groups, with
an assigned density factor h for each group. At the endpoint this
uses the gcd with the last primorial and h = W / (X * φ(W/g)). -/
def grouped (S : Cells) (F G : ℕ → ℝ) (h : Finset ℕ → ℝ) : ℝ :=
  ∑ s ∈ S, h s * (∑ b ∈ s, F b) * ∑ b ∈ s, G b

/-- The arithmetic comparison uses a prescribed group size, whereas
the empirical projection uses its actual size. This correction cannot
simply be omitted on a truncated interval. -/
theorem grouped_error (S : Cells) (F G : ℕ → ℝ) (h : Finset ℕ → ℝ)
    (hd : (S : Set (Finset ℕ)).PairwiseDisjoint id) :
    (∑ b ∈ S.biUnion id, F b * G b) - grouped S F G h =
      ∑ s ∈ S, (cov s F G + (1 - h s * s.card) *
        (s.card * avg s F * avg s G)) := by
  rw [decompose S F G hd, baseline, grouped, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← card_avg s F, ← card_avg s G]
  ring

/-- A small number of atypical characters can be kept in the
expansion. This is the finite bound used with a uniform estimate
on a block of Jacobi sums and two bounds on coefficient mass. -/
theorem character_block {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (J : ι → κ → ℂ) (B : ℝ)
    (hj : ∀ i ∈ I, ∀ k ∈ K, ‖J i k‖ ≤ B) :
    ‖∑ i ∈ I, ∑ k ∈ K, a i * b k * J i k‖ ≤
      (∑ i ∈ I, ‖a i‖) * (∑ k ∈ K, ‖b k‖) * B := by
  rw [sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hj i hi k hk) (by positivity)

end
end BitstringSieve.Mixed.Accumulation
