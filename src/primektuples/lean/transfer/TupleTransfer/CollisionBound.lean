import TupleTransfer.CleanPairs
import TupleTransfer.CollisionLog

/-!
# An unconditional bound for survival from first-hit coincidences

Only pairs with disjoint prime factors after stripping the hit enter
the main sum. The cost of all excluded partners, including each start
paired with itself, telescopes using the reciprocal population.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

def population (H : Finset ℕ) (x : ℕ) (B : ℝ) (i : ℕ) := alive H x i + B

def contribution (H : Finset ℕ) (x : ℕ) (B : ℝ) (i : ℕ) :=
  (trial i:ℝ) * clean H x i B / (population H x B i * population H x B (i+1))

def energy (H : Finset ℕ) (x u y : ℕ) (B : ℝ) :=
  ∑ i ∈ stages u y, contribution H x B i

theorem pop_pos (H : Finset ℕ) (x i : ℕ) (hp : 0 < B) : 0 < population H x B i :=
  add_pos_of_nonneg_of_pos (alive_nn _ _ _) hp

theorem energy_nn (H : Finset ℕ) (x u y : ℕ) (hp : 0 < B) : 0 ≤ energy H x u y B :=
  sum_nonneg fun i _ => div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (clean_nn _ _ _ _))
    (mul_pos (pop_pos H x i hp) (pop_pos H x (i+1) hp)).le

theorem jump_cost (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hp : 0 < B) (hb : ((x:ℝ)+1)/u ≤ B) :
    let V := population H x B
    (log (V i) - log (V (i+1)))^2 ≤ freq H i *
      (contribution H x B i + overhead H x u * B * (1/V (i+1) - 1/V i)) := by
  let V := population H x B
  have ha : 0 < V i := pop_pos _ _ _ hp
  have hr : 0 < V (i+1) := pop_pos _ _ _ hp
  have ht : V (i+1) ≤ V i := add_le_add_right (alive_anti H x (Nat.le_succ i)) _
  have he : V i - V (i+1) = deleted H x i := by
    unfold V population deleted
    ring
  have hd : 1/V (i+1) - 1/V i = deleted H x i / (V i * V (i+1)) := by
    rw [← he]
    rw [div_sub_div _ _ hr.ne' ha.ne',one_mul,mul_one,mul_comm (V (i+1))]
  have hc : deleted H x i ^ 2 ≤ freq H i *
      ((trial i:ℝ) * clean H x i B + overhead H x u * B * deleted H x i) := by
    refine (hit_cauchy (s.start.trans (s.primes hi).1) x).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (clean_bound s hi hu hb) (freq_nn _ _)))
    rw [s.frequency hi,← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (prm_pos _).ne')]
  refine (log_jump hr ht).trans ?_
  rw [he,hd,contribution,← mul_div_assoc,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hc (mul_pos ha hr).le

theorem log_bound (s : Segment H x u y K) (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) :
    (log (roughCount H u x + B) - log (roughCount H y x + B))^2 ≤
      (log (rho H u) - log (rho H y)) * (energy H x u y B + overhead H x u) := by
  have hu' : 0 < u := by omega
  have hp := lt_of_lt_of_le (by positivity : 0 < ((x:ℝ)+1)/u) hb
  let V := population H x B
  have hg := weighted_sq (v := fun i => log (V i) - log (V (i+1)))
    (f := freq H) (w := fun i =>
      contribution H x B i + overhead H x u * B * (1/V (i+1) - 1/V i))
    (I := stages u y) (fun _ hi => s.freq_pos hi) (fun _ hi => jump_cost s hi hu hp hb)
  have ho := cutoff_mono s.order
  rw [sum_add_distrib,← mul_sum,stages,Depth.telescope (fun i => log (V i)) ho,
    sum_Ico_sub (fun i => 1/V i) ho] at hg
  have hs : B * (1/V (Depth.cutoff y) - 1/V (Depth.cutoff u)) ≤ 1 := by
    have hh := pop_pos H x (Depth.cutoff y) hp
    refine (mul_le_mul_of_nonneg_left (sub_le_self _
      (one_div_nonneg.mpr (pop_pos H x (Depth.cutoff u) hp).le)) hp.le).trans ?_
    rw [mul_one_div]
    exact (div_le_one hh).mpr (le_add_of_nonneg_left (alive_nn _ _ _))
  have hl := mul_le_mul_of_nonneg_left hs (overhead_nn H x hu)
  rw [mul_one,← mul_assoc] at hl
  have hx : V (Depth.cutoff u) = roughCount H u x + B := by rw [← alive_cut H x u]; rfl
  have hy : V (Depth.cutoff y) = roughCount H y x + B := by rw [← alive_cut H x y]; rfl
  rw [hx,hy] at hg hl
  refine hg.trans (le_trans ?_ (mul_le_mul_of_nonneg_right s.total_freq
    (add_nonneg (energy_nn _ _ _ _ hp) (overhead_nn H x hu))))
  exact mul_le_mul_of_nonneg_left (add_le_add_left hl _) (sum_nonneg fun i _ => freq_nn H i)

end
end TupleTransfer.Lower.Collision
