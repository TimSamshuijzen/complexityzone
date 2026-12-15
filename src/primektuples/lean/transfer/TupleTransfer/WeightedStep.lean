import TupleTransfer.HighLevels

/-!
# Logarithmic loss at a floor, paid from survivor-weighted exceptions

A prime can contribute to the clipped logarithmic loss only if its
pre-deletion count exceeds the floor. When the floor is at least twice
the largest jump, at least half the floor is still present afterwards.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}

def relativeBill (a r f A : ℝ) :=
  if a-r ≤ A*f*r then (a-r)/r else 0

def tailBill (a r f A : ℝ) :=
  if (1+A*f)*r < a then f*r else 0

theorem relative_nn {a r : ℝ} (hr : 0 ≤ r) (ha : r ≤ a) (f A : ℝ) :
    0 ≤ relativeBill a r f A := by
  unfold relativeBill
  split
  · exact div_nonneg (sub_nonneg.mpr ha) hr
  exact le_rfl

theorem relative_spec {a r f : ℝ} (hr : 0 ≤ r) (hf : 0 ≤ f) (hA : 0 < A) :
    relativeBill a r f A ≤ A*f ∧
    (relativeBill a r f A = 0 ∨ relativeBill a r f A = (a-r)/r) := by
  have hn := mul_nonneg hA.le hf
  unfold relativeBill
  split
  · rename_i h
    refine ⟨?_,Or.inr rfl⟩
    rcases hr.eq_or_lt with he | hp
    · rwa [← he,div_zero]
    exact (div_le_iff₀ hp).mpr h
  exact ⟨hn,Or.inl rfl⟩

def ordinary (H : Finset ℕ) (x : ℕ) (A : ℝ) (i : ℕ) :=
  relativeBill (alive H x i) (alive H x (i+1)) (freq H i) A

def ordinarySum (H : Finset ℕ) (x u y : ℕ) (A : ℝ) :=
  ∑ i ∈ stages u y, ordinary H x A i

def tailRatio (H : Finset ℕ) (x u y : ℕ) (A : ℝ) :=
  H.card * weightedMass H x u y A / expectedStarts H x u

theorem ordinary_nn (H : Finset ℕ) (x i : ℕ) (A : ℝ) :
    0 ≤ ordinary H x A i :=
  relative_nn (alive_nn H x (i+1)) (alive_anti H x (Nat.le_succ i)) _ _

theorem ordinarySum_nn (H : Finset ℕ) (x u y : ℕ) (A : ℝ) :
    0 ≤ ordinarySum H x u y A :=
  sum_nonneg (fun _ _ => ordinary_nn _ _ _ _)

theorem log_floor_le {a r : ℝ} (hb : 0 < B) (h : r ≤ a) :
    log (max a B) - log (max r B) ≤ (a-r) / max r B := by
  have hp := hb.trans_le (le_max_right r B)
  rw [← log_div (hb.trans_le (le_max_right a B)).ne' hp.ne']
  refine (log_le_sub_one_of_pos
    (div_pos (hb.trans_le (le_max_right a B)) hp)).trans ?_
  rw [sub_le_iff_le_add, ← div_self hp.ne', ← add_div, div_le_div_iff_of_pos_right hp]
  exact max_le (by linarith [le_max_left r B]) (by linarith [le_max_right r B])

theorem scalar_step {a r f C : ℝ} (hr : 0 ≤ r) (ha : r ≤ a) (hf : 0 ≤ f)
    (hc : 0 ≤ C) (hd : a-r ≤ C*f) (hb : 0 < B) (hj : 2*C*f ≤ B) (A : ℝ) :
    B^2 * (log (max a B) - log (max r B) - relativeBill a r f A) ≤
      2*C * tailBill a r f A := by
  have hn : 0 ≤ 2*C * tailBill a r f A := by
    unfold tailBill
    split <;> positivity
  by_cases ht : a ≤ B
  · rw [max_eq_right ht,max_eq_right (ha.trans ht),sub_self]
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (sub_nonpos.mpr (relative_nn hr ha f A))).trans hn
  have hl := log_floor_le hb ha
  have hr' : B ≤ 2*r := by linarith only [ht,hd,hj]
  have hp : 0 < r := by linarith only [hb,hr']
  unfold relativeBill
  split
  · have hg := hl.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr ha) hp (le_max_left _ B))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hg)).trans hn
  rename_i he
  rw [sub_zero,tailBill,if_pos (show (1+A*f)*r < a by linarith only [he])]
  have h₁ := hl.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr ha) hb (le_max_right _ _))
  have h₂ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp h₁) hb.le
  have h₃ := mul_le_mul hr' hd (sub_nonneg.mpr ha) (hb.le.trans hr')
  linarith only [h₂,h₃]

theorem Segment.weighted_step (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hb : 0 < B) (hj : 2 * (K * expectedStarts H x u) * mesh H u ≤ B) (A : ℝ) :
    B^2 * (log (max (alive H x i) B) - log (max (alive H x (i+1)) B) -
      ordinary H x A i) ≤
    2 * (K * expectedStarts H x u) * H.card * (charge H x A i * alive H x (i+1)) := by
  have hc := (mul_pos s.kp s.initial).le
  have hm := (mul_le_mul_of_nonneg_left (s.freq_le hi)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc)).trans hj
  refine (scalar_step (alive_nn H x (i+1)) (alive_anti H x (Nat.le_succ i))
    (freq_nn _ _) hc (s.drop_le hi) hb hm A).trans_eq ?_
  rw [tailBill,charge]
  split
  · rename_i he
    rw [if_neg (not_le.mpr he),s.frequency hi]
    ring
  rename_i he
  rw [if_pos (le_of_not_gt he)]
  ring

theorem Segment.weighted_log (s : Segment H x u y K) (hb : 0 < b)
    (hj : 2 * K * mesh H u ≤ b) (A : ℝ) :
    let B := b * expectedStarts H x u
    b^2 * (log (max (roughCount H u x) B) - log (max (roughCount H y x) B) -
      ordinarySum H x u y A) ≤ 2 * K * tailRatio H x u y A := by
  let M := expectedStarts H x u
  have hm : 0 < M := s.initial
  have ht : 2 * (K * M) * mesh H u ≤ b * M := by
    linarith only [mul_le_mul_of_nonneg_right hj hm.le]
  have hg := sum_le_sum (s := stages u y) fun i hi =>
    s.weighted_step hi (mul_pos hb hm) ht A
  rw [← mul_sum,← mul_sum,sum_sub_distrib,stages,
    Depth.telescope (fun i => log (max (alive H x i) (b*M))) (cutoff_mono s.order),
    alive_cut,alive_cut] at hg
  change (b*M)^2 * (_ - ordinarySum H x u y A) ≤
    2 * (K * M) * H.card * weightedMass H x u y A at hg
  dsimp only
  rw [tailRatio,← mul_div_assoc,le_div_iff₀ s.initial]
  apply le_of_mul_le_mul_right _ hm
  unfold M at *
  linarith only [hg]

end
end TupleTransfer.Lower
