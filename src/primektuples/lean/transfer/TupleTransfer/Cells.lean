import TupleTransfer.Progressions
import BitstringSieve.Main

/-!
# Partition the possible starts by position and residue

Use b intervals with endpoints i x / b, then split each interval into
residue classes modulo q. The first interval includes the start zero,
in agreement with BitstringSieve.tupleCount.
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

variable {q b : ℕ} [NeZero q] {u v : ℝ}

theorem segment_size (hu : 0 ≤ u) (r : ZMod q) :
    Tendsto (fun x : ℕ => ((segment r u x).card:ℝ) / x) atTop (𝓝 (u/q)) := by
  rcases hu.eq_or_lt with he|hu
  · subst u; simp [segment,edge]
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have he (x : ℕ) :
      |((segment r u x).card:ℝ) - (edge u x:ℝ)/q| ≤ 1 := by
    have hc := abs_count_sub_div_le_one (NeZero.pos q) r.val (edge u x)
    rw [Nat.count_eq_card_filter_range] at hc
    have hp (n : ℕ) : n ≡ r.val [MOD q] ↔ (n:ZMod q) = r := by
      rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    simpa only [hp,segment] using hc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (1+1/(q:ℝ)))
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast hx
  have h : |(edge u x:ℝ) - u*x| ≤ 1 := by
    rw [edge,if_neg hu.ne',Nat.cast_add,Nat.cast_one,abs_le]
    constructor <;> linarith [Nat.floor_le (show 0 ≤ u*x by positivity),
      Nat.lt_floor_add_one (u*x)]
  rw [Real.norm_eq_abs,show u/q = (u*x/q)/(x:ℝ) by field_simp; ring,← sub_div,abs_div,
    abs_of_pos hx0]
  apply div_le_div_of_nonneg_right _ hx0.le
  refine (abs_sub_le _ ((edge u x:ℝ)/q) _).trans (add_le_add (he x) ?_)
  rw [← sub_div,abs_div,abs_of_pos hq]
  exact div_le_div_of_nonneg_right h hq.le

noncomputable def cell (q b i x : ℕ) (r : ZMod q) :=
  segment r (((i+1:ℕ):ℝ)/b) x \ segment r ((i:ℝ)/b) x

omit [NeZero q] in
theorem segment_mono (hu : 0 ≤ u) (huv : u ≤ v) (r : ZMod q) (x : ℕ) :
    segment r u x ⊆ segment r v x := by
  apply filter_subset_filter
  apply range_mono
  unfold edge
  split
  · exact Nat.zero_le _
  rename_i h
  have hv : 0 < v := lt_of_lt_of_le (lt_of_le_of_ne hu (Ne.symm h)) huv
  rw [if_neg hv.ne']
  exact Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_right huv
    (Nat.cast_nonneg x))) _

omit [NeZero q] in
private theorem next_segment (r : ZMod q) (b i x : ℕ) :
    segment r ((i:ℝ)/b) x ⊆ segment r (((i+1:ℕ):ℝ)/b) x :=
  segment_mono (by positivity) (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_succ i)) (by positivity)) _ _

theorem cells_sum (q : ℕ) [NeZero q] (hb : 0 < b) (x : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range b, ∑ r : ZMod q, ∑ n ∈ cell q b i x r, f n =
      ∑ n ∈ range (x+1), f n := by
  rw [sum_comm]
  have he (r : ZMod q) : (∑ i ∈ range b, ∑ n ∈ cell q b i x r, f n) =
      ∑ n ∈ (range (x+1)).filter (fun n : ℕ => (n:ZMod q) = r), f n := by
    simp only [cell,sum_sdiff_eq_sub (next_segment r b _ x)]
    rw [sum_range_sub (fun i => ∑ n ∈ segment r ((i:ℝ)/b) x, f n)]
    simp [segment,edge,div_self (Nat.cast_ne_zero.mpr hb.ne' : (b:ℝ) ≠ 0)]
  simp_rw [he]
  exact sum_fiberwise _ (fun n : ℕ => (n : ZMod q)) f

theorem cell_size (b : ℕ) (i : ℕ) (r : ZMod q) :
    Tendsto (fun x : ℕ => ((cell q b i x r).card:ℝ) / x) atTop (𝓝 (1/b / q)) := by
  have ht := (segment_size (by positivity : 0 ≤ ((i+1:ℕ):ℝ)/b) r).sub
    (segment_size (by positivity : 0 ≤ (i:ℝ)/b) r)
  push_cast at ht
  have h' : ((i:ℝ)+1)/b/q - (i:ℝ)/b/(q:ℝ) = 1/b/q := by ring
  rw [h'] at ht
  refine ht.congr (fun x => ?_)
  have he := sum_sdiff_eq_sub (f := fun _ => (1:ℝ)) (next_segment r b i x)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  simp only [Pi.sub_apply,cell,Nat.cast_add,Nat.cast_one,← sub_div]
  simp only [Nat.cast_add,Nat.cast_one] at he
  rw [he]

theorem cell_prime (b i : ℕ) (r : ZMod q) (h : ℕ) :
    Tendsto (fun x : ℕ => (∑ n ∈ cell q b i x r, primeBit h n) * Real.log x / x)
      atTop (𝓝 (1/b * rate (r+(h:ZMod q)))) := by
  have ht := (segment_prime (by positivity : 0 ≤ ((i+1:ℕ):ℝ)/b) r h).sub
    (segment_prime (by positivity : 0 ≤ (i:ℝ)/b) r h)
  have he (a : ℝ) : ((i+1:ℕ):ℝ)/b * a - (i:ℝ)/b * a = 1/b * a := by push_cast; ring
  rw [he] at ht
  refine ht.congr (fun x => ?_)
  rw [cell,sum_sdiff_eq_sub (next_segment r b i x),sub_mul,sub_div]

omit [NeZero q] in
theorem cell_bounds (hb : 0 < b) {i x n : ℕ} {r : ZMod q} (hn : n ∈ cell q b i x r) :
    (n:ZMod q) = r ∧ (i:ℝ)/b*x ≤ n ∧ (n:ℝ) ≤ ((i+1:ℕ):ℝ)/b*x := by
  obtain ⟨hl,hr⟩ := mem_sdiff.mp hn
  obtain ⟨hm,he⟩ := mem_filter.mp hl
  refine ⟨he,?_,?_⟩
  · by_cases hi : i = 0
    · simp [hi]
    have hn' : ¬ n < edge ((i:ℝ)/b) x := fun h =>
      hr (mem_filter.mpr ⟨mem_range.mpr h,he⟩)
    rw [edge,if_neg (by positivity)] at hn'
    refine (Nat.lt_floor_add_one _).le.trans ?_
    exact_mod_cast le_of_not_gt hn'
  · rw [mem_range,edge,if_neg (by positivity)] at hm
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hm)).trans (Nat.floor_le (by positivity))

omit [NeZero q] in
theorem same_cell (hb : 0 < b) {i x m n : ℕ} {r : ZMod q}
    (hm : m ∈ cell q b i x r) (hn : n ∈ cell q b i x r) :
    m ≡ n [MOD q] ∧ |(m:ℝ) - n| ≤ (x:ℝ)/b := by
  obtain ⟨em,lm,um⟩ := cell_bounds hb hm
  obtain ⟨en,ln,un⟩ := cell_bounds hb hn
  refine ⟨?_,?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff,em,en]
  rw [abs_sub_le_iff]
  have h : ((i+1:ℕ):ℝ)/b*x - (i:ℝ)/b*x = (x:ℝ)/b := by push_cast; ring
  exact ⟨(sub_le_sub um ln).trans h.le,(sub_le_sub un lm).trans h.le⟩

end TupleTransfer
