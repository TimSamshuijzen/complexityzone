import TupleTransfer.Expected
import TupleTransfer.Reduction

/-!
# Comparing window starts with the paper's counting function

The windows partition starts from 2 according to their last offset,
whereas tupleCount includes 0 and 1 and cuts off the first offset.
The discrepancy from early windows stabilizes. At the right endpoint
there are at most width H + 1 additional starts.
-/

open Filter Topology Finset BitstringSieve

namespace TupleTransfer

noncomputable section

def beforeSquare (H : Finset ℕ) (n : ℕ) :=
  (range (square n)).filter fun a =>
    2 ≤ a ∧ a + width H < square n ∧ ∀ h ∈ H, (a+h).Prime

theorem mem_beforeSquare {a n : ℕ} {H : Finset ℕ} :
    a ∈ beforeSquare H n ↔ 2 ≤ a ∧ a + width H < square n ∧ ∀ h ∈ H, (a+h).Prime := by
  rw [beforeSquare,mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨by have := h.2.1; omega,h⟩⟩

theorem beforeSquare_step (H : Finset ℕ) {n : ℕ} (hn : width H + 2 ≤ prm n) :
    (beforeSquare H (n+1)).card = (beforeSquare H n).card + (windowStarts H n).card := by
  have hs : beforeSquare H n ⊆ beforeSquare H (n+1) := by
    intro a ha
    obtain ⟨hl,hu,hp⟩ := mem_beforeSquare.mp ha
    exact mem_beforeSquare.mpr ⟨hl,hu.trans (square_strict (Nat.lt_succ_self n)),hp⟩
  have he : beforeSquare H (n+1) \ beforeSquare H n = windowStarts H n := by
    rw [windowStarts_eq hn]
    ext a
    rw [mem_sdiff,mem_beforeSquare,mem_beforeSquare,mem_primeWindowStarts]
    change _ ↔ 2 ≤ a ∧ (square n ≤ a + width H ∧ a + width H < square (n+1)) ∧ _
    constructor
    · rintro ⟨⟨hl,hu,hp⟩,h⟩
      exact ⟨hl,⟨le_of_not_gt (fun hm => h ⟨hl,hm,hp⟩),hu⟩,hp⟩
    rintro ⟨hl,⟨hm,hu⟩,hp⟩
    exact ⟨⟨hl,hu,hp⟩,fun h => not_lt_of_ge hm h.2.1⟩
  rw [← he,add_comm (beforeSquare H n).card,card_sdiff_add_card_eq_card hs]

theorem early_error (H : Finset ℕ) :
    ∃ c : ℝ, ∀ᶠ n in atTop, ((beforeSquare H n).card:ℝ) - observed H n = c := by
  let N := width H + 2
  refine ⟨((beforeSquare H N).card:ℝ) - observed H N,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [beforeSquare_step H (hi.trans (lt_prm i).le),Nat.cast_add,observed,
      Finset.sum_range_succ,add_sub_add_right_eq_sub]
    exact ih

theorem end_error (H : Finset ℕ) (n : ℕ) :
    (beforeSquare H n).card ≤ tupleCount H (square n) ∧
    tupleCount H (square n) ≤ (beforeSquare H n).card + (width H + 3) := by
  let full := (range (square n + 1)).filter fun a => ∀ h ∈ H, (a+h).Prime
  have hs : beforeSquare H n ⊆ full := by
    intro a ha
    obtain ⟨_,hu,hp⟩ := mem_beforeSquare.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  have he : full \ beforeSquare H n ⊆ range 2 ∪ Icc (square n - width H) (square n) := by
    intro a ha
    obtain ⟨hf,hn⟩ := mem_sdiff.mp ha
    obtain ⟨hb,hp⟩ := mem_filter.mp hf
    rw [mem_range] at hb
    rw [mem_union,mem_range,mem_Icc]
    by_cases h : a < 2
    · exact Or.inl h
    have := not_lt.mp (fun h' => hn (mem_beforeSquare.mpr ⟨by omega,h',hp⟩))
    exact Or.inr ⟨by omega,by omega⟩
  refine ⟨card_le_card hs,?_⟩
  change full.card ≤ _
  have hb := (card_le_card he).trans (card_union_le _ _)
  rw [card_range,Nat.card_Icc] at hb
  have := card_sdiff_add_card_eq_card hs
  omega

theorem bounded_window_error (H : Finset ℕ) :
    ∃ B : ℝ, ∀ᶠ n in atTop, |(tupleCount H (square n):ℝ) - observed H n| ≤ B := by
  obtain ⟨c,hc⟩ := early_error H
  refine ⟨|c| + (width H + 3:ℕ),?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨hl,hu⟩ := end_error H n
  have hl' := (Nat.cast_le (α := ℝ)).mpr hl
  have hu' := (Nat.cast_le (α := ℝ)).mpr hu
  rw [Nat.cast_add] at hu'
  rw [abs_le]
  constructor <;> linarith [le_abs_self c,neg_le_abs c,Nat.cast_nonneg (α := ℝ) (width H+3)]

theorem window_error_limit (H : Finset ℕ) :
    Tendsto (fun n => normalized H (square n) - observed H n * scale H.card (square n))
      atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := bounded_window_error H
  have ht := ((scale_zero H.card).comp square_grows).const_mul B
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hB] with n hn
  have hp : 0 ≤ scale H.card (square n) :=
    div_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (by positivity)
  change |normalized H (square n) - _| ≤ B * scale H.card (square n)
  rw [normalized,mul_div_assoc,← scale,← sub_mul,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right hn hp

end
end TupleTransfer
