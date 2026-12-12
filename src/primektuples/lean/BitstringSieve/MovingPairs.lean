import BitstringSieve.Grid

/-!
Moving cutoffs. The same sieve level works on every dyadic piece down to P,
where the initial segment can be bounded by its length. This keeps both
widths independent, including when one of the cutoffs approaches full depth.
-/
open Finset Real
namespace BitstringSieve.Quad
open Depth
noncomputable section

/-- The window of the larger member determines the cutoffs on both sides. -/
def moving (N L : ℕ) (z w : ℕ → ℕ) : Finset ℕ :=
  (range N).biUnion fun n => (doubles L (z n) (w n)).filter (InWindow {0,2} n)

def lower (L J : ℕ) := L ⌈/⌉ (2^(J+2))

def Fits (N J : ℕ) (z : ℕ → ℕ) : Prop := ∀ n < N, prm n ≤ factor (z n) J

/-- The explicit external input, needed only on the indicated rectangles. -/
def Distribution (P J K m : ℕ) : Prop :=
  ∀ L : ℕ, L ≤ P → P < L^2 →
    prm m ≤ lower L J ∧ prm m ≤ lower L K ∧ RectangleGrid L (lower L J) (lower L K) m

theorem lower_spec (L J : ℕ) : L ≤ factor (lower L J) (J+2) := by
  rw [factor, mul_comm]
  exact (ceilDiv_le_iff_le_mul (by positivity : 0 < (2:ℕ)^(J+2))).mp le_rfl

theorem lower_le {N L J n : ℕ} {z : ℕ → ℕ} (h : Fits N J z) (hn : n < N)
    (hu : L ≤ 4 * prm n) : lower L J ≤ z n := by
  rw [lower, ceilDiv_le_iff_le_mul (by positivity : 0 < (2:ℕ)^(J+2))]
  exact hu.trans ((Nat.mul_le_mul_left 4 (h n hn)).trans_eq (by unfold factor; ring))

theorem moving_step {N J K : ℕ} {z w : ℕ → ℕ} (hz : Fits N J z) (hw : Fits N K w) (L : ℕ) :
    moving N L z w ⊆ moving N (L/2) z w ∪ doubles L (lower L J) (lower L K) := by
  intro a ha
  obtain ⟨n, hn, hb⟩ := mem_biUnion.mp ha
  obtain ⟨hd, hwin⟩ := mem_filter.mp hb
  obtain ⟨ha', h₂, hu, hl, hr, hc, he⟩ := mem_filter.mp hd
  rw [mem_union]
  by_cases h : L ≤ 4 * prm n
  · have hcop {a b c : ℕ} (hbc : b ≤ c) (h : Nat.Coprime a (primorial c)) :
        Nat.Coprime a (primorial b) :=
      coprime_primorial_iff.mpr fun p hp hle => coprime_primorial_iff.mp h p hp (hle.trans hbc)
    exact Or.inr (mem_filter.mpr ⟨ha', h₂, hu, hl, hr,
      hcop (lower_le hz (mem_range.mp hn) h) hc, hcop (lower_le hw (mem_range.mp hn) h) he⟩)
  · have hnext : prm (n+1) ≤ L/2 := by have := next_le_twice n; omega
    have hu' := hwin.2.trans_le (Nat.pow_le_pow_left hnext 2)
    rw [show width {0,2} = 2 by decide] at hu'
    exact Or.inl (mem_biUnion.mpr ⟨n,hn,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (by omega), h₂, hu', hl, hr, hc, he⟩, hwin⟩⟩)

def bandCost (J K m : ℕ) : ℝ :=
  (J+2 : ℝ) * (K+2 : ℝ) * 10 * sieveCost * rho {0,2} (prm m)

theorem bandCost_nonneg (J K m : ℕ) : 0 ≤ bandCost J K m := by
  have hr := rho_nonneg {0,2} (prm m)
  unfold bandCost sieveCost
  positivity

theorem moving_bound {N J K m : ℕ} {z w : ℕ → ℕ} (hz : Fits N J z) (hw : Fits N K w)
    (h : Distribution (prm N) J K m) (L : ℕ) (hL : L ≤ prm N) :
    ((moving N L z w).card : ℝ) * log (prm m)^2 ≤
      (prm N : ℝ) * log (prm m)^2 + 2 * bandCost J K m * (L : ℝ)^2 := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hsmall : L^2 ≤ prm N
    · have hsub : moving N L z w ⊆ range (L^2) := by
        intro a ha
        obtain ⟨n, _, hn⟩ := mem_biUnion.mp ha
        exact (mem_filter.mp (mem_filter.mp hn).1).1
      have hh := (card_le_card hsub).trans ((card_range _).le.trans hsmall)
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg (by have := bandCost_nonneg J K m; positivity)
          (sq_nonneg _)))
    obtain ⟨hz', hw', hb⟩ := h L hL (lt_of_not_ge hsmall)
    have hpos : 0 < L := by
      by_contra! hzero
      have : L = 0 := by omega
      simp [this] at hsmall
    have hhalf := Nat.div_lt_self hpos (by decide : 1 < 2)
    have hi := ih (L/2) hhalf (hhalf.le.trans hL)
    have hd := doubles_bound (boxLevel_of_grid hb) hz' hw' (lower_spec L J) (lower_spec L K)
    have hd' : ((doubles L (lower L J) (lower L K)).card : ℝ) * log (prm m)^2 ≤
        bandCost J K m * (L : ℝ)^2 := by
      refine hd.trans_eq ?_
      unfold bandCost
      push_cast
      ring
    have h₂ : (↑(L/2 : ℕ) : ℝ) * 2 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 2
    have h₃ : 2 * (↑(L/2 : ℕ) : ℝ)^2 ≤ (L : ℝ)^2 := by
      nlinarith [sq_nonneg (↑(L/2 : ℕ) : ℝ)]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (bandCost_nonneg J K m)
    have hs := (card_le_card (moving_step hz hw L)).trans (card_union_le _ _)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (sq_nonneg _)).trans ?_
    rw [Nat.cast_add]
    linarith only [hi, hd', h₄]

end
end BitstringSieve.Quad
