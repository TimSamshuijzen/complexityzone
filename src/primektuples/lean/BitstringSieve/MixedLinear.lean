import BitstringSieve.MixedBands

/-!
A uniform linear upper bound and a bound on the change between two
exponents. Neither bound uses the distribution hypothesis for two composites.
-/
open Finset Real
namespace BitstringSieve.Mixed
open Depth Quad
noncomputable section

def strip (N L h : ℕ) (α β : ℝ) :=
  (pairs N h α \ pairs N h β).filter fun a => a+2 < L^2

def layers (L h m J z : ℕ) :=
  (range J).biUnion fun i => layer L h m (factor z i)

theorem strip_cover {L N h m : ℕ} {α β : ℝ} (hh : h = 0 ∨ h = 2)
    (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) (hl : L ≤ prm N)
    (hm : prm m < bottom L α) :
    strip N L h α β ⊆ strip N (L/2) h α β ∪
      layers L h m (numBands N α β) (bottom L α) := by
  intro a ha'
  obtain ⟨hs,hu⟩ := mem_filter.mp ha'
  obtain ⟨n,hn,hw,q,hq,h₁,h₂,hd,hc⟩ := witness hh hb hs
  unfold InWindow at hw
  rw [show width {0,2} = 2 by decide] at hw
  rw [mem_union]
  by_cases hlo : L ≤ 4 * prm n
  · have hlt : prm n < L := lt_of_not_ge fun h =>
      (not_lt_of_ge ((Nat.pow_le_pow_left h 2).trans hw.1)) hu
    obtain ⟨i,hi,hi'⟩ := covers ha hab hb hl hlo hlt h₁ h₂
    have hqL : q < L := by
      have h := h₂.trans (rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ prm n from prm_pos n) : (1:ℝ) ≤ prm n) hb)
      rw [rpow_one] at h
      exact (Nat.cast_le.mp h).trans_lt hlt
    have hq' := hm.trans_le ((Nat.le_mul_of_pos_right _ (show 0 < (2:ℕ)^i by positivity)).trans
      (mem_Ico.mp hi').1)
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add] at hd
    exact Or.inr (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hi',hq,hqL⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),eq_neg_of_add_eq_zero_left hd,hc m hq'⟩⟩⟩)
  · have hnext : prm (n+1) ≤ L/2 := by have := next_le_twice n; omega
    exact Or.inl (mem_filter.mpr ⟨hs,hw.2.trans_le (Nat.pow_le_pow_left hnext 2)⟩)

def layerCost (N J : ℕ) : ℝ :=
  1000 * C * compareCost * J * rho {0,2} (prm N)

theorem layerCost_nonneg (N J : ℕ) : 0 ≤ layerCost N J := by
  have := C_pos
  have := rho_nonneg {0,2} (prm N)
  unfold layerCost compareCost
  positivity

theorem layers_bound {N m z : ℕ} (L h J : ℕ) (hm : m ≤ N)
    (hz : prm m < z) (ht : log (prm N) ≤ 100 * log (prm m)) :
    ((layers L h m J z).card : ℝ) * log (prm N) ≤ layerCost N J * (L : ℝ)^2 := by
  have he := sum_le_sum (s := range J) fun i _ =>
    layer_bound (L := L) h (hz.trans_le
      (show z ≤ factor z i from Nat.le_mul_of_pos_right _ (by positivity)))
  rw [← sum_mul, ← Nat.cast_sum, sum_const, card_range, nsmul_eq_mul] at he
  have hc : ((layers L h m J z).card : ℝ) * log (prm m) ≤ _ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (log_prm_nonneg m)).trans he
  have h₁ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (layers L h m J z).card)
  have h₂ := mul_le_mul_of_nonneg_left (compare_twin hm ht)
    (show 0 ≤ 1000 * C * J * (L : ℝ)^2 by have := C_pos; positivity)
  unfold layerCost
  linarith only [h₁,h₂,hc]

theorem strip_bound {L N h : ℕ} {α β : ℝ} (hh : h = 0 ∨ h = 2)
    (ha : 1/2 ≤ α) (hab : α ≤ β) (hb : β ≤ 1)
    (hN : 20 ≤ log (prm N)) (hL : L ≤ prm N) :
    ((strip N L h α β).card : ℝ) * log (prm N) ≤
      (prm N : ℝ) * log (prm N) + 2 * layerCost N (numBands N α β) * (L : ℝ)^2 := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hsmall : L^2 ≤ prm N
    · have hsub : strip N L h α β ⊆ range (L^2) := by
        intro a hs
        exact mem_range.mpr ((Nat.le_add_right a 2).trans_lt (mem_filter.mp hs).2)
      have hh' := (card_le_card hsub).trans ((card_range _).le.trans hsmall)
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh') (log_prm_nonneg N)).trans
        (le_add_of_nonneg_right (mul_nonneg (by
          have := layerCost_nonneg N (numBands N α β); positivity) (sq_nonneg _)))
    obtain ⟨m,hm,hz,ht⟩ := choose_level ha (hab.trans hb) hN hL (lt_of_not_ge hsmall)
    have hpos : 0 < L := by
      by_contra! hzero
      have : L = 0 := by omega
      simp [this] at hsmall
    have hhalf := Nat.div_lt_self hpos (by decide : 1 < 2)
    have h₁ := ih (L/2) hhalf (hhalf.le.trans hL)
    have h₂ := layers_bound L h (numBands N α β) hm hz ht
    have hs := (card_le_card (strip_cover hh (by linarith : 0 ≤ α) hab hb hL hz)).trans
      (card_union_le _ _)
    have h₃ : (↑(L/2 : ℕ) : ℝ) * 2 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 2
    have h₄ : 2 * (↑(L/2 : ℕ) : ℝ)^2 ≤ (L : ℝ)^2 := by
      nlinarith [sq_nonneg (↑(L/2 : ℕ) : ℝ)]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (layerCost_nonneg N (numBands N α β))
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (log_prm_nonneg N)).trans ?_
    rw [Nat.cast_add]
    linarith only [h₁,h₂,h₅]

def linearCost := 2 * (initialCost + 8000 * C * compareCost)

theorem linearCost_pos : 0 < linearCost := by
  have := C_pos
  have := initial_nonneg
  unfold linearCost compareCost
  positivity

theorem strip_full (N h : ℕ) (α β : ℝ) :
    strip N (prm N) h α β = pairs N h α \ pairs N h β := by
  refine filter_true_of_mem fun a ha => ?_
  obtain ⟨_,_,n,hn,hw,_⟩ := mem_trials.mp (mem_pairs.mp (mem_sdiff.mp ha).1).1
  unfold InWindow at hw
  rw [show width {0,2} = 2 by decide] at hw
  exact hw.2.trans_le (Nat.pow_le_pow_left (prm_strictMono.monotone (mem_Ico.mp hn).2) 2)

theorem scale_mean {N : ℕ} (hN : 20 ≤ log (prm N)) :
    0 < mean N ∧ (prm N : ℝ)^2 * rho {0,2} (prm N) ≤ 2 * mean N := by
  have hn : 1 ≤ N := by
    by_contra! h
    rw [show N = 0 by omega, prm_zero, Nat.cast_one, log_one] at hN
    norm_num at hN
  have hp : (2 : ℝ) ≤ prm N := by exact_mod_cast (prm_prime hn).two_le
  have hρ := rho_pos twins_admissible (prm N)
  have he : ((prm N : ℝ)^2 - 1) * rho {0,2} (prm N) ≤ mean N := expected_lower _ _
  refine ⟨(mul_pos (by nlinarith) hρ).trans_le he, ?_⟩
  linarith only [he, mul_le_mul_of_nonneg_right
    (show (2 : ℝ) ≤ (prm N : ℝ)^2 by nlinarith) hρ.le]

/-- A Lipschitz bound in the exponent up to a finite endpoint error.
The mixed count is measured separately for h=0 (CP) and h=2 (PC). -/
theorem increment_bound {N h : ℕ} {α β : ℝ} (hh : h = 0 ∨ h = 2)
    (ha : 1/2 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) (hN : 20 ≤ log (prm N)) :
    (((pairs N h α).card : ℝ) - (pairs N h β).card) / mean N ≤
      linearCost * ((β-α) + 1/log (prm N)) := by
  have hv := strip_bound hh ha hab hb hN le_rfl
  have hd : ((pairs N h α \ pairs N h β).card : ℝ) =
      ((pairs N h α).card : ℝ) - (pairs N h β).card := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add]
    exact congrArg Nat.cast (card_sdiff_add_card_eq_card (pairs_antitone N h hab))
  rw [strip_full, hd] at hv
  have ht : 0 < log (prm N) := by linarith
  let t := 1 + (β-α) * log (prm N)
  have ht₁ : 1 ≤ t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) ht.le)
  have ht₀ := zero_lt_one.trans_le ht₁
  have hj : (numBands N α β : ℝ) ≤ 4 * t := by
    have hh := bands_le N (show 1-(β-α) ≤ 1 by linarith)
    rw [sub_sub_cancel] at hh
    simpa only [numBands, Nat.cast_add, Nat.cast_ofNat] using hh
  have hr := rho_nonneg {0,2} (prm N)
  have hc := C_pos
  have hk : 0 < compareCost := by unfold compareCost; positivity
  have hp := initial_nonneg
  have hu := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ 2 * 1000 * C * compareCost * (prm N : ℝ)^2 * rho {0,2} (prm N) by positivity)
  have hl := mul_le_mul_of_nonneg_left (show log (prm N) ≤ log (prm N)^2 by nlinarith)
    (Nat.cast_nonneg (α := ℝ) (prm N))
  have hi := (hl.trans (initial_bound N)).trans (le_mul_of_one_le_right
    (mul_nonneg hp (mul_nonneg (sq_nonneg _) hr)) ht₁)
  obtain ⟨hem,he⟩ := scale_mean hN
  have he' := mul_le_mul_of_nonneg_left he
    (mul_nonneg (add_nonneg hp (show 0 ≤ 8000*C*compareCost by positivity)) ht₀.le)
  rw [div_le_iff₀ hem]
  apply le_of_mul_le_mul_right _ ht
  rw [show linearCost * (β - α + 1 / log (prm N)) * mean N * log (prm N) =
      linearCost * mean N * t by unfold t; field_simp; ring]
  unfold layerCost at hv
  unfold linearCost
  linarith only [hi, hu, he', hv]

/-- In particular, O(1-α + 1/log P) for each mixed orientation. -/
theorem linear_bound {N h : ℕ} {α : ℝ} (hh : h = 0 ∨ h = 2)
    (ha : 1/2 ≤ α) (hb : α ≤ 1) (hN : 20 ≤ log (prm N)) :
    ((pairs N h α).card : ℝ) / mean N ≤ linearCost * ((1-α) + 1/log (prm N)) := by
  have ht := increment_bound hh ha hb le_rfl hN
  rwa [pairs_full N h (by omega), card_empty, Nat.cast_zero, sub_zero] at ht

end
end BitstringSieve.Mixed
