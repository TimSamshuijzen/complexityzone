import TupleTransfer.PairLower

/-!
# Four prime factors on each side of an arbitrary admissible pair

We include multiplicities and discard the starts 0 and 1. The strict fifth
root absorbs the width of the whole pattern, even at a perfect fifth power.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower
noncomputable section

variable {H : Finset ℕ} {x z n : ℕ}

private theorem fifth_exists (m : ℕ) : ∃ t : ℕ, m < t^5 :=
  ⟨m+1, (Nat.lt_succ_self m).trans_le (Nat.le_self_pow (by decide) _)⟩

def strictFifth (H : Finset ℕ) (x : ℕ) := Nat.find (fifth_exists (x + width H))

theorem strictFifth_spec (H : Finset ℕ) (x : ℕ) :
    x + width H < strictFifth H x ^ 5 ∧
    ∀ t < strictFifth H x, t^5 ≤ x + width H :=
  ⟨Nat.find_spec (fifth_exists _), fun _ ht => le_of_not_gt (Nat.find_min (fifth_exists _) ht)⟩

theorem strictFifth_depth (H : Finset ℕ) : LogDepth (strictFifth H) (1/5) := by
  have ht := ((Mertens.log_grows.const_div_atTop (log 64)).add_const 1).div_const 5
  rw [zero_add] at ht
  have he : ∀ᶠ x : ℕ in atTop,
      1/5 ≤ log (strictFifth H x) / log x ∧
      log (strictFifth H x) / log x ≤ (log 64 / log x + 1)/5 := by
    filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (width H)] with x hx hw
    let t := strictFifth H x
    obtain ⟨h,h'⟩ := strictFifth_spec H x
    have hl : x < t^5 := lt_of_le_of_lt (Nat.le_add_right _ _) h
    have hp : 1 < t := by
      by_contra! hh
      exact (not_le_of_gt (hx.trans hl)) ((Nat.pow_le_pow_left hh 5).trans_eq (one_pow _))
    have hu : t^5 ≤ 64*x := calc
      _ ≤ (2*(t-1))^5 := Nat.pow_le_pow_left (by omega) _
      _ = 32*(t-1)^5 := by ring
      _ ≤ 32*(x+width H) := Nat.mul_le_mul_left _ (h' (t-1) (by change t-1 < t; omega))
      _ ≤ _ := by omega
    have hx' : (1:ℝ) < x := by exact_mod_cast hx
    have h₁ := log_le_log (by linarith : 0 < (x:ℝ))
      (show (x:ℝ) ≤ (t:ℝ)^5 by exact_mod_cast hl.le)
    have h₂ := log_le_log (by positivity : 0 < (t:ℝ)^5)
      (show (t:ℝ)^5 ≤ 64*x by exact_mod_cast hu)
    rw [log_pow] at h₁
    rw [log_pow, log_mul (by norm_num) (by positivity)] at h₂
    change 1/5 ≤ log t / log x ∧ log t / log x ≤ _
    rw [le_div_iff₀ (log_pos hx'),div_le_iff₀ (log_pos hx'),div_mul_eq_mul_div,div_mul_eq_mul_div,
      add_mul,div_mul_cancel₀ _ (log_pos hx').ne']
    norm_num at h₁ h₂
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

/-- The predicted number of survivors diverges at every positive log depth. -/
theorem prediction_grows (ha : Admissible H) {a : ℝ} {u : ℕ → ℕ}
    (hu : LogDepth u a) (hp : 0 < a) :
    Tendsto (fun x : ℕ => (x+1:ℝ)*rho H (u x)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h := (scale_zero H.card).const_mul b
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt (plus_one_density H hu hp) (main_pos ha hp)] with x hx
  exact (lt_of_mul_lt_mul_right hx (scale_nonneg _ _)).le

private theorem list_lower (l : List ℕ) (h : ∀ a ∈ l, z ≤ a) : z^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem factors_of_rough {r : ℕ} (hn : 1 < n) (hz : n < z^(r+1))
    (hc : Nat.Coprime n (primorial z)) : n.primeFactorsList.length ≤ r := by
  have h : ∀ p ∈ n.primeFactorsList, z ≤ p := by
    intro p hp
    obtain ⟨hpr, hd⟩ := (Nat.mem_primeFactorsList (by omega : n ≠ 0)).mp hp
    exact le_of_not_gt fun h => coprime_primorial_iff.mp hc p hpr h.le hd
  have hpos : 0 < z := Nat.pos_of_ne_zero (fun he => by simp [he] at hz)
  have he := list_lower _ h
  rw [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at he
  by_contra! hlen
  exact (not_le_of_gt hz) ((Nat.pow_le_pow_right hpos hlen).trans he)

theorem four_factors (hn : 1 < n) (hz : n < z^5) (hc : Nat.Coprime n (primorial z)) :
    n.primeFactorsList.length ≤ 4 :=
  factors_of_rough hn hz hc

def almostStarts (H : Finset ℕ) (x : ℕ) :=
  (range (x+1)).filter fun n => 2 ≤ n ∧ ∀ h ∈ H, (n+h).primeFactorsList.length ≤ 4

theorem almost_lower (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, (3/25)*((x+1:ℝ)*rho H (strictFifth H x)) ≤
      ((almostStarts H x).card:ℝ) + 2 := by
  filter_upwards [pair_fifth ha hk (strictFifth_depth H)] with x hx
  have hs : sifted H (strictFifth H x) x ⊆ almostStarts H x ∪ range 2 := by
    intro n hn
    obtain ⟨hr,hc⟩ := mem_filter.mp hn
    rcases lt_or_ge n 2 with h|h
    · exact mem_union_right _ (mem_range.mpr h)
    refine mem_union_left _ (mem_filter.mpr ⟨hr,h,fun i hi => ?_⟩)
    exact four_factors (by omega) (lt_of_le_of_lt
      (Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hr)) (le_width hi))
      (strictFifth_spec H x).1) (hc i hi)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hc
  apply hx.trans
  unfold roughCount
  exact_mod_cast hc

theorem infinitelyMany_four_factors (ha : Admissible H) (hk : H.card = 2) :
    ∀ B : ℕ, ∃ n ≥ B, ∀ h ∈ H, 1 < n+h ∧ (n+h).primeFactorsList.length ≤ 4 := by
  intro B
  have ht := prediction_grows ha (strictFifth_depth H) (by norm_num)
  obtain ⟨x,hx,hl⟩ := ((almost_lower ha hk).and
    (ht.eventually (eventually_gt_atTop (10*((B:ℝ)+2))))).exists
  have hlt : (B:ℝ) < (almostStarts H x).card := by linarith
  obtain ⟨n,hn,hb⟩ : ∃ n ∈ almostStarts H x, B ≤ n := by
    by_contra! h
    have hs : almostStarts H x ⊆ range B := fun m hm => mem_range.mpr (h m hm)
    have := card_le_card hs
    rw [card_range] at this
    exact (not_le_of_gt hlt) (Nat.cast_le.mpr this)
  obtain ⟨_,hn',hh⟩ := mem_filter.mp hn
  exact ⟨n,hb,fun i hi => ⟨by omega,hh i hi⟩⟩

end
end TupleTransfer.Lower
