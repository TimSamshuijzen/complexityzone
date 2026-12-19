import TupleTransfer.AlmostPairs
import TupleTransfer.UniformLower
import TupleTransfer.PairRows

/-!
# Almost-prime members of every fixed admissible pattern

A log depth strictly between 1/(6k+2) and 1/(6k+1) suffices.
The lower endpoint pays for the full width of the pattern.
-/

open Filter Topology Finset BitstringSieve Real
open scoped Classical

namespace TupleTransfer.Lower
open Collision
noncomputable section

variable {H : Finset ℕ} {a d : ℝ} {z : ℕ → ℕ}

theorem log_member_le {x n h : ℕ} (hx : 1 < x) (hn : 1 < n+h)
    (hu : n+h ≤ 2*x) {c : ℝ} (hl : log 2 ≤ c * log x) :
    log (n+h:ℕ) / log x ≤ 1+c := by
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hv := log_le_log (Nat.cast_pos.mpr (by omega : 0 < n+h) : (0:ℝ) < _)
    (show ((n+h:ℕ):ℝ) ≤ 2*x by exact_mod_cast hu)
  rw [log_mul (by norm_num) (by positivity)] at hv
  apply (div_le_iff₀ (log_pos hx')).mpr
  linarith only [hv,hl]

theorem exists_large_start {S : ℕ → Finset ℕ} (ha : Admissible H)
    (hz : LogDepth z a) (hp : 0 < a) (hd : 0 < d)
    (hc : ∀ᶠ x in atTop, d * expectedStarts H x (z x) ≤ ((S x).card:ℝ) + 2)
    (B : ℕ) : ∃ x, ∃ n ∈ S x, B ≤ n := by
  have ht := (prediction_grows ha hz hp).const_mul_atTop hd
  obtain ⟨x,hx,hl⟩ := (hc.and (ht.eventually (eventually_gt_atTop ((B:ℝ)+2)))).exists
  refine ⟨x,?_⟩
  by_contra! h
  have hs : S x ⊆ range B := fun m hm => mem_range.mpr (h m hm)
  have he := card_le_card hs
  rw [card_range] at he
  exact (not_le_of_gt hl) (hx.trans (add_le_add_right (Nat.cast_le.mpr he) _))

/-- The extra fraction in the exponent absorbs every fixed offset. -/
theorem power_gt_width (H : Finset ℕ) {r : ℕ} (hz : LogDepth z a) (hp : 0 < a)
    (hr : 1 < (r:ℝ)*a) :
    ∀ᶠ x : ℕ in atTop, x + width H < z x ^ r := by
  have hl := (Mertens.log_grows.const_div_atTop (log 2)).add_const 1
  rw [zero_add] at hl
  have ht := (show Tendsto (fun x : ℕ => log (z x) / log x) atTop (𝓝 a) from hz).const_mul (r:ℝ)
  filter_upwards [hl.eventually_lt ht hr,eventually_gt_atTop 1,
    eventually_ge_atTop (width H),(hz.grows hp).eventually (eventually_gt_atTop 0)]
    with x h hx hw hu
  have he : (1:ℝ) < x := by exact_mod_cast hx
  have hlog := (mul_lt_mul_of_pos_right h (log_pos he))
  rw [add_mul,div_mul_cancel₀ _ (log_pos he).ne',mul_assoc,div_mul_cancel₀ _ (log_pos he).ne'] at hlog
  have hl' : log (2*(x:ℝ)) < log ((z x:ℝ)^r) := by
    rw [log_mul (by norm_num) (by positivity),log_pow]
    simpa only [one_mul] using hlog
  have hlt : 2*(x:ℝ) < (z x:ℝ)^r := lt_of_not_ge fun hge =>
    (not_le_of_gt hl') (log_le_log (by positivity) hge)
  exact lt_of_le_of_lt (by omega : x + width H ≤ 2*x) (by exact_mod_cast hlt)

/-- A direct consequence of the uniform survivor bound, with multiplicity. -/
theorem infinitelyMany_bounded_factors (ha : Admissible H) :
    ∀ B : ℕ, ∃ n ≥ B, ∀ h ∈ H, 1 < n+h ∧
      (n+h).primeFactorsList.length ≤ 6*H.card+1 := by
  intro B
  by_cases h0 : H = ∅
  · exact ⟨B,le_rfl,by simp [h0]⟩
  have hk := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  have he := zero_lt_one.trans (edge_gt hk)
  let a := 1/(edge H + 1/2)
  have hp : 0 < a := by unfold a; positivity
  have ht : edge H * a < 1 := by
    unfold a
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  have hr : 1 < ((6*H.card+1+1:ℕ):ℝ)*a := by
    unfold a
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    unfold edge
    push_cast
    linarith
  have hp' : ((edge H * a)^H.card)^4 < 1 :=
    pow_lt_one₀ (by positivity) (pow_lt_one₀ (by positivity) ht hk.ne') (by decide)
  obtain ⟨d,hd,hd'⟩ := exists_between (sub_pos.mpr hp')
  let z := atExponent a
  have hz : LogDepth z a := atExponent_depth hp
  have hc := fixed_pattern_lower ha hk hz hp ht hd'
  let S := fun x => sifted H (z x) x
  have hg := (prediction_grows ha hz hp).const_mul_atTop hd
  obtain ⟨x,hx,hw,hb⟩ := (hc.and ((power_gt_width H hz hp hr).and
    (hg.eventually (eventually_gt_atTop ((max B 2:ℕ):ℝ))))).exists
  have hlt : max B 2 < (S x).card := Nat.cast_lt (α := ℝ) |>.mp (hb.trans_le hx)
  obtain ⟨n,hn,hN⟩ : ∃ n ∈ S x, max B 2 ≤ n := by
    by_contra! h
    have hs : S x ⊆ range (max B 2) := fun m hm => mem_range.mpr (h m hm)
    exact (not_le_of_gt hlt) ((card_le_card hs).trans_eq (card_range _))
  obtain ⟨hm,hc'⟩ := mem_filter.mp hn
  refine ⟨n,by omega,fun i hi => ⟨by omega,factors_of_rough (by omega) ?_ (hc' i hi)⟩⟩
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hm)) (le_width hi)) hw

end
end TupleTransfer.Lower
