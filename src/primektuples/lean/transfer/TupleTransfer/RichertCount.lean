import TupleTransfer.RichertCost
import TupleTransfer.RichertSquares
import TupleTransfer.AlmostTuples

/-!
# Richert weights for a simultaneous bound on every member

For squarefree m the full sum is β Ω(m) - log m / log x. The initial
sieve removes primes below the band. Above it the fee is negative.
A single member with too many factors therefore costs at least t.
-/

open Filter Topology Finset BitstringSieve Real
open scoped Classical

namespace TupleTransfer.Lower.Richert.Weights
open Collision
noncomputable section

variable {H : Finset ℕ} {u x m r : ℕ} {α β ε t : ℝ}

def trials (u : ℕ) (β : ℝ) (x : ℕ) := band u (atExponent β x)

theorem charge_nn (hx : 1 < x) (m : ℕ) : 0 ≤ charge β x m (trials u β x) := by
  apply sum_nonneg
  intro p hp
  obtain ⟨hpr,_,hu⟩ := mem_band.mp hp
  exact ite_nonneg (fee_nn hx hpr hu) le_rfl

theorem member_cost (hx : 1 < x) (hm : 1 < m) (hs : Squarefree m)
    (hc : Nat.Coprime m (primorial u)) (hlog : log m / log x ≤ 1 + ε)
    (hβ : 0 < β) (ht : 1 + ε + t ≤ ((r:ℝ)+1)*β)
    (hf : r < m.primeFactorsList.length) : t ≤ charge β x m (trials u β x) := by
  have hn : m ≠ 0 := by omega
  have hk : r+1 ≤ m.primeFactors.card := by
    rw [← Nat.toFinset_factors,List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hn).mp hs)]
    exact hf
  have hl : ∑ p ∈ m.primeFactors, log p = log m := by
    rw [← log_prod _ (fun p : ℕ => (p:ℝ)) (fun p hp =>
      (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos).ne'),
      ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  have hw : t ≤ ∑ p ∈ m.primeFactors, fee β x p := by
    simp only [fee,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,hl]
    have he : (r:ℝ)+1 ≤ m.primeFactors.card := by exact_mod_cast hk
    linarith only [ht,hlog,mul_le_mul_of_nonneg_right he hβ.le]
  have he : (trials u β x).filter (fun p => p ∣ m) =
      m.primeFactors.filter (fun p => p ≤ atExponent β x) := by
    ext p
    simp only [trials,mem_filter,mem_band,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,_,hu⟩,hd⟩
      exact ⟨⟨hp,hd,hn⟩,hu⟩
    · rintro ⟨⟨hp,hd,_⟩,hu⟩
      exact ⟨⟨hp,lt_of_not_ge (fun h => coprime_primorial_iff.mp hc p hp h hd),hu⟩,hd⟩
  rw [charge,← sum_filter,he,sum_filter]
  refine hw.trans (sum_le_sum fun p _ => ?_)
  split_ifs with hp
  · exact le_rfl
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hu : (x:ℝ)^β < p := (Nat.floor_lt (by positivity)).mp (lt_of_not_ge hp)
  have ht := log_le_log (by positivity) hu.le
  rw [log_rpow (by positivity)] at ht
  exact sub_nonpos.mpr ((le_div_iff₀ (log_pos hx')).mpr ht)

def good (H : Finset ℕ) (u x r : ℕ) :=
  (sifted H u x).filter fun n =>
    2 ≤ n ∧ ∀ h ∈ H, Squarefree (n+h) ∧ (n+h).primeFactorsList.length ≤ r

/-- Count all offsets together. The row estimate is per offset. The
square loss per offset can be made arbitrarily small. -/
theorem count {s f δ d : ℝ} (ha : Admissible H) (hα : 0 < α) (hβ : 0 < β)
    (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t)
    (hcost : 1 + ε + t ≤ ((r:ℝ)+1)*β)
    (hmargin : (H.card:ℝ)*f ≤ (s - H.card*δ - d)*t)
    (supply : ∀ᶠ x in atTop, s * expectedStarts H x (atExponent α x) ≤
      roughCount H (atExponent α x) x)
    (cost : ∀ᶠ x in atTop, ∀ h, total H (atExponent α x) β x h (trials (atExponent α x) β x) ≤
      f * expectedStarts H x (atExponent α x)) :
    ∀ᶠ x in atTop, d * expectedStarts H x (atExponent α x) ≤
      ((good H (atExponent α x) x r).card:ℝ)+2 := by
  filter_upwards [supply,cost,repeat_small ha hα hδ,
    eventually_gt_atTop 1,eventually_ge_atTop (width H),
    (Mertens.log_grows.const_mul_atTop hε).eventually_ge_atTop (log 2)]
    with x hs ht' hr hx hw hl
  let u := atExponent α x
  let S := sifted H u x
  let C := (good H u x r ∪ range 2) ∪ H.biUnion (repeats H u x)
  let E := expectedStarts H x u
  have hE : 0 ≤ E := mul_nonneg (by positivity) (rho_nonneg _ _)
  have hc : (C.card:ℝ) ≤ (good H u x r).card + 2 + H.card*(δ*E) := by
    have hu := (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le :
      (good H u x r ∪ range 2).card + (H.biUnion (repeats H u x)).card ≤ _)
    have hv := Nat.cast_le (α := ℝ) |>.mpr hu
    rw [card_range,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at hv
    have hh := sum_le_sum hr
    rw [sum_const,nsmul_eq_mul] at hh
    exact hv.trans (add_le_add le_rfl hh)
  have hcharge : ∀ n ∈ S, t ≤ (if n ∈ C then t else 0) +
      ∑ h ∈ H, charge β x (n+h) (trials u β x) := by
    intro n hn
    split_ifs with hbad
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => charge_nn hx _)
    rw [zero_add]
    obtain ⟨hng,hbig,hsq⟩ : n ∉ good H u x r ∧ 2 ≤ n ∧ ∀ h ∈ H, Squarefree (n+h) := by
      simp only [C,mem_union,mem_range,mem_biUnion,not_or] at hbad
      have hbig := le_of_not_gt hbad.1.2
      exact ⟨hbad.1.1,hbig,fun h hh => Classical.byContradiction fun hf =>
        hbad.2 ⟨h,hh,mem_filter.mpr ⟨hn,hbig,hf⟩⟩⟩
    obtain ⟨h,hh,hf⟩ : ∃ h ∈ H, r+1 ≤ (n+h).primeFactorsList.length := by
      refine Classical.byContradiction fun hno => hng (mem_filter.mpr ⟨hn,hbig,?_⟩)
      exact fun i hi => ⟨hsq i hi,Nat.le_of_lt_succ (lt_of_not_ge
        (fun hf => hno ⟨i,hi,hf⟩))⟩
    obtain ⟨hm,hc'⟩ := mem_filter.mp hn
    have hlog := log_member_le (n := n) (h := h) hx (by omega) (by
      have := mem_range.mp hm
      have := (le_width hh).trans hw
      omega) hl
    exact (member_cost hx (by omega) (hsq h hh) (hc' h hh) hlog hβ hcost hf).trans
      (single_le_sum (f := fun i => charge β x (n+i) (trials u β x))
        (fun _ _ => charge_nn hx _) hh)
  have hg := sum_le_sum hcharge
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    sum_comm (s := S) (t := H)] at hg
  have hb : ((S.filter (fun n => n ∈ C)).card:ℝ) ≤ C.card :=
    Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
  have hu := sum_le_sum (s := H) fun h _ => ht' h
  rw [sum_const,nsmul_eq_mul] at hu
  change s * E ≤ (S.card:ℝ) at hs
  change (∑ h ∈ H, ∑ n ∈ S, charge β x (n+h) (trials u β x)) ≤ H.card * (f * E) at hu
  change d * E ≤ ((good H u x r).card:ℝ)+2
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_right hs ht.le,hg,hu,
    mul_le_mul_of_nonneg_right (hb.trans hc) ht.le,mul_le_mul_of_nonneg_right hmargin hE]

end
end TupleTransfer.Lower.Richert.Weights
