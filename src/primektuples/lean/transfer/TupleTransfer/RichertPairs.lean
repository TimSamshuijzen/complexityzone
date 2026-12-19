import TupleTransfer.RichertCost
import TupleTransfer.RichertSquares

/-!
# Infinitely many pairs of squarefree products of at most three primes

At a squarefree member the sum of the untruncated Richert weights is
3 Ω / 8 - log(m)/log(x). Discarding negative weights only increases it.
-/

open Filter Topology Finset BitstringSieve Real
open scoped Classical

namespace TupleTransfer.Lower.Richert
open Collision
noncomputable section

variable {H : Finset ℕ} {x h n m : ℕ}

theorem charge_nn (hx : 1 < x) (m : ℕ) : 0 ≤ charge x m (trials x) := by
  apply sum_nonneg
  intro p hp
  obtain ⟨hpr,_,hu⟩ := mem_band.mp hp
  exact ite_nonneg (fee_nn hx hpr hu) le_rfl

theorem four_cost (hx : 1 < x) (hm : 1 < m) (hs : Squarefree m)
    (hc : Nat.Coprime m (primorial (base x))) (hlog : log m / log x ≤ 1.01)
    (hf : 4 ≤ m.primeFactorsList.length) : 0.49 ≤ charge x m (trials x) := by
  have hn : m ≠ 0 := by omega
  have hk : 4 ≤ m.primeFactors.card := by
    rw [← Nat.toFinset_factors,List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hn).mp hs)]
    exact hf
  have hl : ∑ p ∈ m.primeFactors, log p = log m := by
    rw [← log_prod _ (fun p : ℕ => (p:ℝ)) (fun p hp =>
      (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos).ne'),
      ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  have hw : 0.49 ≤ ∑ p ∈ m.primeFactors, fee x p := by
    simp only [fee,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,hl]
    linarith [show (4:ℝ) ≤ m.primeFactors.card by exact_mod_cast hk]
  have he : (trials x).filter (fun p => p ∣ m) =
      m.primeFactors.filter (fun p => p ≤ atExponent (3/8) x) := by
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
  have hu : (x:ℝ)^(3/8:ℝ) < p := (Nat.floor_lt (by positivity)).mp (lt_of_not_ge hp)
  have ht := log_le_log (by positivity) hu.le
  rw [log_rpow (by positivity)] at ht
  exact sub_nonpos.mpr ((le_div_iff₀ (log_pos hx')).mpr ht)

def good (H : Finset ℕ) (x : ℕ) :=
  (sifted H (base x) x).filter fun n =>
    2 ≤ n ∧ ∀ h ∈ H, Squarefree (n+h) ∧ (n+h).primeFactorsList.length ≤ 3

theorem count (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, 1/100 * expectedStarts H x (base x) ≤ ((good H x).card:ℝ)+2 := by
  filter_upwards [supply ha hk,cost ha hk,repeat_small ha,
    eventually_gt_atTop 1,eventually_ge_atTop (width H),
    Mertens.log_grows.eventually_ge_atTop (100*log 2)] with x hs ht hr hx hw hl
  let S := sifted H (base x) x
  let C := (good H x ∪ range 2) ∪ H.biUnion (repeats H x)
  let E := expectedStarts H x (base x)
  have hE : 0 ≤ E := mul_nonneg (by positivity) (rho_nonneg _ _)
  have hc : (C.card:ℝ) ≤ (good H x).card + 2 + 2*(1/100*E) := by
    have hu := (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le :
      (good H x ∪ range 2).card + (H.biUnion (repeats H x)).card ≤ _)
    have hv := Nat.cast_le (α := ℝ) |>.mpr hu
    rw [card_range,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at hv
    have hh := sum_le_sum hr
    rw [sum_const,nsmul_eq_mul,hk,Nat.cast_ofNat] at hh
    exact hv.trans (add_le_add le_rfl hh)
  have hcharge : ∀ n ∈ S, (0.49:ℝ) ≤ (if n ∈ C then 0.49 else 0) +
      ∑ h ∈ H, charge x (n+h) (trials x) := by
    intro n hn
    split_ifs with hbad
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => charge_nn hx _)
    rw [zero_add]
    obtain ⟨hng,hbig,hsq⟩ : n ∉ good H x ∧ 2 ≤ n ∧ ∀ h ∈ H, Squarefree (n+h) := by
      simp only [C,mem_union,mem_range,mem_biUnion,not_or] at hbad
      have hbig := le_of_not_gt hbad.1.2
      exact ⟨hbad.1.1,hbig,fun h hh => Classical.byContradiction fun hf =>
        hbad.2 ⟨h,hh,mem_filter.mpr ⟨hn,hbig,hf⟩⟩⟩
    obtain ⟨h,hh,hf⟩ : ∃ h ∈ H, 4 ≤ (n+h).primeFactorsList.length := by
      refine Classical.byContradiction fun hno => hng (mem_filter.mpr ⟨hn,hbig,?_⟩)
      exact fun i hi => ⟨hsq i hi,Nat.le_of_lt_succ (lt_of_not_ge
        (fun hf => hno ⟨i,hi,hf⟩))⟩
    obtain ⟨hm,hc'⟩ := mem_filter.mp hn
    have hlog : log (n+h:ℕ) / log x ≤ 1.01 := by
      have hx' : (1:ℝ) < x := by exact_mod_cast hx
      have hu : n+h ≤ 2*x := by
        have := mem_range.mp hm
        have := (le_width hh).trans hw
        omega
      have hv := log_le_log (Nat.cast_pos.mpr (by omega : 0 < n+h) : (0:ℝ) < _)
        (show ((n+h:ℕ):ℝ) ≤ 2*x by exact_mod_cast hu)
      rw [log_mul (by norm_num) (by positivity)] at hv
      apply (div_le_iff₀ (log_pos hx')).mpr
      linarith only [hv,hl]
    exact (four_cost hx (by omega) (hsq h hh) (hc' h hh) hlog hf).trans
      (single_le_sum (f := fun i => charge x (n+i) (trials x)) (fun _ _ => charge_nn hx _) hh)
  have hg := sum_le_sum hcharge
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    sum_comm (s := S) (t := H)] at hg
  have hb : ((S.filter (fun n => n ∈ C)).card:ℝ) ≤ C.card :=
    Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
  have hu := sum_le_sum (s := H) fun h _ => ht h
  rw [sum_const,nsmul_eq_mul,hk,Nat.cast_ofNat] at hu
  change 99/100 * E ≤ (S.card:ℝ) at hs
  change (∑ h ∈ H, ∑ n ∈ S, charge x (n+h) (trials x)) ≤ 2 * (23/100 * E) at hu
  change 1/100 * E ≤ _
  linarith only [hs,hg,hu,hb,hc,hE]

theorem infinitelyMany_three_factors (ha : Admissible H) (hk : H.card = 2) :
    ∀ B : ℕ, ∃ n ≥ B, ∀ h ∈ H, 1 < n+h ∧ Squarefree (n+h) ∧
      (n+h).primeFactorsList.length ≤ 3 := by
  intro B
  have ht := prediction_grows ha base_depth (by norm_num)
  obtain ⟨x,hx,hl⟩ := ((count ha hk).and
    (ht.eventually (eventually_gt_atTop (100*((B:ℝ)+2))))).exists
  unfold expectedStarts at hx
  have hlt : (B:ℝ) < (good H x).card := by linarith
  obtain ⟨n,hn,hb⟩ : ∃ n ∈ good H x, B ≤ n := by
    by_contra! h
    have hs : good H x ⊆ range B := fun m hm => mem_range.mpr (h m hm)
    have := card_le_card hs
    rw [card_range] at this
    exact (not_le_of_gt hlt) (Nat.cast_le.mpr this)
  obtain ⟨_,hn',hh⟩ := mem_filter.mp hn
  exact ⟨n,hb,fun i hi => ⟨by omega,hh i hi⟩⟩

end
end TupleTransfer.Lower.Richert
