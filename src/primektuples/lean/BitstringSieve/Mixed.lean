import BitstringSieve.Quadratic

/-!
The offset h is the composite member, so h = 0 counts CP and h = 2 counts PC.
Trials require a surviving composite on just that side. The other member
is tested for primality separately. As in the experiments, start at 5².
-/
open Finset Real
namespace BitstringSieve.Mixed
open Depth Quad
noncomputable section

def partner (h a : ℕ) := a + (2 - h)

def trials (N h : ℕ) (α : ℝ) : Finset ℕ :=
  (Ico 3 N).biUnion fun n => (range (prm (n+1)^2)).filter fun a =>
    2 ≤ a ∧ InWindow {0,2} n a ∧ ¬(a+h).Prime ∧ powerCut α n < (a+h).minFac

def pairs (N h : ℕ) (α : ℝ) :=
  (trials N h α).filter fun a => (partner h a).Prime

theorem mem_trials {N h a : ℕ} {α : ℝ} :
    a ∈ trials N h α ↔ 2 ≤ a ∧ ¬(a+h).Prime ∧
      ∃ n ∈ Ico 3 N, InWindow {0,2} n a ∧ (prm n : ℝ)^α < (a+h).minFac := by
  have he (n : ℕ) : powerCut α n < (a+h).minFac ↔ (prm n : ℝ)^α < (a+h).minFac :=
    Nat.floor_lt (by positivity)
  constructor
  · intro ha
    obtain ⟨n,hn,ht⟩ := mem_biUnion.mp ha
    obtain ⟨_,h₂,hw,hc,hq⟩ := mem_filter.mp ht
    exact ⟨h₂,hc,n,hn,hw,(he n).mp hq⟩
  · rintro ⟨h₂,hc,n,hn,hw,hq⟩
    exact mem_biUnion.mpr ⟨n,hn,mem_filter.mpr ⟨mem_range.mpr
      ((Nat.le_add_right _ _).trans_lt hw.2),h₂,hw,hc,(he n).mpr hq⟩⟩

theorem mem_pairs {N h a : ℕ} {α : ℝ} :
    a ∈ pairs N h α ↔ a ∈ trials N h α ∧ (partner h a).Prime := mem_filter

theorem pairs_antitone (N h : ℕ) : Antitone (pairs N h) := by
  intro α β hle a ha
  obtain ⟨ht,hp⟩ := mem_pairs.mp ha
  obtain ⟨h₂,hc,n,hn,hw,hq⟩ := mem_trials.mp ht
  have hp₁ : (1:ℝ) ≤ prm n := by exact_mod_cast (show 1 ≤ prm n from prm_pos n)
  exact mem_pairs.mpr ⟨mem_trials.mpr ⟨h₂,hc,n,hn,hw,
    (rpow_le_rpow_of_exponent_le hp₁ hle).trans_lt hq⟩,hp⟩

theorem member_range {n a h : ℕ} (hh : h ≤ 2) (hn : 3 ≤ n)
    (hw : InWindow {0,2} n a) : prm n < a+h ∧ a+h < prm (n+1)^2 := by
  unfold InWindow at hw
  rw [show width {0,2} = 2 by decide] at hw
  have hp : 5 ≤ prm n := by simpa only [prm_three] using prm_strictMono.monotone hn
  have h₁ : prm n + 2 < prm n^2 := by nlinarith
  omega

theorem pairs_full (N h : ℕ) (hh : h ≤ 2) : pairs N h 1 = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro a ha
  obtain ⟨h₂,hc,n,hn,hw,hq⟩ := mem_trials.mp (mem_pairs.mp ha).1
  rw [rpow_one] at hq
  have hp := Nat.minFac_prime (by omega : a+h ≠ 1)
  have he := prm_succ_le_of_prime hp (Nat.cast_lt.mp hq)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left he 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < a+h) hc)))
    (member_range hh (mem_Ico.mp hn).1 hw).2

/-- A start lost between two powers has a least prime divisor in that strip.
Both members survive through every prime strictly below this divisor. -/
theorem witness {N h a : ℕ} {α β : ℝ} (hh : h = 0 ∨ h = 2) (hβ : β ≤ 1)
    (ha : a ∈ pairs N h α \ pairs N h β) :
    ∃ n < N, InWindow {0,2} n a ∧
    ∃ q, Nat.Prime q ∧ (prm n : ℝ)^α < q ∧ (q : ℝ) ≤ (prm n : ℝ)^β ∧
      q ∣ a+h ∧ ∀ m, prm m < q → Candidate (primorial (prm m)) {0,2} a := by
  obtain ⟨hl,hu⟩ := mem_sdiff.mp ha
  obtain ⟨ht,hp⟩ := mem_pairs.mp hl
  obtain ⟨h₂,hc,n,hn,hw,hq⟩ := mem_trials.mp ht
  let q := (a+h).minFac
  have hb : (q : ℝ) ≤ (prm n : ℝ)^β := le_of_not_gt fun h' =>
    hu (mem_pairs.mpr ⟨mem_trials.mpr ⟨h₂,hc,n,hn,hw,h'⟩,hp⟩)
  have hle : q ≤ prm n := by
    have hu := hb.trans (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ prm n from prm_pos n) : (1 : ℝ) ≤ prm n) hβ)
    rw [rpow_one] at hu
    exact Nat.cast_le.mp hu
  refine ⟨n,(mem_Ico.mp hn).2,hw,q,Nat.minFac_prime (by omega),hq,hb,Nat.minFac_dvd _,?_⟩
  intro m hm i hi
  by_cases he : i = h
  · subst i
    refine coprime_primorial_iff.mpr fun r hr hr' hd => ?_
    exact (not_le_of_gt (hr'.trans_lt hm)) (Nat.minFac_le_of_dvd hr.two_le hd)
  · simp only [mem_insert, mem_singleton] at hi
    have hei : i = 2 - h := by omega
    rw [hei]
    exact candidate_of_prime hp (hm.trans_le hle |>.trans
      (member_range (show 2 - h ≤ 2 by omega) (mem_Ico.mp hn).1 hw).1)

end
end BitstringSieve.Mixed
