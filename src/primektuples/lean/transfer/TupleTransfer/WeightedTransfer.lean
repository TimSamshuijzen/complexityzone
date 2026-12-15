import TupleTransfer.WeightedEnvelope
import TupleTransfer.InteriorTest

/-!
# From survivor-weighted to unweighted exceptional primes

A finite family of weighted estimates with a sufficiently large
combined saving supplies its own positive lower bound on survivors.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}
variable {a q : ℕ → ℝ} {N T : ℕ} {c α : ℝ} {z : ℕ → ℕ}

def payDepth (d t : ℝ) := d * exp (-(1+t))

theorem payDepth_pos (hd : 0 < d) (t : ℝ) : 0 < payDepth d t :=
  mul_pos hd (exp_pos _)

theorem log_payDepth (hd : 0 < d) (t : ℝ) : log d - log (payDepth d t) - 1 = t := by
  rw [payDepth,log_mul hd.ne' (exp_pos _).ne',log_exp]
  ring

def smallTail (H : Finset ℕ) (x u y : ℕ) (K d A t : ℝ) : Prop :=
  2 * K * tailRatio H x u y A ≤ payDepth d t ^ 2

def checksPass (H : Finset ℕ) (x u y : ℕ) (K d : ℝ) (a q : ℕ → ℝ) (N T : ℕ) : Prop :=
  ∀ j ∈ Ico N T, smallTail H x u y K d (a j) (q j)

def credit (a q : ℕ → ℝ) (N T : ℕ) := ∑ j ∈ Ico N T, gapWeight a j * q j

theorem Segment.weighted_survival (s : Segment H x u y K) (hd : 0 < d)
    (hs : d * expectedStarts H x u ≤ roughCount H u x)
    (g : Thresholds a) (hnt : N ≤ T)
    (hj : 2 * K * mesh H u ≤ c) (hb : ∀ j ∈ Ico N T, c ≤ payDepth d (q j))
    (hl : log (rho H u) - log (rho H y) < credit a q N T)
    (hw : checksPass H x u y K d a q N T) :
    c * expectedStarts H x u < roughCount H y x := by
  by_contra! h
  have he := s.floors_budget hd hs g hnt (fun j => payDepth d (q j)) (fun j hj' =>
    ⟨payDepth_pos hd _,hj.trans (hb j hj'),
      h.trans (mul_le_mul_of_nonneg_right (hb j hj') s.initial.le),hw j hj'⟩)
  simp only [log_payDepth hd] at he
  exact (not_le.mpr hl) he

theorem Segment.unweight (s : Segment H x u y K)
    (hs : c * expectedStarts H x u ≤ roughCount H y x) (A : ℝ) :
    c * (H.card * exceptionalMass H x u y A) ≤ tailRatio H x u y A := by
  rw [tailRatio,le_div_iff₀ s.initial]
  have hg (i : ℕ) (hi : i ∈ stages u y) :
      charge H x A i * (c * expectedStarts H x u) ≤
        charge H x A i * alive H x (i+1) := by
    have hh := alive_anti H x (show i+1 ≤ Depth.cutoff y from (mem_Ico.mp hi).2)
    rw [alive_cut] at hh
    exact mul_le_mul_of_nonneg_left (hs.trans hh) (charge_nn _ _ _ _)
  have he := sum_le_sum hg
  rw [← sum_mul] at he
  change exceptionalMass H x u y A * _ ≤ weightedMass H x u y A at he
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) H.card)]

theorem Segment.weighted_transfer (s : Segment H x u y K) (hd : 0 < d)
    (hs : d * expectedStarts H x u ≤ roughCount H u x)
    (g : Thresholds a) (hnt : N ≤ T) (hc : 0 < c)
    (hj : 2 * K * mesh H u ≤ c) (hb : ∀ j ∈ Ico N T, c ≤ payDepth d (q j))
    (hl : log (rho H u) - log (rho H y) < credit a q N T)
    (hw : checksPass H x u y K d a q N T) :
    c * expectedStarts H x u < roughCount H y x ∧
    (∀ A : ℝ, c * (H.card * exceptionalMass H x u y A) ≤ tailRatio H x u y A) ∧
    ∀ A ≥ K / c, exceptionalMass H x u y A = 0 := by
  have hh := s.weighted_survival hd hs g hnt hj hb hl hw
  refine ⟨hh,s.unweight hh.le,?_⟩
  intro A hA
  have hp := (div_pos s.kp hc).le.trans hA
  refine s.no_exceptions hp ?_
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hA) s.initial.le
  rw [mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left hh.le hp)

end
end TupleTransfer.Lower
