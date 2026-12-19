import BitstringSieve.SingularSeries

/-!
# Shared definitions for the primorial shift average

The fixed-modulus argument and the quantitative Chen argument use the
same cells, local rates, normalized counts and moving windows.
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer
noncomputable section

variable {q : ℕ}

noncomputable def edge (u : ℝ) (x : ℕ) :=
  if u = 0 then 0 else ⌊u*x⌋₊+1

noncomputable def segment (r : ZMod q) (u : ℝ) (x : ℕ) :=
  (range (edge u x)).filter fun n : ℕ => (n : ZMod q) = r

noncomputable def primeBit (h n : ℕ) : ℝ := if (n+h).Prime then 1 else 0

noncomputable def rate (a : ZMod q) : ℝ :=
  if IsUnit a then (q.totient:ℝ)⁻¹ else 0

def freq (s : Finset ℕ) (h : ℕ) := (∑ n ∈ s, primeBit h n) / (s.card:ℝ)

def independent (H s : Finset ℕ) := (s.card:ℝ) * ∏ h ∈ H, freq s h

noncomputable def cell (q b i x : ℕ) (r : ZMod q) :=
  segment r (((i+1:ℕ):ℝ)/b) x \ segment r ((i:ℝ)/b) x

theorem rates_product (H : Finset ℕ) (r : ZMod q) :
    (∏ h ∈ H, (q:ℝ) * rate (r+(h:ZMod q))) =
      if ResidueCandidate q H r then ((q:ℝ)/q.totient)^H.card else 0 := by
  by_cases hc : ResidueCandidate q H r
  · rw [if_pos hc,← prod_const]
    apply prod_congr rfl
    intro h hh
    rw [rate,if_pos (hc h hh),div_eq_mul_inv]
  rw [if_neg hc]
  unfold ResidueCandidate at hc
  obtain ⟨h,hs⟩ := not_forall.mp hc
  obtain ⟨hh,hn⟩ := Classical.not_imp.mp hs
  exact prod_eq_zero hh (by rw [rate,if_neg hn,mul_zero])

theorem sum_rates (H : Finset ℕ) (q : ℕ) [NeZero q] :
    (∑ r : ZMod q, ∏ h ∈ H, (q:ℝ) * rate (r+(h:ZMod q))) =
      (candidateCount q H : ℝ) * ((q:ℝ)/q.totient)^H.card := by
  simp_rw [rates_product]
  rw [← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card,candidateCount_eq_residueCount,residueCount]

local instance (z : ℕ) : NeZero (primorial z) := ⟨(primorial_pos z).ne'⟩

/-- Sum a statistic over cells, with the normalization of the tuple count. -/
def aggregate (H : Finset ℕ) (z b x : ℕ) (f : Finset ℕ → ℝ) :=
  ∑ i ∈ range b, ∑ r : ZMod (primorial z),
    f (cell (primorial z) b i x r) * Real.log x ^ H.card / x

def baseline (H : Finset ℕ) (z b x : ℕ) := aggregate H z b x (independent H)

def normalized (H : Finset ℕ) (x : ℕ) := (tupleCount H x : ℝ) * Real.log x ^ H.card / x

theorem tuple_count_eq (H : Finset ℕ) (x : ℕ) :
    (tupleCount H x : ℝ) = ∑ n ∈ range (x+1), ∏ h ∈ H, primeBit h n := by
  have he (n : ℕ) : (∏ h ∈ H, primeBit h n) =
      if ∀ h ∈ H, (n+h).Prime then (1:ℝ) else 0 := by
    split
    · rename_i hp
      exact prod_eq_one (fun h hh => if_pos (hp h hh))
    · rename_i hp
      obtain ⟨h,hh⟩ := not_forall.mp hp
      obtain ⟨hh,hn⟩ := Classical.not_imp.mp hh
      exact prod_eq_zero hh (if_neg hn)
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- The number of allowed perturbations of each free offset. -/
def choices (q b x : ℕ) := x / (b*q) + 1

def window (q b x n : ℕ) := (range (choices q b x)).image (fun t => n + q*t)

def movingFactor (q b x : ℕ) (s : Finset ℕ) (h : ℕ) :=
  (∑ y ∈ s, primeBit h y) * Real.log x / choices q b x

def score (H : Finset ℕ) (a q b x n : ℕ) (s : Finset ℕ) :=
  primeBit a n * Real.log x / x * ∏ h ∈ H.erase a, movingFactor q b x s h

def box (H : Finset ℕ) (a q b x : ℕ) :=
  ∑ n ∈ range (x+1), score H a q b x n (window q b x n)

end
end TupleTransfer
