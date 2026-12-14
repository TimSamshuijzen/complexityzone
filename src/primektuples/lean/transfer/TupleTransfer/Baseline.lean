import TupleTransfer.Cells
import TupleTransfer.Interaction

/-!
# The independent count has the sieve's singular series

The progression theorem applies with a fixed modulus. The sum over
residues counts exactly the classes surviving the bitstring sieve.
No joint distribution of shifted primes is used in this calculation.
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

noncomputable section

variable {q b : ℕ} [NeZero q]

theorem freq_limit (hb : 0 < b) (i : ℕ) (r : ZMod q) (h : ℕ) :
    Tendsto (fun x : ℕ => freq (cell q b i x r) h * Real.log x)
      atTop (𝓝 ((q:ℝ) * rate (r+(h:ZMod q)))) := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have ht := (cell_prime b i r h).div (cell_size b i r) (by positivity)
  have he (a : ℝ) : 1/b*a / (1/(b:ℝ)/q) = q*a := by field_simp; ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (x:ℝ) ≠ 0),freq]
  ring

theorem independent_limit (H : Finset ℕ) (hb : 0 < b) (i : ℕ) (r : ZMod q) :
    Tendsto (fun x : ℕ => independent H (cell q b i x r) * Real.log x ^ H.card / x)
      atTop (𝓝 (1/b/(q:ℝ) * ∏ h ∈ H, (q:ℝ) * rate (r+(h:ZMod q)))) := by
  refine ((cell_size b i r).mul
    (tendsto_finset_prod H (fun h _ => freq_limit hb i r h))).congr (fun x => ?_)
  simp only [independent,Pi.mul_apply,prod_mul_distrib,prod_const]
  ring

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
  push_neg at hc
  obtain ⟨h,hh,hn⟩ := hc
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

def correction (H : Finset ℕ) (z b x : ℕ) := aggregate H z b x (interaction H)

def normalized (H : Finset ℕ) (x : ℕ) := (tupleCount H x : ℝ) * Real.log x ^ H.card / x

theorem baseline_fixed (H : Finset ℕ) (z : ℕ) (hb : 0 < b) :
    Tendsto (baseline H z b) atTop (𝓝 (singularPartial H z)) := by
  have ht := tendsto_finset_sum (range b) fun i _ =>
    tendsto_finset_sum (univ : Finset (ZMod (primorial z))) fun r _ =>
      independent_limit H hb i r
  have hq : (0:ℝ) < primorial z := Nat.cast_pos.mpr (primorial_pos z)
  have hp : (0:ℝ) < (primorial z).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (primorial_pos z))
  simp only [← mul_sum,sum_rates,sum_const,nsmul_eq_mul,card_range] at ht
  unfold baseline aggregate
  convert ht using 2
  rw [singularPartial,rho_single_eq,rho,div_pow,div_pow]
  field_simp
  ring

theorem tuple_count_eq (H : Finset ℕ) (x : ℕ) :
    (tupleCount H x : ℝ) = ∑ n ∈ range (x+1), ∏ h ∈ H, primeBit h n := by
  have he (n : ℕ) : (∏ h ∈ H, primeBit h n) =
      if ∀ h ∈ H, (n+h).Prime then (1:ℝ) else 0 := by
    split
    · rename_i hp
      exact prod_eq_one (fun h hh => if_pos (hp h hh))
    · rename_i hp
      push_neg at hp
      obtain ⟨h,hh,hn⟩ := hp
      exact prod_eq_zero hh (if_neg hn)
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem decomposition (H : Finset ℕ) (z x : ℕ) (hb : 0 < b) :
    normalized H x = baseline H z b x + correction H z b x := by
  rw [normalized,tuple_count_eq,← cells_sum (primorial z) hb]
  simp only [expand_cell,sum_add_distrib,add_mul,add_div,sum_mul,sum_div,
    baseline,correction,aggregate]

end
end TupleTransfer
