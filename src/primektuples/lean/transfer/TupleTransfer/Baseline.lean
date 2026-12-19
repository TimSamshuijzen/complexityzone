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

local instance (z : ℕ) : NeZero (primorial z) := ⟨(primorial_pos z).ne'⟩

def correction (H : Finset ℕ) (z b x : ℕ) := aggregate H z b x (interaction H)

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

theorem decomposition (H : Finset ℕ) (z x : ℕ) (hb : 0 < b) :
    normalized H x = baseline H z b x + correction H z b x := by
  rw [normalized,tuple_count_eq,← cells_sum (primorial z) hb]
  simp only [expand_cell,sum_add_distrib,add_mul,add_div,sum_mul,sum_div,
    baseline,correction,aggregate]

end
end TupleTransfer
