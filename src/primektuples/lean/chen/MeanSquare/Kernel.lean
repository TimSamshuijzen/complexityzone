import MeanSquare.Short

/-!
Sliding Fourier sums have a geometric multiplier. Its square is bounded
by a decreasing function with total mass at most 4 M J. This permits
bounds on all prefixes of lags, without a logarithmic loss.
-/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def transform (M : ℕ) (A : ℕ → ℂ) (h : ℕ) := ∑ j ∈ range M, phase (freq M j) h * A j
def response (M J h : ℕ) := ∑ t ∈ range J, phase (-freq M t) h
def envelope (M J h : ℕ) := (min (J:ℝ) (M/(h:ℝ)))^2

variable {M J x h : ℕ}

lemma grid_parseval (M : ℕ) (A : ℕ → ℂ) :
    power M (transform M A) = (M:ℝ)*power M A := by
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hc (α : ℝ) (i : ℕ) : conj (phase α i) = phase (-α) i := by
    simp [phase,e,Real.fourierChar_apply,← Complex.exp_conj]
    rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  have hf (i j : ℕ) : phase (freq M i) j = phase (freq M j) i := by
    unfold phase freq
    congr 1;ring
  have ht (i j : ℕ) : phase (-freq M i) j = phase (-freq M j) i := by
    unfold phase freq
    congr 1;ring
  apply Complex.ofReal_injective
  simp only [power,transform,Complex.ofReal_sum,Complex.ofReal_mul,he,map_sum,map_mul,hc,
    Complex.ofReal_natCast]
  rw [mul_sum]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  calc
    _ = ∑ n ∈ range M, (if n=i then (M:ℂ) else 0) * (A n * conj (A i)) := by
      refine sum_congr rfl fun n hn => ?_
      rw [← ortho (mem_range.mp hn) (mem_range.mp hi),sum_mul]
      exact sum_congr rfl fun j _ => by rw [hf n j,ht i j];ring
    _ = _ := by simp [ite_mul,hi]

lemma envelope_nonneg (M J h : ℕ) : 0 ≤ envelope M J h := sq_nonneg _

lemma envelope_le (M J : ℕ) {h : ℕ} (hh : 0 < h) :
    envelope M J h * (h:ℝ)^2 ≤ (M:ℝ)^2 := by
  rw [envelope,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

lemma response_le (J : ℕ) {r : ℕ} (hh : h < M) (hr : 0 < r)
    (he : min h (M-h) = r) : ‖response M J h‖^2 ≤ envelope M J r := by
  have hm : 0 < M := by omega
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply le_min
  · exact (norm_sum_le _ _).trans_eq (by simp)
  have hc : 4*((r:ℝ)/M) ≤ ‖e (-(h:ℝ)/M)-1‖ := by
    have hu := two_mul_norm_unitAddCircle_le_abs_sin ((h:ℝ)/M)
    rw [UnitAddCircle.norm_eq,abs_sub_round_div_natCast_eq,Nat.mod_eq_of_lt hh,he] at hu
    rw [e_step,neg_div,mul_neg,Real.sin_neg,abs_neg]
    linarith
  have hp : response M J h = ∑ t ∈ range J, (e (-(h:ℝ)/M))^t := by
    refine sum_congr rfl fun t _ => ?_
    rw [← e_pow,phase,freq]
    congr 1;ring
  have ht : ‖response M J h‖*‖e (-(h:ℝ)/M)-1‖ ≤ 2 := by
    rw [hp,← norm_mul,geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  rw [le_div_iff₀ (by positivity)]
  have he := (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ht
  field_simp at he
  linarith

private lemma envelope_mass (hm : 0 < M) (J x : ℕ) :
    ∑ i ∈ range x, envelope M J (i+1) ≤ 4*M*(J:ℝ) := by
  let d := fun i : ℕ => (M:ℝ)+J*(i:ℝ)
  let F := fun i => 4*(M:ℝ)^2*J/d i
  have hd (i) : 0 < d i := by unfold d; positivity
  have he (i : ℕ) : envelope M J (i+1) ≤ F i-F (i+1) := by
    have ht : d (i+1) = d i + J := by unfold d;push_cast;ring
    have hs : min (J:ℝ) (M/(↑(i+1:ℕ):ℝ)) * d (i+1) ≤ 2*M*(J:ℝ) := by
      let z := min (J:ℝ) (M/(↑(i+1:ℕ):ℝ))
      have h1 := mul_le_mul_of_nonneg_right (show z ≤ J from min_le_left _ _) (Nat.cast_nonneg M)
      have h2 := mul_le_mul_of_nonneg_right
        (show z * (↑(i+1:ℕ):ℝ) ≤ M from (le_div_iff₀ (by positivity)).mp (min_le_right _ _))
        (Nat.cast_nonneg J)
      change z * (M+J*(↑(i+1:ℕ):ℝ)) ≤ _
      linarith only [h1,h2]
    calc
      _ ≤ (2*M*(J:ℝ)/d (i+1))^2 := pow_le_pow_left₀ (by positivity)
        ((le_div_iff₀ (hd _)).mpr hs) 2
      _ ≤ _ := by
        unfold F
        have := hd i
        rw [ht]
        field_simp
        nlinarith [show 0 ≤ (M:ℝ)^2*J^3 by positivity]
  refine (sum_le_sum (s:=range x) (fun i _ => he i)).trans ?_
  rw [sum_range_sub']
  have hx : 0 ≤ F x := div_nonneg (by positivity) (hd _).le
  exact (sub_le_self _ hx).trans_eq (by simp [F,d];field_simp)

lemma weighted_envelope {a : ℕ → ℝ} {C : ℝ} (hm : 0 < M) (J x : ℕ) (hc : 0 ≤ C)
    (ha : ∀ t, ∑ h ∈ Icc 1 t, a h ≤ (t:ℝ)*C) :
    ∑ h ∈ Icc 1 x, envelope M J h * a h ≤ 4*M*J*C := by
  let b := fun i => envelope M J (i+1)
  have hmono (i : ℕ) : b (i+1) ≤ b i := by
    unfold b envelope
    apply pow_le_pow_left₀ (by positivity)
    apply min_le_min le_rfl
    gcongr;omega
  rw [sum_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (envelope_mass hm J x) hc)
  rw [sum_mul]
  change ∑ i ∈ range x, b i * a (i+1) ≤ ∑ i ∈ range x, b i * C
  have hs (t) : ∑ i ∈ range t, a (i+1) ≤ ∑ _i ∈ range t, C := by
    rw [← sum_one a,sum_const,card_range,nsmul_eq_mul]
    exact ha t
  have hh (f : ℕ → ℝ) :
      ∑ i ∈ range x, b i * f i =
        b (x-1)*(∑ i ∈ range x, f i) -
          ∑ i ∈ range (x-1), (b (i+1)-b i)*(∑ j ∈ range (i+1), f j) := by
    simpa only [smul_eq_mul] using sum_range_by_parts b f x
  rw [hh,hh (fun _ => C)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (hs x) (envelope_nonneg _ _ _))
    (sum_le_sum fun i _ => mul_le_mul_of_nonpos_left (hs _) (sub_nonpos.mpr (hmono i)))

end TupleTransfer.MeanSquare
