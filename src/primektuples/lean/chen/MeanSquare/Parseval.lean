import MeanSquare.Fourier

/-!
Sample the Fourier transform on a grid of size 2x+1. Orthogonality recovers
every n+h needed for the noncyclic correlation, even when n+h > x.
-/

open scoped ComplexConjugate
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def freq (M j : ℕ) := (j:ℝ)/M
def corr (x : ℕ) (f g : ℕ → ℝ) (h : ℕ) :=
  ∑ i ∈ range x, f (i+1)*g (i+1+h)
def energy (x : ℕ) (f : ℕ → ℝ) := ∑ h ∈ Icc 1 x, f h ^ 2

lemma energy_nonneg (x : ℕ) (f : ℕ → ℝ) : 0 ≤ energy x f := sum_nonneg fun _ _ => sq_nonneg _

lemma e_pow (z : ℝ) (j : ℕ) : e (j*z) = e z ^ j := by
  induction j with
  | zero => simp [e_eq];exact ⟨0,by simp⟩
  | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,e_add,ih,pow_succ]

lemma ft_neg (f : ℕ → ℝ) (x : ℕ) (α : ℝ) : ft f x (-α) = conj (ft f x α) := by
  simp only [ft,map_sum,map_mul,Complex.conj_ofReal,phase,e,Real.fourierChar_apply,
    ← Complex.exp_conj]
  refine sum_congr rfl fun i _ => ?_
  simp

variable {i n M x : ℕ}

lemma ortho (hi : i < M) (hn : n < M) :
    ∑ j ∈ range M, phase (freq M j) i * phase (-freq M j) n =
      if i=n then (M:ℂ) else 0 := by
  have hm : 0 < M := by omega
  let z := ((i:ℝ)-n)/M
  have h (j : ℕ) : phase (freq M j) i * phase (-freq M j) n = e z ^ j := by
    rw [phase,phase,← e_add,← e_pow]
    unfold freq z
    congr 1; ring
  simp_rw [h]
  split_ifs with he
  · subst n
    have hz : e z = 1 := (e_eq z).mpr ⟨0,by simp [z]⟩
    simp [hz]
  have h0 : e z ≠ 1 := by
    rw [ne_eq,e_eq]; rintro ⟨a,ha⟩
    have hz : (i:ℝ)-n=a*M := (div_eq_iff (by positivity)).mp ha
    have hd : n ≡ i [MOD M] := Nat.modEq_iff_dvd.mpr
      ⟨a,by rw [mul_comm];exact_mod_cast hz⟩
    exact he (hd.eq_of_lt_of_lt hn hi).symm
  have h1 : e z ^ M = 1 := by
    rw [← e_pow,e_eq]
    exact ⟨(i:ℤ)-n,by unfold z; push_cast; field_simp⟩
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr h0)
  rw [geom_sum_mul,h1,sub_self]

lemma invert (f : ℕ → ℝ) (hx : x < M) (hi : 1 ≤ i) (hu : i ≤ x) :
    ∑ j ∈ range M, phase (freq M j) i * ft f x (-freq M j) = (M:ℂ)*f i := by
  have hft (α : ℝ) : ft f x α = ∑ n ∈ Icc 1 x, (f n:ℂ)*phase α n :=
    (sum_one (fun n => (f n:ℂ)*phase α n) x).symm
  simp_rw [hft,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ n ∈ Icc 1 x, (f n:ℂ)*(if i=n then (M:ℂ) else 0) := by
      refine sum_congr rfl fun n hn => ?_
      rw [← ortho (hu.trans_lt hx) ((mem_Icc.mp hn).2.trans_lt hx),mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by simp [mul_ite,mem_Icc.mpr ⟨hi,hu⟩,mul_comm]

lemma parseval (f : ℕ → ℝ) (hx : x < M) :
    ∑ j ∈ range M, ‖ft f x (freq M j)‖^2 = (M:ℝ)*energy x f := by
  apply Complex.ofReal_injective
  have he (z : ℂ) : (‖z‖:ℂ)^2 = z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
    he,← ft_neg]
  have hf (j : ℕ) : ft f x (freq M j) =
      ∑ n ∈ Icc 1 x, (f n:ℂ)*phase (freq M j) n :=
    (sum_one (fun n => (f n:ℂ)*phase (freq M j) n) x).symm
  simp only [hf,sum_mul,energy,Complex.ofReal_sum,Complex.ofReal_pow,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [mul_assoc,← mul_sum]
  rw [invert f hx (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  ring

lemma triple (f g b : ℕ → ℝ) (hx : 2*x < M) :
    ∑ j ∈ range M, ft b x (freq M j) * ft f x (freq M j) * ft g (2*x) (-freq M j) =
      (M:ℂ)*↑(∑ h ∈ Icc 1 x, b h * corr x f g h : ℝ) := by
  have hf (α : ℝ) : ft b x α = ∑ n ∈ Icc 1 x, (b n:ℂ)*phase α n :=
    (sum_one (fun n => (b n:ℂ)*phase α n) x).symm
  simp only [hf,sum_mul,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have hw (α : ℝ) : ft f x α = ∑ n ∈ range x, (f (n+1):ℂ)*phase α (n+1) := rfl
  simp only [hw,corr,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hh' := mem_Icc.mp hh
  have he := invert (i:=i+1+h) g hx (by omega) (by omega)
  calc
    _ = (b h:ℂ)*f (i+1)*(∑ j ∈ range M, phase (freq M j) (i+1+h) *
        ft g (2*x) (-freq M j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [phase_add _ (i+1) h]
      ring
    _ = _ := by rw [he]; ring

lemma bessel (f g : ℕ → ℝ) (x : ℕ) {B : ℝ} (hb : ∀ α, ‖ft g (2*x) α‖ ≤ B) :
    energy x (corr x f g) ≤ B^2 * energy x f := by
  let M := 2*x+1
  let b := corr x f g
  have hm : (0:ℝ) < M := by unfold M; positivity
  have hx : x < M := by unfold M; omega
  have he := triple (x:=x) (M:=M) f g b (by unfold M; omega)
  have he' : ∑ h ∈ Icc 1 x, b h * corr x f g h = energy x b := by
    simp only [energy,sq,b]
  rw [he'] at he
  let U := fun j => ‖ft b x (freq M j)‖
  let V := fun j => ‖ft f x (freq M j)‖
  have h : (M:ℝ)*energy x b ≤ (∑ j ∈ range M, U j * V j)*B := by
    have hh := norm_sum_le (range M) fun j => ft b x (freq M j) * ft f x (freq M j) *
      ft g (2*x) (-freq M j)
    rw [he,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (energy_nonneg _ _)] at hh
    refine hh.trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  have hc := sum_mul_sq_le_sq_mul_sq (range M) U V
  change _ ≤ (∑ j ∈ range M, ‖ft b x (freq M j)‖^2) *
    (∑ j ∈ range M, ‖ft f x (freq M j)‖^2) at hc
  rw [parseval b hx,parseval f hx] at hc
  rcases (energy_nonneg x b).eq_or_lt with h0 | hp
  · change energy x b ≤ _
    rw [← h0]
    exact mul_nonneg (sq_nonneg _) (energy_nonneg _ _)
  have ht := pow_le_pow_left₀ (mul_nonneg hm.le hp.le) h 2
  rw [mul_pow (∑ j ∈ range M, U j * V j)] at ht
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (M:ℝ)^2*energy x b by positivity)).mp
  change (M:ℝ)^2*energy x b * energy x b ≤ _
  linarith only [ht.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg B))]

end TupleTransfer.MeanSquare
