import PowerRange.BandDual

/-! Moving the upper cutoff on the Λ divisor transfers a signed sum of
dyadic blocks from Type I to Type II. This identity holds for any test
function, including an individual Fourier phase or a short prefix. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Real
noncomputable section
namespace TupleTransfer.MeanSquare.RootBands

variable {N J j W U V : ℕ}

def Energy (J : ℕ) (f : ℕ → ℂ) := ∑ i ∈ range J, ‖f i‖^2

namespace Switch

def scales (N : ℕ) := Icc (Nat.log 2 (0+1)) (Nat.log 2 N)

/-- The initial segment and the linear Type I term in the block
containing the multiplier m. -/
def entry (N U V : ℕ) (f : ℕ → ℂ) (m : ℕ) :=
  (if m ≤ U then Λ m • f m else 0) +
  (if m ≤ U*V then vaughanVonMangoldtTypeICoeff U V m •
    ∑ k ∈ Ioc 0 (N/m), f (m*k) else 0)

def part (N U V : ℕ) (f : ℕ → ℂ) :=
  (∑ m ∈ Ioc 0 (min N U), Λ m • f m) +
  ∑ m ∈ Ioc 0 (min N (U*V)), vaughanVonMangoldtTypeICoeff U V m •
    ∑ k ∈ Ioc 0 (N/m), f (m*k)

def delta (N W U V : ℕ) (f : ℕ → ℂ) (t : ℕ) :=
  ∑ m ∈ dyadicBlock 0 N t, (entry N U V f m - entry N W V f m)

private lemma total (N U V : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Ioc 0 N, entry N U V f m = part N U V f := by
  have he (d : ℕ) : (Ioc 0 N).filter (· ≤ d) = Ioc 0 (min N d) := by
    ext; simp [mem_Ioc];tauto
  simp only [entry,sum_add_distrib,← sum_filter,he,part]

theorem sum_delta (N W U V : ℕ) (f : ℕ → ℂ) :
    ∑ t ∈ scales N, delta N W U V f t = part N U V f - part N W V f := by
  unfold scales delta
  rw [← sum_Ioc_eq_sum_dyadic,sum_sub_distrib,total,total]

/-- Every cofactor at most V cancels when the blocks are combined. -/
theorem transfer (hw : W ≤ U) (N V : ℕ) (f : ℕ → ℂ) :
    ∑ t ∈ scales N, delta N W U V f t =
      ∑ m ∈ Ioc W U, Λ m • ∑ k ∈ Ioc V (N/m),
        vaughanTypeIICoeff (R:=ℝ) V k • f (m*k) := by
  let D := N/(V+1)
  let g (m : ℕ) := Λ m • ∑ k ∈ Ioc V (N/m),
    vaughanTypeIICoeff (R:=ℝ) V k • f (m*k)
  have cut (w : ℕ) : ∑ m ∈ Ioc w D, g m = ∑ m ∈ Ioc w (max D U), g m := by
    refine sum_subset (Ioc_subset_Ioc_right (le_max_left _ _)) ?_
    intro m hm hn
    have hh := (mem_Ioc.mp hm).1
    have hd : D < m := lt_of_not_ge (fun h => hn (mem_Ioc.mpr ⟨hh,h⟩))
    have hv : N/m < V+1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < m),mul_comm]
      exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos V)).mp hd
    simp [g,Ioc_eq_empty_of_le (show N/m ≤ V by omega)]
  have he := sum_Ioc_consecutive g hw (le_max_right D U)
  rw [← cut,← cut] at he
  rw [sum_delta]
  have h := (sum_Ioc_vonMangoldt_smul_eq_vaughan N U V f).symm.trans
    (sum_Ioc_vonMangoldt_smul_eq_vaughan N W V f)
  unfold g D at he
  rw [← he] at h
  unfold part
  linear_combination (norm := abel) h

/-- The real sum over ordered pairs of *distinct* scales. -/
def off (S : Finset ℕ) (F : ℕ → ℂ) : ℝ :=
  ∑ t ∈ S, ∑ u ∈ S.erase t, (F t * conj (F u)).re

theorem expand (S : Finset ℕ) (F : ℕ → ℂ) :
    off S F + ∑ t ∈ S, ‖F t‖^2 = ‖∑ t ∈ S, F t‖^2 := by
  have he (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  unfold off
  rw [he,map_sum,sum_mul,Complex.re_sum,← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [he,mul_sum,Complex.re_sum]
  exact sum_erase_add _ _ ht

/-- A test supported below the first possible product in the remaining
Type II rectangle has exact cancellation on the original N-grid. -/
theorem cancel (hw : W ≤ U) (f : ℕ → ℂ)
    (hf : ∀ n, (W+1)*(V+1) ≤ n → n ≤ N → f n = 0) :
    off (scales N) (delta N W U V f) =
      -∑ t ∈ scales N, ‖delta N W U V f t‖^2 := by
  apply eq_neg_of_add_eq_zero_left
  rw [expand,transfer hw]
  have hz (m) (hm : m ∈ Ioc W U) (k) (hk : k ∈ Ioc V (N/m)) : f (m*k) = 0 := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
    have hm' := (mem_Ioc.mp hm).1
    apply hf _ (Nat.mul_le_mul hm' hl)
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hu
  rw [sum_eq_zero (s:=Ioc W U) (f:=fun m => Λ m • ∑ k ∈ Ioc V (N/m),
      vaughanTypeIICoeff (R:=ℝ) V k • f (m*k))
    (fun m hm => by rw [sum_eq_zero (fun k hk => by rw [hz m hm k hk,smul_zero]),smul_zero]),norm_zero,zero_pow (by decide : 2 ≠ 0)]

private lemma coeff_prime {p : ℕ} (hp : p.Prime) (U V : ℕ) (hv : 0 < V) :
    vaughanVonMangoldtTypeICoeff U V p = -(if p ≤ U then log p else 0) := by
  rw [vaughanVonMangoldtTypeICoeff_apply,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d k =>
      truncLe U Λ d * truncLe V (ArithmeticFunction.moebius : ArithmeticFunction ℝ) k),
    hp.divisors]
  simp [hp.ne_one.symm,truncLe_apply,ArithmeticFunction.vonMangoldt_apply_prime hp,
    Nat.div_self hp.pos,show 1 ≤ V from hv]

/-- At the single product 2p, the block containing p contributes
-log p while the full sum vanishes. This witnesses strict cancellation
for every prime p ≥ 5 crossing the cutoff, on the full N-grid. -/
theorem strict_cancel {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hw : 1 ≤ W)
    (hl : W < p) (hu : p ≤ U) (hv : p ≤ V) (hn : 2*p ≤ N) :
    off (scales N) (delta N W U V (fun n => if n = 2*p then 1 else 0)) ≤
      -(log p)^2 := by
  let f := fun n : ℕ => if n = 2*p then (1:ℂ) else 0
  let t := Nat.log 2 p
  have ht : t ∈ scales N := by
    rw [scales,mem_Icc]
    exact ⟨Nat.log_mono_right hp.pos,Nat.log_mono_right (by omega)⟩
  have h1 : 2^t ≤ p := Nat.pow_log_le_self _ hp.ne_zero
  have h2 : p < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have h3 : 3 ≤ 2^t := by rw [pow_succ] at h2;omega
  have he (m) (hm : m ∈ dyadicBlock 0 N t) : 3 ≤ m ∧ m < 2*p := by
    obtain ⟨_,ha,hb⟩ := mem_dyadicBlock_iff.mp hm
    rw [pow_succ] at hb
    omega
  have h0 (m) (hm : m ∈ dyadicBlock 0 N t) (hne : m ≠ p) (k : ℕ) : f (m*k) = 0 := by
    refine if_neg fun hk => ?_
    obtain ⟨h4,hlt⟩ := he m hm
    have hkp : k < p := by
      by_contra! h
      have hh := Nat.mul_le_mul h4 h
      omega
    have hk0 : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hk;omega
    have hm' : p ∣ m := (hp.dvd_mul.mp (show p ∣ m*k by rw [hk];simp)).resolve_right
      (fun hh => hkp.not_ge (Nat.le_of_dvd hk0 hh))
    obtain ⟨b,hb⟩ := hm'
    have hb' : b < 2 := (Nat.mul_lt_mul_left hp.pos).mp (by rw [← hb,mul_comm];omega)
    rcases (show b = 0 ∨ b = 1 by omega) with hb'|hb' <;> simp [hb'] at hb <;> omega
  have ht' : delta N W U V f t = -(log p : ℂ) := by
    unfold delta
    rw [sum_eq_single p]
    · have hsum : ∑ k ∈ Ioc 0 (N/p), f (p*k) = 1 := by
        rw [sum_eq_single 2]
        · simp [f,mul_comm p 2]
        · intro k _ hne
          exact if_neg (fun h => hne (Nat.eq_of_mul_eq_mul_left hp.pos
            (h.trans (mul_comm 2 p))))
        · exact fun h => False.elim (h (mem_Ioc.mpr ⟨by decide,(Nat.le_div_iff_mul_le hp.pos).mpr hn⟩))
      have hpu : p ≤ U*V := hu.trans (Nat.le_mul_of_pos_right _ (by omega))
      have hfp : f p = 0 := if_neg (by omega)
      simp [entry,hsum,coeff_prime hp _ _ (by omega : 0 < V),hu,hl.not_ge,hpu,hfp,
        Complex.real_smul]
    · intro m hm hne
      have hf : f m = 0 := if_neg (he m hm).2.ne
      simp [entry,hf,h0 m hm hne]
    · exact fun h => False.elim (h (mem_dyadicBlock_iff.mpr ⟨mem_Ioc.mpr
        ⟨hp.pos,by omega⟩,h1,h2⟩))
  change off (scales N) (delta N W U V f) ≤ _
  rw [cancel (hl.le.trans hu) f (by
    intro n hlo _
    have h := Nat.mul_le_mul (show 2 ≤ W+1 by omega) (show p+1 ≤ V+1 by omega)
    exact if_neg (by omega))]
  apply neg_le_neg
  refine le_trans ?_ (single_le_sum (f:=fun u => ‖delta N W U V f u‖^2) (fun _ _ => sq_nonneg _) ht)
  rw [ht',norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Switch

end TupleTransfer.MeanSquare.RootBands
