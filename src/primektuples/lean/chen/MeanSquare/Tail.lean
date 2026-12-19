import MeanSquare.RMS
import Mathlib.Analysis.PSeries

/-!
A summable majorant in mean square. At a new prime p the large value
of the factor occurs only on multiples of p. Dividing by p preserves
all earlier factors, so the estimate stays uniform even for D s > x.
-/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def cost (p : ℕ) := 6 / (p:ℝ)^(3/2:ℝ)
def mass (s : Finset ℕ) := ∏ p ∈ s, cost p
def budget (R : ℕ) := ∑ s ∈ family R, mass s
def total := ⨆ R, budget R

variable {p x R : ℕ} {s : Finset ℕ}

lemma cost_nonneg (p : ℕ) : 0 ≤ cost p := by unfold cost; positivity
lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass s := prod_nonneg fun p _ => cost_nonneg p

private lemma cost_le (hp : p.Prime) :
    1/((p:ℝ)-1)^4 + 1/((p:ℝ)-1)^2/p ≤ cost p ^ 2 := by
  have ht := prime_two hp
  have ha : (0:ℝ) < p := by linarith
  have hb : (0:ℝ) < p-1 := by linarith
  rw [cost,div_pow,← Real.rpow_mul_natCast ha.le,
    show (3/2:ℝ)*(↑(2:ℕ)) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  calc
    _ ≤ 1/((p:ℝ)/2)^4 + 1/((p:ℝ)/2)^2/p := by gcongr <;> linarith
    _ ≤ _ := by field_simp; linarith

-- The multiple-counting argument also used in TupleTransfer/GapMoment.
private lemma multiples (hp : p.Prime) (hn : p ∉ s) (hs : Good s) (x : ℕ) :
    ∑ h ∈ (Icc 1 x).filter (p ∣ ·), main s h ^ 2 = energy (x/p) (main s) := by
  have he : (Icc 1 x).filter (p ∣ ·) = (Icc 1 (x/p)).image (p * ·) := by
    ext h
    constructor
    · intro hmem
      obtain ⟨hl,hd⟩ := mem_filter.mp hmem
      obtain ⟨j,rfl⟩ := hd
      obtain ⟨hpos,hmax⟩ := mem_Icc.mp hl
      refine mem_image.mpr ⟨j,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
    · intro hmem
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
      obtain ⟨hpos,hmax⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hpos,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hmax⟩,dvd_mul_right _ _⟩
  rw [he,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he)]
  refine sum_congr rfl fun j _ => congrArg (· ^ 2) (prod_congr rfl fun q hq => ?_)
  have hnd : ¬ q ∣ p := by
    intro hd
    exact hn (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hd) ▸ hq)
  simp only [u,localWeight,(hs q hq).dvd_mul,hnd,false_or]

lemma main_bound (hs : Good s) (x : ℕ) : RMS x (main s) (mass s) := by
  refine ⟨mass_nonneg _,?_⟩
  induction s using Finset.induction_on generalizing x with
  | empty => simp [main,mass,energy,Nat.card_Icc]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' := hs.sub (subset_insert p s)
    let A := 1/((p:ℝ)-1)^4
    let B := 1/((p:ℝ)-1)^2
    have hA : 0 ≤ A := by unfold A; positivity
    have hB : 0 ≤ B := by unfold B; positivity
    have he (h : ℕ) : main (insert p s) h ^ 2 ≤
        A * main s h ^ 2 + (if p ∣ h then B * main s h ^ 2 else 0) := by
      rw [show main (insert p s) h = u p h * main s h from prod_insert hn,mul_pow]
      unfold u localWeight
      split_ifs with h
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        simp [B]
      unfold A
      simp only [div_pow,neg_sq,one_pow,add_zero]
      have ht : 0 < (p:ℝ)-1 := by linarith [prime_two hp]
      field_simp
      exact le_rfl
    refine (sum_le_sum (s:=Icc 1 x) (fun h _ => he h)).trans ?_
    rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,multiples hp hn hs']
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hs' x) hA)
      (mul_le_mul_of_nonneg_left ((ih hs' (x/p)).trans
        (mul_le_mul_of_nonneg_right Nat.cast_div_le (sq_nonneg _))) hB)).trans ?_
    rw [show mass (insert p s) = cost p * mass s from prod_insert hn,mul_pow]
    have hu : A+B/p ≤ cost p ^ 2 := cost_le hp
    exact le_trans (le_of_eq (by ring : _ = (A+B/p)*((x:ℝ)*mass s ^ 2)))
      ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring))

lemma sub_family (hz : R ≤ x) : family R ⊆ family x := by
  intro s h
  obtain ⟨hg,hd⟩ := mem_family.mp h
  exact mem_family.mpr ⟨hg,hd.trans hz⟩

lemma budget_bdd : BddAbove (Set.range budget) := by
  have hc : Summable cost := by
    unfold cost
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left 6
  refine ⟨exp (∑' p, cost p),?_⟩
  rintro _ ⟨R,rfl⟩
  calc
    budget R ≤ ∑ t ∈ (primes R).powerset, mass t :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => mass_nonneg t
    _ = ∏ p ∈ primes R, (1+cost p) := (prod_one_add _).symm
    _ ≤ exp (∑ p ∈ primes R, cost p) := by
      rw [Real.exp_sum]
      exact prod_le_prod (fun p _ => add_nonneg zero_le_one (cost_nonneg p)) fun p _ =>
        by rw [add_comm]; exact add_one_le_exp _
    _ ≤ _ := exp_le_exp.mpr (hc.sum_le_tsum _ (fun p _ => cost_nonneg p))

lemma budget_le (R : ℕ) : budget R ≤ total := le_ciSup budget_bdd R

lemma budget_limit : Tendsto budget atTop (nhds total) :=
  tendsto_atTop_ciSup (fun _ _ h => sum_le_sum_of_subset_of_nonneg (sub_family h)
    fun t _ _ => mass_nonneg t) budget_bdd

lemma approx_bound (R x : ℕ) : RMS x (approx R) total :=
  (RMS.sum (family R) (fun _ ht => main_bound (mem_family.mp ht).1 x)).weaken (budget_le R)

lemma cutoff_limit : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : 16 ≠ 0)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

end TupleTransfer.MeanSquare
