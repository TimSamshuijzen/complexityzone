import MeanSquare.Parseval

/-! Bounds on root mean squares over the positive gaps 1 through x. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

structure RMS (x : ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  le : energy x f ≤ x*a^2

namespace RMS
variable {x : ℕ} {a b : ℝ} {f g : ℕ → ℝ}

lemma of_abs (ha : 0 ≤ a) (hf : ∀ i ∈ Icc 1 x, |f i| ≤ a) : RMS x f a := by
  refine ⟨ha,(sum_le_sum (g:=fun _ => a^2) ?_).trans (by simp [Nat.card_Icc])⟩
  intro i hi
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf i hi) 2

lemma weaken (hf : RMS x f a) (hab : a ≤ b) : RMS x f b :=
  ⟨hf.nn.trans hab,hf.le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.nn hab 2) (Nat.cast_nonneg _))⟩

lemma mono (hg : RMS x g a) (hf : ∀ i ∈ Icc 1 x, |f i| ≤ |g i|) : RMS x f a := by
  refine ⟨hg.nn,(sum_le_sum ?_).trans hg.le⟩
  intro i hi
  exact sq_le_sq.mpr (hf i hi)

lemma smul (hf : RMS x f a) (hb : 0 ≤ b) : RMS x (fun i => b*f i) (b*a) := by
  refine ⟨mul_nonneg hb hf.nn,?_⟩
  simp only [energy,mul_pow,← mul_sum]
  rw [mul_left_comm (x:ℝ)]
  exact mul_le_mul_of_nonneg_left hf.le (sq_nonneg _)

lemma add (hf : RMS x f a) (hg : RMS x g b) :
    RMS x (fun i => f i + g i) (a+b) := by
  have ha := hf.nn
  have hb := hg.nn
  have hu : ∑ i ∈ Icc 1 x, f i*g i ≤ (x:ℝ)*a*b := by
    have hc := (sum_mul_sq_le_sq_mul_sq (Icc 1 x) f g).trans
      (mul_le_mul hf.le hg.le (energy_nonneg _ _) (by positivity))
    exact le_of_sq_le_sq (hc.trans_eq (by ring)) (by positivity)
  have he : energy x (fun i => f i+g i) =
      energy x f + energy x g + 2 * ∑ i ∈ Icc 1 x, f i*g i := by
    unfold energy
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  exact ⟨add_nonneg ha hb,by rw [he];linarith only [hf.le,hg.le,hu]⟩

lemma sub (hf : RMS x f a) (hg : RMS x g b) :
    RMS x (fun i => f i - g i) (a+b) := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.mono (by intro i _;simp))

lemma sum {ι : Type} (s : Finset ι) {F : ι → ℕ → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, RMS x (F i) (A i)) :
    RMS x (fun n => ∑ i ∈ s, F i n) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact of_abs le_rfl (by simp)
  | @insert i s hn ih =>
    simp only [sum_insert hn]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma limit {F : ℕ → ℕ → ℝ} {A : ℕ → ℝ} (h : ∀ᶠ n in atTop, RMS n (F n) (A n))
    (ha : Tendsto A atTop (nhds 0)) :
    Tendsto (fun n : ℕ => energy n (F n)/n) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (energy_nonneg _ _) (Nat.cast_nonneg _)) ?_ (show Tendsto (fun n => A n ^ 2) atTop
      (nhds 0) by simpa using ha.pow 2)
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  exact (div_le_iff₀ (by positivity)).mpr ((hn.le).trans_eq (mul_comm _ _))

end RMS

end TupleTransfer.MeanSquare
