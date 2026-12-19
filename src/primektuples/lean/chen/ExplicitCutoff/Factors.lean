import ExplicitCutoff.Intervals

/-!
# Local densities and the error in a product of at most z factors
-/

open Filter Topology Finset BitstringSieve Real
open scoped Classical

namespace TupleTransfer.Explicit
noncomputable section

def localRate {q : ℕ} (r : ZMod q) (j : ℕ) := (q:ℝ) * rate (r+(j:ZMod q))

variable {x z b q : ℕ} {t : ℝ} {S H : Finset ℕ} [NeZero q] {r : ZMod q}

theorem local_bounds (r : ZMod q) (j : ℕ) :
    0 ≤ localRate r j ∧ localRate r j ≤ q :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (rate_bounds _).1,
   mul_le_of_le_one_right (Nat.cast_nonneg _) (rate_bounds _).2⟩

theorem Regular.lower (A : Regular x b t r S) (R : Room x z t)
    (hq : (q:ℝ) ≤ t) (hb : 0 < b) (hb' : (b:ℝ) ≤ t) :
    (x:ℝ)/(2*t^2) ≤ S.card := by
  have ht := R.tp
  have hq' := NeZero.pos q
  have h1 : (x:ℝ)/t^2 ≤ (x:ℝ)/b/q := by
    rw [div_div]
    exact div_le_div_of_nonneg_left R.xp.le (by positivity)
      (by rw [sq]; gcongr)
  have h2 : (8:ℝ) ≤ x/t^2 := by
    apply (show (8:ℝ) ≤ t by linarith [R.big]).trans
    exact R.unit.trans (div_le_div_of_nonneg_left R.xp.le (by positivity)
      (R.power (by decide)))
  rw [mul_comm (2:ℝ),← div_div]
  linarith [(abs_le.mp A.size).1]

theorem Regular.factor (A : Regular x b t r S) (R : Room x z t)
    (hq : (q:ℝ) ≤ t) (hb : 0 < b) (hb' : (b:ℝ) ≤ t) {j : ℕ} (hj : (j:ℝ) ≤ t) :
    |freq S j * log x - localRate r j| ≤ 1/t^14 := by
  have ht := R.tp
  have hx := R.xp
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hs := A.lower R hq hb hb'
  have hp : (0:ℝ) < S.card := lt_of_lt_of_le (by positivity) hs
  have he : x/(b:ℝ)*rate (r+(j:ZMod q)) = x/(b:ℝ)/q * localRate r j := by
    unfold localRate
    field_simp
  have hv := A.primes j hj
  rw [he] at hv
  have hw := mul_le_mul A.size ((local_bounds r j).2.trans hq)
    (local_bounds r j).1 (by norm_num)
  rw [freq,div_mul_eq_mul_div,show _ / (S.card:ℝ) - localRate r j =
    ((∑ y ∈ S, primeBit j y)*log x - localRate r j * S.card)/S.card by
      rw [sub_div,mul_div_cancel_right₀ _ hp.ne'],abs_div,abs_of_pos hp,
    div_le_iff₀ hp]
  refine (abs_sub_le _ (x/(b:ℝ)/q * localRate r j) _).trans ?_
  rw [mul_comm (localRate r j),← sub_mul,abs_mul,abs_of_nonneg (local_bounds r j).1,
    abs_sub_comm (x/(b:ℝ)/q)]
  apply (add_le_add hv hw).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/t^14))
  have hi : 6*(x/t^18) + 4*t ≤ 10*(x/t^18) := by linarith only [R.unit]
  apply hi.trans
  field_simp
  nlinarith [R.big]

private theorem telescope {f g : ℕ → ℝ} {M e : ℝ} (hM : 1 ≤ M) (he : 0 ≤ e)
    (hs : ∀ j ∈ H, |f j| ≤ M ∧ |g j| ≤ M ∧ |f j - g j| ≤ e) :
    |(∏ j ∈ H, f j) - ∏ j ∈ H, g j| ≤ H.card * M^H.card * e := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert j H hn ih =>
    have h := hs j (mem_insert_self _ _)
    have hs' (i : ℕ) (hi : i ∈ H) := hs i (mem_insert_of_mem hi)
    have hm : 0 ≤ M := zero_le_one.trans hM
    have hg : |∏ i ∈ H, g i| ≤ M^H.card := by
      rw [abs_prod,← prod_const]
      exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i hi => (hs' i hi).2.1)
    rw [prod_insert hn,prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    apply (abs_sub_le _ (f j * ∏ i ∈ H, g i) _).trans
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul h.1 (ih hs') (abs_nonneg _) hm)
      (mul_le_mul h.2.2 hg (abs_nonneg _) he)).trans
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hM
      (show 0 ≤ M^H.card * e by positivity)]

local instance (z : ℕ) : NeZero (primorial z) := ⟨(primorial_pos z).ne'⟩

theorem ideal_bound (R : Room x z t) (r : ZMod (primorial z)) (hs : H ⊆ range z) :
    |∏ j ∈ H, localRate r j| ≤ t := by
  have hq : (1:ℝ) ≤ primorial z := by exact_mod_cast primorial_pos z
  have hk : H.card ≤ z := (card_le_card hs).trans_eq (card_range _)
  rw [abs_prod]
  apply le_trans _ (le_trans (pow_le_pow_right₀ (by linarith : 1 ≤ 2*(primorial z:ℝ)) hk) R.prod)
  rw [← prod_const]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [abs_of_nonneg (local_bounds r j).1]
  linarith [(local_bounds r j).2]

theorem product_error (R : Room x z t) (r : ZMod (primorial z)) (hs : H ⊆ range z)
    (f : ℕ → ℝ) (hf : ∀ j ∈ H, |f j - localRate r j| ≤ 1/t^14) :
    |(∏ j ∈ H, f j) - ∏ j ∈ H, localRate r j| ≤ 1/t^12 := by
  have ht := R.tp
  have hq : (1:ℝ) ≤ primorial z := by exact_mod_cast primorial_pos z
  have hM : 1 ≤ 2*(primorial z:ℝ) := by linarith
  have hk : H.card ≤ z := (card_le_card hs).trans_eq (card_range _)
  have h1 : 1/t^14 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ R.to_one)
  have h2 : (H.card:ℝ) ≤ t :=
    (Nat.cast_le.mpr hk).trans (by linarith [R.b_le])
  refine (telescope hM (by positivity : 0 ≤ 1/t^14) (fun j hj => ?_)).trans ?_
  · have hh := local_bounds r j
    have hu := abs_le.mp ((hf j hj).trans h1)
    exact ⟨abs_le.mpr (by constructor <;> linarith [hh.1,hh.2]),
      by rw [abs_of_nonneg hh.1]; linarith [hh.2],hf j hj⟩
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul h2 ((pow_le_pow_right₀ hM hk).trans R.prod)
      (by positivity) ht.le) (by positivity : 0 ≤ 1/t^14)).trans_eq
  field_simp

end
end TupleTransfer.Explicit
