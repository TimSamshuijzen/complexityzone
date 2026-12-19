import ExplicitCutoff.Factors

/-!
# The two normalizations in the calibration test

A baseline cell has weight its size divided by x. A residue class in
the box average has weight the normalized count of its anchor primes.
-/

open Filter Topology Finset BitstringSieve Real
open scoped Classical

namespace TupleTransfer.Explicit
noncomputable section

variable {x z b q i n a : ℕ} {t : ℝ} {S H : Finset ℕ}
local instance (z : ℕ) : NeZero (primorial z) := ⟨(primorial_pos z).ne'⟩

theorem offset (R : Room x z t) (hs : H ⊆ range z) (hj : a ∈ H) : (a:ℝ) ≤ t :=
  (Nat.cast_le.mpr (mem_range.mp (hs hj)).le).trans (by linarith [R.b_le])

private theorem combine (R : Room x z t) {w v y P : ℝ} (hv : v ≤ 1) (hp : |P| ≤ t)
    (hw : |w-v| ≤ 1/t^12) (hy : |y - w*P| ≤ w*(1/t^12)) :
    |y - v*P| ≤ 1/t^10 := by
  have ht := R.tp
  have h1 : 1/t^12 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ R.to_one)
  have h2 : w ≤ 2 := by linarith [(abs_le.mp hw).2]
  apply (abs_sub_le _ (w*P) _).trans
  rw [← sub_mul,abs_mul]
  apply (add_le_add (hy.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
    (mul_le_mul hw hp (abs_nonneg _) (by positivity))).trans
  field_simp
  nlinarith [R.big]

private theorem weight_size (R : Room x z t) [NeZero q] {r : ZMod q}
    (A : Regular x b t r S) :
    |(S.card:ℝ)/x - 1/(b:ℝ)/q| ≤ 1/t^12 := by
  have hx := R.xp
  have ht := R.tp
  rw [show (1:ℝ)/b/q = ((x:ℝ)/b/q)/x by
    rw [div_right_comm _ (q:ℝ) x,div_right_comm (x:ℝ) b x,div_self hx.ne'],
    ← sub_div,abs_div,abs_of_pos hx,div_le_div_iff₀ hx (by positivity),one_mul]
  have h : 4 ≤ (x:ℝ)/t^12 := by
    exact (by linarith [R.big] : 4 ≤ t).trans
      (R.unit.trans (div_le_div_of_nonneg_left hx.le (by positivity) (R.power (by decide))))
  exact (le_div_iff₀ (by positivity)).mp (A.size.trans h)

theorem cell_error (R : Room x z t) (h : Ready x) (hb : 0 < b) (hb' : (b:ℝ) ≤ t)
    (hi : i ∈ range b) (r : ZMod (primorial z)) (hs : H ⊆ range z) :
    |independent H (cell (primorial z) b i x r) * log x ^ H.card / x -
      1/(b:ℝ)/(primorial z:ℝ) * ∏ j ∈ H, localRate r j| ≤ 1/t^10 := by
  let S := cell (primorial z) b i x r
  have A : Regular x b t r S := regular_cell R h R.q_le hb hi r
  have h1 : 1/(b:ℝ)/(primorial z:ℝ) ≤ 1 :=
    (div_le_self (by positivity) (by exact_mod_cast primorial_pos z)).trans
      (div_le_self zero_le_one (by exact_mod_cast hb))
  apply combine R h1 (ideal_bound R r hs) (weight_size R A)
  have he := product_error R r hs (fun j => freq S j * log x)
    (fun j hj => A.factor R R.q_le hb hb' (offset R hs hj))
  rw [prod_mul_distrib,prod_const] at he
  have hf := mul_le_mul_of_nonneg_left he (show 0 ≤ (S.card:ℝ)/x by positivity)
  rw [← abs_of_nonneg (show 0 ≤ (S.card:ℝ)/x by positivity),← abs_mul,mul_sub] at hf
  unfold independent
  change |(S.card:ℝ) * (∏ j ∈ H, freq S j) * log x ^ H.card / x - _| ≤ _
  rw [show (S.card:ℝ) * (∏ j ∈ H, freq S j) * log x ^ H.card / x =
    (S.card:ℝ)/x*((∏ j ∈ H, freq S j)*log x ^ H.card) by ring]
  simpa only [abs_of_nonneg (show 0 ≤ (S.card:ℝ)/x by positivity)] using hf

private theorem factor_window (q b x n j : ℕ) [NeZero q] :
    movingFactor q b x (window q b x n) j = freq (window q b x n) j * log x := by
  have he : (window q b x n).card = choices q b x := by
    rw [window,card_image_of_injective,card_range]
    exact fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos q) (Nat.add_left_cancel h)
  rw [movingFactor,freq,he,div_mul_eq_mul_div]

private theorem anchor_weight (R : Room x z t) (h : Ready x) (r : ZMod (primorial z))
    (ha : (a:ℝ) ≤ t) :
    |(∑ n ∈ block r (x+1), primeBit a n * log x / x) -
      rate (r+(a:ZMod (primorial z)))| ≤ 1/t^12 := by
  have hx := R.xp
  have ht := R.tp
  have he := block_estimate R h R.q_le (N := x+1)
    (by push_cast; linarith [R.lt_x,R.big]) r ha
  rw [Nat.cast_succ,add_mul,one_mul] at he
  let v := rate (r+(a:ZMod (primorial z)))
  rw [← sum_div,← sum_mul,show rate (r+(a:ZMod (primorial z))) = x*v/x by unfold v; field_simp,← sub_div,abs_div,abs_of_pos hx,
    div_le_iff₀ hx]
  have hf : 3*(x/t^18) ≤ 1/t^12*x := by
    field_simp
    linarith [R.big,le_self_pow₀ R.to_one (by decide : 6 ≠ 0)]
  refine le_trans ?_ hf
  rw [abs_le]
  unfold v
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
    (rate_bounds (r+(a:ZMod (primorial z)))).1,(rate_bounds (r+(a:ZMod (primorial z)))).2,
    R.big,R.unit]

theorem class_error (R : Room x z t) (h : Ready x) (hb : 0 < b) (hb' : (b:ℝ) ≤ t)
    (r : ZMod (primorial z)) (hs : H ⊆ range z) (ha : a ∈ H) :
    |(∑ n ∈ block r (x+1), score H a (primorial z) b x n (window (primorial z) b x n)) -
      1/(primorial z:ℝ) * ∏ j ∈ H, localRate r j| ≤ 1/t^10 := by
  have he : H.erase a ⊆ range z := (erase_subset _ _).trans hs
  have hq : (0:ℝ) < primorial z := Nat.cast_pos.mpr (primorial_pos z)
  rw [← mul_prod_erase _ (localRate r) ha,← mul_assoc,
    show 1/(primorial z:ℝ) * localRate r a = rate (r+(a:ZMod (primorial z))) by
      unfold localRate; field_simp]
  apply combine R (rate_bounds _).2 (ideal_bound R r he) (anchor_weight R h r (offset R hs ha))
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn,hr⟩ := mem_filter.mp hn
  have A : Regular x b t r (window (primorial z) b x n) :=
    hr ▸ regular_window R h R.q_le hb (Nat.le_of_lt_succ (mem_range.mp hn))
  have hl := R.lp
  have hn' : 0 ≤ primeBit a n * log x / x := by
    unfold primeBit
    split <;> positivity
  rw [score,← mul_sub,abs_mul,abs_of_nonneg hn']
  apply mul_le_mul_of_nonneg_left _ hn'
  refine product_error R r he _ fun j hj => ?_
  rw [factor_window]
  exact A.factor R R.q_le hb hb' (offset R he hj)

end
end TupleTransfer.Explicit
