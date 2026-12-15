import TupleTransfer.DepthScale
import TupleTransfer.WeightTriangle

/-!
# A uniform density estimate on a curved product region

Write Y = floor(sqrt x). If p,q ≤ Y and pq > x^β, then
(log p)(log q) ≥ (2β-1)(log Y)^2. The density estimate at depth
one is uniform in all three arguments once they are large.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def beyond (β : ℝ) (x p q : ℕ) := (x:ℝ)^β < (p:ℝ)*q

instance (β : ℝ) (x p q : ℕ) : Decidable (beyond β x p q) := by
  unfold beyond
  infer_instance

theorem log_rectangle (hb : 1/2 < β) (hy : 1 < y) (hx : y*y ≤ x)
    (hp : 0 < p) (hq : 0 < q) (hpy : p ≤ y) (hqy : q ≤ y) (ht : beyond β x p q) :
    (2*β-1)*(log y)^2 ≤ log p * log q := by
  have hp' : (0:ℝ) < p := by positivity
  have hq' : (0:ℝ) < q := by positivity
  have hy' : (1:ℝ) < y := by exact_mod_cast hy
  have hx' : (0:ℝ) < x := by exact_mod_cast (lt_of_lt_of_le (by positivity) hx)
  have he := log_le_log (Real.rpow_pos_of_pos hx' β) ht.le
  rw [log_mul hp'.ne' hq'.ne',log_rpow hx'] at he
  have ha := log_le_log (by positivity : 0 < (y:ℝ)*y) (by exact_mod_cast hx : (y:ℝ)*y ≤ x)
  rw [log_mul (by positivity) (by positivity)] at ha
  have h₁ := log_le_log hp' (Nat.cast_le.mpr hpy)
  have h₂ := log_le_log hq' (Nat.cast_le.mpr hqy)
  have hh := (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ β)).trans he
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
    mul_le_mul_of_nonneg_right hh (log_pos hy').le]

def drift (H : Finset ℕ) (p : ℕ) := log (rho H p * log p ^ H.card)

theorem drift_limit (ha : Admissible H) :
    Tendsto (drift H) atTop (𝓝 (log (mainTerm H 1))) :=
  (at_one H).log (at_one_pos ha).ne'

theorem drift_expand (ha : Admissible H) (hk : H.card = 2) (hp : 1 < p) :
    drift H p = log (rho H p) + 2 * log (log p) := by
  have hl := log_pos (show (1:ℝ) < p by exact_mod_cast hp)
  rw [drift,hk,log_mul (rho_pos ha _).ne' (by positivity),log_pow,Nat.cast_ofNat]

theorem density_rectangle (ha : Admissible H) (hk : H.card = 2)
    (hb : 1/2 < β) (hd : 0 < d) :
    ∀ᶠ u in atTop, ∀ x y p q : ℕ, u < p → u < q → p ≤ y → q ≤ y → y*y ≤ x →
      beyond β x p q →
      (log (rho H p)-log (rho H y)) + (log (rho H q)-log (rho H y)) ≤
        -2*log (2*β-1) + d := by
  let c := log (mainTerm H 1)
  have hh : ∀ᶠ u in atTop, ∀ t ≥ u, c-d/4 ≤ drift H t ∧ drift H t ≤ c+d/4 := by
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (((drift_limit ha).eventually_const_le (show c-d/4 < c by linarith)).and
      ((drift_limit ha).eventually_le_const (show c < c+d/4 by linarith)))
    exact (eventually_ge_atTop N).mono fun _ hu t ht => hN t (hu.trans ht)
  filter_upwards [hh,eventually_ge_atTop 1] with u hu hu'
  intro x y p q hp hq hpy hqy hx ht
  have hp' := hu'.trans_lt hp
  have hq' := hu'.trans_lt hq
  have hy := hp'.trans_le hpy
  have ha' : 0 < 2*β-1 := by linarith
  have lp := log_pos (show (1:ℝ) < p by exact_mod_cast hp')
  have lq := log_pos (show (1:ℝ) < q by exact_mod_cast hq')
  have ly := log_pos (show (1:ℝ) < y by exact_mod_cast hy)
  have he := log_le_log (mul_pos ha' (pow_pos ly 2))
    (log_rectangle hb hy hx (by omega) (by omega) hpy hqy ht)
  rw [log_mul ha'.ne' (by positivity),log_pow,Nat.cast_ofNat,log_mul lp.ne' lq.ne'] at he
  have h₁ := (hu p hp.le).2
  have h₂ := (hu q hq.le).2
  have h₃ := (hu y (hp.le.trans hpy)).1
  rw [drift_expand ha hk hp'] at h₁
  rw [drift_expand ha hk hq'] at h₂
  rw [drift_expand ha hk hy] at h₃
  linarith only [h₁,h₂,h₃,he]

theorem log_nine_tenths : -2 * log (2*((9:ℝ)/10)-1) ≤ 893/2000 := by
  have hh := congrArg log (show (5/4:ℝ)^3 = 2*(125/128) by norm_num)
  rw [log_pow,log_mul (by norm_num) (by norm_num),Nat.cast_ofNat] at hh
  rw [show 2*((9:ℝ)/10)-1 = (5/4)⁻¹ by norm_num,log_inv]
  linarith only [hh,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 125/128)]

theorem log_twenty_two : -2 * log (2*((22:ℝ)/25)-1) ≤ 549/1000 := by
  have hh := congrArg log (show (25/19:ℝ)^5 = 2^2*((25/19)^5/4) by norm_num)
  rw [log_pow,log_mul (by norm_num) (by norm_num),log_pow] at hh
  push_cast at hh
  rw [show 2*((22:ℝ)/25)-1 = (25/19)⁻¹ by norm_num,log_inv]
  linarith only [hh,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (25/19)^5/4)]

end
end TupleTransfer.Lower.Collision
