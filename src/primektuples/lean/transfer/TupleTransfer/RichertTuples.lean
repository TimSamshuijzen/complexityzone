import TupleTransfer.RichertCount

/-!
# Squarefree almost-prime tuples in all dimensions

Sieve first to x^a with a = 1/(6k+15). Charge every divisor p in
(x^a, x^(8a)] the weight 8a - log p/log x. Even at the last prime
the residual progression has relative depth 6k+7. This leaves room to
apply the uniform fourth-power bound at 6k+6.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Richert.Tuples
open Collision
noncomputable section

variable {H : Finset ℕ}

def depth (H : Finset ℕ) := 1/(edge H + 14)

theorem depth_pos (H : Finset ℕ) : 0 < depth H := by unfold depth edge; positivity

theorem depth_eq (H : Finset ℕ) : (edge H + 14) * depth H = 1 := by
  unfold depth edge
  field_simp

/-- Bernoulli's inequality with k/(6k+1) ≥ 1/7. -/
theorem attenuation (hk : 0 < H.card) {m : ℝ} (hm : 0 ≤ m) :
    (edge H / (edge H + m))^H.card ≤ 7/(7+m) := by
  have he := zero_lt_one.trans (edge_gt hk)
  have he' : edge H ≤ 7*(H.card:ℝ) := by
    unfold edge
    linarith [show (1:ℝ) ≤ H.card by exact_mod_cast hk]
  have hl : (7+m)/7 ≤ ((edge H + m)/edge H)^H.card := by
    rw [add_div (edge H),div_self he.ne']
    refine le_trans ?_ (one_add_mul_le_pow (a := m/edge H) (by
      linarith [show 0 ≤ m/edge H by positivity]) H.card)
    rw [← mul_div_assoc]
    have : m/7 ≤ H.card*m/edge H := by
      rw [div_le_div_iff₀ (by norm_num) he]
      linarith only [mul_le_mul_of_nonneg_right he' hm]
    linarith
  rw [← inv_div,inv_pow]
  exact (inv_anti₀ (by positivity) hl).trans_eq (inv_div _ _)

theorem supply (ha : Admissible H) (hk : 0 < H.card) :
    ∀ᶠ x in atTop, 0.98 * expectedStarts H x (atExponent (depth H) x) ≤
      roughCount H (atExponent (depth H) x) x := by
  have hp := depth_pos H
  have he := zero_lt_one.trans (edge_gt hk)
  refine fixed_pattern_lower ha hk (atExponent_depth hp) hp
    (by linarith only [depth_eq H,hp]) ?_
  have h := pow_le_pow_left₀ (by positivity)
    (attenuation hk (by norm_num : (0:ℝ) ≤ 14)) 4
  rw [depth,← mul_div_assoc,mul_one]
  linarith only [h]

theorem row_upper (ha : Admissible H) (hk : 0 < H.card) :
    ∀ᶠ x in atTop, ∀ p ∈ band (atExponent (depth H) x) (atExponent (8*depth H) x),
      ∀ h, (p:ℝ) * (Weights.row H (atExponent (depth H) x) x h p).card ≤
        1.12 * expectedStarts H x (atExponent (depth H) x) := by
  let v := edge H + 5
  let a := depth H
  have hp : 0 < a := depth_pos H
  have he := zero_lt_one.trans (edge_gt hk)
  have hv : 0 < v := by unfold v; positivity
  have hlen : v*a < 1-8*a := by
    have hh : (edge H + 14) * a = 1 := depth_eq H
    unfold v
    linarith only [hh,hp]
  have hr := (mul_pos hv hp).trans hlen
  have hscale : v/(1-8*a) * a < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr,one_mul]
    exact hlen
  obtain ⟨C,hC,hC'⟩ := choose_scale ha hk hp (div_pos hv hr) hscale
  obtain ⟨P⟩ := setup_exists ha hk (by norm_num : (1:ℝ) < 101/100) zero_lt_one hC
  refine Weights.rows (v₀ := v) (e := 0.12) P (atExponent_depth hp) hp
    (sub_pos.mp hr) hC' ?_ (by norm_num)
  intro i hi Q hQ hcop c x hx hb hw
  have h := general_tail P i hi hQ hcop c x hx hb
    ((pow_le_pow_left₀ he.le (by unfold v; linarith : edge H ≤ v) _).trans hw)
  rw [one_mul] at h
  have hv' : (edge H^H.card)^4 ≤ 0.12 * (v^H.card)^4 := by
    have ht := pow_le_pow_left₀ (by positivity)
      (attenuation hk (by norm_num : (0:ℝ) ≤ 5)) 4
    change ((edge H/v)^H.card)^4 ≤ _ at ht
    rw [div_pow,div_pow] at ht
    exact (div_le_iff₀ (by positivity)).mp (ht.trans (by norm_num))
  have hl := le_of_mul_le_mul_right (h.trans (hv'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hw 4) (by norm_num)))) (pow_pos (P.w_pos i hb) 4)
  rw [one_mul]
  exact (abs_le.mp hl).2

theorem cost (ha : Admissible H) (hk : 0 < H.card) :
    ∀ᶠ x in atTop, ∀ h, Weights.total H (atExponent (depth H) x) (8*depth H) x h
      (Weights.trials (atExponent (depth H) x) (8*depth H) x) ≤
      11 * depth H * expectedStarts H x (atExponent (depth H) x) := by
  let a := depth H
  have hp : 0 < a := depth_pos H
  have hprice : 8*a * log (8*a/a) - (8*a-a) < 9.7*a := by
    rw [mul_div_cancel_right₀ _ hp.ne',show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
    linarith only [mul_lt_mul_of_pos_right log_two_lt_d9 hp,hp]
  have ht := Weights.band_cost hp le_rfl (by linarith : a ≤ 8*a) le_rfl
    (by norm_num : (0:ℝ) ≤ 1.12) hprice (row_upper ha hk)
  filter_upwards [ht] with x hx h
  have hE : 0 ≤ expectedStarts H x (atExponent a x) :=
    mul_nonneg (by positivity) (rho_nonneg _ _)
  exact (hx h).trans (by unfold a at *; linarith only [mul_nonneg hp.le hE])

/-- The factor limit is rounded down after reserving a/2 for the width. -/
theorem threshold (H : Finset ℕ) :
    1 + depth H / 2 + 12 * H.card * depth H ≤
      ((((9*H.card+7)/4:ℕ):ℝ)+1) * (8*depth H) := by
  have hp := depth_pos H
  have he : (6*(H.card:ℝ)+15) * depth H = 1 := by
    simpa only [edge,add_assoc,show (1:ℝ)+14 = 15 by norm_num] using depth_eq H
  have hr : 18*(H.card:ℝ)+16 ≤ 8*((((9*H.card+7)/4:ℕ):ℝ)+1) := by
    exact_mod_cast (show 18*H.card+16 ≤ 8*((9*H.card+7)/4+1) by omega)
  linarith only [mul_le_mul_of_nonneg_right hr hp.le,he,hp]

def starts (H : Finset ℕ) (x : ℕ) :=
  Weights.good H (atExponent (depth H) x) x ((9*H.card+7)/4)

/-- At least 5% of the initial prediction, up to the two excluded starts. -/
theorem count (ha : Admissible H) (hk : 0 < H.card) :
    ∀ᶠ x in atTop, 1/20 * expectedStarts H x (atExponent (depth H) x) ≤
      ((starts H x).card:ℝ)+2 := by
  have hp := depth_pos H
  have hk' : (0:ℝ) < H.card := by exact_mod_cast hk
  refine Weights.count (r := (9*H.card+7)/4) (ε := depth H/2) (δ := 1/100/H.card)
    (t := 12 * H.card * depth H) (s := 0.98) (f := 11 * depth H) (d := 1/20)
    ha hp (by positivity) (by positivity) (by positivity) (by positivity)
    (threshold H) ?_ (supply ha hk) (cost ha hk)
  rw [mul_div_cancel₀ _ hk'.ne']
  linarith only [mul_pos hk' hp]

/-- Once the cutoff exceeds the width, any prime common to two members
would divide their nonzero difference and would already have been sieved. -/
theorem squarefree_product {n z : ℕ} (hw : width H ≤ z)
    (hs : ∀ h ∈ H, Nat.Coprime (n+h) (primorial z))
    (hf : ∀ h ∈ H, Squarefree (n+h)) : Squarefree (∏ h ∈ H, (n+h)) := by
  have hc : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → Nat.Coprime (n+a) (n+b) := by
    intro a ha b hb hab
    by_contra hn
    obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    apply coprime_primorial_iff.mp (hs a ha) p hp _ hpa
    rcases lt_or_gt_of_ne hab with h|h
    · have hle := Nat.le_of_dvd (by omega : 0 < (n+b)-(n+a)) (Nat.dvd_sub hpb hpa)
      have := (le_width hb).trans hw
      omega
    · have hle := Nat.le_of_dvd (by omega : 0 < (n+a)-(n+b)) (Nat.dvd_sub hpa hpb)
      have := (le_width ha).trans hw
      omega
  suffices ∀ K ⊆ H, Squarefree (∏ h ∈ K, (n+h)) from this H (Subset.refl _)
  intro K
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a K ha ih =>
    intro hK
    obtain ⟨ha',hsub⟩ := insert_subset_iff.mp hK
    rw [prod_insert ha]
    have hcop := (Nat.coprime_prod_right_iff (s := fun h => n+h) (t := K)).mpr
      (fun b hb => hc a ha' b (hsub hb) (fun he => ha (he ▸ hb)))
    exact (Nat.squarefree_mul hcop).mpr ⟨hf a ha',ih hsub⟩

/-- All members can simultaneously avoid any prescribed finite initial
segment of primes. The whole product is squarefree. -/
theorem infinitelyMany_squarefree_product (ha : Admissible H) (z B : ℕ) :
    ∃ n ≥ B, Squarefree (∏ h ∈ H, (n+h)) ∧ ∀ h ∈ H, 1 < n+h ∧
      Nat.Coprime (n+h) (primorial z) ∧ Squarefree (n+h) ∧
      (n+h).primeFactorsList.length ≤ (9*H.card+7)/4 := by
  by_cases h0 : H = ∅
  · exact ⟨B,le_rfl,by simp [h0]⟩
  have hk := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  have hp := depth_pos H
  let S := fun x => (starts H x).filter fun _ => max (width H) z ≤ atExponent (depth H) x
  have hh : ∀ᶠ x in atTop, 1/20 * expectedStarts H x (atExponent (depth H) x) ≤
      ((S x).card:ℝ)+2 := by
    filter_upwards [count ha hk,((atExponent_depth hp).grows hp).eventually
      (eventually_ge_atTop (max (width H) z))] with x hx hx'
    simpa [S,(max_le_iff.mp hx').1,(max_le_iff.mp hx').2] using hx
  obtain ⟨x,n,hn,hb⟩ := exists_large_start (S := S) ha (atExponent_depth hp) hp
    (by norm_num : (0:ℝ) < 1/20) hh B
  obtain ⟨hs,he⟩ := mem_filter.mp hn
  obtain ⟨hr,hn',hf⟩ := mem_filter.mp hs
  have hc := (mem_filter.mp hr).2
  obtain ⟨hw,hz⟩ := max_le_iff.mp he
  refine ⟨n,hb,squarefree_product hw hc (fun i hi => (hf i hi).1),
    fun i hi => ⟨by omega,?_,hf i hi⟩⟩
  exact coprime_primorial_iff.mpr fun p hp' hle =>
    coprime_primorial_iff.mp (hc i hi) p hp' (hle.trans hz)

/-- Every admissible pattern, including the empty one. All offsets are
fixed, and the same start works for all members. -/
theorem infinitelyMany (ha : Admissible H) :
    ∀ B : ℕ, ∃ n ≥ B, ∀ h ∈ H, 1 < n+h ∧ Squarefree (n+h) ∧
      (n+h).primeFactorsList.length ≤ (9*H.card+7)/4 := by
  intro B
  obtain ⟨n,hb,_,hh⟩ := infinitelyMany_squarefree_product ha 0 B
  exact ⟨n,hb,fun h hmem => ⟨(hh h hmem).1,(hh h hmem).2.2⟩⟩

end
end TupleTransfer.Lower.Richert.Tuples
