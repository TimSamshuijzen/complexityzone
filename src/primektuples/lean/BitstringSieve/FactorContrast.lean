import BitstringSieve.BandCorrelation

/-!
The exact jf condition inside the comparison retaining p and q.
See FACTOR_CONTRAST.md for the distribution and asymptotic arguments.
-/

open Finset
namespace BitstringSieve.FactorContrast
open BandCorrelation

/-- At the split just below the third prime, all three primes must
be assigned to the same factor. -/
theorem three_primes {D : ℝ} {n p q r : ℕ} (h : supports D n)
    (hn : 0 < n) (hD : 1 ≤ D)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hrq : r < q) (hqp : q < p) (hdp : p ∣ n) (hdq : q ∣ n) (hdr : r ∣ n) :
    (p:ℝ)*q*r*r ≤ D := by
  obtain ⟨a,b,hab,ha,hb⟩ := h 1 le_rfl hD
  have hn' : (n:ℝ) ≤ D := by
    rw [hab,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans hb
  have hrD := (Nat.cast_le.mpr (Nat.le_of_dvd hn hdr)).trans hn'
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hpos : 0 < (p:ℝ)*q*r := by
    have := hp.pos
    have := hq.pos
    have := hr.pos
    positivity
  by_contra! hbad
  have hfrac : D/((p:ℝ)*q*r) < r := by
    rw [div_lt_iff₀ hpos]
    linarith
  let R := ((r:ℝ)+D/((p:ℝ)*q*r))/2
  have hR : R < r := by unfold R; linarith
  have h1 : 1 ≤ R := by
    have := div_nonneg (by linarith : 0 ≤ D) hpos.le
    unfold R
    linarith
  obtain ⟨u,v,huv,hu,hv⟩ := h R h1 (hR.le.trans hrD)
  have hlt : u < r := by exact_mod_cast hu.trans_lt hR
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at huv; omega)
  rw [huv] at hdp hdq hdr
  have h₁ := (hp.dvd_mul.mp hdp).resolve_left
    (Nat.not_dvd_of_pos_of_lt hu0 (hlt.trans (hrq.trans hqp)))
  have h₂ := (hq.dvd_mul.mp hdq).resolve_left (Nat.not_dvd_of_pos_of_lt hu0 (hlt.trans hrq))
  have h₃ := (hr.dvd_mul.mp hdr).resolve_left (Nat.not_dvd_of_pos_of_lt hu0 hlt)
  have hd := ((Nat.coprime_primes hp hq).mpr hqp.ne').mul_dvd_of_dvd_of_dvd h₁ h₂
  have hpr := (Nat.coprime_primes hp hr).mpr (hrq.trans hqp).ne'
  have hqr := (Nat.coprime_primes hq hr).mpr hrq.ne'
  have hd' := (Nat.coprime_mul_iff_left.mpr ⟨hpr,hqr⟩).mul_dvd_of_dvd_of_dvd hd h₃
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at huv; omega)
  have hl : (p:ℝ)*q*r ≤ v := by exact_mod_cast Nat.le_of_dvd hv0 hd'
  have he : R ≤ D/((p:ℝ)*q*r) :=
    (le_div_iff₀ hpos).mpr ((mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ R)).trans hv)
  unfold R at he
  linarith

theorem affine_range {E R T : ℝ}
    (ht : (42/100-E)/3 < T) (hr : T ≤ R) :
    42/100 < E + R + 2*T := by linarith

/-- m is the value of the lower test on the empty pattern. On all
other patterns it is bounded above by zero after subtracting the hits. -/
theorem calibrate {s m y : ℝ} (hs : 0 ≤ s) (hu : s ≤ 4539/10000)
    (hm : m ≤ 1) (hy : 4499/10000 ≤ y) (h : y ≤ m*s) :
    991/1000 ≤ m ∧ m ≤ 1 := by
  refine ⟨?_,hm⟩
  by_contra! hbad
  linarith [mul_le_mul_of_nonneg_right hbad.le hs]

theorem isolated {m b x : ℝ} (hm : 991/1000 ≤ m)
    (hs : m-x ≤ 0) (hrest : m-b ≤ 0) :
    991/1000 ≤ b+x-m := by linarith

/-- Tests on the same finite set of medium primes can force only
a bounded number of large primes to have a large negative slope sum. -/
theorem bad_columns (B T : Finset ℕ) (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    {C ε K : ℝ} (hu : ∀ i ∈ B, u i ≤ C) (ht : C+1 ≤ T.card*ε)
    (hb : ∀ H ⊆ B, -K ≤ ∑ i ∈ H, (u i + ∑ j ∈ T, v i j)) :
    ((B.filter fun i => ∀ j ∈ T, v i j ≤ -ε).card : ℝ) ≤ K := by
  let A := B.filter fun i => ∀ j ∈ T, v i j ≤ -ε
  have hsum : ∑ i ∈ A, (u i + ∑ j ∈ T, v i j) ≤ ∑ _i ∈ A, (-1 : ℝ) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi',hv⟩ := mem_filter.mp hi
    have h := sum_le_sum hv
    rw [sum_const,nsmul_eq_mul] at h
    linarith [hu i hi']
  rw [sum_const,nsmul_eq_mul] at hsum
  change (A.card : ℝ) ≤ K
  linarith [hb A (filter_subset _ _)]

/-- Weighted double counting. If every row has many bad entries even
after deleting fewer than k columns, k distinct columns share a
positive proportion of the row mass. -/
theorem common_subset (A B : Finset ℕ) (w v : ℕ → ℝ) (bad : ℕ → Finset ℕ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hv : ∀ j ∈ B, 0 ≤ v j)
    (ha : 0 < ∑ i ∈ A, w i) (hb : ∑ j ∈ B, v j ≤ 1)
    {δ : ℝ} (hd : 0 < δ) {k : ℕ}
    (hdeg : ∀ i ∈ A, ∀ T : Finset ℕ, T.card < k →
      2*δ ≤ ∑ j ∈ B with j ∈ bad i ∧ j ∉ T, v j)
    (n : ℕ) (hn : n ≤ k) :
    ∃ T : Finset ℕ, T ⊆ B ∧ T.card = n ∧
      δ^n * (∑ i ∈ A, w i) ≤ ∑ i ∈ A with T ⊆ bad i, w i := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨T,ht,hcard,hbig⟩ := ih (by omega)
    let R := A.filter fun i => T ⊆ bad i
    let m := ∑ i ∈ R, w i
    have hm : 0 < m := lt_of_lt_of_le (mul_pos (pow_pos hd _) ha) hbig
    let C := B.filter fun j => j ∉ T
    let f := fun j => ∑ i ∈ R with j ∈ bad i, w i
    have hsum : 2*δ*m ≤ ∑ j ∈ C, v j * f j := by
      unfold m f
      simp only [sum_filter (s := R),mul_sum,mul_ite,mul_zero]
      rw [sum_comm (s := C)]
      refine sum_le_sum fun i hi => ?_
      have hi' := (mem_filter.mp hi).1
      have hh := mul_le_mul_of_nonneg_right (hdeg i hi' T (by omega)) (hw i hi')
      unfold C
      simp only [sum_filter,sum_mul,ite_mul,zero_mul] at hh ⊢
      refine hh.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      by_cases hj : j ∈ bad i <;> by_cases hj' : j ∈ T <;> simp [hj,hj']
    obtain ⟨j,hj,hf⟩ : ∃ j ∈ C, δ*m ≤ f j := by
      by_contra! h
      have hcv : ∑ j ∈ C, v j ≤ 1 := le_trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _ => hv j hj)) hb
      have he : ∑ j ∈ C, v j * f j ≤ (∑ j ∈ C, v j) * (δ*m) := by
        rw [sum_mul]
        exact sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (h j hj).le (hv j (mem_filter.mp hj).1)
      linarith [mul_le_mul_of_nonneg_right hcv (mul_pos hd hm).le,mul_pos hd hm]
    obtain ⟨hj',hjt⟩ := mem_filter.mp hj
    refine ⟨insert j T,insert_subset hj' ht,by rw [card_insert_of_not_mem hjt,hcard],?_⟩
    have he : (A.filter fun i => insert j T ⊆ bad i) = R.filter fun i => j ∈ bad i := by
      ext i
      simp [R,insert_subset_iff,and_assoc,and_comm,and_left_comm]
    rw [he,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left hbig hd.le).trans hf

/-- Combine the column cap with the double count. The mass of a
family of heavy rows is at most K times the largest row atom
divided by δ^k, with no factor for the number of columns. -/
theorem sparse_rows (A B : Finset ℕ) (w v : ℕ → ℝ) (bad : ℕ → Finset ℕ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hv : ∀ j ∈ B, 0 ≤ v j)
    (ha : 0 < ∑ i ∈ A, w i) (hb : ∑ j ∈ B, v j ≤ 1)
    {δ M K : ℝ} (hd : 0 < δ) (hm : 0 ≤ M) (hmax : ∀ i ∈ A, w i ≤ M)
    (k : ℕ) (hdeg : ∀ i ∈ A, ∀ T : Finset ℕ, T.card < k →
      2*δ ≤ ∑ j ∈ B with j ∈ bad i ∧ j ∉ T, v j)
    (hcap : ∀ T ⊆ B, T.card = k → ((A.filter fun i => T ⊆ bad i).card : ℝ) ≤ K) :
    δ^k * (∑ i ∈ A, w i) ≤ K*M := by
  obtain ⟨T,ht,hk,hl⟩ := common_subset A B w v bad hw hv ha hb hd hdeg k le_rfl
  refine hl.trans ?_
  have h : (∑ i ∈ A with T ⊆ bad i, w i) ≤ ∑ _i ∈ A.filter (fun i => T ⊆ bad i), M :=
    sum_le_sum fun i hi => hmax i (mem_filter.mp hi).1
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hcap T ht hk) hm)

/-- On a rough cofactor the affine test loses at most the sum of
the negative slopes, with no sign assumption on the individual terms. -/
theorem rough_floor (T : Finset ℕ) (v : ℕ → ℝ) {u m : ℝ}
    (hu : m ≤ u) :
    m ≤ u + (∑ j ∈ T, v j) + ∑ j ∈ T, BandCorrelation.negPart (v j) := by
  rw [add_assoc,← sum_add_distrib]
  refine hu.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => ?_))
  unfold BandCorrelation.negPart
  linarith [le_max_left (-(v j)) (0:ℝ)]

/-- Extra hits beyond the first are charged to unordered pairs. -/
theorem extra_pairs (n : ℕ) :
    (n:ℝ) ≤ 1 + n*(n-1 : ℝ)/2 := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> norm_num
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  nlinarith [mul_nonneg (by linarith : 0 ≤ (n:ℝ)-1) (by linarith : 0 ≤ (n:ℝ)-2)]

section Comparison
variable {ι : Type*} (T : Finset ι) (W J : ι → ℝ) (θ : ℝ)

/-- The retained primes are included in the index. J tests whether
the remaining quotient has the required factorization. -/
def contrast (H : ι → ℝ) :=
  ∑ i ∈ T, W i * (J i - θ) * H i

theorem center (H : ι → ℝ) :
    contrast T W J θ H =
    (∑ i ∈ T, W i * J i * H i) - θ * ∑ i ∈ T, W i * H i := by
  unfold contrast
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Subtract the short test before estimating the correlation. -/
theorem subtract (H U : ι → ℝ) (k : ℝ) :
    contrast T W J θ H =
    contrast T W J θ (fun i => H i - k*U i) + k * contrast T W J θ U := by
  unfold contrast
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem short_test {α : Type*} (D : Finset α) (coef : α → ℝ)
    (test : α → ι → ℝ) (c : ℝ) :
    contrast T W J θ (fun i => c + ∑ d ∈ D, coef d * test d i) =
    c * contrast T W J θ (fun _ => 1) + ∑ d ∈ D, coef d * contrast T W J θ (test d) := by
  unfold contrast
  simp only [mul_add,mul_sum,sum_add_distrib,mul_one]
  rw [sum_comm (s := D)]
  congr 1 <;> apply sum_congr rfl <;> intro i hi
  · ring
  · exact sum_congr rfl fun _ _ => by ring

/-- G dominates the desired signed score. R is a part of G which
can be paid for by a short test Q, up to E for repeated hits.
The nonnegative error e allows an exceptional set of coefficients. -/
theorem transfer (H G R Q E e : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ W i) (hj : ∀ i ∈ T, 0 ≤ J i ∧ J i ≤ 1)
    (he : ∀ i ∈ T, 0 ≤ e i) (hp : ∀ i ∈ T, 0 ≤ E i)
    (hg : ∀ i ∈ T, H i ≤ G i + e i)
    (hr : ∀ i ∈ T, R i ≤ G i + e i)
    (hq : ∀ i ∈ T, R i ≤ Q i + E i) :
    (∑ i ∈ T, W i * J i * H i) ≤
    contrast T W J θ Q + θ * (∑ i ∈ T, W i * Q i) +
      ∑ i ∈ T, W i * (G i - R i + E i + 2*e i) := by
  rw [center,sub_add_cancel,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hl,hu⟩ := hj i hi
  have hx : H i - Q i ≤ G i - R i + E i + 2*e i := by
    linarith [hg i hi,hq i hi,he i hi]
  have hy : 0 ≤ G i - R i + E i + 2*e i := by
    linarith [hr i hi,hp i hi,he i hi]
  have hz := mul_le_mul_of_nonneg_left hx hl
  have ht := mul_le_mul_of_nonneg_right hu hy
  rw [mul_assoc,mul_assoc (W i) (J i) (Q i),← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (hw i hi)

end Comparison

theorem thresholds {E : ℝ} (hl : 1929/10000 < E) (hh : E ≤ 1/5) :
    22/300 ≤ (42/100-E)/3 ∧ (42/100-E)/3 < 757/10000 ∧
    2 < (2169/10000 : ℝ)/(22/300) ∧ (2169/10000 : ℝ)/(22/300) < 3 := by
  constructor
  · linarith
  constructor
  · linarith
  norm_num

theorem triple_region {C R S : ℝ}
    (hc : 594/1000 ≤ C) (hr : R ≤ 1/5)
    (hs : (42/100-R)/2 < S) (ht : R + S < 394/1000) :
    42/100 < R + 2*S ∧ 1/5 < C - R - S ∧ 11/100 < S := by
  constructor
  · linarith
  constructor
  · linarith
  · linarith

theorem quadruple_region {C R : ℝ}
    (hc : 594/1000 ≤ C) (hc' : C ≤ 596/1000)
    (hr : 176/1000 ≤ R) (hr' : R ≤ 1/5) :
    let b := (42/100-R)/2
    52/1000 ≤ C-R-3*b ∧ C-R-3*b ≤ R-b ∧ 11/100 ≤ b := by
  dsimp
  constructor
  · linarith
  constructor <;> linarith

theorem triple_product {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : x+y+z ≤ 596/1000) :
    x*y*z ≤ ((596/1000 : ℝ)/3)^3 := by
  have hh : 27*(x*y*z) ≤ (x+y+z)^3 := by
    have h₁ := mul_nonneg hz (sq_nonneg (x-y))
    have h₂ := mul_nonneg (sq_nonneg (x+y-2*z))
      (show 0 ≤ 4*x+4*y+z by linarith)
    linarith
  have h := pow_le_pow_left₀ (show 0 ≤ x+y+z by positivity) hc 3
  linarith

theorem quadruple_product {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hc : x+y+z+w ≤ 596/1000) :
    x*y*z*w ≤ ((596/1000 : ℝ)/4)^4 := by
  have h₁ : 4*(x*y) ≤ (x+y)^2 := by linarith [sq_nonneg (x-y)]
  have h₂ : 4*(z*w) ≤ (z+w)^2 := by linarith [sq_nonneg (z-w)]
  have h₃ : (x+y)*(z+w) ≤ (596/1000 : ℝ)^2/4 := by
    linarith [sq_nonneg (x+y-(z+w)),
      pow_le_pow_left₀ (show 0 ≤ x+y+z+w by positivity) hc 2]
  have h₄ := pow_le_pow_left₀ (show 0 ≤ (x+y)*(z+w) by positivity) h₃ 2
  rw [mul_pow] at h₄
  linarith [mul_le_mul h₁ h₂ (by positivity) (by positivity)]

theorem volumes :
    ((6/100 : ℚ)*(9/100)/2 - (6/1000)^2/4) * (3/(596/1000))^3 > 343/1000 ∧
    (24/1000 : ℚ) * (52/1000)^2 / 12 * (4/(596/1000))^4 > 108/10000 := by
  norm_num

theorem pair_cost :
    (3615/100000 : ℚ)^2/2 * (568/1000) / (22/300) < 507/100000 := by norm_num

theorem band_bound {ρ γ i e g u : ℝ}
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 553/2) (hg : γ ≤ 32724/100000)
    (hi : 16168/100000 ≤ i) (he : e ≤ 507/100000)
    (hg' : g ≤ 3615/100000) (hu : 0 ≤ u) (hu' : u ≤ 9222/1000) :
    ρ * (γ - 991/1000 * (3*(56/100)*i-e)) + 991/1000 * (1+g)*u < 27 := by
  have h := mul_le_mul_of_nonneg_left
    (show γ - 991/1000 * (3*(56/100)*i-e) ≤
      32724/100000 - 991/1000 * (3*(56/100)*(16168/100000)-507/100000)
      by linarith) hρ
  linarith [mul_le_mul_of_nonneg_right hg' hu]

theorem full_bound {ρ f u v : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ 553/2)
    (hf : f ≤ 2826/1000) (hu : u ≤ 9222/1000) (hv : 3538/10000 ≤ v) :
    ρ * (f - 45/100 - 991/1000*v) + 45/100 + 991/1000*u < 570 := by
  linarith [mul_le_mul_of_nonneg_left hf hρ,mul_le_mul_of_nonneg_left hv hρ]

end BitstringSieve.FactorContrast
