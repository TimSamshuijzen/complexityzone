import BitstringSieve.ParitySieve

/-!
Large prime divisors and small divisor patterns in equation (12).
The distribution, prime number theorem and sieve inputs to the
asymptotic bounds are given in BAND_CORRELATION.md.
-/

open Finset
namespace BitstringSieve.BandCorrelation

/-- A nonzero well-factorable coefficient gives a factorization at
every split of the level. The second size test is written without division. -/
def supports (D : ℝ) (n : ℕ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → R ≤ D → ∃ a b : ℕ, n = a*b ∧ (a:ℝ) ≤ R ∧ R*b ≤ D

variable {p q n : ℕ} {D : ℝ}

theorem two_primes (h : supports D n) (hn : 0 < n) (hD : 1 ≤ D)
    (hp : p.Prime) (hq : q.Prime) (hlt : q < p)
    (hdp : p ∣ n) (hdq : q ∣ n) :
    (p:ℝ)*q*q ≤ D := by
  obtain ⟨a,b,hab,ha,hb⟩ := h 1 le_rfl hD
  have hn' : (n:ℝ) ≤ D := by
    rw [hab,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans hb
  have hqD : (q:ℝ) ≤ D :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hn hdq)).trans hn'
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpos : 0 < (p:ℝ)*q := by positivity
  by_contra! hbad
  have hfrac : D/((p:ℝ)*q) < q := by
    rw [div_lt_iff₀ hpos]
    linarith
  let R := ((q:ℝ)+D/((p:ℝ)*q))/2
  have hR : R < q := by unfold R; linarith
  have h1 : 1 ≤ R := by
    have := div_nonneg (by linarith : 0 ≤ D) hpos.le
    unfold R
    linarith
  obtain ⟨u,v,huv,hu,hv⟩ := h R h1 (hR.le.trans hqD)
  have hlt' : u < q := by exact_mod_cast hu.trans_lt hR
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at huv; omega)
  rw [huv] at hdp hdq
  have h₁ := (hp.dvd_mul.mp hdp).resolve_left (Nat.not_dvd_of_pos_of_lt hu0 (hlt'.trans hlt))
  have h₂ := (hq.dvd_mul.mp hdq).resolve_left (Nat.not_dvd_of_pos_of_lt hu0 hlt')
  have hd := ((Nat.coprime_primes hp hq).mpr hlt.ne').mul_dvd_of_dvd_of_dvd h₁ h₂
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at huv; omega)
  have hl : (p:ℝ)*q ≤ v := by exact_mod_cast Nat.le_of_dvd hv0 hd
  have he : R ≤ D/((p:ℝ)*q) :=
    (le_div_iff₀ hpos).mpr ((mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ R)).trans hv)
  unfold R at he
  linarith

theorem separation {P Q : ℝ} (hb : 1929/10000 < P) (h : P+2*Q ≤ 42/100) :
    Q < 11355/100000 := by linarith

/-- The extra independent hit corrects density 1/p to 1/(p-1). -/
theorem local_correction {t : ℝ} (h : 2 < t) :
    1/t + (1-1/t) * (1/(t-1)^2) = 1/(t-1) := by
  have h₁ : t ≠ 0 := by linarith
  have h₂ : t-1 ≠ 0 := by linarith
  field_simp
  ring

/-- Only the empty divisor and products of two primes survive the
even-parity model in this exponent range. -/
theorem parity_range {r : ℕ} (he : Even r) (h : r*1929 < 4300) :
    r = 0 ∨ r = 2 := by obtain ⟨k,hk⟩ := he; omega

section Sign
variable (B : Finset ℕ) (F : ℕ → ℝ)

def negPart (x : ℝ) := max (-x) 0

/-- A lower bound on every subset bounds the entire negative mass.
The sieve test only has to be applied once to the set of losses. -/
theorem negative_budget {K : ℝ}
    (h : ∀ H ⊆ B, -K ≤ ∑ p ∈ H, F p) :
    ∑ p ∈ B, negPart (F p) ≤ K := by
  have he : ∑ p ∈ B, negPart (F p) = -(∑ p ∈ B with F p < 0, F p) := by
    rw [sum_filter,← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold negPart
    split <;> simp <;> linarith
  rw [he]
  linarith only [h _ (filter_subset (fun p => F p < 0) B)]

/-- Fixing the small radical s and a band prime p leaves at most
floor(N/(s*p)) possible cofactors. -/
theorem fiber_card {N s p : ℕ} (hc : Nat.Coprime s p) :
    ((Icc 1 N).filter fun c => s ∣ c ∧ p ∣ c).card ≤ N/(s*p) := by
  let A := (Icc 1 N).filter fun c => s ∣ c ∧ p ∣ c
  have hd (c : ℕ) (h : c ∈ A) : s*p ∣ c :=
    hc.mul_dvd_of_dvd_of_dvd (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
  by_cases h : s*p = 0
  · have he : A = ∅ := by
      ext c
      simp only [not_mem_empty, iff_false]
      intro hc'
      have h₀ := (mem_Icc.mp (mem_filter.mp hc').1).1
      have hh := hd c hc'
      rw [h,zero_dvd_iff] at hh
      omega
    change A.card ≤ _
    rw [he,card_empty]
    exact Nat.zero_le _
  have hp := Nat.pos_of_ne_zero h
  have he : (Icc 1 (N/(s*p))).card = N/(s*p) := by simp
  rw [← he]
  refine card_le_card_of_injOn (fun c => c/(s*p)) ?_ ?_
  · intro c hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hh).1
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr
      (by rw [one_mul]; exact Nat.le_of_dvd hl (hd c hh)),Nat.div_le_div_right hu⟩
  · intro c hc' d hd' heq
    have hi := congrArg (fun r => s*p*r) heq
    exact (Nat.mul_div_cancel' (hd c hc')).symm.trans (hi.trans (Nat.mul_div_cancel' (hd d hd')))

theorem weighted_loss (g : ℕ → ℝ) {K M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ p ∈ B, g p ≤ M)
    (h : ∀ H ⊆ B, -K ≤ ∑ p ∈ H, F p) :
    ∑ p ∈ B, g p * negPart (F p) ≤ M*K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (negative_budget B F h) hM)
  rw [mul_sum]
  exact sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_right (hg p hp) (le_max_right _ _)

end Sign


/-- Each supported test has at most one band prime. Its hit
indicator is affine in the chosen band pattern H. -/
def test (s A : Finset ℕ) : ℝ := if s ⊆ A then 1 else 0

def slope (s A : Finset ℕ) (p : ℕ) := test s (insert p A) - test s A

theorem single_test {s A H : Finset ℕ} (ht : (s ∩ H).card ≤ 1) :
    test s (A ∪ H) = test s A + ∑ p ∈ H, slope s A p := by
  by_cases hs : s ⊆ A
  · have hz : ∀ p, slope s A p = 0 := by
      intro p
      simp [slope,test,hs,hs.trans (subset_insert p A)]
    have hu : s ⊆ A ∪ H := hs.trans subset_union_left
    simp [hz,test,hs,hu]
  by_cases hf : s ⊆ A ∪ H
  · obtain ⟨p,hp,hna⟩ := not_subset.mp hs
    have hh := (mem_union.mp (hf hp)).resolve_left hna
    have he : s ⊆ insert p A := by
      intro q hq
      rcases mem_union.mp (hf hq) with h|h
      · exact mem_insert_of_mem h
      · exact mem_insert.mpr (.inl (card_le_one.mp ht _ (mem_inter.mpr ⟨hq,h⟩)
          _ (mem_inter.mpr ⟨hp,hh⟩)))
    rw [sum_eq_single_of_mem p hh]
    · simp [test,slope,hf,hs,he]
    intro q _ hn
    have hx : ¬ s ⊆ insert q A := fun h =>
      hn ((mem_insert.mp (h hp)).resolve_right hna).symm
    simp [slope,test,hx,hs]
  · have hz : ∀ p ∈ H, slope s A p = 0 := by
      intro p hp
      have hx : ¬ s ⊆ insert p A := by
        intro h
        exact hf (h.trans (insert_subset (mem_union_right _ hp) subset_union_left))
      simp [slope,test,hx,hs]
    rw [sum_eq_zero hz]
    simp [test,hf,hs]

theorem affine (T : Finset (Finset ℕ)) (b : Finset ℕ → ℝ)
    (a h : Finset ℕ) (ht : ∀ s ∈ T, (s ∩ h).card ≤ 1) :
    ∑ s ∈ T, b s * test s (a ∪ h) =
    (∑ s ∈ T, b s * test s a) + ∑ p ∈ h, ∑ s ∈ T, b s * slope s a p := by
  rw [sum_comm (s := h),← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [single_test (ht s hs),mul_add,mul_sum]

/-- Comparison with a majorant, keeping the negative part of the
test only on the excess sample. -/
theorem dominate {ι : Type*} (T : Finset ι) (w W F : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hW : ∀ i ∈ T, w i ≤ W i) :
    -(∑ i ∈ T, W i * negPart (F i)) ≤ ∑ i ∈ T, w i * F i ∧
    ∑ i ∈ T, w i * F i ≤ (∑ i ∈ T, W i * F i) + ∑ i ∈ T, W i * negPart (F i) := by
  rw [← sum_neg_distrib,← sum_add_distrib]
  constructor
  · refine sum_le_sum fun i hi => ?_
    have hl := mul_le_mul_of_nonneg_right (hW i hi) (le_max_right (-(F i)) 0)
    have hu := mul_le_mul_of_nonneg_left (le_max_left (-(F i)) 0) (hw i hi)
    unfold negPart
    linarith
  · refine sum_le_sum fun i hi => ?_
    have hn : 0 ≤ F i + negPart (F i) := by
      unfold negPart
      linarith [le_max_left (-(F i)) (0:ℝ)]
    have := mul_le_mul_of_nonneg_right (hW i hi) hn
    have hp : 0 ≤ w i * negPart (F i) :=
      mul_nonneg (hw i hi) (le_max_right _ _)
    linarith

theorem correlation {hit base model err : ℝ}
    (h₁ : -err ≤ hit) (h₂ : hit ≤ model + err)
    (h₃ : -err ≤ base) (h₄ : base ≤ model + err) :
    |hit - base| ≤ model + 2*err := by
  rw [abs_le]
  constructor <;> linarith


/-- Forbidding the band and using an even-parity model on the other
primes subtracts its model mass from the signed error. -/
theorem forbid {mass lower small band : ℝ} (h : lower - (small - band) ≤ mass) :
    band ≤ mass - lower + small := by linarith

theorem upper_reverse {S₀ S₁ T₀ T₁ Y₁ f F δ : ℝ}
    (hlo : (Y₁ - 1) * f - (T₁ - T₀) ≤ S₁ - S₀)
    (hhi : S₁ ≤ Y₁ * F + δ) (hs : 0 ≤ S₀) :
    T₀ ≤ Y₁ * (F - f) + f + T₁ + δ := by
  linarith [ParitySieve.complement_bound hlo hhi]

/-- The factor indexed by r is placed in the sequence. Only the two
prescribed primes p,q and the Selberg-square modulus remain outside. -/
theorem reverse_room {P Q z δ : ℝ} (hd : 0 < δ)
    (hz : 2*z ≤ 1/2-P-Q-δ) :
    P+Q+2*z < 1/2 ∧ (202:ℝ)/1000+204/1000+593/1000 < 1 := by
  constructor <;> linarith

/-- Away from the prescribed primes, the coprimality density exactly
cancels the totient in the progression main term. -/
theorem reverse_density (h : 0 < n) (x : ℝ) :
    (x * (n.totient : ℝ) / n) / (n.totient : ℝ) = x / n := by
  have hn : (0:ℝ) < n := by positivity
  have ht : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr h
  field_simp
  ring

theorem log_band :
    2 * Real.log ((42/100)/(1929/10000)-1) / (42/100) - 45/100 < 328/1000 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 16338/100000) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hl : Real.log ((42/100)/(1929/10000)-1) < 16338/100000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  linarith

theorem rough_mass :
    (1+Real.log (198/100))/(594/1000) < 2834/1000 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 6833/10000) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hl : Real.log (198/100) < 6833/10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  linarith

/-- Pointwise reciprocal estimate used to average the available
distribution level. Here z is the mean and t the deviation. -/
theorem reciprocal {z t b : ℝ} (hz : 0 < z) (hb : 0 < b) (ht : b ≤ z-t) :
    1/(z-t) ≤ 1/z + t/z^2 + t^2/(z^2*b) := by
  have hp := hb.trans_le ht
  have h : 1/(z-t) = 1/z + t/z^2 + t^2/(z^2*(z-t)) := by
    field_simp
    ring
  rw [h]
  exact add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg t)
    (mul_pos (sq_pos_of_pos hz) hb) (mul_le_mul_of_nonneg_left ht (sq_nonneg z))) _

theorem ratio_check :
    (106:ℚ)/100 / (10049/10000) * (30471/100000) * (51/2) *
      (2/(595/10000) * (1+((1/100)^2+(1/1000)^2)/(12*(595/10000)*(54/1000)))) <
      553/2 := by norm_num

theorem final_bounds {ratio γ upper : ℝ}
    (h₀ : 0 ≤ ratio) (hr : ratio ≤ 553/2)
    (hg : γ ≤ 328/1000) (hu : upper ≤ 2834/1000) :
    ratio*γ < 91 ∧ ratio*(upper-45/100)+45/100 < 660 := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left hg h₀]
  · linarith [mul_le_mul_of_nonneg_left hu h₀]


/-- Group first by the small radical, then by the selected band prime.
The common cap applies to the whole sum of negative coefficients. -/
theorem count_loss (N s : ℕ) (rad : ℕ → ℕ) (B : Finset ℕ)
    (F : ℕ → ℝ) (K M : ℝ) (hm : 0 ≤ M) (hr : ∀ c, rad c ∣ c)
    (hc : ∀ p ∈ B, Nat.Coprime s p)
    (hmx : ∀ p ∈ B, (↑(N/(s*p)) : ℝ) ≤ M)
    (h : ∀ H ⊆ B, -K ≤ ∑ p ∈ H, F p) :
    (∑ p ∈ B, ∑ _c ∈ (Icc 1 N).filter (fun c => rad c = s ∧ p ∣ c),
        negPart (F p)) ≤ M*K := by
  simp only [sum_const,nsmul_eq_mul]
  apply weighted_loss B F _ hm _ h
  intro p hp
  have he : ((Icc 1 N).filter fun c => rad c = s ∧ p ∣ c) ⊆
      ((Icc 1 N).filter fun c => s ∣ c ∧ p ∣ c) := by
    intro c hx
    obtain ⟨hl,he,hp'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hl,he ▸ hr c,hp'⟩
  have := (card_le_card he).trans (fiber_card (hc p hp))
  exact le_trans (Nat.cast_le.mpr this) (hmx p hp)

theorem subset_floor {B : Finset ℕ} {F : ℕ → ℝ}
    {a b main cap : ℝ} (hb : b ≤ cap) (ha : a ≤ 1) (hm : 0 ≤ main)
    (h : ∀ H ⊆ B, main - (b + ∑ p ∈ H, F p) ≤ a) :
    ∀ H ⊆ B, -(cap+1) ≤ ∑ p ∈ H, F p := by
  intro H hh
  linarith [h H hh]

/-- Force an independent hit to see the sign of its model coefficient. -/
theorem force_positive {ℓ γ f : ℝ} (hl : 2 < ℓ) (hf : 0 < f)
    (h : f - (ℓ-2)*γ ≤ 0) : 0 < γ := by
  by_contra! hn
  linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ ℓ-2) hn]

end BitstringSieve.BandCorrelation
