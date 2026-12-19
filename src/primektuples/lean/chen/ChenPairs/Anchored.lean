import ChenPairs.FactorMoment
import ChenPairs.Results

/-!
# Keeping a prescribed Chen pair inside a longer tuple

The factor bound on the other offsets grows with the start. In particular
this argument does not give a fixed almost-prime order at those offsets.
-/

open Filter Finset BitstringSieve Real
open scoped Classical

namespace ChenPairs.Anchored
open FactorMoment
noncomputable section

variable {a b x B n : ℕ} {H : Finset ℕ}

def large (a b B x : ℕ) := (starts a b x).filter fun n => B + x.sqrt < n

theorem large_lower (hab : a < b) (ha : Admissible {a,b}) (B : ℕ) :
    ∀ᶠ x : ℕ in atTop, 0.1 * singularSeries {a,b} * x / (log x)^2 ≤
      ((large a b B x).card:ℝ) := by
  have hp := singularSeries_pos ha
  filter_upwards [count_lower hab ha (show (0.2:ℝ) < 0.335 by norm_num),
    loss_eventually B 0 (show 0 < 0.1 * singularSeries {a,b} by positivity),
    eventually_gt_atTop 1] with x hc hl hx
  have hs : starts a b x ⊆ large a b B x ∪ range (B+x.sqrt+1) := by
    intro n hn
    by_cases h : B+x.sqrt < n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    exact mem_union_right _ (mem_range.mpr (by omega))
  have he := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at he
  have hd : 0 < (log x)^2 := sq_pos_of_pos (log_pos (by exact_mod_cast hx))
  simp only [Nat.add_zero] at hl
  have hu : ((starts a b x).card:ℝ) ≤ (large a b B x).card + ((B:ℝ) + x.sqrt + 1) :=
    by exact_mod_cast he
  apply (div_le_iff₀ hd).mpr
  linarith only [hl,(div_le_iff₀ hd).mp (hc.trans hu)]

/-- Translation to a positive member is injective, so the estimate
over all positive integers still bounds the cost on the Chen starts. -/
theorem sum_upper (a b B : ℕ) (H : Finset ℕ) (hx : width H ≤ x) :
    ∑ n ∈ large a b B x, ∑ h ∈ H, weight (2*x) (n+h) ≤
      H.card * ((2*x:ℕ) * (1 + log (2*x:ℕ))^2 : ℝ) := by
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => ((2*x:ℕ):ℝ) * (1 + log (2*x:ℕ))^2) ?_)
    (by rw [sum_const,nsmul_eq_mul])
  intro h hh
  let f := fun n : ℕ => n+h-1
  have hm (n : ℕ) (hn : n ∈ large a b B x) : 0 < n ∧ n ≤ x := by
    obtain ⟨hs,hl⟩ := mem_filter.mp hn
    have := mem_range.mp (mem_filter.mp hs).1
    omega
  have hi : Set.InjOn f (large a b B x) := by
    intro i hi j hj he
    have := hm i hi
    have := hm j hj
    unfold f at he
    omega
  have hs : (large a b B x).image f ⊆ range (2*x) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    have := hm n hn
    have := (le_width hh).trans hx
    apply mem_range.mpr
    unfold f
    omega
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
    (f := fun i => weight (2*x) (i+1)) (fun _ _ _ => nonneg _ _)).trans (sum_bound (2*x)))
  rw [sum_image hi]
  apply le_of_eq
  refine sum_congr rfl fun n hn => ?_
  have := hm n hn
  rw [show f n + 1 = n+h by unfold f; omega]

private theorem room (H : Finset ℕ) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, H.card * ((2*x:ℕ) * (1 + log (2*x:ℕ))^2 : ℝ) <
      K * x / (log x)^2 * (log x)^5 := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually (eventually_gt_atTop (1+log 2)),
    (hl.const_mul_atTop hK).eventually (eventually_gt_atTop (8*(H.card:ℝ))),
    eventually_gt_atTop 1] with x h₁ h₂ hx
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hp := log_pos hx'
  change 1 + log 2 < log x at h₁
  change 8*(H.card:ℝ) < K * log x at h₂
  push_cast
  rw [log_mul (by norm_num) (by positivity)]
  have he : 0 ≤ 1 + (log 2 + log x) := by linarith [log_two_gt_d9]
  have hs := pow_le_pow_left₀ he (by linarith : 1 + (log 2 + log x) ≤ 2*log x) 2
  calc
    _ ≤ H.card * (2*(x:ℝ) * (2*log x)^2) := by gcongr
    _ = 8*H.card * ((x:ℝ)*(log x)^2) := by ring
    _ < K * log x * ((x:ℝ)*(log x)^2) := mul_lt_mul_of_pos_right h₂ (by positivity)
    _ = _ := by field_simp

theorem exists_light (hab : a < b) (ha : Admissible {a,b}) (H : Finset ℕ) (B : ℕ) :
    ∃ x, 1 < x ∧ width H ≤ x ∧ ∃ n ∈ large a b B x,
      ∑ h ∈ H, weight (2*x) (n+h) ≤ (log x)^5 := by
  let K := 0.1 * singularSeries {a,b}
  have hp : 0 < K := mul_pos (by norm_num) (singularSeries_pos ha)
  obtain ⟨x,hl,hr,hx,hw⟩ := ((large_lower hab ha B).and ((room H hp).and
    ((eventually_gt_atTop 1).and (eventually_ge_atTop (width H))))).exists
  refine ⟨x,hx,hw,?_⟩
  by_contra! h
  have he := sum_le_sum (s := large a b B x) fun n hn => (h n hn).le
  rw [sum_const,nsmul_eq_mul] at he
  exact (not_le_of_gt hr) ((mul_le_mul_of_nonneg_right hl
    (pow_nonneg (log_natCast_nonneg x) 5)).trans (he.trans (sum_upper a b B H hw)))

private theorem log_bound {m : ℕ} (hx : 1 < x) (hn : 1 < n) (hxn : x.sqrt < n)
    (hl : 10 ≤ log (log n)) (hm : 0 < m) (hm' : m ≤ 2*x)
    (hw : weight (2*x) m ≤ (log x)^5) :
    (m.primeFactorsList.length:ℝ) ≤ 16 * log (log n) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have he := (factor_bound hm hm').trans (pow_le_pow_left₀ (nonneg _ _) hw 2)
  have hc := log_le_log (by positivity) he
  rw [log_pow,log_pow,log_pow] at hc
  have hsq : (x:ℝ) < (n:ℝ)^2 := by
    exact_mod_cast (show x < n^2 by rw [sq]; exact Nat.sqrt_lt.mp hxn)
  have hu := log_le_log (by positivity) hsq.le
  rw [log_pow,Nat.cast_ofNat] at hu
  have hv := log_le_log (log_pos hx') hu
  rw [log_mul (by norm_num) (log_pos hn').ne'] at hv
  push_cast at hc
  linarith only [hc,hv,hl,log_two_lt_d9,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m.primeFactorsList.length)]

/-- Keep any fixed admissible pair while imposing the extra bounds on
every member of an arbitrary finite set of offsets. -/
theorem with_pair (hab : a < b) (ha : Admissible {a,b}) (H : Finset ℕ) (B : ℕ) :
    ∃ n ≥ B, (n+a).Prime ∧ 1 < n+b ∧ Squarefree (n+b) ∧ (n+b).primeFactorsList.length ≤ 2 ∧
      ∀ h ∈ H, 1 < n+h ∧ ((n+h).primeFactorsList.length:ℝ) ≤ 16 * log (log n) := by
  have hg := tendsto_log_atTop.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hg.eventually (eventually_ge_atTop 10))
  obtain ⟨x,hx,hw,n,hn,hs⟩ := exists_light hab ha H (max N (max 1 B))
  obtain ⟨hp,hl⟩ := mem_filter.mp hn
  obtain ⟨hr,hp,hm,hq,hf⟩ := mem_filter.mp hp
  have hu := mem_range.mp hr
  refine ⟨n,by omega,hp,hm,hq,hf,fun h hh => ⟨by omega,?_⟩⟩
  apply log_bound hx (by omega) (by omega) (hN n (by omega)) (by omega)
  · have := (le_width hh).trans hw
    omega
  · exact (single_le_sum (f := fun i => weight (2*x) (n+i)) (fun _ _ => nonneg _ _) hh).trans hs

/-- At any designated offset of an admissible tuple one can keep a
prime while allowing the other factor counts to grow doubly logarithmically.
The construction even works without admissibility by adjoining a shift of two. -/
theorem with_prime (a : ℕ) (H : Finset ℕ) (B : ℕ) :
    ∃ n ≥ B, (n+a).Prime ∧
      ∀ h ∈ H, 1 < n+h ∧ ((n+h).primeFactorsList.length:ℝ) ≤ 16 * log (log n) := by
  have h : a < a+2 := by omega
  have ha := (admissible_iff_even h).mpr (by simp)
  obtain ⟨n,hn,hp,_,_,_,hf⟩ := with_pair h ha H B
  exact ⟨n,hn,hp,hf⟩

end
end ChenPairs.Anchored
