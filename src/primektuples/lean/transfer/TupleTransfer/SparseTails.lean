import TupleTransfer.WeightedTest

/-!
# An exponential saving at arbitrarily sparse thresholds suffices

No uniformity in the starting point for x is needed. The thresholds
can be arbitrary positive real numbers and the exponent can be small.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}
variable {a q : ℕ → ℝ} {N T : ℕ} {c α : ℝ} {z : ℕ → ℕ}

theorem smallTail_of_exp (hk : 0 < K) (hd : 0 < d) {t : ℝ}
    (ht : 1 + log (2*K) - 2*log d ≤ 2*t - 1)
    (he : tailRatio H x u y A ≤ exp (-(4*t))) :
    smallTail H x u y K d A t := by
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*K)).trans ?_
  apply (log_le_log_iff (by positivity) (sq_pos_of_pos (payDepth_pos hd t))).mp
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow, payDepth,
    log_mul hd.ne' (exp_pos _).ne',log_exp,Nat.cast_ofNat]
  linarith only [ht]

theorem spaced_sequence {P : ℝ → Prop} (h : ∃ᶠ A in atTop, P A) :
    ∃ a : ℕ → ℝ, Thresholds a ∧ (∀ j, 2 * a j ≤ a (j+1)) ∧ ∀ j, P (a j) := by
  have hh (t : ℝ) : ∃ v, P v ∧ 0 < v ∧ 2*t ≤ v :=
    (h.and_eventually ((eventually_gt_atTop 0).and (eventually_ge_atTop (2*t)))).exists
  choose f hf using hh
  let a : ℕ → ℝ := Nat.rec (f 0) (fun _ z => f z)
  have he (j : ℕ) : P (a j) ∧ 0 < a j := by
    cases j with
    | zero => exact ⟨(hf 0).1,(hf 0).2.1⟩
    | succ j => exact ⟨(hf (a j)).1,(hf (a j)).2.1⟩
  have hg (j : ℕ) : 2 * a j ≤ a (j+1) := (hf (a j)).2.2
  exact ⟨a,⟨fun j => (he j).2,fun j => by linarith [(he j).2,hg j]⟩,hg,fun j => (he j).1⟩

theorem spaced_credit (g : Thresholds a) (hs : ∀ j, 2 * a j ≤ a (j+1))
    (hc : 0 < c) (L : ℝ) :
    ∃ T : ℕ, L < credit a (fun j => c * a j) 0 T := by
  obtain ⟨T,ht⟩ := exists_nat_gt (L / (c/2))
  refine ⟨T,?_⟩
  have he (j : ℕ) (_ : j ∈ Ico 0 T) : c/2 ≤ gapWeight a j * (c * a j) := by
    have hp := g.pos j
    have hh := one_div_le_one_div_of_le (by positivity) (hs j)
    refine le_trans (b := (1/a j - 1/(2*a j)) * (c * a j)) ?_
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hh _) (by positivity))
    exact le_of_eq (by field_simp; ring)
  refine lt_of_lt_of_le ?_ (sum_le_sum he)
  simpa only [sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul] using
    (div_lt_iff₀ (by positivity : 0 < c/2)).mp ht

def SparseSaving (H : Finset ℕ) (z : ℕ → ℕ) :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ A : ℝ in atTop, ∀ᶠ x in atTop,
    tailRatio H x (z x) (nearRoot x) A ≤ exp (-(c*A))

theorem Start.positive_iff_sparse (s : Start H z α K d) :
    PositiveLiminf H ↔ SparseSaving H z := by
  constructor
  · intro h
    obtain ⟨A,_,he⟩ := s.weighted_zero h
    refine ⟨1,zero_lt_one,((eventually_ge_atTop A).mono ?_).frequently⟩
    intro t ht
    filter_upwards [he] with x hx
    rw [hx t ht]
    exact (exp_pos _).le
  rintro ⟨c,hc,hh⟩
  have hp : 0 < c/4 := by positivity
  have hg := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop hp
  have hl := hg.eventually_ge_atTop (1 + log (2*K) / 2 - log d)
  obtain ⟨a,g,hs,hw⟩ := spaced_sequence (hh.and_eventually hl)
  obtain ⟨T,ht⟩ := spaced_credit g hs hp (logCost H α)
  apply s.weighted_eventual g (Nat.zero_le T) ht
  intro j _
  obtain ⟨he,hj⟩ := hw j
  change _ ≤ c/4 * a j at hj
  filter_upwards [he] with x hx
  refine smallTail_of_exp s.kp s.dp (by linarith only [hj]) ?_
  rwa [show 4*(c/4 * a j) = c*a j by ring]

end
end TupleTransfer.Lower
