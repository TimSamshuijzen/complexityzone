import BitstringSieve.LateLoss

/-!
Change the stopping index in each window. For nondecreasing indices, the windows
affected by one prime are consecutive. The density lost over their lengths pays
for the actual losses, up to a boundary term for each prime.
-/
open Finset Real Filter
open scoped Topology
namespace BitstringSieve
noncomputable section

def stageMean (H : Finset ℕ) (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((prm (n+1) : ℝ)^2 - (prm n : ℝ)^2) * rho H (prm (m n))

namespace Depth

def widthSq (n : ℕ) : ℝ := (prm (n+1) : ℝ)^2 - (prm n : ℝ)^2

def dropAt (H : Finset ℕ) (i : ℕ) : ℝ := rho H (prm i) - rho H (prm (i+1))

def removed (H : Finset ℕ) (n i : ℕ) :=
  stageStarts H n (prm i) \ stageStarts H n (prm (i+1))

def windows (m : ℕ → ℕ) (i N : ℕ) :=
  (range N).filter fun n => m n ≤ i ∧ i < n

def upperFactor (H : Finset ℕ) : ℝ := 1 + (18 * (exponent H : ℝ)) ^ exponent H

theorem upperFactor_ge (H : Finset ℕ) : 1 ≤ upperFactor H :=
  le_add_of_nonneg_right (by positivity)

theorem drop_nonneg (H : Finset ℕ) (i : ℕ) : 0 ≤ dropAt H i :=
  sub_nonneg.mpr (rho_antitone H (prm_lt_succ i).le)

theorem drop_formula (H : Finset ℕ) (i : ℕ) :
    dropAt H i = rho H (prm i) * ((nu H (prm (i+1)) : ℝ) / prm (i+1)) := by
  rw [dropAt, rho_prm_succ]
  ring

theorem selected_sum (m : ℕ → ℕ) (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range N, ∑ n ∈ windows m i N, f n i =
      ∑ n ∈ range N, ∑ i ∈ Ico (m n) n, f n i := by
  simp only [windows, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← sum_filter]
  have h : (range N).filter (fun i => m n ≤ i ∧ i < n) = Ico (m n) n := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    have := mem_range.mp hn
    omega
  rw [h]

theorem telescope (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Ico a b, (f i - f (i+1)) = f a - f b := by
  have he := sum_Ico_sub (fun i => -f i) h
  simpa only [neg_sub_neg] using he

theorem removed_sum (H : Finset ℕ) {m : ℕ → ℕ} (hm : ∀ n, m n ≤ n) (N : ℕ) :
    (∑ i ∈ range N, ∑ n ∈ windows m i N, ((removed H n i).card : ℝ)) =
    (∑ n ∈ range N, ((stageStarts H n (prm (m n))).card : ℝ)) -
      ∑ n ∈ range N, ((windowStarts H n).card : ℝ) := by
  rw [selected_sum m N (fun n i => ((removed H n i).card : ℝ)), ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have h (i : ℕ) : ((removed H n i).card : ℝ) =
      ((stageStarts H n (prm i)).card : ℝ) - (stageStarts H n (prm (i+1))).card := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add]
    exact congrArg Nat.cast (card_sdiff_add_card_eq_card
      (stage_antitone H n (prm_lt_succ i).le))
  simp_rw [h]
  exact telescope (fun i => ((stageStarts H n (prm i)).card : ℝ)) (hm n)

theorem mean_sum (H : Finset ℕ) {m : ℕ → ℕ} (hm : ∀ n, m n ≤ n) (N : ℕ) :
    (∑ i ∈ range N, (∑ n ∈ windows m i N, widthSq n) * dropAt H i) =
      (∑ n ∈ range N, stageMean H m n) - ∑ n ∈ range N, expectedCount H n := by
  simp_rw [sum_mul]
  rw [selected_sum m N (fun n i => widthSq n * dropAt H i), ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, show ∑ i ∈ Ico (m n) n, dropAt H i =
    rho H (prm (m n)) - rho H (prm n) from telescope (fun i => rho H (prm i)) (hm n),
    mul_sub]
  rfl

theorem width_sum {m : ℕ → ℕ} (hmono : Monotone m) {i N j : ℕ}
    (hj : j ∈ windows m i N) :
    (prm (j+1) : ℝ)^2 ≤ (∑ n ∈ windows m i N, widthSq n) + (prm (i+1) : ℝ)^2 := by
  obtain ⟨hjN, hmi, hij⟩ := mem_filter.mp hj
  have hsub : Ico (i+1) (j+1) ⊆ windows m i N := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    have hnj : n ≤ j := by omega
    exact mem_filter.mpr ⟨mem_range.mpr (hnj.trans_lt (mem_range.mp hjN)),
      (hmono hnj).trans hmi, hl⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := widthSq) hsub
    (fun n _ _ => sub_nonneg.mpr (by exact_mod_cast Nat.pow_le_pow_left (prm_lt_succ n).le 2 :
      (prm n : ℝ)^2 ≤ (prm (n+1) : ℝ)^2))
  have he : ∑ n ∈ Ico (i+1) (j+1), widthSq n =
      (prm (j+1) : ℝ)^2 - (prm (i+1) : ℝ)^2 :=
    sum_Ico_sub (fun n => (prm n : ℝ)^2) (by omega)
  rw [he] at h
  linarith

/-- Count all first hits at q = p_(i+1) in a prefix, charging each forbidden residue once. -/
theorem removed_prefix {H : Finset ℕ} (ha : Admissible H) (i : ℕ) (S : Finset ℕ)
    (x : ℕ) (hx : prm (i+1)^2 ≤ x) (hS : ∀ n ∈ S, prm (n+1)^2 ≤ x) :
    (∑ n ∈ S, ((removed H n i).card : ℝ)) ≤ upperFactor H * (x * dropAt H i) := by
  let q := prm (i+1)
  have hq : q.Prime := prm_succ_prime _
  have hcop := coprime_prm_succ_primorial i
  let F := H.image (fun h : ℕ => -(h : ZMod q))
  let T := fun s : ZMod q => (range x).filter (fun a : ℕ =>
    (a : ZMod q) = s ∧ Candidate (primorial (prm i)) H a)
  have hsub : (S.biUnion (fun n => removed H n i)) ⊆ F.biUnion T := by
    intro a ha'
    obtain ⟨n, hn, hl⟩ := mem_biUnion.mp ha'
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hl
    obtain ⟨hb,hw,hc⟩ := mem_stageStarts.mp h1
    refine mem_biUnion.mpr ⟨(a : ZMod q), ?_, mem_filter.mpr ⟨mem_range.mpr
      ((Nat.le_add_right _ _).trans_lt (hw.2.trans_le (hS n hn))), rfl, hc⟩⟩
    by_contra hn'
    apply h2
    rw [mem_stageStarts, primorial_prm_succ, candidate_step hq, forall_not_dvd_iff]
    exact ⟨hb,hw,hc,hn'⟩
  have hd : (S : Set ℕ).PairwiseDisjoint (fun n => removed H n i) := by
    intro n _ m _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a hn hm
    have h1 := (mem_stageStarts.mp (mem_sdiff.mp hn).1).2.1
    have h2 := (mem_stageStarts.mp (mem_sdiff.mp hm).1).2.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact window_disjoint H h h1 h2
    · exact window_disjoint H h h2 h1
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have ht : (prm i : ℝ) ≤ (x : ℝ) / q := by
    rw [le_div_iff₀ hq0]
    change q^2 ≤ x at hx
    exact_mod_cast (show prm i * q ≤ x by
      rw [pow_two] at hx
      exact (Nat.mul_le_mul_right q (prm_lt_succ i).le).trans hx)
  rw [← Nat.cast_sum, ← card_biUnion hd]
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have ht' : ∀ s ∈ F, ((T s).card : ℝ) ≤ upperFactor H * ((x : ℝ)/q * rho H (prm i)) :=
    fun s _ => class_upper ha hq.pos i hcop s x ht
  refine (sum_le_sum ht').trans_eq ?_
  rw [sum_const, nsmul_eq_mul, show F.card = nu H q from forbidden_card hq.pos H, drop_formula]
  unfold q
  ring

theorem column_bound {H : Finset ℕ} (ha : Admissible H) {m : ℕ → ℕ} (hmono : Monotone m)
    (N i : ℕ) :
    (∑ n ∈ windows m i N, ((removed H n i).card : ℝ)) ≤
      upperFactor H * (((∑ n ∈ windows m i N, widthSq n) + (prm (i+1) : ℝ)^2) * dropAt H i) := by
  have hu : 0 ≤ upperFactor H := zero_le_one.trans (upperFactor_ge _)
  rcases (windows m i N).eq_empty_or_nonempty with h | h
  · rw [h, sum_empty, sum_empty, zero_add]
    exact mul_nonneg hu (mul_nonneg (sq_nonneg _) (drop_nonneg _ _))
  let j := (windows m i N).max' h
  have hj : j ∈ windows m i N := max'_mem _ _
  have hij := (mem_filter.mp hj).2.2
  have hb (n : ℕ) (hn : n ∈ windows m i N) : prm (n+1)^2 ≤ prm (j+1)^2 :=
    Nat.pow_le_pow_left (prm_strictMono.monotone (Nat.succ_le_succ (le_max' _ _ hn))) _
  have hx : prm (i+1)^2 ≤ prm (j+1)^2 :=
    Nat.pow_le_pow_left (prm_strictMono.monotone (Nat.succ_le_succ hij.le)) _
  refine (removed_prefix ha i _ _ hx hb).trans ?_
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (width_sum hmono hj) (drop_nonneg _ _)) hu

def boundary (H : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, (prm (i+1) : ℝ)^2 * dropAt H i

theorem boundary_log_bound {H : Finset ℕ} (ha : Admissible H) (N : ℕ) (hN : 1 ≤ N) :
    boundary H N * log (prm N) ≤
      20 * H.card * upperFactor H * ∑ n ∈ range N, expectedCount H n := by
  have hp : (2 : ℝ) ≤ prm N := by exact_mod_cast (prm_prime hN).two_le
  have hu : 0 ≤ upperFactor H := zero_le_one.trans (upperFactor_ge _)
  have hr := rho_nonneg H (prm N)
  have h (i : ℕ) (hi : i ∈ range N) : (prm (i+1) : ℝ)^2 * dropAt H i ≤
      2 * H.card * upperFactor H * ((prm N : ℝ) * rho H (prm N)) := by
    have hq : (0 : ℝ) < prm (i+1) := Nat.cast_pos.mpr (prm_pos _)
    have h2 : (prm (i+1) : ℝ) ≤ 2 * prm i := by exact_mod_cast next_le_twice i
    have h3 : (nu H (prm (i+1)) : ℝ) ≤ H.card := by exact_mod_cast nu_le_card H (prm (i+1))
    have h4 : (prm i : ℝ) * rho H (prm i) ≤ upperFactor H * ((prm N : ℝ) * rho H (prm N)) :=
      (density_compare ha (mem_range.mp hi).le).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (mul_nonneg (Nat.cast_nonneg _) hr))
    rw [drop_formula, show (prm (i+1) : ℝ)^2 *
      (rho H (prm i) * ((nu H (prm (i+1)) : ℝ) / prm (i+1))) =
      (prm (i+1) : ℝ) * nu H (prm (i+1)) * rho H (prm i) by field_simp; ring]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (Nat.cast_nonneg _)
      (by positivity)) (rho_nonneg H (prm i)), mul_le_mul_of_nonneg_left h4
      (Nat.cast_nonneg (α := ℝ) H.card)]
  have he := expected_lower H N
  have hlow : (prm N : ℝ)^2 * rho H (prm N) ≤ 2 * ∑ n ∈ range N, expectedCount H n := by
    nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (prm N : ℝ)^2 by nlinarith) hr]
  have hsum := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  unfold boundary
  linarith only [mul_le_mul_of_nonneg_right hsum (log_prm_nonneg N),
    mul_le_mul_of_nonneg_right (prime_log_bound N)
      (show 0 ≤ 2 * H.card * upperFactor H * ((prm N : ℝ) * rho H (prm N)) by positivity),
    mul_le_mul_of_nonneg_left hlow
      (show 0 ≤ 10 * H.card * upperFactor H by positivity)]

end Depth
open Depth

/-- Once a stopping rule is nondecreasing, changing the depth can cost at most
a constant times the change in expected counts, plus a vanishing boundary term. -/
theorem depth_transfer {H : Finset ℕ} (ha : Admissible H) {m : ℕ → ℕ}
    (hmono : Monotone m) (hm : ∀ n, m n ≤ n) (N : ℕ) :
    (∑ n ∈ range N, ((stageStarts H n (prm (m n))).card : ℝ)) -
      (∑ n ∈ range N, ((windowStarts H n).card : ℝ)) ≤
    upperFactor H * (((∑ n ∈ range N, stageMean H m n) -
      ∑ n ∈ range N, expectedCount H n) + boundary H N) := by
  have h := sum_le_sum (s := range N) fun i _ => column_bound ha hmono N i
  simp only [← mul_sum, add_mul, sum_add_distrib] at h
  rw [← removed_sum H hm, ← mean_sum H hm]
  exact h

/-- If the cumulative means agree to leading order, the actual counts differ
by o(sum of the full-depth means), without any conjecture on prime tuples. -/
theorem stageRatio_sub_tendsto_zero {H : Finset ℕ} (ha : Admissible H) {m : ℕ → ℕ}
    (hmono : Monotone m) (hm : ∀ n, m n ≤ n)
    (he : Tendsto (fun N => (∑ n ∈ range N, stageMean H m n) /
      ∑ n ∈ range N, expectedCount H n) atTop (𝓝 1)) :
    Tendsto (fun N => stageRatio H (prm ∘ m) N - stageRatio H prm N) atTop (𝓝 0) := by
  let E := fun N => ∑ n ∈ range N, expectedCount H n
  let C := 20 * (H.card : ℝ) * upperFactor H
  have hlog : Tendsto (fun N => log (prm N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp prm_strictMono.tendsto_atTop)
  have hc : Tendsto (fun N => C / log (prm N)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have ht := ((he.sub (tendsto_const_nhds (x := (1 : ℝ)))).add hc).const_mul (upperFactor H)
  rw [sub_self, zero_add, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · refine Eventually.of_forall fun N => sub_nonneg.mpr ?_
    unfold stageRatio
    apply div_le_div_of_nonneg_right _ (sum_nonneg fun n _ => expectedCount_nonneg H n)
    exact sum_le_sum fun n _ => Nat.cast_le.mpr (card_le_card
      (stage_antitone H n (prm_strictMono.monotone (hm n))))
  · filter_upwards [eventually_ge_atTop 1, (tendsto_sum_expectedCount ha).eventually_gt_atTop 0]
      with N hN hE
    have hp := log_pos (by exact_mod_cast (prm_prime hN).one_lt : (1 : ℝ) < prm N)
    have hbd : boundary H N / E N ≤ C / log (prm N) :=
      (div_le_div_iff₀ hE hp).mpr (boundary_log_bound ha N hN)
    unfold stageRatio
    rw [← sub_div]
    refine (div_le_div_of_nonneg_right (depth_transfer ha hmono hm N) hE.le).trans ?_
    rw [mul_div_assoc, add_div, sub_div, div_self hE.ne']
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hbd) (zero_le_one.trans (upperFactor_ge _))

end
end BitstringSieve
