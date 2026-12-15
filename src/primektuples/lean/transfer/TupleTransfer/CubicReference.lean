import TupleTransfer.IntersectionErrors
import TupleTransfer.PairMargin

/-!
# The local frequency calculation for the cubic sieve

The pair term excludes repeated trials. Bounding this correction
by the mesh and dropping the distinctness restriction in the triple
term suffices for a positive margin.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

variable {J : Finset ℕ} {f : ℕ → ℝ} {μ : ℝ}

theorem distinct_upper (hf : ∀ i, 0 ≤ f i) (J : Finset ℕ) (r : ℕ) :
    distinctMass f r J ≤ (∑ i ∈ J, f i)^r := by
  induction r generalizing J with
  | zero => simp [distinctMass]
  | succ r ih =>
    rw [distinctMass,pow_succ',sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((ih _).trans ?_) (hf i)
    exact pow_le_pow_left₀ (sum_nonneg fun j _ => hf j)
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => hf j) r

theorem distinct_one (J : Finset ℕ) (f : ℕ → ℝ) :
    distinctMass f 1 J = ∑ i ∈ J, f i := by simp [distinctMass]

theorem distinct_two (hf : ∀ i, 0 ≤ f i) (hb : ∀ i ∈ J, f i ≤ μ) :
    (∑ i ∈ J, f i) * ((∑ i ∈ J, f i) - μ) ≤ distinctMass f 2 J := by
  rw [distinctMass,sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hf i)
  rw [distinct_one,← sum_erase_add _ _ hi]
  linarith only [hb i hi]

theorem reference_lower (s : Segment H x u y K)
    (hl : log (rho H u) - log (rho H y) ≤ 11/6) (hm : mesh H u ≤ 1/1000) :
    63/100 ≤ cubicReference H u y := by
  let L := ∑ i ∈ stages u y, freq H i
  have ht : L ≤ 11/6 := s.total_freq.trans hl
  have hh : 0 ≤ (11/6 - L) * ((L - 19/12)^2 + 59/16) :=
    mul_nonneg (sub_nonneg.mpr ht) (by positivity)
  have he : L * (L - 1/1000) ≤ distinctMass (freq H) 2 (stages u y) :=
    distinct_two (freq_nn H) (fun _ hi => (s.freq_le hi).trans hm)
  have hg : distinctMass (freq H) 3 (stages u y) ≤ L^3 :=
    distinct_upper (freq_nn H) _ _
  rw [cubicReference,cubicSum,distinct_one]
  unfold L at *
  linarith only [hh,ht,he,hg]

theorem pair_reference (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, 63/100 ≤ cubicReference H (fifth x) x.sqrt := by
  have s := pair_start ha hk
  filter_upwards [segments_to s sqrt_depth (Eventually.of_forall fun _ => le_rfl),
    (cost_limit s sqrt_depth).eventually_le_const (pair_cost_sharp ha hk),
    s.mesh_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/1000)] with x seg hl hm
  exact reference_lower seg hl hm

end
end TupleTransfer.Lower.Collision
