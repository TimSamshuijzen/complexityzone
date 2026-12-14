import BitstringSieve.EvenPairs

/-!
Finite steps of THREE_OR_MORE.md. Use full block logs rather than
normalized coordinates, with the ramp parameter u = 2δ log n.
-/
open Finset Filter
open scoped Topology
namespace BitstringSieve.ThreeOrMore
open Mixed.Complement EvenPairs
noncomputable section

def slope (x : ℕ → ℝ) (s : Finset ℕ) (u : ℝ) :=
  (diff x s 0 - diff x s (-u)) / u

variable {x : ℕ → ℝ} {i j k : ℕ} {u : ℝ} {s : Finset ℕ}

theorem one_block (hu : 0 < u) (hi : u ≤ x i) : slope x {i} u = 1 := by
  rw [slope, single, single,
    max_eq_left (by linarith : 0 ≤ 0 + x i), max_eq_right (by linarith : 0 - x i ≤ 0),
    max_eq_left (by linarith : 0 ≤ -u + x i), max_eq_right (by linarith : -u - x i ≤ 0)]
  exact div_eq_of_eq_mul hu.ne' (by ring)

theorem two_blocks (hij : i ≠ j) (hi : 0 ≤ x i) (hij' : x i ≤ x j)
    (hu : 0 ≤ u) (h : u ≤ x i + x j) :
    slope x {i,j} u = max (u+x i-x j) 0 / u := by
  rw [slope, two hij hi hij', two_symm hij, two_shape hij hi hij' hu,
    max_eq_left (by linarith : 0 ≤ x i + x j - u)]
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem three_interior (hij : i ≠ j) (hk : k ∉ ({i,j} : Finset ℕ))
    (hi : 0 ≤ x i) (h₁ : x i ≤ x j) (h₂ : x j ≤ x k)
    (hu : 0 < u) (h : x k + u ≤ x i + x j) :
    slope x {k,i,j} u = -2 := by
  rw [slope, diff_insert hk, diff_insert hk, zero_add, zero_sub, two_symm hij,
    show -u - x k = -(x k + u) by ring, two_symm hij,
    two_shape hij hi h₁ (by linarith : 0 ≤ -u + x k),
    two_shape hij hi h₁ (by linarith : 0 ≤ x k + u),
    max_eq_left (by linarith : 0 ≤ x i + x j - (-u + x k)),
    max_eq_left (by linarith : 0 ≤ x i + x j - (x k + u)),
    min_eq_right (by linarith : x i + x j - (-u + x k) ≤ 2*x i),
    min_eq_right (by linarith : x i + x j - (x k + u) ≤ 2*x i)]
  exact div_eq_of_eq_mul hu.ne' (by ring)

theorem too_large (hi : i ∉ s) (hs : 2 ≤ s.card) (hx : ∀ j ∈ s, 0 ≤ x j)
    (hu : 0 ≤ u) (h : (∑ j ∈ s, x j) + u ≤ x i) :
    slope x (insert i s) u = 0 := by
  have hn := far_left hx (show -(-u+x i) + ∑ j ∈ s, x j ≤ 0 by linarith)
  rw [reflection hs] at hn
  have hp := (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ (by norm_num))
  rw [slope, dominant hi hs hx (by linarith), diff_insert hi, hp,
    far_left hx (by linarith : -u - x i + ∑ j ∈ s, x j ≤ 0)]
  simp

/-- B includes neither primes nor products of two primes. -/
def weight (δ : ℝ) (n : ℕ) :=
  if Odd n ∧ Squarefree n ∧ 3 ≤ n.primeFactors.card then
    -slope (blockLog n) n.primeFactors (2*δ*Real.log n) else 0

def test (δ : ℝ) (n : ℕ) := prime n - weight δ n

theorem support {δ : ℝ} {n : ℕ} (h : weight δ n ≠ 0) :
    Odd n ∧ Squarefree n ∧ 3 ≤ n.primeFactors.card := by
  unfold weight at h
  split_ifs at h with hc
  · exact hc
  · exact (h rfl).elim

theorem transfer (δ : ℝ) (N : ℕ) :
    mass (weight δ) (weight δ) N = (tupleCount {0,2} N : ℝ)
      + mass (test δ) (test δ) N - mass prime (test δ) N - mass (test δ) prime N := by
  rw [← prime_mass]
  simp only [mass, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by unfold test; ring

/-- All three zero moments, including removal of two-factor terms,
are inputs. The gap stays equal to two. -/
theorem twin_iff (δ : ℕ → ℝ)
    (tt : Tendsto (fun N => ratio (test (δ N)) (test (δ N)) N) atTop (𝓝 0))
    (pt : Tendsto (fun N => ratio prime (test (δ N)) N) atTop (𝓝 0))
    (tp : Tendsto (fun N => ratio (test (δ N)) prime N) atTop (𝓝 0)) :
    HardyLittlewood {0,2} ↔
      Tendsto (fun N => ratio (weight (δ N)) (weight (δ N)) N) atTop (𝓝 1) := by
  constructor
  · intro h
    have t : Tendsto (fun N => (tupleCount {0,2} N : ℝ) / scale N) atTop (𝓝 1) :=
      twin_prime_asymptotic_of_hardyLittlewood h
    have he := ((t.add tt).sub pt).sub tp
    norm_num at he
    refine he.congr' (Eventually.of_forall fun N => ?_)
    simp only [ratio, transfer]
    ring
  · intro h
    unfold HardyLittlewood
    rw [singularSeries_twin, show ({0,2} : Finset ℕ).card = 2 by decide]
    have he := ((h.sub tt).add pt).add tp
    norm_num at he
    refine he.congr' (Eventually.of_forall fun N => ?_)
    simp only [ratio, transfer, scale]
    ring

theorem margin :
    (99/70 : ℚ)*(103/100) + 1/40 + 1/100 < 3/2 ∧
    (1/500 : ℚ) - 2/2000 > 1/200000 := by norm_num

end
end BitstringSieve.ThreeOrMore
