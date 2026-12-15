import TupleTransfer.CubicSieve

/-!
# Discrepancies in simultaneous congruences

At a leaf the weight w is the indicator that all chosen trials hit
the start, and b is the product of their local frequencies. No
independence of the finite sample is assumed.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

def intersectionError (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    ℕ → Finset ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, w, b => (∑ n ∈ S, w n) - S.card * b
  | r+1, J, w, b => ∑ i ∈ J,
      intersectionError S f g r (J.erase i) (fun n => w n * f n i) (b * g i)

theorem intersection_sum (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (r : ℕ)
    (J : Finset ℕ) (w : ℕ → ℝ) (b : ℝ) :
    intersectionError S f g r J w b =
      (∑ n ∈ S, w n * distinctMass (f n) r J) - S.card * b * distinctMass g r J := by
  induction r generalizing J w b with
  | zero => simp [intersectionError,distinctMass]
  | succ r ih =>
    simp only [intersectionError,ih,sum_sub_distrib,distinctMass,mul_sum,← mul_assoc]
    rw [sum_comm (s := J)]

def momentError (H : Finset ℕ) (x u y r : ℕ) :=
  intersectionError (sifted H u x) (fun n => hitIndicator (obstructions H u y n))
    (freq H) r (stages u y) (fun _ => 1) 1

theorem moment_error_eq (H : Finset ℕ) (x u y r : ℕ) :
    momentError H x u y r = hitMoment H x u y r -
      roughCount H u x * distinctMass (freq H) r (stages u y) := by
  rw [momentError,intersection_sum,moment_intersections]
  simp only [one_mul,mul_one,roughCount]

def cubicReference (H : Finset ℕ) (u y : ℕ) :=
  cubicSum 1 (distinctMass (freq H) 1 (stages u y)) (distinctMass (freq H) 2 (stages u y))
    (distinctMass (freq H) 3 (stages u y))

def cubicGap (H : Finset ℕ) (x u y : ℕ) :=
  momentError H x u y 1 - 5/12 * momentError H x u y 2 + momentError H x u y 3 / 12

theorem intersection_bound (H : Finset ℕ) (x : ℕ) (ho : u ≤ y) :
    cubicReference H u y / 12 * roughCount H u x ≤
      roughCount H y x + cubicGap H x u y := by
  have hh := cubic_sieve H x ho
  unfold cubicSum at hh
  simp only [cubicGap,moment_error_eq,cubicReference,cubicSum]
  linarith only [hh]

end
end TupleTransfer.Lower.Collision
