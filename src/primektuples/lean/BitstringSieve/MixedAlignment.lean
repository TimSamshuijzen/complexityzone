import BitstringSieve.MixedJacobiPhases

/-!
Condition on the smaller prime in a trial product. The two tests are
on the free cofactor and the shifted partner. See ALIGNMENT.md for
the analytic bounds on the three margins and the boundary term.
-/
open Finset Filter
open scoped Topology
namespace BitstringSieve.Mixed.Alignment
noncomputable section

/-- The factor extracted from the trial coefficient when p is fixed.
The interval restriction has already been applied to the row. -/
theorem factor_row {W : ℕ} (χ : MulChar (ZMod W) ℂ) (p : ℕ) (Q : Finset ℕ) :
    (∑ q ∈ Q, star (χ ((p*q : ℕ) : ZMod W))) =
      star (χ (p : ZMod W)) * ∑ q ∈ Q, star (χ (q : ZMod W)) := by
  rw [mul_sum]
  exact sum_congr rfl fun q _ => by simp [map_mul, mul_comm]

/-- At fixed p, divisibility of n by d asks for exactly one
progression for the shifted prime. Offsets u and v allow both signs. -/
theorem cofactor_progression {p n b u v d : ℕ} (hp : 0 < p)
    (h : b+v = p*n+u) :
    d ∣ n ↔ b+v ≡ u [MOD p*d] := by
  rw [h, ← Nat.mul_dvd_mul_iff_left hp, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h' => by simpa using h'.add_right u,
    fun h' => Nat.ModEq.add_right_cancel' u (by simpa using h')⟩

/-- Ordinary and conditional survival at a prime above two. -/
theorem local_densities (r : ℝ) (hr : 2 < r) :
    (1-1/r)*(1-1/(r-1)) = 1-2/r ∧
    (1-1/r)*(1-1/(r-1)^2) = 1-1/(r-1) := by
  have h : r ≠ 0 := by linarith
  have h' : r-1 ≠ 0 := by linarith
  constructor <;> field_simp <;> ring

def prime (n : ℕ) : ℝ := if n.Prime then 1 else 0
def rough (z n : ℕ) : ℝ := if z < n.minFac then 1 else 0
def composite (z n : ℕ) : ℝ :=
  if z < n.minFac ∧ ¬n.Prime then 1 else 0

theorem rough_split {z n : ℕ} (hn : z < n) :
    rough z n = prime n + composite z n := by
  by_cases hp : n.Prime
  · simp [prime, rough, composite, hp, hp.minFac_eq, hn]
  · simp [prime, rough, composite, hp]

def pairs (I : Finset ℕ) (b : ℕ → ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, f n * g (b n)

/-- An exact count identity. No cofactor outside the rough sets is
required in the last term, and neither of its two entries is prime. -/
theorem count_table (I : Finset ℕ) (b : ℕ → ℕ) {u v : ℕ}
    (hu : ∀ n ∈ I, u < n) (hv : ∀ n ∈ I, v < b n) :
    pairs I b prime prime =
      pairs I b prime (rough v) + pairs I b (rough u) prime -
      pairs I b (rough u) (rough v) + pairs I b (composite u) (composite v) := by
  unfold pairs
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [rough_split (hu n hn), rough_split (hv n hn)]
  ring

/-- Change from the four cumulative counts to disjoint cells.
The input values can also be differences from a model. -/
structure Margins where
  pp : ℝ
  pr : ℝ
  rp : ℝ
  rr : ℝ

def Margins.pc (m : Margins) : ℝ := m.pr - m.pp
def Margins.cp (m : Margins) : ℝ := m.rp - m.pp
def Margins.cc (m : Margins) : ℝ := m.rr - m.pr - m.rp + m.pp

theorem table_error (m : Margins) :
    m.pc + m.pp = m.pr ∧ m.cp + m.pp = m.rp ∧
    m.cc - m.pp = m.rr - m.pr - m.rp := by
  simp [Margins.pc, Margins.cp, Margins.cc]

/-- The p-dependent correction belongs in the shifted prime density.
The prescribed product model has the required three margins. -/
theorem model_margins (S U V a b : ℝ) (hs : S ≠ 0) :
    S*a*b + S*a*(V-b) = S*V*a ∧
    S*a*b + S*(U/S-a)*b = U*b ∧
    S*a*b + S*a*(V-b) + S*(U/S-a)*b + S*(U/S-a)*(V-b) = U*V := by
  constructor
  · ring
  constructor <;> field_simp <;> ring

/-- The arithmetic product model on the two composite entries. -/
theorem composite_model (S U V a b : ℝ) (hs : S ≠ 0) :
    S*(U/S-a)*(V-b) = U*V - S*V*a - U*b + S*a*b := by
  field_simp
  ring

/-- A mean-square estimate on the shifted prime test transfers to
absolute errors on any collection of disjoint rows of products. -/
theorem row_smoothing (S : Finset ℕ) (T : ℕ → Finset ℕ) (g : ℕ → ℝ)
    (hd : (S : Set ℕ).PairwiseDisjoint T) :
    (∑ p ∈ S, |∑ c ∈ T p, g c|)^2 ≤
      ((S.biUnion T).card : ℝ) * ∑ c ∈ S.biUnion T, (g c)^2 := by
  have h : (∑ p ∈ S, |∑ c ∈ T p, g c|) ≤ ∑ c ∈ S.biUnion T, |g c| := by
    rw [sum_biUnion hd]
    exact sum_le_sum fun p _ => abs_sum_le_sum_abs _ _
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (S.biUnion T) (fun _ => (1 : ℝ)) (fun c => |g c|)

/-- Moving either cutoff leaves the PP term unchanged. The change
in CC involves only the three margin errors. -/
theorem move_cutoff (x y : Margins) (he : x.pp = y.pp) :
    x.cc - y.cc = (x.rr-y.rr) - (x.pr-y.pr) - (x.rp-y.rp) := by
  unfold Margins.cc
  rw [he]
  ring

/-- The boundary adjustment e is the unevaluated RP error there.
Choosing zero instead costs the whole RP error. -/
theorem transfer (m : Margins) (H e : ℝ) :
    |H - (m.cc + e)| ≤ |H - m.pp| + |m.pr| + |m.rp - e| + |m.rr| := by
  rw [show H - (m.cc + e) = (H - m.pp) + m.pr + (m.rp-e) + -m.rr by
    unfold Margins.cc; ring]
  calc
    _ ≤ |H - m.pp + m.pr + (m.rp-e)| + |(-m.rr)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg]
      gcongr
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))

/-- The transfer is stable under every choice of row signs or deletions. -/
theorem signed_rows (S : Finset ℕ) (m : ℕ → Margins) (H e a : ℕ → ℝ)
    (ha : ∀ p ∈ S, |a p| ≤ 1) :
    |∑ p ∈ S, a p * (H p - ((m p).cc + e p))| ≤
      ∑ p ∈ S, (|H p - (m p).pp| + |(m p).pr| + |(m p).rp - e p| + |(m p).rr|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha p hp)).trans (transfer _ _ _)

/-- A large discrepancy forces a set of rows of appreciable model mass.
The pointwise allowance r covers endpoints and summable errors. -/
theorem mass_bound (S : Finset ℕ) (f w r : ℕ → ℝ) (C t : ℝ)
    (hf : ∀ p ∈ S, |f p| ≤ C * w p + r p)
    (ht : ∀ p ∈ S, 0 ≤ t * w p) :
    |∑ p ∈ S, f p| ≤ (∑ p ∈ S, (t * w p + r p)) +
      C * ∑ p ∈ S.filter (fun p => t * w p + r p < |f p|), w p := by
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  split
  · linarith [hf p hp, ht p hp]
  · rename_i h
    simpa using le_of_not_gt h

/-- The diagonal of the row square contains a single copy of each hit. -/
theorem distinct_pairs (n w : ℝ) (hw : 0 < w) :
    (n-w)^2 / w = n/w + (n*(n-1)/w - 2*n + w) := by
  field_simp
  ring

/-- Only the trivial row size bound is needed for the diagonal. -/
theorem diagonal_bound (n w size K : ℝ) (hw : 0 < w) (hn : n ≤ size)
    (hs : size ≤ K*w) : n/w ≤ K := (div_le_iff₀ hw).mpr (hn.trans hs)

/-- Weighted Cauchy bounds the absolute first moment of the rows. -/
theorem variance_bound (S : Finset ℕ) (f w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 < w p) :
    (∑ p ∈ S, |f p|)^2 ≤ (∑ p ∈ S, w p) * ∑ p ∈ S, (f p)^2 / w p := by
  have ha (p : ℕ) (hp : p ∈ S) : Real.sqrt (w p) * (|f p| / Real.sqrt (w p)) = |f p| := by
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw p hp)).ne'
  have hb (p : ℕ) (hp : p ∈ S) : (Real.sqrt (w p))^2 = w p :=
    Real.sq_sqrt (hw p hp).le
  have hc (p : ℕ) (hp : p ∈ S) : (|f p| / Real.sqrt (w p))^2 = (f p)^2 / w p := by
    rw [div_pow, hb p hp, sq_abs]
  have h := sum_mul_sq_le_sq_mul_sq S (fun p => Real.sqrt (w p))
    (fun p => |f p| / Real.sqrt (w p))
  rwa [sum_congr rfl ha, sum_congr rfl hb, sum_congr rfl hc] at h

theorem limit_iff (H C E : ℕ → ℝ)
    (herr : Tendsto (fun n => H n - (C n + E n)) atTop (𝓝 0)) :
    Tendsto H atTop (𝓝 0) ↔ Tendsto (fun n => C n + E n) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa using h.sub herr
  · intro h
    simpa using herr.add h

end
end BitstringSieve.Mixed.Alignment
