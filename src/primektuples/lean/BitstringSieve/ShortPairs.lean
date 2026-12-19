import BitstringSieve.BalancedTransfer

/-!
See SHORT_PAIRS.md. Coordinates here are logs divided by log n.
The short divisors are the singletons and the indicated pairs.
The asymptotic removal of the cut boundary is outside Lean.
-/

namespace BitstringSieve.ShortPairs
noncomputable section

def weight (x : ℝ) := x * (1 - x)

def three (f : ℝ → ℝ) (a b c : ℝ) := f a + f b + f c

def four (f : ℝ → ℝ) (a b c d : ℝ) :=
  f a + f b + f c + f d - (f a + f b) - (f a + f c) -
    if a + d ≤ b + c then f a + f d else f b + f c

theorem ordered_pairs {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    a + b ≤ c + d ∧ a + c ≤ b + d ∧
    (a + d ≤ b + c → a ≤ 1/4 * (a + b + c + d)) := by
  constructor
  · linarith
  constructor
  · linarith
  intro
  linarith

theorem triple_pairs {a b c : ℝ} (h : a+b+c = 1) :
    three weight a b c = 2*(a*b+a*c+b*c) := by
  unfold three weight
  linear_combination -(a+b+c) * h

theorem star {a b c d : ℝ} (h : a+d ≤ b+c) (hs : a+b+c+d = 1) :
    four weight a b c d = -2*(a*b+a*c+a*d) ∧
    four id a b c d = -2*a := by
  simp only [four, if_pos h, weight, id]
  constructor
  · linear_combination 2*a * hs
  · ring

theorem triangle {a b c d : ℝ} (h : b+c < a+d) (hs : a+b+c+d = 1) :
    four weight a b c d = -2*(a*b+a*c+b*c) ∧
    four id a b c d = 2*d-1 := by
  simp only [four, if_neg (not_le.mpr h), weight, id]
  constructor
  · linear_combination (a+b+c-d) * hs
  · linarith

def defect (linear quadratic : ℝ) := (2/3)*linear - quadratic

theorem triple_gap {a b c : ℝ} (h : a+b+c = 1) :
    defect (three id a b c) (three weight a b c) =
    (a-1/3)^2 + (b-1/3)^2 + (c-1/3)^2 := by
  simp only [defect, three, weight, id]
  linarith

theorem triple_bounds {a b c : ℝ} (h : a+b+c = 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2) :
    defect (three id a b c) (three weight a b c) ∈ Set.Icc (0 : ℝ) (1/6) := by
  rw [triple_gap h, Set.mem_Icc]
  constructor
  · positivity
  · nlinarith [mul_nonneg ha (show 0 ≤ 1/2-a by linarith),
      mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ 1/2-b by linarith),
      mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ 1/2-c by linarith)]

theorem star_gap {a b c d : ℝ} (h : a+d ≤ b+c) (hs : a+b+c+d = 1) :
    defect (four id a b c d) (four weight a b c d) = 2*a*(1/3-a) := by
  rw [defect, (star h hs).1, (star h hs).2]
  linear_combination 2*a * hs

theorem triangle_gap {a b c d : ℝ} (h : b+c < a+d) (hs : a+b+c+d = 1) :
    defect (four id a b c d) (four weight a b c d) =
      (2/3)*(d^2-(c-a)^2+(b-a)*(c-b)) := by
  rw [defect, (triangle h hs).1, (triangle h hs).2]
  linear_combination (2/3)*(a+b+c-d+1) * hs

theorem four_bounds {a b c d : ℝ} (hs : a+b+c+d = 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1/2) :
    defect (four id a b c d) (four weight a b c d) ∈ Set.Icc (0 : ℝ) (1/6) := by
  rw [Set.mem_Icc]
  rcases le_or_gt (a+d) (b+c) with h | h
  · rw [star_gap h hs]
    constructor
    · exact mul_nonneg (by positivity) (by linarith)
    · nlinarith [sq_nonneg (a-1/6)]
  · rw [triangle_gap h hs]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc),
        mul_nonneg (show 0 ≤ d-(c-a) by linarith) (show 0 ≤ d+(c-a) by linarith)]
    · nlinarith [sq_nonneg (b-a), sq_nonneg (c-b), sq_nonneg (c-a),
        mul_nonneg (show 0 ≤ 1/2-d by linarith) (show 0 ≤ 1/2+d by linarith)]

/-- In the triangle case all three smaller coordinates exceed 1/2 - d. -/
theorem triangle_lower {a b c d : ℝ} (hs : a+b+c+d = 1)
    (hab : a ≤ b) (hbc : b ≤ c) (h : b+c < a+d) :
    (1/2-d)*(1/2+d) ≤ a*b+a*c+b*c := by
  let t : ℝ := 1/2-d
  have ha : 0 ≤ a-t := by dsimp [t]; linarith
  have hb : 0 ≤ b-t := by linarith
  have hc : 0 ≤ c-t := by linarith
  have hp := add_nonneg (add_nonneg (mul_nonneg ha hb) (mul_nonneg ha hc)) (mul_nonneg hb hc)
  dsimp [t] at hp
  nlinarith [congrArg (fun z : ℝ => z*d) hs]

theorem four_slope {a b c d : ℝ} (hs : a+b+c+d = 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1/2) :
    four id a b c d ≤ 0 ∧ four weight a b c d ≤ (3/4) * four id a b c d := by
  rcases le_or_gt (a+d) (b+c) with h | h
  · rw [(star h hs).1, (star h hs).2]
    constructor
    · linarith
    · nlinarith [mul_nonneg ha (show 0 ≤ b+c+d-3/4 by linarith)]
  · rw [(triangle h hs).1, (triangle h hs).2]
    constructor
    · linarith
    · nlinarith [triangle_lower hs hab hbc h,
        mul_nonneg (show 0 ≤ 1/2-d by linarith) (show 0 ≤ d-1/4 by linarith)]

/-- Tests in the closure of the two regions give the sharp interval. -/
theorem sharp {k : ℝ}
    (ht : three weight (1/3) (1/3) (1/3) ≤ k * three id (1/3) (1/3) (1/3))
    (hq : four weight (1/4) (1/4) (1/4) (1/4) ≤ k * four id (1/4) (1/4) (1/4) (1/4)) :
    2/3 ≤ k ∧ k ≤ 3/4 := by
  norm_num [three, four, weight] at ht hq
  constructor <;> linarith

theorem separation {t q b c : ℝ} (ht : b ≤ (2/3)*t) (hq : c ≤ -(3/4)*q) :
    b+c ≤ (17/24)*(t-q) - (t+q)/24 := by linarith

theorem signed {u l q : ℝ} (h : defect l q ∈ Set.Icc (0 : ℝ) (1/6)) :
    u*q ≤ (2/3)*(u*l) + max (-u) 0 / 6 := by
  rw [Set.mem_Icc, defect] at h
  rcases le_total 0 u with hu | hu
  · rw [max_eq_right (by linarith : -u ≤ 0)]
    nlinarith [mul_nonneg hu h.1]
  · rw [max_eq_left (by linarith : 0 ≤ -u)]
    nlinarith [mul_le_mul_of_nonpos_left h.2 hu]

theorem regroup {z rest pos neg l q : ℝ} (hz : z = rest + q)
    (hg : pos-neg = defect l q) : z = rest + (2/3)*l + neg - pos := by
  unfold defect at hg
  linarith

theorem test {z rest pos neg l q budget cap : ℝ} (hz : z = rest + q)
    (hg : pos-neg = defect l q) (hn : neg ≤ cap)
    (ht : rest + (2/3)*l - pos ≤ budget - cap) : z ≤ budget := by
  rw [regroup hz hg]
  linarith

/-- Replace a closest pair by its common logarithmic average. -/
def grouped (s t : ℝ) := 2*s*t + t^2/2

def collapsed (a b c : ℝ) :=
  if b-a ≤ c-b then grouped c (a+b) else grouped a (b+c)

def loss (a b c : ℝ) := (min (b-a) (c-b))^2 / 2

theorem collapse (a b c : ℝ) :
    2*(a*b+a*c+b*c) = collapsed a b c - loss a b c := by
  unfold collapsed loss
  split
  next h => rw [min_eq_left h]; unfold grouped; ring
  next h => rw [min_eq_right (le_of_not_ge h)]; unfold grouped; ring

theorem collapse_three {a b c : ℝ} (h : a+b+c = 1) :
    three weight a b c = collapsed a b c - loss a b c := by
  rw [triple_pairs h, collapse]

theorem collapse_four {a b c d : ℝ} (hs : a+b+c+d = 1) (h : b+c < a+d) :
    four weight a b c d = -collapsed a b c + loss a b c := by
  rw [(triangle h hs).1, neg_mul, collapse, neg_sub]
  ring

theorem signed_loss {z rest groupedSum tp tn qp qn : ℝ}
    (h : z = rest + groupedSum - tp + tn + qp - qn)
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hqp : 0 ≤ qp) (hqn : 0 ≤ qn)
    (ha : tn + qp ≤ 0.003491) (hb : tp + qn ≤ 0.003463) :
    z - (rest + groupedSum) ∈ Set.Icc (-0.003463 : ℝ) 0.003491 := by
  rw [Set.mem_Icc]
  constructor <;> linarith

theorem grouped_test {base h k s z rest groupedSum e : ℝ}
    (hz : z - (rest + groupedSum) ≤ 0.003491 + e)
    (ht : base - 2*h - 16*k - s + 16*(rest + groupedSum) ≤ 1.305282 + e) :
    base - 2*h - 16*k - s + 16*z ≤ 1.361138 + 17*e := by linarith

end
end BitstringSieve.ShortPairs
