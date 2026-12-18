import BitstringSieve.GaussPair

/-!
Common denominators for the two prime products. Lower-case variables
represent exponents of squared inverse normalized polynomial values.
The analytic inputs to these finite calculations are in JOINT_SPECTRUM.md.
-/
namespace BitstringSieve.JointSpectrum

/-- At the new cutoff the length of ab can be exchanged for that
of the residual sr on either side of the global moment estimate. -/
theorem length_exchange {A B E C : ℝ} (ha : 201/1000 ≤ A) (ha' : A ≤ 202/1000)
    (hb : 203/1000 ≤ B) (hb' : B ≤ 204/1000)
    (he : 1929/10000 ≤ E) (he' : E ≤ 1/5) (hc : A+B+E+C = 1) :
    C < A+B ∧ A+B-C ≤ 12/1000 ∧ B-E ≤ 111/10000 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem swap {x y a b w : ℝ}
    (h : x-y ≤ max 0 (w-1+a-b)) (h' : y-x ≤ max 0 (w-1+b-a))
    (hw : w ≤ 975/1000) (ha : a-b ≤ 25/1000) (hb : b-a ≤ 25/1000) :
    x = y := by
  rw [max_eq_left (by linarith : w-1+a-b ≤ 0)] at h
  rw [max_eq_left (by linarith : w-1+b-a ≤ 0)] at h'
  linarith

theorem left_shape {a b e s r : ℝ} (hab : a = b) (hbe : b = e)
    (hs : a+b = s+r) :
    a+b+e+s+r = 5*b := by linarith

/-- At the square-root scale the exact equalities may have slack. -/
theorem center_left {a b e s r n : ℝ} (ha : b-a ≤ 3/1000)
    (he : b-e ≤ 111/10000) (hs : 2*b-(s+r) ≤ 14/1000)
    (hn : n ≤ 2*b+94/1000) :
    n ≤ 2/5*(a+b+e+s+r) + 11/100 := by linarith

theorem left_count {b n u : ℝ} (hu : 0 < u) (hu' : u ≤ 39/80)
    (hf : b ≤ max 0 (u+39/80-812/1000))
    (hn : n ≤ 2*b+815/10000) (hs : n ≤ 5*b) :
    n < u := by
  rw [max_def] at hf
  split_ifs at hf <;> linarith

/-- Moment inequalities indexed by powers of p,q,j,f in that order. -/
theorem lower_j_combination {p q j f c d e g : ℝ}
    (hc : p+q+j+f-3*f ≤ c) (hd : p+q+j+f-(2*q+2*j) ≤ d)
    (he : p+q+j+f-(p+2*q+f) ≤ e) (hg : p+q+j+f-(2*p+j+f) ≤ g) :
    p+q+j+2*f ≤ 5*c+12*d+8*e+16*g := by
  linarith

theorem upper_j_combination {p q j f c d e g : ℝ}
    (hc : p+q+j+f-3*f ≤ c) (hd : p+q+j+f-(p+3*j) ≤ d)
    (he : p+q+j+f-(p+2*q+f) ≤ e) (hg : p+q+j+f-(2*p+2*f) ≤ g) :
    p+q+j+2*f ≤ 5*c+16*d+24*e+4*g := by
  linarith

set_option maxHeartbeats 800000 in
theorem lower_j_endpoint {P Q J F : ℝ} (hp : 205/1000 ≤ P) (hp' : P ≤ 206/1000)
    (hq : 23/100 ≤ Q) (hq' : Q ≤ 24/100) (hj : 25/100 ≤ J)
    (hj' : J ≤ 2535/10000) (ht : P+Q+J+F = 1) :
    5*max 0 (975/1000-3*F) + 12*max 0 (975/1000-(2*Q+2*J)) +
    8*max 0 (975/1000-(P+2*Q+F)) + 16*max 0 (975/1000-(2*P+J+F)) ≤
      513/1000 := by
  simp only [max_def]
  split_ifs <;> linarith

set_option maxHeartbeats 800000 in
theorem upper_j_endpoint {P Q J F : ℝ} (hp : 205/1000 ≤ P) (hp' : P ≤ 206/1000)
    (hq : 23/100 ≤ Q) (hq' : Q ≤ 24/100) (hj : 2535/10000 ≤ J)
    (hj' : J ≤ 26/100) (ht : P+Q+J+F = 1) :
    5*max 0 (975/1000-3*F) + 16*max 0 (975/1000-(P+3*J)) +
    24*max 0 (975/1000-(P+2*Q+F)) + 4*max 0 (975/1000-(2*P+2*F)) ≤
      513/1000 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- Linear interpolation between the zero-cost length and .975. -/
theorem chord {y a : ℝ} (ha : 882/1000 ≤ a)
    (hy : 882/1000 ≤ y) (hy' : y ≤ 975/1000) :
    (93/1000)*max 0 (y-a) ≤ (y-882/1000)*max 0 (975/1000-a) := by
  simp only [max_def]
  split_ifs <;> nlinarith [mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr ha)]

/-- If one prime was marked, two cubes and a square suffice. -/
theorem one_marked {x y z : ℝ} (hx : x+y+z ≤ 3*x) (hy : x+y+z ≤ 3*y)
    (hz : x+y+z ≤ 2*z) (hp : 0 ≤ x+y+z) : x+y+z = 0 := by
  linarith

theorem two_marked {x y : ℝ} (hx : x+y ≤ x) (hy : x+y ≤ y)
    (hp : 0 ≤ x+y) : x+y = 0 := by linarith

/-- The two vectors live on the same set of denominators, of
exponent z. The variable h records the loss in conductor. -/
theorem common {z m n S T h k c f : ℝ}
    (hs : z+m = S+h) (ht : z+n = T+k) (hh : 0 ≤ h)
    (hm : m ≤ 2/5*S+c) (hn : n ≤ 2*f) :
    m+n ≤ 5/3*c + 2/3*(T+f+k) := by
  linarith

/-- The obstruction from a large pairing is impossible under the
common-denominator constraints for the full range through 39/80. -/
theorem full_range {z m n S T h k f u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 39/80)
    (hs : z+m = S+h) (ht : z+n = T+k) (hh : 0 ≤ h)
    (hm : m ≤ 2/5*S+815/10000) (hm' : m < u)
    (hn : n ≤ 2*f) (hk : 0 ≤ k) (hT : 0 ≤ T)
    (hc : 93/1000*(T+f) ≤ 513/1000*max 0 (u+39/80-2*k-882/1000)) :
    m+n < u := by
  have hc' := common hs ht hh hm hn
  rw [max_def] at hc
  split_ifs at hc <;> linarith

/-- Exact central scale. The full modulus has exponent .5 and the
right primitive conductor has exponent between .03 and .48. -/
theorem center_range {z m n S T h k f : ℝ}
    (hs : z+m = S+h) (ht : z+n = T+k) (hh : 0 ≤ h)
    (hm : m ≤ 2/5*S+11/100) (hn : n ≤ 2*f)
    (hk : 2/100 ≤ k) (hk' : k ≤ 47/100)
    (hc : 93/1000*(T+f) ≤ 513/1000*max 0 (1-2*k-882/1000)) :
    m+n ≤ 149/300 := by
  have hc' := common hs ht hh hm hn
  rw [max_def] at hc
  split_ifs at hc <;> linarith

/-- Counting one coordinate at a time forces full length on
the left when all the characters of a full modulus are needed. -/
theorem center_small_right {z m n S T h k : ℝ}
    (hs : z+m = S+h) (ht : z+n = T+k) (hh : 0 ≤ h)
    (hk : k < 1/2) (hm' : 5*m ≤ S+3/2)
    (hn : n = 0) (hT : T = 0) :
    m+n < 1/2 := by linarith

/-- Average the single-prime bounds on the right, using the
sum of the four length exponents. -/
theorem center_right_average {p q j f P Q J F z n k : ℝ}
    (ht : z+n = p+q+j+f+k) (h : P+Q+J+F = 1)
    (hp : n ≤ p+1/2-P) (hq : n ≤ q+1/2-Q)
    (hj : n ≤ j+1/2-J) (hf : n ≤ f+1/2-F) :
    3*n ≤ 1+z-k := by linarith

/-- Squaring each prime separately gives a second bound which
is more useful when the left vector has small total loss. -/
theorem center_right_squares {p q j f z n k : ℝ}
    (ht : z+n = p+q+j+f+k) (hk : 0 ≤ k)
    (hp : n ≤ 2*p+9/100) (hq : n ≤ 2*q+4/100)
    (hj : n ≤ 2*j) (hf : n ≤ 2*f) :
    n ≤ z+65/1000 := by linarith

theorem center_left_unmarked {x h : ℝ}
    (hh : 57/1000 ≤ h) (hh' : h ≤ 407/1000)
    (hx : x ≤ max 0 (188/1000-2*h)) :
    5*x+h < 435/1000 := by
  rw [max_def] at hx
  split_ifs at hx <;> linarith

/-- When marked factors are allowed, keep the full loss from
the exchange inequalities and switch from fourth to second powers. -/
theorem center_left_marked {x h S : ℝ}
    (hh : 73/1000 ≤ h) (hh' : h ≤ 407/1000)
    (hx : 5*x ≤ S+281/10000)
    (h4 : S ≤ 4*x+max 0 (188/1000-2*h))
    (h2 : S ≤ 2*x+max 0 (594/1000-2*h)) :
    S+h < 435/1000 := by
  by_cases hcut : h ≤ 32/100
  · rw [max_def] at h4
    split_ifs at h4 <;> linarith
  · rw [max_eq_left (by linarith : 594/1000-2*h ≤ 0)] at h2
    linarith

theorem center_left_range {z m n S h : ℝ}
    (hs : z+m = S+h) (hh : S+h < 435/1000) (hn : n ≤ z+65/1000) :
    m+n < 1/2 := by linarith

theorem center_small_left {z m n h : ℝ}
    (hs : z+m = 0+h) (hh : h < 1/2) (hm : m = 0)
    (hn : 3*n ≤ 1+z) :
    m+n < 1/2 := by linarith

theorem phase_cost {z m n S T h k u : ℝ}
    (hs : z+m = S+h) (ht : z+n = T+k) (hp : m+n < u) :
    z+m+n-(S+T+h+k)/2-u/2 < 0 := by linarith

theorem complement {u m : ℝ} (hu : 39/80 ≤ u) (hu' : u ≤ 41/80)
    (hm : 48/100 ≤ m) (hm' : m ≤ 1/2) :
    -u ≤ -(48/100) ∧ -m ≤ -(48/100) ∧ -(1-m) ≤ -(48/100) ∧
    u-1 ≤ -(48/100) := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end BitstringSieve.JointSpectrum
