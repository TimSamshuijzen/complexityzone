import BitstringSieve.DominantDivisor

/-!
See THREE_PRIME_REGION.md and FIVE_PRIMES.md. Finite checks for the two-prime selection
and the cofactor correction. The analytic estimates are external.
-/
open Nat Finset ArithmeticFunction
namespace BitstringSieve.ThreePrimeRegion
noncomputable section

/-- Exponents x and y belong to the designated prime factors.
The inequalities are those of Fouvry, Corollary 5, with margin g. -/
def region (g x y : ℝ) : Prop :=
  x ≤ y ∧ y+3*x ≤ 1-g ∧ x+y ≤ 29/56-g ∧
  4*y+x ≤ 403/266-g ∧ 7*y/4+x ≤ 403/532-g

/-- The selected region includes a box of fixed positive area. -/
theorem box {x y : ℝ} (hx : 188/1000 ≤ x) (hx' : x ≤ 197/1000)
    (hy : 313/1000 ≤ y) (hy' : y ≤ 319/1000) :
    1/2 < x+y ∧ region (1/1000) x y := by
  unfold region
  repeat' constructor
  all_goals linarith

/-- The complementary factor is the largest on a three-prime input. -/
theorem shape {x y g t : ℝ} (hg : 0 < g) (hg' : g ≤ 1/1000)
    (hl : 1/2-g/4 ≤ x+y) (hr : region g x y) (ht : 1 ≤ x+y+t) :
    16/100 < x ∧ x < 1/4 ∧ 1/4 < y ∧ y < 34/100 ∧ 48/100 < t := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := hr
  repeat' constructor
  all_goals linarith

/-- The other inputs of the bilinear distribution theorem can include
a short cofactor divisor, a sieve marker and dyadic rounding losses. -/
theorem slack {x y g r s : ℝ} (hg : 0 < g) (hr : region g x y)
    (hx' : r ≤ x+g/10)
    (hy : y+g/10 ≤ s) (hy' : s ≤ y+g/5) :
    r ≤ s ∧ s+3*r < 1 ∧ s+r < 29/56 ∧
    4*s+r < 403/266 ∧ 7*s/4+r < 403/532 := by
  obtain ⟨h,h₁,h₂,h₃,h₄⟩ := hr
  repeat' constructor
  all_goals linarith

/-- A = X^a is the small prime, d the exponent of the marked modulus,
e the exponent of the modulus on the opposite side. -/
theorem completion {a d e : ℝ} (ha : 16/100 ≤ a) (ha' : a ≤ 1/4)
    (hd : d ≤ 518/1000) (he : e ≤ 6/10) :
    d+e-1 < a ∧ 2*(d+e-1)+a < min d e := by
  rw [lt_min_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The short divisor sum multiplying a marked pair. -/
def cofactor (r u : ℕ) : ℤ :=
  ∑ b ∈ r.divisors.filter (fun b => b ≤ u), μ b

theorem cofactor_prime {r u : ℕ} (hr : r.Prime) (hu : 1 ≤ u) (hlt : u < r) :
    cofactor r u = 1 := by
  have hc : r.divisors.filter (fun b => b ≤ u) = {1} := by
    ext b
    rw [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hb,_⟩,h⟩
      rcases (Nat.dvd_prime hr).mp hb with hb | hb
      · exact hb
      · omega
    · rintro rfl
      exact ⟨⟨one_dvd _, hr.ne_zero⟩,hu⟩
  simp [cofactor,hc]

/-- Every factorization into three factors above T survives removing
any two primes. This is stated for arbitrary factors by recording
which group of factors was left untouched. -/
theorem untouched {a b c t p q : ℕ} (ha : t < a) (hb : t < b) (hc : t < c)
    (hp : p.Prime) (hq : q.Prime) (hd : p*q ∣ a*b*c) :
    t < a*b*c/(p*q) := by
  have aux {x y z : ℕ} (h : p*q ∣ x*y*z) (hx : t < x) (hy : t < y)
      (hz : t < z) (hp' : p ∣ x) : t*(p*q) < x*y*z := by
    obtain ⟨x',rfl⟩ := hp'
    have h' : q ∣ x'*y*z := by
      rw [mul_assoc, mul_assoc] at h
      rw [mul_assoc]
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos h
    have step {u v : ℕ} (hh : q ∣ u) (hu : 0 < u) (hv : t < v) :
        t*(p*q) < p*u*v := by
      rw [mul_comm t]
      exact Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left p (Nat.le_of_dvd hu hh)) hv
        (Nat.mul_pos hp.pos hu)
    have hx' : 0 < x' := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hx)
    rcases (hq.dvd_mul.mp h') with hq' | hq'
    · simpa only [mul_assoc] using step hq' (Nat.mul_pos hx' (Nat.zero_lt_of_lt hy)) hz
    · have hq'' := dvd_mul_of_dvd_right hq' x'
      have hs := step hq'' (Nat.mul_pos hx' (Nat.zero_lt_of_lt hz)) hy
      convert hs using 1
      ring
  rw [← Nat.mul_lt_mul_right (Nat.mul_pos hp.pos hq.pos), Nat.div_mul_cancel hd]
  have h := (dvd_mul_right p q).trans hd
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact aux hd ha hb hc h
    · rw [mul_comm a b] at hd ⊢
      exact aux hd hb ha hc h
  · rw [show a*b*c = c*a*b by ring] at hd ⊢
    exact aux hd hc ha hb h

/-- A second box with more room for sieving the free cofactors. -/
theorem sieve_box {x y : ℝ} (hx : 199/1000 < x) (hx' : x ≤ 2/10)
    (hy : 301/1000 < y) (hy' : y ≤ 302/1000) :
    1/2 < x+y ∧ x+y+97/1000 ≤ 599/1000 ∧ region (1/1000) x y := by
  unfold region
  repeat' constructor
  all_goals linarith

theorem longer_completion {a d e : ℝ} (ha : 199/1000 ≤ a) (ha' : a ≤ 2/10)
    (hd : d ≤ 599/1000) (he : e ≤ 599/1000) :
    d+e-1 < a ∧ 2*(d+e-1)+a < min d e := by
  rw [lt_min_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Two lower sieve weights cannot simply be multiplied. -/
theorem vector_lower {a b la lb ua ub : ℝ} (ha : la ≤ a) (hb : lb ≤ b)
    (ha' : a ≤ ua) (hb' : b ≤ ub) (hna : 0 ≤ a) (hnb : 0 ≤ b) :
    la*ub + ua*lb - ua*ub ≤ a*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'),
    mul_le_mul_of_nonneg_right ha (hnb.trans hb'),
    mul_le_mul_of_nonneg_left hb (hna.trans ha')]

theorem penalty_aux (ys : List ℝ) (b : ℝ) :
    (ys.length:ℝ) - ys.sum / b ≤ (ys.map (fun x => max 0 (1 - x / b))).sum := by
  induction ys with
  | nil => simp
  | cons x ys ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one, add_div]
    linarith [le_max_right (0:ℝ) (1 - x / b)]

/-- If eight or more factors occur, the sum of the positive penalties
is at least 2.78. Inputs are exponents of the prime factors. -/
theorem penalty (xs : List ℝ) (hn : 8 ≤ xs.length) (hx : xs.sum ≤ 501/1000) :
    (278:ℝ)/100 ≤ (xs.map (fun x => max 0 (1 - x / (96/1000)))).sum := by
  have hl : (8:ℝ) ≤ xs.length := by exact_mod_cast hn
  linarith [penalty_aux xs (96/1000)]

/-- The linear upper bound used in the estimate of F(4). -/
theorem chord {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/(2+t) ≤ 1/2 - t/6 := by
  rw [div_le_iff₀ (by linarith : 0 < 2+t)]
  nlinarith

/-- f, F and the penalty cost in units of exp(γ)/2. -/
theorem positive_margin {f F c : ℝ} (hf : 1098/1000 ≤ f)
    (hF : F ≤ 1153/1000) (hc : c ≤ 1388/1000) :
    1/25 < 2*f - F - 2*c / (278/100) := by linarith

theorem two_changes {A : Type*} [CommRing A] (i j f g : A) :
    (i-2*f)*(j-2*g) = i*j-2*f*j-2*i*g+4*f*g := by ring

/-- The extra roughness marker and dyadic rounding fit in the margins.
The variables are upper or lower logarithmic scales in Proposition 8.2
of Maynard II. The fixed positive residue is the gap. -/
theorem convolution {n q p d ε : ℝ} (hn : 3029/10000 ≤ n) (hn' : n ≤ 3041/10000)
    (hq : q ≤ 3021/10000) (hp : p ≤ 2001/10000) (hd : d ≤ 951/10000)
    (he : ε ≤ 1/10000) :
    q < n-ε ∧ 2*n+p+2*d < 1-8*ε ∧ 2*n+q+4*p+3*d < 2-15*ε ∧
    n+q+5*p+2*d < 2-15*ε := by
  repeat' constructor
  all_goals linarith

/-- If the entire part supported on small primes fits, the partial
Möbius sum contains all its divisors. -/
theorem small_part {s r u : ℕ} (hs : 1 < s) (hsu : s ≤ u) (hsr : s ∣ r)
    (hr : r ≠ 0) (hh : ∀ d, d ∣ r → d ≤ u → d ∣ s) :
    cofactor r u = 0 := by
  have he : r.divisors.filter (fun d => d ≤ u) = s.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    have hpos : 0 < s := by omega
    exact ⟨fun h => ⟨hh d h.1.1 h.2, hpos.ne'⟩,
      fun h => ⟨⟨h.1.trans hsr, hr⟩, (Nat.le_of_dvd hpos h.1).trans hsu⟩⟩
  rw [cofactor, he, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply,
    if_neg (by omega : s ≠ 1)]

theorem seven_penalty (xs : List ℝ) (hn : 7 ≤ xs.length) (hx : xs.sum ≤ 501/1000) :
    (166:ℝ)/100 ≤ (xs.map (fun x => max 0 (1 - x / (94/1000)))).sum := by
  have hl : (7:ℝ) ≤ xs.length := by exact_mod_cast hn
  linarith [penalty_aux xs (94/1000)]

theorem single_margin {f c : ℝ} (hf : 1098/1000 ≤ f) (hc : c ≤ 1388/1000) :
    1/4 < f - c / (166/100) := by linarith

end
end BitstringSieve.ThreePrimeRegion
