import BitstringSieve.CofactorSieve

/-!
Prime sets represent squarefree divisors. We work with discrepancies
multiplied by φ of the modulus. The factor 1/φ is in the outer coefficient.
See PARITY_SIEVE.md for the signed remainder and analytic estimates.
-/

open Finset
namespace BitstringSieve.ParitySieve

def localHit (c p : ℕ) : ℝ := if p ∣ c then p - (1:ℝ) else 0

def raw (c : ℕ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, localHit c p
def eta (c : ℕ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, (localHit c p - 1)
def mass (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p : ℝ) - 1)
def modulus (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem raw_hit (c : ℕ) (s : Finset ℕ) :
    raw c s = if ∀ p ∈ s, p ∣ c then mass s else 0 := by
  split
  · rename_i h
    exact prod_congr rfl fun p hp => if_pos (h p hp)
  · rename_i h
    push_neg at h
    obtain ⟨p,hp,hn⟩ := h
    exact prod_eq_zero hp (if_neg hn)

theorem signed_misses (c : ℕ) (s : Finset ℕ) :
    eta c s = (-1:ℝ) ^ (s.filter fun p => ¬ p ∣ c).card *
      ∏ p ∈ s with p ∣ c, ((p : ℝ)-2) := by
  unfold eta
  rw [← prod_filter_mul_prod_filter_not s (fun p => p ∣ c),mul_comm]
  congr 1
  · rw [← prod_const]
    refine prod_congr rfl fun p hp => ?_
    simp [localHit,(mem_filter.mp hp).2]
  · refine prod_congr rfl fun p hp => ?_
    rw [localHit,if_pos (mem_filter.mp hp).2]
    ring

theorem recombine (c : ℕ) (s : Finset ℕ) :
    ∑ d ∈ s.powerset, eta c d = raw c s := by
  unfold eta raw
  rw [← prod_one_add]
  exact prod_congr rfl fun p _ => by ring

/-- Removing the primes in h leaves the raw modulus s \ h. -/
theorem expand (c : ℕ) (s : Finset ℕ) :
    eta c s = ∑ h ∈ s.powerset, (-1:ℝ)^h.card * raw c (s \ h) := by
  simpa [eta,raw] using prod_sub (localHit c) (fun _ => (1:ℝ)) s

def unitTerm (d : Finset ℕ) : ℝ := if d = ∅ then 1 else 0

theorem unit_sum (s : Finset ℕ) :
    ∑ d ∈ s.powerset, unitTerm d = 1 := by simp [unitTerm]

theorem unit_expand (s : Finset ℕ) :
    unitTerm s = ∑ h ∈ s.powerset, (-1:ℝ)^h.card := by
  classical
  have he : (∏ _p ∈ s, ((1:ℝ)-1)) = unitTerm s := by
    by_cases h : s = ∅
    · simp [h,unitTerm]
    · rw [unitTerm,if_neg h]
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr h
      exact prod_eq_zero hp (sub_self _)
  rw [← he,prod_sub]
  simp

/-- The mask uses the divisor d*e and both halves of a factorization. -/
def cell (c : ℕ) (d e : Finset ℕ) : ℝ :=
  eta c d * eta c e - unitTerm d * unitTerm e

theorem cell_sum (c : ℕ) (u v : Finset ℕ) :
    ∑ d ∈ u.powerset, ∑ e ∈ v.powerset, cell c d e = raw c u * raw c v - 1 := by
  simp only [cell,sum_sub_distrib,← mul_sum,← sum_mul,recombine,unit_sum,mul_one]

theorem cell_expand (c : ℕ) (d e : Finset ℕ) :
    cell c d e = ∑ i ∈ d.powerset, ∑ j ∈ e.powerset,
      (-1:ℝ)^(i.card+j.card) * (raw c (d \ i) * raw c (e \ j) - 1) := by
  unfold cell
  rw [expand,expand,unit_expand,unit_expand,sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [pow_add]; ring

variable (S : Finset ℕ) (w : ℕ → ℝ)

def error (u v : Finset ℕ) : ℝ := ∑ c ∈ S, w c * (raw c u * raw c v - 1)
def moment (d e : Finset ℕ) : ℝ := ∑ c ∈ S, w c * cell c d e

theorem forward (u v : Finset ℕ) :
    error S w u v = ∑ d ∈ u.powerset, ∑ e ∈ v.powerset, moment S w d e := by
  unfold error moment
  simp_rw [← cell_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem inverse (d e : Finset ℕ) :
    moment S w d e = ∑ i ∈ d.powerset, ∑ j ∈ e.powerset,
      (-1:ℝ)^(i.card+j.card) * error S w (d \ i) (e \ j) := by
  unfold moment error
  simp_rw [cell_expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun _ _ => by ring


/-- The mask is on d*e², not the size d*e of a divisor. -/
def lowPart (Z : ℕ) (u v : Finset ℕ) : ℝ :=
  ∑ d ∈ u.powerset, ∑ e ∈ v.powerset,
    if modulus d * modulus e ^ 2 ≤ Z then moment S w d e else 0

def highPart (Z : ℕ) (u v : Finset ℕ) : ℝ :=
  ∑ d ∈ u.powerset, ∑ e ∈ v.powerset,
    if Z < modulus d * modulus e ^ 2 then moment S w d e else 0

theorem decompose (Z : ℕ) (u v : Finset ℕ) :
    lowPart S w Z u v + highPart S w Z u v = error S w u v := by
  rw [lowPart,highPart,forward,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases le_or_gt (modulus d * modulus e ^ 2) Z with h|h
  · simp [h,not_lt.mpr h]
  · simp [h,not_le.mpr h]

theorem mod_mono {d u : Finset ℕ} (h : d ⊆ u) (hp : ∀ p ∈ u, 1 ≤ p) :
    modulus d ≤ modulus u := by
  have he : modulus (u \ d) * modulus d = modulus u := prod_sdiff h
  have hon : 0 < modulus (u \ d) :=
    prod_pos fun p hv => hp p (mem_sdiff.mp hv).1
  nth_rw 1 [← he]
  exact Nat.le_mul_of_pos_left _ hon

theorem high_zero {Z : ℕ} {u v : Finset ℕ}
    (hu : ∀ p ∈ u, 1 ≤ p) (hv : ∀ p ∈ v, 1 ≤ p)
    (h : modulus u * modulus v ^ 2 ≤ Z) :
    highPart S w Z u v = 0 := by
  refine sum_eq_zero fun d hd => sum_eq_zero fun e he => if_neg (not_lt.mpr ?_)
  exact (Nat.mul_le_mul (mod_mono (mem_powerset.mp hd) hu)
    (Nat.pow_le_pow_left (mod_mono (mem_powerset.mp he) hv) 2)).trans h

theorem high_range {Z U V d e : ℕ} (hd : 1 ≤ d) (hu : d ≤ U)
    (hv : U * V^2 ≤ Z) (h : Z < d * e^2) :
    V < e ∧ Z < (d*e)^2 := by
  constructor
  · by_contra! hle
    exact (not_le.mpr h) ((Nat.mul_le_mul hu (Nat.pow_le_pow_left hle 2)).trans hv)
  · rw [mul_pow]
    exact h.trans_le (Nat.mul_le_mul_right _ (by nlinarith))

/-- The index can include the sieve component, as well as (u,v).
Its signed coefficient absorbs 1/φ(uv). -/
def blend {ι : Type*} (B : Finset ι) (wt : ι → ℝ)
    (u v : ι → Finset ℕ) (F : Finset ℕ → Finset ℕ → ℝ) :=
  ∑ i ∈ B, wt i * F (u i) (v i)

theorem blend_split {ι : Type*} (B : Finset ι) (wt : ι → ℝ)
    (u v : ι → Finset ℕ) (Z : ℕ) :
    blend B wt u v (error S w) =
    blend B wt u v (lowPart S w Z) + blend B wt u v (highPart S w Z) := by
  unfold blend
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← mul_add,decompose]

/-- Subtracting the small original divisors changes the projected
upper estimate by at most the two independently bounded errors. -/
theorem transfer {ι : Type*} (B : Finset ι) (wt : ι → ℝ)
    (u v : ι → Finset ℕ) (Z : ℕ) {small a b : ℝ}
    (hl : |blend B wt u v (lowPart S w Z)| ≤ a) (hs : |small| ≤ b) :
    |(blend B wt u v (error S w) - small) -
      blend B wt u v (highPart S w Z)| ≤ a + b := by
  rw [blend_split S w B wt u v Z]
  rw [abs_le] at hl hs ⊢
  constructor <;> linarith

/-- After the inverse expansion, h | d and k | e. The exponents of
the three moduli are B, A+H, K. The margins allow fixed dyadic losses. -/
theorem distribution {A B P H K D E : ℝ}
    (ha : A ≤ 202/1000) (hb : B ≤ 204/1000)
    (hp : 205/1000 ≤ P) (hp' : P ≤ 206/1000)
    (hh : H ≤ D) (hk : K ≤ E)
    (hd : D ≤ 48/1000) (he : D + 2*E ≤ 3858/10000) :
    B ≤ P - 1/1000000 ∧
    2*P+(A+H)+2*K ≤ 1 - 15/1000000 ∧
    2*P+5*(A+H)+2*K ≤ 2 - 40/1000000 := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem sector {D E : ℝ} (hd : 0 ≤ D) (hd' : D ≤ 48/1000)
    (he : 3858/10000 < D + 2*E) :
    1689/10000 < E ∧ 1929/10000 < D+E := by
  exact ⟨by linarith, by linarith⟩

theorem split_cut :
    (48:ℚ)/1000 + 2*(1689/10000) = 3858/10000 ∧
    (48:ℚ)/1000 + 1689/10000 = 2169/10000 ∧
    (48:ℚ)/1000 + 372/1000 = 42/100 := by norm_num

theorem sieve_margin :
    (2:ℝ)/5 + 1/20 < 2 * Real.log (11/10) / (42/100) := by
  let y := Real.log (11/10) / 8
  have he : Real.exp y ^ 8 = 11/10 := by
    rw [← Real.exp_nat_mul,show (↑(8:ℕ) : ℝ) * y = Real.log (11/10) by unfold y; push_cast; ring,
        Real.exp_log (by norm_num)]
  have hc : (101197:ℝ)/100000 < Real.exp y := by
    by_contra! h
    have := pow_le_pow_left₀ (Real.exp_pos y).le h 8
    rw [he] at this
    norm_num at this
  have hl := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 101197/100000) hc
  have hh := Real.add_one_le_exp (-y)
  rw [Real.exp_neg,← one_div] at hh
  have hy : 8*y = Real.log (11/10) := by unfold y; ring
  linarith only [hy,hh,hl]

open Filter

/-- This formulation of a limsup bound doesn't require boundedness below. -/
def upper (F : ℕ → ℝ) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, F n ≤ b + ε

theorem upper_transfer {R C : ℕ → ℝ} {b : ℝ}
    (h : Tendsto (fun n => R n - C n) atTop (nhds 0)) :
    upper R b ↔ upper C b := by
  have aux (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, |R n - C n| < ε/2 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp h (ε/2) (by linarith))
  constructor
  · intro hr ε he
    filter_upwards [aux ε he, hr (ε/2) (by linarith)] with n hn hb
    rw [abs_lt] at hn
    linarith
  · intro hc ε he
    filter_upwards [aux ε he, hc (ε/2) (by linarith)] with n hn hb
    rw [abs_lt] at hn
    linarith

theorem positive_supply {G main R : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, main n - R n ≤ G n)
    (hm : ∀ᶠ n in atTop, 9/20 ≤ main n)
    (hr : upper R (2/5)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1/20 - ε ≤ G n := by
  intro ε he
  filter_upwards [hs,hm,hr ε he] with n hn hb hc
  linarith


/-- The lower sieve on a complementary sample reverses the sign of
the original remainder. All terms here are normalized by the original
main mass. The upper and lower bounds may have different losses. -/
theorem complement_bound {S₀ S₁ T₀ T₁ Y₁ f F δ : ℝ}
    (hlo : (Y₁ - 1) * f - (T₁ - T₀) ≤ S₁ - S₀)
    (hhi : S₁ ≤ Y₁ * F + δ) :
    T₀ + S₀ ≤ Y₁ * (F - f) + f + T₁ + δ := by
  linarith

theorem complement_constant {f F r : ℝ}
    (hf : 9/20 ≤ f) (hF : F ≤ 100/21)
    (hr : 1 ≤ r) (hr' : r ≤ (12/100) / (86/1000) * 400000) :
    r*(F-f)+f < 2410000 := by
  have ha := mul_le_mul_of_nonneg_left hF (by linarith : 0 ≤ r)
  have hb := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hr)
  linarith

theorem level_room :
    (202:ℚ)/1000 + 204/1000 + 42/100 + 2*(86/1000) = 998/1000 ∧
    (2:ℚ)/(2169/10000) - 9/20 < 9 := by norm_num

/-- Under the linear-sieve sign convention, the discrepancy on
the nonnegative difference of two samples uses the same coefficients. -/
theorem residual_sub {ι : Type*} (B : Finset ι) (wt : ι → ℝ)
    (u v : ι → Finset ℕ) (W : ℕ → ℝ) :
    blend B wt u v (error S (fun c => W c - w c)) =
    blend B wt u v (error S W) - blend B wt u v (error S w) := by
  simp only [blend,error,sub_mul,sum_sub_distrib,mul_sub]
  ring

/-- An even truncation of inclusion-exclusion has a nonnegative
remainder. This binomial identity is used for the very small primes. -/
theorem alternating (n k : ℕ) :
    (∑ i ∈ range (k+1), (-1:ℤ)^i * (↑((n+1).choose i) : ℤ)) =
    (-1:ℤ)^k * (↑(n.choose k) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ,pow_succ,Nat.cast_add]
    ring

theorem even_cover (n k : ℕ) :
    (if n = 0 then (1:ℤ) else 0) ≤
    ∑ i ∈ range (2*k+1), (-1:ℤ)^i * (↑(n.choose i) : ℤ) := by
  cases n with
  | zero =>
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < i)]
      simp
    · simp
  | succ n =>
    rw [alternating,pow_mul]
    simp

/-- Finite square completion for the Selberg coefficients. Here A is
the divisibility incidence matrix, z the coefficient vector and b the
diagonal entries. -/
theorem diagonalize {ι : Type*} (T : Finset ι) (z b : ι → ℝ)
    (A : ι → ι → ℝ) :
    (∑ d ∈ T, ∑ e ∈ T, z d * z e * ∑ h ∈ T, b h * A h d * A h e) =
      ∑ h ∈ T, b h * (∑ d ∈ T, z d * A h d)^2 := by
  simp only [mul_sum]
  calc
    _ = ∑ h ∈ T, ∑ d ∈ T, ∑ e ∈ T,
          z d * z e * (b h * A h d * A h e) := by
      rw [sum_comm (f := fun h d => ∑ e ∈ T, z d * z e * (b h * A h d * A h e))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun h _ => ?_
      rw [sq,sum_mul,mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun _ _ => by ring

/-- The factor omitted by a complementary divisor flips the sign
exactly when it contains an odd number of missed primes. -/
theorem disjoint_sign (c : ℕ) {d e : Finset ℕ} (h : Disjoint d e) :
    eta c d * eta c e =
    (-1:ℝ) ^ ((d ∪ e).filter fun p => ¬ p ∣ c).card *
      ∏ p ∈ d ∪ e with p ∣ c, ((p : ℝ)-2) := by
  rw [← signed_misses,eta,eta,eta,prod_union h]

theorem model_ratio :
    (1:ℚ)/400000 <
      (1/10)/(315/1000) * (2/411) * (2/47) * (2/51) := by norm_num

end BitstringSieve.ParitySieve
