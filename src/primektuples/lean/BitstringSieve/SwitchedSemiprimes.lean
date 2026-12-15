import BitstringSieve.OvertoneLedger
import BitstringSieve.MixedDeterminant

/-!
The binary–ternary term on the squarefree fifth-root sample.
Both signs are handled by putting the gap on either side of the equation.
The estimates using the large sieve and the ternary divisor theorem are on paper.
-/

open Finset
namespace BitstringSieve.SwitchedSemiprimes
open OvertoneLedger

variable {X u a b c d e k m i j : ℕ}

/-- The two small parts of any ordered ternary split are forced to be prime. -/
theorem first_two (h : eligible u (c*d*e)) (hc : 1 < c) (hcd : c < d) (hde : d < e) :
    c.Prime ∧ d.Prime := by
  have large : ∀ t : ℕ, 1 < t → t ∣ c*d*e → u+1 ≤ t.minFac := by
    intro t ht hd
    exact h.2.2.2 _ (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), dvd_trans (Nat.minFac_dvd t) hd, h.2.1.ne_zero⟩)
  have hc' := large c hc (dvd_mul_of_dvd_left (dvd_mul_right c d) e)
  have hd' := large d (by omega) (dvd_mul_of_dvd_left (dvd_mul_left d c) e)
  have hv : u+1 ≤ c := hc'.trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd c))
  have hs : d < (u+1)^2 := by
    by_contra! hge
    apply (not_le.mpr h.2.2.1)
    calc
      _ = (u+1)*(u+1)^2*(u+1)^2 := by ring
      _ ≤ c*d*e := Nat.mul_le_mul (Nat.mul_le_mul hv hge) (by omega)
  constructor
  · by_contra hn
    have := (Nat.pow_le_pow_left hc' 2).trans (Nat.minFac_sq_le_self (by omega) hn)
    omega
  · by_contra hn
    exact (not_le.mpr hs) ((Nat.pow_le_pow_left hd' 2).trans
      (Nat.minFac_sq_le_self (by omega) hn))

/-- Multiplicity one. A successful candidate is recognized by a single least factor. -/
theorem least_factor (hc : c.Prime) (hd : d.Prime) (hlt : c < d) :
    (c*d).minFac = c := by
  have h := Nat.minFac_le_of_dvd hc.two_le (dvd_mul_right c d)
  have hp := Nat.minFac_prime (show c*d ≠ 1 by
    have := Nat.mul_le_mul hc.two_le hd.two_le
    omega)
  rcases hp.dvd_mul.mp (Nat.minFac_dvd _) with h1|h1
  · exact (Nat.prime_dvd_prime_iff_eq hp hc).mp h1
  · have := (Nat.prime_dvd_prime_iff_eq hp hd).mp h1
    omega

theorem semiprime_iff (h : eligible u (k*e)) (hk : 1 < k) :
    (∃ c d : ℕ, c.Prime ∧ d.Prime ∧ c < d ∧ d < e ∧ k = c*d) ↔
      k.minFac ^ 2 < k ∧ k < k.minFac * e := by
  constructor
  · rintro ⟨c,d,hc,hd,hcd,hde,rfl⟩
    rw [least_factor hc hd hcd, sq]
    exact ⟨(Nat.mul_lt_mul_left hc.pos).mpr hcd, (Nat.mul_lt_mul_left hc.pos).mpr hde⟩
  rintro ⟨hl,hh⟩
  obtain ⟨d,hd⟩ := Nat.minFac_dvd k
  have hp := Nat.minFac_prime (show k ≠ 1 by omega)
  rw [sq] at hl
  have hcd := (Nat.mul_lt_mul_left hp.pos).mp (hl.trans_eq hd)
  have hde := (Nat.mul_lt_mul_left hp.pos).mp (hd.symm.trans_lt hh)
  have ht := first_two (hd ▸ h : eligible u (k.minFac*d*e)) hp.one_lt hcd hde
  exact ⟨_,_,hp,ht.2,hcd,hde,hd⟩

/-- Size constraints on the complementary product in the long part. -/
theorem switch (h₁ : a*b ≤ X) (h₂ : k*e ≤ X) (hl : X < a*k)
    (hab : a < b) : e < a ∧ b*e < X ∧ a^2 < X ∧ X < k^2 := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (by omega : 0 < a*k)
  have hk : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < a*k)
  have he : e < a := (Nat.mul_lt_mul_left hk).mp (by rw [mul_comm k a]; omega)
  have hbe : b*e < X := by
    calc
      _ < b*a := (Nat.mul_lt_mul_left (by omega : 0 < b)).mpr he
      _ = a*b := mul_comm _ _
      _ ≤ X := h₁
  have hs : a^2 < X := by rw [sq]; exact ((Nat.mul_lt_mul_left ha).mpr hab).trans_le h₁
  have hak := (Nat.mul_lt_mul_left ha).mp (by rw [← sq]; exact hs.trans hl : a*a < a*k)
  exact ⟨he,hbe,hs,hl.trans (by rw [sq]; exact (Nat.mul_lt_mul_right hk).mpr hak)⟩

/-- At gap two the switched equation has only one progression in k. -/
theorem coprime (h : eligible u (a*b)) (hu : 2 ≤ u)
    (hg : a*b+2 = k*e ∨ k*e+2 = a*b) : e.Coprime b := by
  refine Nat.coprime_of_dvd fun p hp hpe hpb => ?_
  have hd := dvd_mul_of_dvd_right hpb a
  have he := dvd_mul_of_dvd_right hpe k
  have h2 : p ∣ 2 := by
    rcases hg with h₁|h₁
    · exact (Nat.dvd_add_right hd).mp (h₁.symm ▸ he : p ∣ a*b+2)
    · exact (Nat.dvd_add_right he).mp (h₁.symm ▸ hd : p ∣ k*e+2)
  have := h.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.1.ne_zero⟩)
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  omega

theorem progression (hc : e.Coprime b) (hb : 0 < b)
    (heq : e*k+i = b*a+j) {k' a' : ℕ} (hkk : k ≤ k') :
    e*k'+i = b*a'+j ↔ ∃ t : ℕ, k' = k+b*t ∧ a' = a+e*t :=
  Mixed.Determinant.line_iff hc hb heq hkk

/-- Divisibility of the last binary factor becomes a test with modulus a*h. -/
theorem lift_test {h : ℕ} (ha : 0 < a) (heq : k*e+i = a*b+j) :
    h ∣ b ↔ k*e+i ≡ j [MOD a*h] := by
  rw [heq, Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.le_add_left _ _),
    Nat.add_sub_cancel, Nat.mul_dvd_mul_iff_left ha]

theorem short_prime {t : ℕ} (hm : eligible u m) (ht : 1 < t) (hd : t ∣ m)
    (hs : t < (u+1)^2) : t.Prime := by
  by_contra hn
  have hp := hm.2.2.2 _ (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega : t ≠ 1),dvd_trans (Nat.minFac_dvd t) hd,hm.2.1.ne_zero⟩)
  exact (not_le.mpr hs) ((Nat.pow_le_pow_left (show u+1 ≤ t.minFac from hp) 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))

/-- The subrange through X^(2/5) has four forced prime variables c,d,e,a. -/
theorem interior_primes (h₁ : eligible u (a*b)) (h₂ : eligible u (k*e))
    (he : 1 < e) (hea : e < a) (hX : X < (u+1)^5) (ha : a^5 ≤ X^2) :
    a.Prime ∧ e.Prime := by
  have h : a < (u+1)^2 := by
    by_contra! hge
    have hh := Nat.pow_le_pow_left hge 5
    rw [← pow_mul, mul_comm 2 5, pow_mul] at hh
    exact (not_le.mpr (Nat.pow_lt_pow_left hX (by decide : 2 ≠ 0))) (hh.trans ha)
  exact ⟨short_prime h₁ (by omega) (dvd_mul_right a b) h,
    short_prime h₂ he (dvd_mul_left e k) (hea.trans h)⟩

theorem short_progression {H : ℕ} (h₁ : a*b ≤ X) (h₂ : k*e ≤ X)
    (hx : 0 < X) (h : X ≤ H*(b*e)) : a*k ≤ H*X := by
  apply le_of_mul_le_mul_right _ hx
  calc
    _ ≤ a*k*(H*(b*e)) := Nat.mul_le_mul_left _ h
    _ = H*(a*b*(k*e)) := by ring
    _ ≤ H*(X*X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
    _ = _ := by ring

noncomputable section

variable {ι : Type*} (T : Finset ι) (value : ι → ℕ) (D : Finset ℕ) (w : ℕ → ℝ)

/-- D is the support of the upper-bound sieve, including 1.
For the interior take value = b. For the other estimate take value = b*c*d*e. -/
def passes (D : Finset ℕ) (n : ℕ) := ∀ d ∈ D, d ∣ n → d = 1

def tests (h : ℕ) : ℝ := ((T.filter fun t => h ∣ value t).card : ℝ)

def quadratic (M : ℕ → ℝ) : ℝ :=
  ∑ r ∈ D, ∑ s ∈ D, w r * w s * M (Nat.lcm r s)

theorem square_identity :
    (∑ t ∈ T, (∑ d ∈ D, if d ∣ value t then w d else 0)^2) =
      quadratic D w (tests T value) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  unfold quadratic
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [tests, ← sum_boole, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases hr : r ∣ value t <;> by_cases hs : s ∣ value t <;>
    simp [Nat.lcm_dvd_iff,hr,hs,mul_comm]

open scoped Classical in
theorem upper_sieve (hd : 1 ∈ D) (hw : w 1 = 1) :
    ((T.filter fun t => passes D (value t)).card : ℝ) ≤ quadratic D w (tests T value) := by
  rw [← square_identity, ← sum_boole]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h
  · rw [sum_eq_single_of_mem 1 hd, if_pos (one_dvd _), hw]
    · norm_num
    intro d hmem hne
    exact if_neg fun ht => hne (h d hmem ht)
  · exact sq_nonneg _

open scoped Classical in
/-- Only absolute errors at the least common multiples are needed. -/
theorem upper_with_error (hd : 1 ∈ D) (hw : w 1 = 1) (M : ℕ → ℝ) :
    ((T.filter fun t => passes D (value t)).card : ℝ) ≤
      quadratic D w M + quadratic D (fun r => |w r|) (fun h => |tests T value h - M h|) := by
  apply (upper_sieve T value D w hd hw).trans
  unfold quadratic
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← abs_mul, ← abs_mul, ← sub_le_iff_le_add', ← mul_sub]
  exact le_abs_self _


/-- Concrete progression count for a specified family of factorizations.
The set T may contain a separate row for each choice of a, k, e. -/
theorem progression_bound (A K E : ι → ℕ)
    (ha : ∀ t ∈ T, 0 < A t) (heq : ∀ t ∈ T, K t*E t+i = A t*value t+j)
    (hd : 1 ∈ D) (hw : w 1 = 1) (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ u) :
    ((T.filter fun t => u < (value t).minFac).card : ℝ) ≤
      quadratic D w (fun h => ((T.filter fun t =>
        K t*E t+i ≡ j [MOD A t*h]).card : ℝ)) := by
  classical
  have hh : tests T value = (fun h => ((T.filter fun t =>
      K t*E t+i ≡ j [MOD A t*h]).card : ℝ)) := by
    funext h
    unfold tests
    rw [filter_congr (fun t ht => lift_test (h := h) (ha t ht) (heq t ht))]
  rw [← hh]
  refine le_trans ?_ (upper_sieve T value D w hd hw)
  exact_mod_cast card_le_card (show (T.filter fun t => u < (value t).minFac) ⊆
      T.filter (fun t => passes D (value t)) from by
    intro t ht
    obtain ⟨hmem,hp⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hmem,?_⟩
    intro d hd' hdv
    obtain ⟨hd₁,hd₂⟩ := hD d hd'
    by_contra hn
    have := Nat.minFac_le_of_dvd (by omega : 2 ≤ d) hdv
    omega)

/-- The surviving fraction for the four remaining variables at each odd prime. -/
theorem local_density {p : ℝ} (hp : 0 < p) :
    1 - ((1 - (1-1/p)^3) + (1-1/p)^2/p) = (1-1/p)^2 * (1-2/p) := by
  field_simp
  ring

end

end BitstringSieve.SwitchedSemiprimes
