import BitstringSieve.LargeDivisor
import BitstringSieve.DominantDivisor

/-!
The cofactor projection in BALANCED_TRANSFER.md. The arithmetic function b
may depend on the ambient integer and is held fixed during inversion.
The distribution estimates are hypotheses of the real comparisons.
-/

open Nat Finset ArithmeticFunction
namespace BitstringSieve.BalancedTransfer
noncomputable section

def project (b : ArithmeticFunction ℝ) (n D : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ D), (b * (↑μ : ArithmeticFunction ℝ)) d

def tail (b : ArithmeticFunction ℝ) (r D : ℕ) : ℝ :=
  ∑ d ∈ r.divisors.filter (fun d => D < d), (b * (↑μ : ArithmeticFunction ℝ)) d

theorem inversion (b : ArithmeticFunction ℝ) (r D : ℕ) :
    project b r D + tail b r D = b r := by
  have he : b * (↑μ : ArithmeticFunction ℝ) * (↑ζ : ArithmeticFunction ℝ) = b := by
    rw [mul_assoc, coe_moebius_mul_coe_zeta, mul_one]
  unfold project tail
  simp_rw [← not_le]
  rw [sum_filter_add_sum_filter_not, ← coe_mul_zeta_apply, he]

theorem short_divisors {p r D : ℕ} (hp : p.Prime) (hd : D < p) :
    (p*r).divisors.filter (fun d => d ≤ D) = r.divisors.filter (fun d => d ≤ D) := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨hf, _, hr⟩, hle⟩
    have hpos := Nat.pos_of_dvd_of_pos hf (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hr))
    have hc := hp.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hpos (hle.trans_lt hd))
    exact ⟨⟨hc.symm.dvd_of_dvd_mul_left hf, hr⟩, hle⟩
  · rintro ⟨⟨hf, hr⟩, hle⟩
    exact ⟨⟨dvd_mul_of_dvd_right hf p, hp.ne_zero, hr⟩, hle⟩

theorem large_prime (b : ArithmeticFunction ℝ) {p r D : ℕ} (hp : p.Prime) (hd : D < p) :
    project b (p*r) D + tail b r D = b r := by
  rw [project, short_divisors hp hd]
  exact inversion b r D

theorem tail_zero (b : ArithmeticFunction ℝ) {r D : ℕ} (h : r ≤ D) :
    tail b r D = 0 := by
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hd, hlt⟩ := mem_filter.mp hd
  obtain ⟨hd, hne⟩ := Nat.mem_divisors.mp hd
  exact (not_lt_of_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans h) hlt).elim

theorem complete (b : ArithmeticFunction ℝ) {p r D : ℕ} (hp : p.Prime)
    (hd : D < p) (hr : r ≤ D) : project b (p*r) D = b r := by
  simpa only [tail_zero b hr, add_zero] using large_prime b (r := r) hp hd

/-- Only boundary terms can survive, and their complementary multiplier is short. -/
theorem boundary {p r d e D Y : ℕ} (hr : r < p) (hp : p*r ≤ Y^2)
    (h : r = d*e) (hd : D < d) (he : 0 < e) :
    D < r ∧ r < Y ∧ D*e < Y := by
  have h1 : d ≤ r := by rw [h]; exact Nat.le_mul_of_pos_right d he
  have h2 : r < Y := by
    by_contra! hle
    have ht := Nat.mul_lt_mul_of_pos_right hr (lt_of_le_of_lt (Nat.zero_le D) (hd.trans_le h1))
    nlinarith [Nat.mul_le_mul hle hle]
  exact ⟨hd.trans_le h1, h2, (Nat.mul_lt_mul_of_pos_right hd he).trans (h ▸ h2)⟩

/-- The signed weight is unrestricted, even when the two classes
have opposite signs. -/
theorem weighted (b : ArithmeticFunction ℝ) {p r D : ℕ} (hp : p.Prime)
    (hd : D < p) (u : ℝ) :
    u*b r - u*project b (p*r) D = u*tail b r D := by
  linear_combination -u * large_prime b (r := r) hp hd

/-- z is the sum on neighbors with no prime above their square root,
t the complementary tail. -/
theorem transfer {r w low err proj z t square : ℝ}
    (hh : low+r = 2*w+err) (hp : w = proj-z+t+square) :
    r = 2*(t-z)+(2*proj-low)+2*square+err := by linarith

theorem comparison {r w low err proj z t square M e : ℝ}
    (hh : low+r = 2*w+err) (hp : w = proj-z+t+square)
    (hl : |low-M| ≤ e) (hm : |2*proj-M| ≤ e)
    (hs : |square| ≤ e) (he : |err| ≤ e) :
    |r-2*(t-z)| ≤ 5*e := by
  rw [transfer hh hp]
  rw [abs_le] at *
  constructor <;> linarith

theorem test {base h k s r z t e : ℝ}
    (hr : |r-2*(t-z)| ≤ e)
    (hb : base-2*h-16*k-s+16*(z-t) ≤ 1.361138+e) :
    base-2*h-16*k-s-8*r ≤ 1.361138+9*e := by
  rw [abs_le] at hr
  linarith

end
end BitstringSieve.BalancedTransfer
