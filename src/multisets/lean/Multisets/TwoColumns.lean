import Multisets.TwinCounts

/-!
# Primitive equations at distance two

A representation is at distance two when the gcd belongs to the cell
two columns to the left. Both even and odd primitive sums are allowed.
The odd sums 2a + bc supply the edges used in the density estimate.
-/

namespace Multisets

variable {r k n g u v s t a b c : ℕ}

def TwoColumns (r k n : ℕ) : Prop :=
  InCell r k n ∧ ∃ x y, SumPair r k n x y ∧ InCell r (k-2) (Nat.gcd x y)

/-- Unordered addends may be supplied in either order. -/
private theorem two_of_scaled (hg : InCell r (k+1) g) (hn : InCell r (k+3) n)
    (hu : InCell r (k+3) (u*g)) (hv : InCell r (k+3) (v*g))
    (hcop : Nat.Coprime u v) (he : n = (u+v)*g) : TwoColumns r (k+3) n := by
  rw [add_mul] at he
  refine ⟨hn, ?_⟩
  rcases lt_trichotomy (u*g) (v*g) with h | h | h
  · exact ⟨_, _, ⟨hu, hv, h, he.symm⟩, by rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]; exact hg⟩
  · rw [he, h] at hn
    exact (hv.not_self_sum hn).elim
  · exact ⟨_, _, ⟨hv, hu, h, by rw [add_comm, ← he]⟩,
      by rw [Nat.gcd_comm, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]; exact hg⟩

private theorem quotient_two (hg : InCell r (k+1) g) (hu : InCell r (k+3) (u*g)) :
    PrimeProduct (rowPrime r) 2 u := by
  have hu0 := left_ne_zero_of_mul hu.pos.ne'
  have h := Nat.perm_primeFactorsList_mul hu0 hg.pos.ne'
  have he := h.length_eq
  rw [hu.1, List.length_append, hg.1] at he
  exact ⟨u.primeFactorsList, by omega, fun q hq => ⟨Nat.prime_of_mem_primeFactorsList hq,
    hu.2.2 q (h.mem_iff.mpr (List.mem_append_left _ hq))⟩, (Nat.prod_primeFactorsList hu0).symm⟩

theorem PrimeProduct.two_iff {p : ℕ} : PrimeProduct p 2 u ↔
    ∃ b c, b.Prime ∧ b ≤ p ∧ c.Prime ∧ c ≤ p ∧ u = b*c := by
  constructor
  · rintro ⟨l, hl, hall, rfl⟩
    obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp hl
    have hb := hall b (by simp)
    have hc := hall c (by simp)
    exact ⟨b, c, hb.1, hb.2, hc.1, hc.2, by simp⟩
  · rintro ⟨b,c,hb,hb',hc,hc',rfl⟩
    refine ⟨[b,c], rfl, ?_, by simp⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ⟨by assumption, by assumption⟩

private theorem scale_two (hg : InCell r (k+1) g) (hu : PrimeProduct (rowPrime r) 2 u) :
    InCell r (k+3) (u*g) := by
  obtain ⟨b,c,hb,hb',hc,hc',rfl⟩ := PrimeProduct.two_iff.mp hu
  rw [mul_assoc]
  exact (hg.mul_prime hc hc').mul_prime hb hb'

/-- Exact primitive characterization, including repeated prime factors. -/
theorem twoColumns_iff :
    TwoColumns r (k+3) n ↔ ∃ g u v, InCell r (k+1) g ∧
      PrimeProduct (rowPrime r) 2 u ∧ PrimeProduct (rowPrime r) 2 v ∧
      PrimeProduct (rowPrime r) 2 (u+v) ∧ Nat.Coprime u v ∧ n = (u+v)*g := by
  constructor
  · rintro ⟨hn,x,y,⟨hx,hy,_,he⟩,hg⟩
    let d := Nat.gcd x y
    change InCell r (k+1) d at hg
    obtain ⟨u,hu⟩ := Nat.gcd_dvd_left x y
    obtain ⟨v,hv⟩ := Nat.gcd_dvd_right x y
    have ex : x = u*d := hu.trans (mul_comm _ _)
    have ey : y = v*d := hv.trans (mul_comm _ _)
    have ez : n = (u+v)*d := by rw [add_mul, ← ex, ← ey, he]
    refine ⟨d,u,v,hg,quotient_two hg (ex ▸ hx),quotient_two hg (ey ▸ hy),
      quotient_two hg (ez ▸ hn), ?_, ez⟩
    change Nat.gcd u v = 1
    apply Nat.mul_right_cancel hg.pos
    rw [← Nat.gcd_mul_right, ← ex, ← ey, one_mul]
  · rintro ⟨g,u,v,hg,hu,hv,hw,hcop,rfl⟩
    exact two_of_scaled hg (scale_two hg hw) (scale_two hg hu) (scale_two hg hv) hcop rfl

/-- At the center a = s the remaining factor is forced to be prime. -/
theorem center_iff (hs : s ∈ rowPrimes r) (ht : t ∈ rowPrimes r) :
    (∃ b ∈ rowPrimes r, ∃ c ∈ rowPrimes r, s*t = 2*s + b*c) ↔ t ∈ twinEnds r := by
  obtain ⟨ps,ls⟩ := mem_rowPrimes.mp hs
  obtain ⟨pt,lt⟩ := mem_rowPrimes.mp ht
  have ht2 := pt.two_le
  have he : s*t = 2*s + s*(t-2) := by
    rw [mul_comm 2, ← mul_add, Nat.add_sub_of_le ht2]
  constructor
  · rintro ⟨b,hb,c,hc,h⟩
    have pb := (mem_rowPrimes.mp hb).1
    have pc := (mem_rowPrimes.mp hc).1
    have hbc : s*(t-2) = b*c := Nat.add_left_cancel (he.symm.trans h)
    refine mem_twinEnds.mpr ⟨pt, ?_, lt⟩
    rcases ps.dvd_mul.mp (show s ∣ b*c by rw [← hbc]; exact dvd_mul_right _ _) with h | h
    · rw [← (Nat.prime_dvd_prime_iff_eq ps pb).mp h] at hbc
      rwa [Nat.mul_left_cancel ps.pos hbc]
    · rw [← (Nat.prime_dvd_prime_iff_eq ps pc).mp h, mul_comm b] at hbc
      rwa [Nat.mul_left_cancel ps.pos hbc]
  · intro h
    exact ⟨s,hs,t-2,mem_rowPrimes.mpr ⟨(mem_twinEnds.mp h).2.1, by omega⟩,he⟩

/-- A prime shift distinct from both factors gives a primitive sum. -/
def OffCenter (r s t : ℕ) : Prop :=
  ∃ a ∈ rowPrimes r, a ≠ s ∧ a ≠ t ∧
    ∃ b ∈ rowPrimes r, ∃ c ∈ rowPrimes r, s*t = 2*a + b*c

theorem offCenter_twoColumns (hn : InCell r (k+3) n)
    (hs : s ∈ rowPrimes r) (ht : t ∈ rowPrimes r) (hs2 : s ≠ 2) (ht2 : t ≠ 2)
    (hd : s*t ∣ n / rowPrime r) (h : OffCenter r s t) : TwoColumns r (k+3) n := by
  obtain ⟨a,ha,has,hat,b,hb,c,hc,he⟩ := h
  obtain ⟨pa,la⟩ := mem_rowPrimes.mp ha
  obtain ⟨pb,lb⟩ := mem_rowPrimes.mp hb
  obtain ⟨pc,lc⟩ := mem_rowPrimes.mp hc
  have ps := (mem_rowPrimes.mp hs).1
  have pt := (mem_rowPrimes.mp ht).1
  have hcop : Nat.Coprime (2*a) (b*c) := by
    rw [← Nat.coprime_self_add_right, ← he, Nat.coprime_mul_iff_left,
      Nat.prime_two.coprime_iff_not_dvd, pa.coprime_iff_not_dvd,
      Nat.prime_two.dvd_mul, pa.dvd_mul, Nat.prime_dvd_prime_iff_eq Nat.prime_two ps,
      Nat.prime_dvd_prime_iff_eq Nat.prime_two pt, Nat.prime_dvd_prime_iff_eq pa ps,
      Nat.prime_dvd_prime_iff_eq pa pt]
    exact ⟨not_or.mpr ⟨Ne.symm hs2, Ne.symm ht2⟩, not_or.mpr ⟨has, hat⟩⟩
  obtain ⟨hp,x,hx,ex⟩ := cell_product.mp hn
  rw [ex, Nat.mul_div_cancel_left _ hp.pos] at hd
  obtain ⟨y,hy,ey⟩ := (hx.factor ps (dvd_trans (dvd_mul_right s t) hd)).2
  rw [ey, mul_dvd_mul_iff_left ps.ne_zero] at hd
  obtain ⟨z,hz,ez⟩ := (hy.factor pt hd).2
  have hg : InCell r (k+1) (rowPrime r*z) := cell_product.mpr ⟨hp,z,hz,rfl⟩
  have en : n = (2*a+b*c)*(rowPrime r*z) := by rw [ex,ey,ez,← he]; ring
  exact two_of_scaled hg hn
    (scale_two hg (PrimeProduct.two_iff.mpr ⟨2,a,Nat.prime_two,pa.two_le.trans la,pa,la,rfl⟩))
    (scale_two hg (PrimeProduct.two_iff.mpr ⟨b,c,pb,lb,pc,lc,rfl⟩)) hcop en

end Multisets
