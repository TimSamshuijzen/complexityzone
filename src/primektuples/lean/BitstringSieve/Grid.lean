import BitstringSieve.DoubleComposite

/-!
Derive the sieve input from a bound on ordinary pairs of residue classes.
The mapping (u,v) ↦ (u,uv) on the good pairs accounts for the two local
factors, including the collision at 2.
-/
open Finset
namespace BitstringSieve.Quad
noncomputable section

local instance primeFact (i : ℕ) : Fact (prm (i+1)).Prime := ⟨prm_succ_prime i⟩

abbrev PairMod (i : ℕ) := ZMod (prm (i+1)) × ZMod (prm (i+1))

def badPairs (i : ℕ) : Finset (PairMod i) :=
  univ.filter fun x => x.1 * x.2 * (x.1 * x.2 + 2) = 0

theorem badPairs_card (i : ℕ) :
    ((badPairs i).card : ℝ) = (prm (i+1) : ℝ)^2 * bad i := by
  let p := prm (i+1)
  let F := ({0,2} : Finset ℕ).image (fun a : ℕ => -(a : ZMod p))
  have hF (x : ZMod p) : x ∈ Fᶜ ↔ x ≠ 0 ∧ x+2 ≠ 0 := by
    simp [F, add_eq_zero_iff_eq_neg]
  have hg (x : PairMod i) : x ∈ (badPairs i)ᶜ ↔ x.1 * x.2 ∈ Fᶜ := by
    rw [hF]
    simp [badPairs, mul_eq_zero]
  have hx (x : PairMod i) (h : x ∈ (badPairs i)ᶜ) : x.1 ≠ 0 :=
    left_ne_zero_of_mul ((hF _).mp ((hg _).mp h)).1
  have he : ((badPairs i)ᶜ).card = (({0} : Finset (ZMod p))ᶜ ×ˢ Fᶜ).card := by
    refine card_bij (fun x _ => (x.1, x.1 * x.2)) ?_ ?_ ?_
    · intro x h
      exact mem_product.mpr ⟨mem_compl.mpr (fun hh => hx x h (mem_singleton.mp hh)),
        (hg x).mp h⟩
    · rintro ⟨u,v⟩ h₁ ⟨s,t⟩ _ h
      obtain ⟨rfl, h'⟩ := Prod.mk.inj h
      exact Prod.ext rfl (mul_left_cancel₀ (hx _ h₁) h')
    · rintro ⟨u,v⟩ h
      have hu : u ≠ 0 := by simpa using (mem_product.mp h).1
      refine ⟨(u,v/u), (hg _).mpr ?_, ?_⟩
      · change u * (v/u) ∈ Fᶜ
        rw [mul_div_cancel₀ _ hu]
        exact (mem_product.mp h).2
      · exact Prod.ext rfl (mul_div_cancel₀ v hu)
  have hc : (badPairs i).card + (p-1) * (p - nu {0,2} p) = p * p := by
    rw [card_product, card_compl ({0} : Finset (ZMod p)), card_compl F, card_singleton, ZMod.card,
      show F.card = nu {0,2} p from forbidden_card (prm_pos _) _] at he
    rw [← he, card_compl, Nat.add_sub_of_le (card_le_univ _)]
    simp [PairMod, ZMod.card, p]
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (prm_pos _)
  have h : ((badPairs i).card : ℝ) + ((p : ℝ)-1) * (p - (nu {0,2} p : ℝ)) = p*p := by
    have h' := congrArg (Nat.cast : ℕ → ℝ) hc
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (nu_le (show 0 < p from prm_pos _) {0,2}),
      Nat.cast_sub (show 1 ≤ p from prm_pos _), Nat.cast_one] using h'
  rw [bad, frac, frac, nu_singleton, Nat.cast_one]
  change ((badPairs i).card : ℝ) = (p : ℝ)^2 * (1-(1-1/p)*(1-(nu {0,2} p : ℝ)/p))
  rw [eq_sub_of_add_eq h]
  field_simp
  ring

abbrev Residues (s : Finset ℕ) := (i : ↥s) → PairMod i.val

def assignments (s : Finset ℕ) : Finset (Residues s) :=
  Fintype.piFinset fun i : ↥s => badPairs i.val

def residues (s : Finset ℕ) (x : ℕ × ℕ) : Residues s :=
  fun _ => (x.1, x.2)

def cell (S : Finset (ℕ × ℕ)) (s : Finset ℕ) (r : Residues s) :=
  S.filter fun x => residues s x = r

theorem assignment_mass (s : Finset ℕ) (X : ℝ) :
    ((assignments s).card : ℝ) * (X / modulus s ^ 2) = mass X s := by
  rw [assignments, Fintype.card_piFinset, Nat.cast_prod]
  simp_rw [badPairs_card]
  rw [prod_coe_sort s (fun i => (prm (i+1) : ℝ)^2 * bad i), prod_mul_distrib, prod_pow]
  have h := modulus_pos s
  change modulus s ^ 2 * _ * _ = _
  rw [mass]
  field_simp
  ring

theorem cell_partition (S : Finset (ℕ × ℕ)) (s : Finset ℕ) :
    (sift S value 0 s).card = ∑ r ∈ assignments s, (cell S s r).card := by
  classical
  have he : sift S value 0 s = (assignments s).biUnion (cell S s) := by
    ext x
    have hr : residues s x ∈ assignments s ↔ ∀ i ∈ s, prm (i+1) ∣ value x := by
      rw [assignments, Fintype.mem_piFinset]
      simp only [badPairs, mem_filter, mem_univ, true_and, residues, Subtype.forall]
      simp only [← ZMod.natCast_zmod_eq_zero_iff_dvd, value, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat]
    simp only [sift, mem_filter, primorial_prm_zero,
      mem_biUnion, cell]
    exact ⟨fun ⟨hx,h⟩ => ⟨_,hr.mpr h.1,hx,rfl⟩, by
      rintro ⟨r, hr', hx, rfl⟩
      exact ⟨hx,hr.mp hr',Nat.coprime_one_right _⟩⟩
  rw [he, card_biUnion]
  intro a _ b _ hab
  rw [Function.onFun, disjoint_left]
  intro x hx hy
  exact hab ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

/-- Equidistribution in a single pair of residue classes. The modulus is a
squarefree product of primes. There is no condition on the polynomial value. -/
def GridLevel (S : Finset (ℕ × ℕ)) (X R : ℝ) : Prop :=
  ∀ s, modulus s ≤ R → ∀ r : Residues s,
    |((cell S s r).card : ℝ) - X / modulus s ^ 2| ≤
      (X / modulus s ^ 2) / (R / modulus s)

theorem level_of_grid {S : Finset (ℕ × ℕ)} {X R : ℝ} (h : GridLevel S X R) :
    Level S value X R := by
  intro s hs
  have ht := (abs_sum_le_sum_abs (fun r => ((cell S s r).card : ℝ) - X / modulus s ^ 2)
    (assignments s)).trans (sum_le_sum fun r _ => h s hs r)
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← mul_div_assoc _ _ (R / modulus s), assignment_mass, ← Nat.cast_sum,
    ← cell_partition] at ht
  exact ht

def RectangleGrid (P z w m : ℕ) : Prop :=
  ∀ C, z ≤ C → C < P → ∀ q, w ≤ q → q < P → q.Prime →
    GridLevel (rectangle P C q) (volume P C q) (prm m)

theorem boxLevel_of_grid {P z w m : ℕ} (h : RectangleGrid P z w m) :
    BoxLevel P z w m := fun C hc ht q hw hu hp =>
  level_of_grid (h C hc ht q hw hu hp)

end
end BitstringSieve.Quad
