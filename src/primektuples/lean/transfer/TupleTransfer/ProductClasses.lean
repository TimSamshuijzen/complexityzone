import TupleTransfer.PairRows

/-!
# Uniform errors for a short product of trial primes

Sieve first through x^(2/25). Two primes up to x^(1/10) and an
additional prime up to x^(1/4) leave length at least x^(11/20).
All residues of the same product use the same local density.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

open Grid

def startPower := atExponent (2/25)
def smallEnd := atExponent (1/10)
def thirdEnd := atExponent (1/4)

def residueBounds (H : Finset ℕ) (x u Q : ℕ) (d : ℝ) :=
  ∀ c : ZMod Q, let X := expectedStarts H x u / Q
    (1-d)*X ≤ classCount H (Depth.cutoff u) Q c (x+1) ∧
    (classCount H (Depth.cutoff u) Q c (x+1):ℝ) ≤ (1+d)*X

def productBounds (H : Finset ℕ) (x u : ℕ) (β d : ℝ) :=
  ∀ Q : ℕ, 0 < Q → Q.Coprime (primorial u) → (Q:ℝ) ≤ (x:ℝ)^β → residueBounds H x u Q d

theorem product_grid (ha : Admissible H) (hk : H.card = 2)
    (hb : β < 1) (hj : 120 ≤ j) (hj' : j ≤ 840)
    (he : height 60 j * (2/25) < 1-β)
    (hl : (PairTable.lo j:ℝ) / 10000000000 ≤ d)
    (hu : (PairTable.hi j:ℝ) / 10000000000 ≤ d) :
    ∀ᶠ x in atTop, productBounds H x (startPower x) β d := by
  have hd : 0 < H.card := by omega
  have hp := height_lt (by decide : 0 < 60) (by omega : 2*60 ≤ j)
  have hr := sub_pos.mpr hb
  have hv : height 60 j / (1-β) * (2/25) < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr,one_mul]
    exact he
  have hα : (0:ℝ) < 2/25 := by norm_num
  obtain ⟨C,hC,hC'⟩ := choose_scale ha hd hα (div_pos (zero_lt_one.trans hp) hr) hv
  obtain ⟨P⟩ := setup_exists ha hd (slack_lt (by decide : 0 < 10000000000))
    (by positivity : (0:ℝ) < 1/↑(10000000000:ℕ)) hC
  have hc : Certificate H.card 60 10000000000 840 20000 32000 PairTable.lo PairTable.hi :=
    by rw [hk]; exact PairTable.certificate
  have hz : LogDepth startPower (2/25) := atExponent_depth hα
  filter_upwards [length_lower P hz hα hr hC',eventually_gt_atTop 0] with x hs hx
  intro Q hQ hg hsize c
  have hx' : (0:ℝ) < x := by positivity
  have hp' : (0:ℝ) < Q := by positivity
  have ht : 0 < (↑(x+1:ℕ):ℝ)/Q := by positivity
  have hm : (1-β) * log x ≤ log ((↑(x+1:ℕ):ℝ)/Q) := by
    have hh := log_le_log hp' hsize
    rw [log_rpow hx'] at hh
    rw [Nat.cast_add,Nat.cast_one,log_div (by positivity) hp'.ne']
    linarith only [hh,log_le_log hx' (le_add_of_nonneg_right zero_le_one)]
  obtain ⟨hB,hw⟩ := hs.2 _ hm
  obtain ⟨hu',hl'⟩ := hc.proves P _ hs.1 j hj hj'
  rw [← cutoff_primorial (startPower x)] at hg
  have h₁ := hu' hQ hg c (x+1) ht hB hw
  have h₂ := hl' hQ hg c (x+1) ht hB hw
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have hn := (mul_pos ht (show 0 < dens H (Depth.cutoff (startPower x)) from rho_pos ha _)).le
  have h₃ := mul_le_mul_of_nonneg_right (h₁.trans hu) hn
  have h₄ := mul_le_mul_of_nonneg_right (h₂.trans hl) hn
  rw [one_mul,rel_eq ha _ ht] at h₃
  rw [mul_assoc,rel_eq ha _ ht] at h₄
  have hX : ((↑(x+1:ℕ):ℝ)/Q) * dens H (Depth.cutoff (startPower x)) =
      expectedStarts H x (startPower x) / Q := by
    rw [dens_cut,expectedStarts,Nat.cast_add,Nat.cast_one]; ring
  rw [hX] at h₃ h₄
  dsimp only
  constructor <;> linarith only [h₃,h₄]

private theorem lower410 : PairTable.lo 410 = 574715618 := by decide +kernel
private theorem upper410 : PairTable.hi 410 = 572355238 := by decide +kernel
private theorem lower580 : PairTable.lo 580 = 1373428 := by decide +kernel
private theorem upper580 : PairTable.hi 580 = 1372380 := by decide +kernel

theorem two_products (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, productBounds H x (startPower x) (1/5) (1/1000) :=
  product_grid (j := 580) ha hk (by norm_num) (by decide) (by decide) (by norm_num [height])
    (by rw [lower580]; norm_num) (by rw [upper580]; norm_num)

theorem three_products (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, productBounds H x (startPower x) (9/20) (3/50) :=
  product_grid (j := 410) ha hk (by norm_num) (by decide) (by decide) (by norm_num [height])
    (by rw [lower410]; norm_num) (by rw [upper410]; norm_num)

end
end TupleTransfer.Lower.Collision
