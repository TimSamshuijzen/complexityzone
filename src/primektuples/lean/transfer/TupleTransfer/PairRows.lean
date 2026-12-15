import TupleTransfer.ClassLength

/-!
# Numerical ceilings for individual first-hit classes

The rows of the existing integer certificate apply to every
progression in the specified range of trial primes.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

open Grid

def atExponent (r : ℝ) := powerCut (fun _ => r)
def bridge := atExponent (20477/100000)
def extended := atExponent (41/200)

theorem atExponent_depth {r : ℝ} (hr : 0 < r) : LogDepth (atExponent r) r :=
  powerCut_depth tendsto_const_nhds hr

theorem atExponent_order {r t : ℝ} (h : r ≤ t) :
    ∀ᶠ x in atTop, atExponent r x ≤ atExponent t x := by
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) h)

theorem pair_rows (ha : Admissible H) (hk : H.card = 2)
    (hz : LogDepth z α) (hα : 0 < α) {β : ℝ} (hβ : β < 1)
    {j : ℕ} (hj : 120 ≤ j) (hj' : j ≤ 840) (he : height 60 j * α < 1 - β)
    (hc : 1 + (PairTable.hi j : ℝ)/10000000000 ≤ c) :
    ∀ᶠ x in atTop, rowBound H x (z x) (atExponent β x) c := by
  have hd : 0 < H.card := by omega
  have hp := height_lt (by decide : 0 < 60) (by omega : 2*60 ≤ j)
  have hr := sub_pos.mpr hβ
  have hv : height 60 j / (1-β) * α < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr,one_mul]
    exact he
  obtain ⟨C,hC,hC'⟩ := choose_scale ha hd hα (div_pos (zero_lt_one.trans hp) hr) hv
  obtain ⟨P⟩ := setup_exists ha hd (slack_lt (by decide : 0 < 10000000000))
    (by positivity : (0:ℝ) < 1/↑(10000000000:ℕ)) hC
  have ht : Certificate H.card 60 10000000000 840 20000 32000 PairTable.lo PairTable.hi :=
    by rw [hk]; exact PairTable.certificate
  have hh := length_rows P hz hα hβ hC' (fun i hi => (ht.proves P i hi j hj hj').1)
  filter_upwards [hh] with x hx
  intro i hi h
  have hw := hx i hi h
  norm_num only [Nat.cast_ofNat] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (rho_nonneg _ _)))

private theorem at_149 : PairTable.hi 149 = 61740275917 := by decide +kernel
private theorem at_232 : PairTable.hi 232 = 19590997527 := by decide +kernel
private theorem at_238 : PairTable.hi 238 = 18117820948 := by decide +kernel

theorem fifth_rows (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, rowBound H x (fifth x) (nearRoot x) (36/5) := by
  have hh := pair_rows (β := 1/2) (c := 36/5) (j := 149) ha hk fifth_depth
    (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num [height])
    (by rw [at_149]; norm_num)
  filter_upwards [hh,nearRoot_le] with x hx hy
  intro i hi h
  have he : atExponent (1/2) x = x.sqrt := by
    rw [atExponent,powerCut,← Real.sqrt_eq_rpow,Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact hx i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le
    (cutoff_mono (hy.trans_eq he.symm))⟩) h

theorem bridge_rows (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, rowBound H x (bridge x) (extended x) 3 :=
  pair_rows (j := 232) ha hk (atExponent_depth (by norm_num)) (by norm_num)
    (by norm_num) (by decide) (by decide) (by norm_num [height]) (by rw [at_232]; norm_num)

theorem initial_rows (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, rowBound H x (fifth x) (extended x) (141/50) :=
  pair_rows (j := 238) ha hk fifth_depth (by norm_num)
    (by norm_num) (by decide) (by decide) (by norm_num [height]) (by rw [at_238]; norm_num)

end
end TupleTransfer.Lower.Collision
