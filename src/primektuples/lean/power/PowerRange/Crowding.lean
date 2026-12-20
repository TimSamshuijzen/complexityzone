import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ModEq

/-! A direct count of the multipliers close to a given point on the circle.
In each block of q integers, record the nearest integer after scaling by q
and translating the error at the left endpoint of the block. -/

open Finset Real
noncomputable section
namespace TupleTransfer.MeanSquare.RootBands

variable {R q : ℕ} {a : ℤ} {T α : ℝ}

/-- The integer label is congruent to a*n modulo q up to a common shift.
Thus at most one n in each block has a given label. -/
private lemma labels (hcop : Int.gcd a q = 1) (z b : ℕ → ℤ) :
    Function.Injective (fun n : ℕ => (n/q, (q:ℤ)*z n + a*n - b (n/q))) := by
  intro n m he
  obtain ⟨hb,he⟩ := Prod.mk.inj he
  rw [hb] at he
  have hc : IsCoprime (q:ℤ) a := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm
  have hd : n ≡ m [MOD q] := by
    apply Nat.modEq_iff_dvd.mpr
    apply hc.dvd_of_dvd_mul_left
    exact ⟨z n - z m,by linarith only [he]⟩
  change n%q = m%q at hd
  calc
    n = n%q + q*(n/q) := (Nat.mod_add_div n q).symm
    _ = m := by rw [hd,hb,Nat.mod_add_div]

private lemma shift_error (hq : 0 < q) (ha : |α - (a:ℝ)/q| ≤ 1/(q:ℝ)^2) (n : ℕ) :
    |((a:ℝ)-q*α)*(n - (q:ℝ)*↑(n/q))| ≤ 1 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hr : (n:ℝ) - q*↑(n/q) = ↑(n%q) := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (Nat.mod_add_div n q).symm
  rw [hr,abs_mul,Nat.abs_cast,abs_sub_comm,
    show (q:ℝ)*α - a = q*(α - (a:ℝ)/q) by field_simp,abs_mul,abs_of_pos hp]
  have hm : (↑(n%q):ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt n hq).le
  refine le_trans (b:=(q:ℝ)*(1/(q:ℝ)^2)*q) (by gcongr) ?_
  field_simp
  exact le_rfl

/-- Count a short arc by residue labels instead of a harmonic majorant. -/
theorem crowd {S : Finset ℕ} (hT : 0 < T) (hq : 0 < q) (hcop : Int.gcd a q = 1)
    (ha : |α - (a:ℝ)/q| ≤ 1/(q:ℝ)^2) (m : ℕ) (hs : ∀ n ∈ S, n ≤ R)
    (hb : ∀ n ∈ S, ‖((α*((m:ℝ)-n):ℝ) : UnitAddCircle)‖ ≤ 1/T) :
    (#S:ℝ) ≤ (↑(R/q)+1:ℝ)*(5+2*q/T) := by
  let z := fun n : ℕ => round (α*((m:ℝ)-n))
  let c := fun j : ℕ => (q:ℝ)*α*m + (a-q*α)*((q:ℝ)*j)
  let b := fun j => round (c j)
  let D := ⌊2+(q:ℝ)/T⌋
  have hh (n) (hn : n ∈ S) : |(q:ℤ)*z n + a*n - b (n/q)| ≤ D := by
    apply Int.le_floor.mpr
    push_cast
    have hu := hb n hn
    rw [UnitAddCircle.norm_eq] at hu
    have hv := shift_error hq ha n
    have hw := abs_sub_round (c (n/q))
    have ht := abs_le.mp hu
    have hx := abs_le.mp hv
    have hy := abs_le.mp hw
    have hp : (0:ℝ) ≤ q := by positivity
    unfold b z
    unfold c at hy ⊢
    rw [abs_le]
    simp only [div_eq_mul_inv] at ht ⊢
    constructor <;> linarith only [mul_le_mul_of_nonneg_left ht.1 hp,
      mul_le_mul_of_nonneg_left ht.2 hp,hx.1,hx.2,hy.1,hy.2]
  have hk : #S ≤ #((range (R/q+1)) ×ˢ Icc (-D) D) := by
    refine card_le_card_of_injOn _ ?_ (labels hcop z b).injOn
    intro n hn
    simp only [Finset.mem_coe,mem_product,mem_range,mem_Icc]
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (hs n hn)),abs_le.mp (hh n hn)⟩
  rw [card_product,card_range] at hk
  have hd : 0 ≤ D := Int.floor_nonneg.mpr (by positivity)
  have he : (#(Icc (-D) D) : ℝ) = (D:ℝ)+1-(-D) := by
    exact_mod_cast Int.card_Icc_of_le (a:=-D) (b:=D) (by omega)
  have hl := (Nat.cast_le (α:=ℝ)).mpr hk
  push_cast at hl
  rw [he] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hx : (D:ℝ) ≤ 2+(q:ℝ)/T := Int.floor_le _
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]

end TupleTransfer.MeanSquare.RootBands
