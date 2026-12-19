import ExplicitCutoff.Prefixes

/-!
# Translating intervals without changing the residue condition
-/

open Filter Topology Finset BitstringSieve Real
open scoped Classical

namespace TupleTransfer.Explicit
noncomputable section

variable {x z N q l u : ℕ} {t : ℝ} [NeZero q]

def block (r : ZMod q) (N : ℕ) :=
  (range N).filter fun n : ℕ => (n:ZMod q) = r

def slice (r : ZMod q) (l u : ℕ) := block r u \ block r l

omit [NeZero q] in
theorem block_mono (r : ZMod q) (h : l ≤ u) : block r l ⊆ block r u :=
  filter_subset_filter _ (range_mono h)

theorem block_size (r : ZMod q) (N : ℕ) :
    |((block r N).card:ℝ) - (N:ℝ)/q| ≤ 1 := by
  have hq := NeZero.pos q
  have hlo : (range (N/q)).card ≤ (block r N).card := by
    refine card_le_card_of_injOn (fun i => r.val+q*i) ?_ ?_
    · intro i hi
      have hh := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (mem_range.mp hi))
      rw [Nat.mul_succ] at hh
      refine mem_filter.mpr ⟨mem_range.mpr ?_,by simp⟩
      change r.val+q*i < N
      have := Nat.mul_div_le N q
      have := r.val_lt
      omega
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  have hhi : (block r N).card ≤ (range (N/q+1)).card := by
    refine card_le_card_of_injOn (fun n => n/q) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hn).1).le))
    · intro m hm n hn he
      have ht : (m:ZMod q) = n := (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
      rw [ZMod.natCast_eq_natCast_iff] at ht
      have he' : m%q = n%q := ht
      change m/q = n/q at he
      have ha := Nat.mod_add_div m q
      rw [he',he,Nat.mod_add_div] at ha
      exact ha.symm
  rw [card_range] at hlo hhi
  have h1 : (N:ℝ)/q < ↑(N/q:ℕ)+1 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast Nat.lt_mul_div_succ N hq |>.trans_eq (mul_comm _ _)
  have h2 : (↑(N/q:ℕ):ℝ) ≤ (N:ℝ)/q := Nat.cast_div_le
  have h3 := Nat.cast_le (α := ℝ) |>.mpr hhi
  push_cast at h3
  rw [abs_le]
  constructor <;> linarith [Nat.cast_le (α := ℝ) |>.mpr hlo]

theorem Room.lt_x (R : Room x z t) : t ≤ x :=
  R.t_le_log.trans (R.lx.trans (div_le_self R.xp.le R.lp.le))

theorem Room.unit (R : Room x z t) : t ≤ x/t^18 := by
  rw [le_div_iff₀ (pow_pos R.tp _)]
  rw [← pow_succ']
  apply (R.power (by decide : 19 ≤ 20)).trans
  rw [← R.logs]
  exact R.lx.trans (div_le_self R.xp.le R.lp.le)

theorem block_estimate (R : Room x z t) (h : Ready x) (hq : (q:ℝ) ≤ t)
    (hu : (N:ℝ) ≤ 3*x) (r : ZMod q) {j : ℕ} (hj : (j:ℝ) ≤ t) :
    |(∑ n ∈ block r N, primeBit j n)*log x - N * rate (r+(j:ZMod q))| ≤ 2*(x/t^18) := by
  let a := r+(j:ZMod q)
  have he : (∑ n ∈ block r N, primeBit j n) = ∑ n ∈ range N, mark a (j+n) := by
    rw [block,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.add_comm j]
    simp only [mark,primeBit,a,Nat.cast_add,add_left_inj]
    by_cases hr : (n:ZMod q) = r <;> simp [hr]
  have hv := prefix_bound R h hq (N := j+N) (by push_cast; linarith [R.lt_x]) a
  have hw := prefix_bound R h hq (N := j) (by linarith [R.lt_x]) a
  rw [sum_range_add,Nat.cast_add] at hv
  rw [he]
  change |(∑ n ∈ range N, mark a (j+n))*log x - N * rate a| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,
    (abs_le.mp hw).1,(abs_le.mp hw).2]

theorem slice_estimate (R : Room x z t) (h : Ready x) (hq : (q:ℝ) ≤ t)
    (hlu : l ≤ u) (hu : (u:ℝ) ≤ 3*x) (r : ZMod q) {j : ℕ} (hj : (j:ℝ) ≤ t) :
    |(∑ n ∈ slice r l u, primeBit j n)*log x -
      ((u:ℝ)-l) * rate (r+(j:ZMod q))| ≤ 4*(x/t^18) := by
  have hv := block_estimate R h hq hu r hj
  have hw := block_estimate R h hq ((Nat.cast_le.mpr hlu).trans hu) r hj
  rw [slice,sum_sdiff_eq_sub (block_mono r hlu),abs_le]
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,
    (abs_le.mp hw).1,(abs_le.mp hw).2]

theorem slice_size (r : ZMod q) (hlu : l ≤ u) :
    |((slice r l u).card:ℝ) - ((u:ℝ)-l)/q| ≤ 2 := by
  rw [slice,card_sdiff_of_subset (block_mono r hlu),
    Nat.cast_sub (card_le_card (block_mono r hlu)),sub_div,abs_le]
  have hv := block_size r u
  have hw := block_size r l
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,
    (abs_le.mp hw).1,(abs_le.mp hw).2]

end
end TupleTransfer.Explicit
