import TupleTransfer.SixProducts
import TupleTransfer.MemberSweeps
import TupleTransfer.TailPowers

/-!
# Certifying one and three trial hits in an oriented tail cell

All assertions are for distinct trial divisors. No squarefreeness
assumption is made on the starts or their two members.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

structure MarkedMember (x i m : ℕ) : Prop where
  depth : 3 ≤ fifth x
  stage : i ∈ band x
  late : twoFifths x < trial i
  pos : 0 < m
  bound : m ≤ x+2
  rough : m.Coprime (primorial (fifth x))
  divides : trial i ∣ m

namespace MarkedMember

variable (H : MarkedMember x i m)
include H

theorem not_one : m ≠ 1 := by
  have := Nat.le_of_dvd H.pos H.divides
  have := (prm_succ_prime i).two_le
  change 2 ≤ trial i at this
  omega

theorem above (hp : p.Prime) (hd : p ∣ m) : fifth x < p :=
  lt_of_not_ge fun h => coprime_primorial_iff.mp H.rough _ hp h hd

theorem thresholds : m < trial i^2*m.minFac ∧ m < trial i*m.minFac^3 ∧
    m < trial i * extraCost (fifth x) 3 := by
  have hu := H.depth
  have hp := above_sieve H.stage
  have hr := H.above (Nat.minFac_prime H.not_one) (Nat.minFac_dvd _)
  have he : (x:ℝ)^((2:ℝ)/5) < trial i := Nat.lt_of_floor_lt H.late
  obtain ⟨hl,hh⟩ := shifted_products (by omega : 4 ≤ fifth x+1)
    (show (trial i).Prime from prm_succ_prime i) hp (fifth_product x) (fifth_power_lt he)
  exact ⟨(H.bound.trans_lt hl).trans_le (Nat.mul_le_mul_left _ hr),
    (H.bound.trans_lt hh).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 3)),
    (H.bound.trans_lt hh).trans_le (Nat.mul_le_mul_left _ (by simp [extraCost]))⟩

theorem mem_factors : p ∈ memberFactors x m ↔ p.Prime ∧ p ∣ m ∧ p ≤ x.sqrt := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨prm_succ_prime j,(mem_filter.mp hj).2,stage_trial (mem_filter.mp hj).1⟩
  rintro ⟨hp,hd,hy⟩
  have hl := H.above hp hd
  obtain ⟨j,rfl⟩ := exists_prm_eq hp
  have hi : Depth.cutoff (fifth x) ≤ j := by
    rcases Depth.cutoff_le (fifth x) with hv|hv
    · exact Nat.le_of_lt_succ (prm_strictMono.lt_iff_lt.mp (hv.trans_lt hl))
    omega
  have hj : j < Depth.cutoff x.sqrt :=
    Nat.lt_of_succ_lt_succ (prm_strictMono.lt_iff_lt.mp (hy.trans_lt (Depth.cutoff_spec _)))
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hj⟩,hd⟩)

theorem prescribed : trial i ∈ memberFactors x m :=
  H.mem_factors.mpr ⟨prm_succ_prime i,H.divides,stage_trial H.stage⟩

theorem hit_range : 1 ≤ (onMember x m).card ∧ (onMember x m).card ≤ 3 :=
  ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨H.stage,H.divides⟩⟩,
    member_limit H.stage H.pos H.divides H.thresholds.2.2⟩

omit H in
theorem factor_count (x m : ℕ) : (memberFactors x m).card = (onMember x m).card :=
  card_image_of_injective _ fun _ _ h => Nat.succ.inj (prm_strictMono.injective h)

theorem one_iff : (onMember x m).card = 1 ↔
    m < trial i*m.minFac^2 ∧ soloWindow x.sqrt (trial i) m := by
  rw [← solo_criterion (prm_succ_prime i) H.divides H.pos H.thresholds.1 (stage_trial H.stage),
    ← factor_count]
  constructor
  · intro hc q hq hd hy
    exact card_le_one.mp hc.le q (H.mem_factors.mpr ⟨hq,hd,hy⟩) _ H.prescribed
  intro he
  have hs : memberFactors x m = {trial i} := by
    ext q
    rw [mem_singleton]
    refine ⟨fun h => ?_,fun h => h.symm ▸ H.prescribed⟩
    obtain ⟨hp,hd,hy⟩ := H.mem_factors.mp h
    exact he _ hp hd hy
  rw [hs,card_singleton]

theorem three_iff : (onMember x m).card = 3 ↔ trial i*m.minFac^2 < m := by
  have hr := Nat.minFac_prime H.not_one
  have hp : (trial i).Prime := prm_succ_prime i
  have hy := stage_trial H.stage
  constructor
  · intro hc
    let T := memberFactors x m
    have hh : trial i ∈ T := H.prescribed
    have hk : 2 ≤ (T.erase (trial i)).card := by
      rw [card_erase_of_mem hh, factor_count,hc]
    have hb : extraCost (m.minFac-1) 2 ≤ ∏ p ∈ T.erase (trial i), p := by
      refine extra_le hk ?_
      intro p h
      obtain ⟨h₁,h₂,_⟩ := H.mem_factors.mp (mem_of_mem_erase h)
      have := Nat.minFac_le_of_dvd h₁.two_le h₂
      have := hr.two_le
      omega
    have he := three_exact H.pos H.rough hc
      (mem_filter.mpr ⟨H.stage,H.divides⟩ : i ∈ onMember x m) H.thresholds.2.2
    rw [← mul_prod_erase _ _ hh] at he
    simp only [extraCost,Nat.sub_add_cancel (show 1 ≤ m.minFac from hr.one_le),le_refl,if_true] at hb
    exact (Nat.mul_lt_mul_of_pos_left hb hp.pos).trans_eq he.symm
  intro he
  obtain ⟨q,hq,hd,ha,hb⟩ := third_prime hp H.divides hr H.thresholds.1 H.thresholds.2.1 he
  have hs : {m.minFac,q,trial i} ⊆ memberFactors x m := by
    refine insert_subset_iff.mpr ⟨H.mem_factors.mpr ⟨hr,Nat.minFac_dvd _,?_⟩,insert_subset_iff.mpr ⟨H.mem_factors.mpr ⟨hq,hd,hb.le.trans hy⟩,?_⟩⟩
    · exact (ha.trans hb).le.trans hy
    exact singleton_subset_iff.mpr H.prescribed
  have hh := card_le_card hs
  rw [factor_count] at hh
  simp [ha.ne,hb.ne,(ha.trans hb).ne] at hh
  exact le_antisymm H.hit_range.2 hh

end MarkedMember

end
end TupleTransfer.Lower.Collision
