import TupleTransfer.Segment

/-!
# Grouping first deletions by the member hit

At a prime above the width, the first losses split into disjoint
sets indexed by the offset. A start remaining after the prime
cannot be congruent to any of these lost starts.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

abbrev trial (i : ℕ) := prm (i+1)

def hits (H : Finset ℕ) (x i h : ℕ) :=
  (sifted H (prm i) x).filter (fun n => trial i ∣ n+h)

theorem mem_hits : n ∈ hits H x i h ↔
    n ≤ x ∧ Candidate (primorial (prm i)) H n ∧ trial i ∣ n+h := by
  simp only [hits,sifted,mem_filter,mem_range,Nat.lt_succ_iff,and_assoc]

theorem survives : n ∈ sifted H (trial i) x ↔
    n ∈ sifted H (prm i) x ∧ ∀ h ∈ H, ¬ trial i ∣ n+h := by
  simp only [sifted,mem_filter,trial,primorial_prm_succ,candidate_step (prm_succ_prime i),and_assoc]

theorem separated (hn : n ∈ hits H x i h) (hh : h ∈ H) (hm : m ∈ sifted H (trial i) x) :
    ¬ n ≡ m [MOD trial i] := by
  intro he
  exact (survives.mp hm).2 h hh (((he.add_right h).dvd_iff (dvd_refl _)).mp (mem_hits.mp hn).2.2)

theorem first_partition (H : Finset ℕ) (x i : ℕ) :
    sifted H (prm i) x \ sifted H (trial i) x = H.biUnion (hits H x i) := by
  ext n
  rw [mem_sdiff,survives,mem_biUnion]
  constructor
  · rintro ⟨hn,hb⟩
    have hh : ¬ ∀ h ∈ H, ¬ trial i ∣ n+h := fun hs => hb ⟨hn,hs⟩
    push_neg at hh
    obtain ⟨h,h₁,h₂⟩ := hh
    exact ⟨h,h₁,mem_filter.mpr ⟨hn,h₂⟩⟩
  rintro ⟨h,hh,hn⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp hn
  exact ⟨ha,fun hg => hg.2 h hh hb⟩

theorem hits_disjoint (hw : width H < trial i) (x : ℕ) :
    Set.PairwiseDisjoint (↑H : Set ℕ) (hits H x i) := by
  intro a ha b hb hab
  refine disjoint_left.mpr ?_
  intro n hn hm
  have he : n+a ≡ n+b [MOD trial i] :=
    (Nat.modEq_zero_iff_dvd.mpr (mem_hits.mp hn).2.2).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_hits.mp hm).2.2).symm
  have ht : a % trial i = b % trial i := Nat.ModEq.add_left_cancel' n he
  rw [Nat.mod_eq_of_lt ((le_width ha).trans_lt hw),
    Nat.mod_eq_of_lt ((le_width hb).trans_lt hw)] at ht
  exact hab ht

theorem hits_total (hw : width H < trial i) (x : ℕ) :
    ∑ h ∈ H, ((hits H x i h).card:ℝ) = deleted H x i := by
  have he := card_sdiff_add_card_eq_card (sifted_anti H x (prm_lt_succ i).le)
  rw [first_partition H x i,card_biUnion (hits_disjoint hw x)] at he
  rw [deleted,alive,alive,roughCount,roughCount,eq_sub_iff_add_eq]
  exact_mod_cast he

def squares (H : Finset ℕ) (x i : ℕ) :=
  ∑ h ∈ H, ((hits H x i h).card:ℝ)^2

theorem hit_cauchy (hw : width H < trial i) (x : ℕ) :
    deleted H x i ^ 2 ≤ H.card * squares H x i := by
  rw [← hits_total hw x]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,squares] using
    sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (fun h => ((hits H x i h).card:ℝ))

theorem before_prime (hn : n ∈ hits H x i h) (hg : g ∈ H)
    (hq : q.Prime) (hd : q ∣ n+g) : trial i ≤ q := by
  have hh := coprime_primorial_iff.mp ((mem_hits.mp hn).2.1 g hg)
  exact prm_succ_le_of_prime hq (lt_of_not_ge (fun h => hh q hq h hd))

theorem member_pos (hn : n ∈ hits H x i h) (hg : g ∈ H) (hp : 2 < trial i) :
    0 < n+g := by
  by_contra! hz
  have he := before_prime hn hg Nat.prime_two (show 2 ∣ n+g by simp [Nat.eq_zero_of_le_zero hz])
  omega

end
end TupleTransfer.Lower.Collision
