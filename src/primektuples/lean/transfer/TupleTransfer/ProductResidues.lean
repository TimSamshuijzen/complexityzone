import TupleTransfer.ProductClasses
import TupleTransfer.ConditionedTest

/-!
# Counting simultaneous hits by product residues

The CRT keeps all offset choices, including repeated offsets. We
count the resulting set of residues, so coincident offsets modulo a
small prime are counted only once.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def badAt (H : Finset ℕ) (p : ℕ) := H.image (fun h : ℕ => -(h : ZMod p))

def joinBad (H : Finset ℕ) (hc : Q.Coprime p) (D : Finset (ZMod Q)) :=
  (D ×ˢ badAt H p).image (ZMod.chineseRemainder hc).symm

theorem badAt_iff (hi : i ∈ stages u y) :
    (n : ZMod (trial i)) ∈ badAt H (trial i) ↔ i ∈ obstructions H u y n := by
  rw [obstructions,mem_filter,and_iff_right hi,← not_iff_not]
  simp only [not_exists,not_and,← forall_not_dvd_iff, badAt]

theorem joinBad_iff (hc : Q.Coprime (trial i)) (D : Finset (ZMod Q)) (hi : i ∈ stages u y) :
    (n : ZMod (Q * trial i)) ∈ joinBad H hc D ↔
      (n : ZMod Q) ∈ D ∧ i ∈ obstructions H u y n := by
  rw [← badAt_iff hi,joinBad,mem_image]
  constructor
  · rintro ⟨⟨c,s⟩,hd,he⟩
    obtain ⟨rfl,rfl⟩ := (natCast_eq_crt_symm_iff hc n c s).mp he.symm
    exact mem_product.mp hd
  · exact fun h => ⟨_,mem_product.mpr h,
      ((natCast_eq_crt_symm_iff hc n _ _).mpr ⟨rfl,rfl⟩).symm⟩

theorem joinBad_card (hc : Q.Coprime p) (hp : 0 < p) (D : Finset (ZMod Q)) :
    (joinBad H hc D).card = D.card * nu H p := by
  rw [joinBad,card_image_of_injective _ (ZMod.chineseRemainder hc).symm.injective,
    card_product,badAt,forbidden_card hp]

theorem class_partition (D : Finset (ZMod Q)) (hc : ∀ n, n ∈ S ↔
    n ∈ sifted H u x ∧ (n : ZMod Q) ∈ D) :
    (S.card:ℝ) = ∑ c ∈ D, (classCount H (Depth.cutoff u) Q c (x+1):ℝ) := by
  let T (c : ZMod Q) := (sifted H u x).filter (fun n : ℕ => (n : ZMod Q) = c)
  have he : S = D.biUnion T := by
    ext n
    rw [hc,mem_biUnion]
    exact ⟨fun h => ⟨_,h.2,mem_filter.mpr ⟨h.1,rfl⟩⟩,by
      rintro ⟨c,hc',hn⟩
      obtain ⟨hs,rfl⟩ := mem_filter.mp hn
      exact ⟨hs,hc'⟩⟩
  have hd : (D : Set (ZMod Q)).PairwiseDisjoint T := by
    intro c _ e _ hne
    exact disjoint_left.mpr fun _ h₁ h₂ =>
      hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  rw [he,card_biUnion hd,Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  simp only [classCount,cutoff_primorial,T,sifted,filter_filter,and_comm]

theorem count_classes (hb : residueBounds H x u Q d) (D : Finset (ZMod Q))
    (hc : ∀ n, n ∈ S ↔ n ∈ sifted H u x ∧ (n : ZMod Q) ∈ D) :
    (1-d) * expectedStarts H x u * D.card / Q ≤ S.card ∧
    (S.card:ℝ) ≤ (1+d) * expectedStarts H x u * D.card / Q := by
  rw [class_partition D hc]
  constructor
  · refine le_trans ?_ (sum_le_sum (s := D) fun c _ => (hb c).1)
    rw [sum_const,nsmul_eq_mul]; exact le_of_eq (by ring)
  · refine le_trans (sum_le_sum (s := D) fun c _ => (hb c).2) ?_
    rw [sum_const,nsmul_eq_mul]; exact le_of_eq (by ring)

theorem stage_coprime (hi : i ∈ stages u y) : (trial i).Coprime (primorial u) := by
  rw [← cutoff_primorial u,(prm_succ_prime i).coprime_iff_not_dvd,
    prime_dvd_primorial_iff (prm_succ_prime i)]
  exact not_le.mpr (prm_strictMono (Nat.lt_succ_of_le (mem_Ico.mp hi).1))

theorem trial_coprime (hj : j ≠ i) : (trial i).Coprime (trial j) := by
  apply (Nat.coprime_primes (prm_succ_prime i) (prm_succ_prime j)).mpr
  exact fun h => hj (Nat.succ.inj (prm_strictMono.injective h.symm))

def cell (H : Finset ℕ) (x u y i j : ℕ) :=
  twoHits (sifted H u x) (obstructions H u y) (obstructions H u y) i j

theorem double_upper (hb : residueBounds H x u (trial i * trial j) d)
    (hi : i ∈ stages u y) (hj : j ∈ stages u y) (hne : j ≠ i) :
    ((cell H x u y i j).card:ℝ) ≤ (1+d)*expectedStarts H x u*freq H i*freq H j := by
  have ht := (count_classes (S := cell H x u y i j) hb
    (joinBad H (trial_coprime hne) (badAt H (trial i))) (by
      intro n
      rw [cell,twoHits,mem_filter,joinBad_iff _ _ hj,badAt_iff hi])).2
  rw [joinBad_card _ (prm_succ_prime j).pos,badAt,forbidden_card (prm_succ_prime i).pos,
    Nat.cast_mul,Nat.cast_mul] at ht
  exact ht.trans_eq (by simp only [freq,trial,div_eq_mul_inv,mul_inv]; ring)

theorem triple_lower (hb : residueBounds H x u (trial i * trial j * trial k) d)
    (hi : i ∈ stages u y) (hj : j ∈ stages u y) (hne : j ≠ i)
    (hki : k ≠ i) (hkj : k ≠ j) (hk : k ∈ stages u y) :
    (1-d)*expectedStarts H x u*freq H i*freq H j*freq H k ≤
      (((cell H x u y i j).filter fun n => k ∈ obstructions H u y n).card:ℝ) := by
  have ht := (count_classes (S := (cell H x u y i j).filter fun n => k ∈ obstructions H u y n)
    hb (joinBad H (Nat.coprime_mul_iff_left.mpr ⟨trial_coprime hki,trial_coprime hkj⟩)
      (joinBad H (trial_coprime hne) (badAt H (trial i)))) (by
        intro n
        rw [cell,twoHits,mem_filter,mem_filter,joinBad_iff _ _ hk,joinBad_iff _ _ hj,badAt_iff hi,
          and_assoc])).1
  rw [joinBad_card _ (prm_succ_prime k).pos,joinBad_card _ (prm_succ_prime j).pos,
    badAt,forbidden_card (prm_succ_prime i).pos] at ht
  simp only [Nat.cast_mul] at ht
  exact le_trans (le_of_eq (by simp only [freq,trial,div_eq_mul_inv,mul_inv]; ring)) ht

end
end TupleTransfer.Lower.Collision
