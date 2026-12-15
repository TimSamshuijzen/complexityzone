import BitstringSieve.Legendre

/-!
# Short intervals of a fixed residue class

Apply Legendre's estimate at a fixed earlier depth. The bound is
uniform in the location of the interval and the later trial prime.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem class_window {S : Finset ℕ} (hw : w ≤ i)
    (hs : ∀ m ∈ S, a ≤ m ∧ m < a+l ∧ Candidate (primorial (prm i)) H m ∧ p ∣ m+h)
    (hp : 0 < p) (hc : p.Coprime (primorial (prm w))) :
    (p:ℝ) * S.card ≤ l * rho H (prm w) + 2 * p * legendreTerms H w := by
  let c := -(h : ZMod p)
  let A (b : ℕ) := (range b).filter (fun m : ℕ =>
    (m : ZMod p) = c ∧ Candidate (primorial (prm w)) H m)
  have he : Disjoint (A a) S := by
    refine disjoint_left.mpr fun m hm hn => ?_
    exact not_lt.mpr (hs m hn).1 (mem_range.mp (mem_filter.mp hm).1)
  have ht : A a ∪ S ⊆ A (a+l) := by
    intro m hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨hl,hg⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le (Nat.le_add_right _ _)),hg⟩
    obtain ⟨_,hl,hg,hd⟩ := hs m hm
    refine mem_filter.mpr ⟨mem_range.mpr hl,eq_neg_of_add_eq_zero_left ?_,?_⟩
    · rw [← Nat.cast_add,ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact hd
    exact fun g h' => coprime_primorial_iff.mpr fun r hr hv =>
      coprime_primorial_iff.mp (hg g h') r hr (hv.trans (prm_strictMono.monotone hw))
  have hu := card_le_card ht
  rw [card_union_of_disjoint he] at hu
  have hd : (classCount H w p c a : ℝ) + S.card ≤ classCount H w p c (a+l) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hu
  have h₁ := (abs_le.mp (classCount_bound H w p hp hc c a)).1
  have h₂ := (abs_le.mp (classCount_bound H w p hp hc c (a+l))).2
  have hv : (S.card:ℝ) ≤ (l:ℝ)/p * rho H (prm w) + 2 * legendreTerms H w := by
    rw [Nat.cast_add,add_div,add_mul] at h₂
    linarith only [hd,h₁,h₂]
  have hr : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  refine (mul_le_mul_of_nonneg_left hv hr.le).trans_eq ?_
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hr.ne']
  ring

theorem short_sieve {S : Finset ℕ} (hw : w ≤ i) (hB : 1 ≤ B)
    (hs : ∀ m ∈ S, Candidate (primorial (prm i)) H m ∧ p ∣ m+h)
    (hx : ∀ m ∈ S, m ≤ ⌊B⌋₊ ∨ (n ≤ m + ⌊B⌋₊ ∧ m ≤ n + ⌊B⌋₊))
    (hp : 0 < p) (hc : p.Coprime (primorial (prm w))) :
    (p:ℝ) * S.card ≤ 5 * B * rho H (prm w) + 4 * p * legendreTerms H w := by
  let L := ⌊B⌋₊
  let U := S.filter fun m => m ≤ L
  let V := S.filter fun m => L < m
  have he : (S.card:ℝ) = U.card + (V.card:ℝ) := by
    have hu : S = U ∪ V := by
      ext m
      by_cases hm : m ≤ L
      · simp [U,V,hm,not_lt.mpr hm]
      simp [U,V,hm,lt_of_not_ge hm]
    have hd : Disjoint U V := by
      exact disjoint_left.mpr fun _ h₁ h₂ =>
        not_lt.mpr (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
    exact_mod_cast (congrArg Finset.card hu).trans (card_union_of_disjoint hd)
  have hu := class_window (p := p) (h := h) (S := U) (a := 0) (l := L+1) (H := H) hw
    (fun m hm => ⟨Nat.zero_le _,by simpa using Nat.lt_succ.mpr (mem_filter.mp hm).2,
      hs m (mem_filter.mp hm).1⟩) hp hc
  have hv := class_window (p := p) (h := h) (S := V) (a := n-L) (l := 2*L+1) (H := H) hw
    (fun m hm => by
      have hh := hx m (mem_filter.mp hm).1
      have ht : L < m := (mem_filter.mp hm).2
      unfold L at *
      exact ⟨by omega,by omega,hs m (mem_filter.mp hm).1⟩) hp hc
  push_cast at hu hv
  have hl : 3*(L:ℝ)+2 ≤ 5*B := by
    unfold L
    linarith [Nat.floor_le (zero_le_one.trans hB)]
  rw [he]
  linarith only [hu,hv,mul_le_mul_of_nonneg_right hl (rho_nonneg H (prm w))]

end
end TupleTransfer.Lower.Collision
