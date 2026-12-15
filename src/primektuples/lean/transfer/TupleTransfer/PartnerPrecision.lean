import TupleTransfer.SiftedWindows
import TupleTransfer.ReplacementCount

/-!
# Uniform errors for the two partner counts

The spacing costs use the density at an earlier fixed depth w.
Common factors cost only a constant times (x+1)/u, even when the
test uses a much larger buffer B.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

open scoped Classical

structure Accurate (H : Finset ℕ) (x u y : ℕ) (B E : ℝ) : Prop where
  nn : 0 ≤ E
  small : ∀ i ∈ stages u y, ∀ h ∈ H,
    (trial i:ℝ) * (front H x i h B).card ≤ E
  same : ∀ i ∈ stages u y, ∀ h ∈ H, ∀ n ∈ hits H x i h,
    (trial i:ℝ) * (hits H x i h).card ≤ (trial i:ℝ) * (partners H x i h n B).card + E
  mixed : ∀ i ∈ stages u y, ∀ h ∈ H, ∀ n ∈ hits H x i h,
    alive H x i ≤ (replacements H x i n B).card + E

def localError (H : Finset ℕ) (x u w : ℕ) (B : ℝ) :=
  5 * B * rho H (prm w) + (4 * legendreTerms H w + overhead H x u) * (((x:ℝ)+1)/u)

theorem short_hit_bound (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hw : w ≤ Depth.cutoff u) (hB : 1 ≤ B)
    {S : Finset ℕ} (hs : S ⊆ hits H x i h) (hx : S ⊆ shortWindow n B) :
    (trial i:ℝ) * S.card ≤
      5 * B * rho H (prm w) + 4 * (((x:ℝ)+1)/u) * legendreTerms H w := by
  have hw' := hw.trans (mem_Ico.mp hi).1
  have hc : (trial i).Coprime (primorial (prm w)) := by
    rw [(prm_succ_prime i).coprime_iff_not_dvd,prime_dvd_primorial_iff (prm_succ_prime i)]
    exact not_le.mpr (prm_strictMono (Nat.lt_succ_of_le hw'))
  have hh := short_sieve (n := n) (p := trial i) (h := h) (S := S) (H := H) hw' hB
    (fun _ hm => (mem_hits.mp (hs hm)).2)
    (fun m hm => by
      have hh := hx hm
      simp only [shortWindow,mem_union,mem_range,mem_Icc] at hh
      omega) (prm_pos _) hc
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (buffer_prime s hi hu le_rfl) (by norm_num)) (Nat.cast_nonneg _)) _)

theorem local_accuracy (s : Segment H x u y K) (hu : 2 ≤ u) (hw : w ≤ Depth.cutoff u)
    (hB : 1 ≤ B) : Accurate H x u y B (localError H x u w B) := by
  let A := ((x:ℝ)+1)/u
  have hu' : 0 < u := by omega
  have ha : 0 ≤ A := by unfold A; positivity
  let W := 5 * B * rho H (prm w) + 4 * A * legendreTerms H w
  have he : localError H x u w B = W + overhead H x u * A := by
    unfold localError W A
    ring
  have hf : 2 * (H.card:ℝ)^2 * factorLimit x u * A ≤ overhead H x u * A :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) ha
  have hg := mul_nonneg (overhead_nn H x hu) ha
  rw [he]
  constructor
  · have := rho_nonneg H (prm w)
    exact add_nonneg (by unfold W; positivity) hg
  · intro i hi h _
    refine le_trans (short_hit_bound (n := 0) s hi hu hw hB (filter_subset _ _) ?_)
      (le_add_of_nonneg_right hg)
    exact fun m hm => mem_union_left _ (mem_range.mpr (Nat.lt_succ.mpr (mem_filter.mp hm).2))
  · intro i hi h hh n hn
    let V := hits H x i h ∩ shortWindow n B
    have hc : hits H x i h ⊆ partners H x i h n B ∪ (V ∪ entangled H x i h n) := by
      intro m hm
      by_cases hv : m ∈ shortWindow n B
      · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hm,hv⟩))
      by_cases hq : independent H (trial i) h n m
      · simp only [shortWindow,mem_union,mem_range,mem_Icc] at hv
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,by omega⟩,by omega,hq⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hm,hq⟩))
    have hr := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hc).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
    push_cast at hr
    have hs : (trial i:ℝ) * V.card ≤ W :=
      short_hit_bound s hi hu hw hB inter_subset_left inter_subset_right
    have ht := (shared_bound s hi hu le_rfl hh hn).trans hf
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (trial i)),hs,ht]
  · intro i hi h _ n hn
    let V := sifted H (prm i) x ∩ shortWindow n B
    have hv : (V.card:ℝ) ≤ W := by
      have hv := short_sieve (H := H) (p := 1) (h := 0) (n := n) (S := V)
        (hw.trans (mem_Ico.mp hi).1) hB
        (fun m hm => ⟨(mem_filter.mp (mem_inter.mp hm).1).2,one_dvd _⟩)
        (fun m hm => by
          have hh := (mem_inter.mp hm).2
          simp only [shortWindow,mem_union,mem_range,mem_Icc] at hh
          omega) one_pos (Nat.coprime_one_left _)
      rw [Nat.cast_one,one_mul] at hv
      have ha' : 1 ≤ A := (show (1:ℝ) ≤ trial i by exact_mod_cast (prm_pos _)).trans
        (buffer_prime s hi hu le_rfl)
      exact hv.trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha' (by norm_num)) (Nat.cast_nonneg _)) _)
    have hc : sifted H (prm i) x ⊆ replacements H x i n B ∪ (V ∪ forbidden H x n) := by
      intro m hm
      by_cases hw : m ∈ shortWindow n B
      · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hm,hw⟩))
      by_cases hc : coprimeTuples H n m
      · simp only [shortWindow,mem_union,mem_range,mem_Icc] at hw
        exact mem_union_left _ (mem_filter.mpr ⟨hm,by omega,by omega,hc⟩)
      unfold coprimeTuples at hc
      push_neg at hc
      obtain ⟨g,hg,t,ht,hd⟩ := hc
      obtain ⟨q,hq,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hd
      exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr
        ⟨q,Nat.mem_primeFactors.mpr ⟨hq,h₁,(member_pos hn hg (hu.trans_lt (s.primes hi).1)).ne'⟩,
        mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨(mem_filter.mp hm).1,h₂⟩⟩⟩⟩))
    have hr := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hc).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
    push_cast at hr
    have ha' : 1 ≤ A := (show (1:ℝ) ≤ trial i by exact_mod_cast (prm_pos _)).trans
      (buffer_prime s hi hu le_rfl)
    exact hr.trans (add_le_add_left (add_le_add hv ((forbidden_count s hi hu le_rfl ha' hn).trans hf)) _)

end
end TupleTransfer.Lower.Collision
