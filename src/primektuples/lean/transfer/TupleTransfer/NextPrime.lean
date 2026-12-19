import TupleTransfer.ManyGaps

/-!
# Counting gaps between consecutive primes

A start with no successor less than H away occupies H consecutive places.
The intervals belonging to different such starts are disjoint. Every
other odd prime up to x begins a consecutive pair with gap below H.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
noncomputable section

/-- For d > 0, the smaller odd prime of each consecutive pair up to x at distance d. -/
def nextStarts (x d : ℕ) :=
  (odds x).filter fun p => p+d ∈ odds x ∧ ∀ n ∈ Ioo p (p+d), ¬ n.Prime

private def isolated (x H : ℕ) :=
  (odds x).filter fun p => ∀ n ∈ Ioo p (p+H), n ∉ odds x

variable {x H p q d : ℕ}

private theorem odd_spec (hp : p ∈ odds x) : p ≤ x ∧ p.Prime ∧ Odd p := by
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  obtain ⟨hu,hh⟩ := Nat.mem_primesBelow.mp hp
  exact ⟨by omega,hh,hh.odd_of_ne_two hne⟩

theorem next_le (x d : ℕ) : (nextStarts x d).card ≤ tupleCount {0,d} x := by
  apply card_le_card
  intro p hp
  obtain ⟨hp,hq,_⟩ := mem_filter.mp hp
  obtain ⟨hu,hp,_⟩ := odd_spec hp
  have hq' := (odd_spec hq).2.1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [hp,hq']⟩

private theorem isolated_bound (x H : ℕ) : (isolated x H).card * H ≤ x+H := by
  have h : ((isolated x H) ×ˢ range H).card ≤ (range (x+H)).card := by
    refine card_le_card_of_injOn (fun a => a.1 + a.2) ?_ ?_
    · rintro ⟨p,i⟩ hi
      obtain ⟨hp,hi⟩ := mem_product.mp hi
      have := (odd_spec (mem_filter.mp hp).1).1
      rw [mem_range] at hi ⊢
      dsimp at *
      omega
    · rintro ⟨p,i⟩ hi ⟨q,j⟩ hj he
      obtain ⟨hp,hi⟩ := mem_product.mp hi
      obtain ⟨hq,hj⟩ := mem_product.mp hj
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨hq,hq'⟩ := mem_filter.mp hq
      rw [mem_range] at hi hj
      dsimp at *
      rcases lt_trichotomy p q with ht|rfl|ht
      · exact False.elim (hp' q (mem_Ioo.mpr ⟨ht,by omega⟩) hq)
      · exact Prod.ext rfl (show i = j by omega)
      · exact False.elim (hq' p (mem_Ioo.mpr ⟨ht,by omega⟩) hp)
  simpa only [card_product,card_range] using h

private theorem covered (x H : ℕ) :
    odds x ⊆ isolated x H ∪ (allowed 0 H).biUnion (nextStarts x) := by
  intro p hp
  by_cases hn : ∀ n ∈ Ioo p (p+H), n ∉ odds x
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,hn⟩)
  push_neg at hn
  obtain ⟨n,hn,ho⟩ := hn
  let S := Ioo p (p+H) ∩ odds x
  have hs : S.Nonempty := ⟨n,mem_inter.mpr ⟨hn,ho⟩⟩
  let q := S.min' hs
  obtain ⟨hI,hq⟩ := mem_inter.mp (min'_mem S hs)
  have ht : p < q ∧ q < p+H := mem_Ioo.mp hI
  have hp' := (odd_spec hp).2.2
  obtain ⟨hu,_,hq'⟩ := odd_spec (show q ∈ odds x from hq)
  have he : Even (q-p) := by
    rw [Nat.even_sub ht.1.le]
    simp [Nat.not_even_iff_odd.mpr hp',Nat.not_even_iff_odd.mpr hq']
  apply mem_union_right
  refine mem_biUnion.mpr ⟨q-p,?_,?_⟩
  · simp [allowed,gap,he,show q-p < H by omega,show 0 < q-p by omega]
  rw [nextStarts,mem_filter,Nat.add_sub_of_le ht.1.le]
  refine ⟨hp,hq,?_⟩
  intro r hr hr'
  have hrp := (odd_spec hp).2.1.two_le
  obtain ⟨hpr,hrq⟩ := mem_Ioo.mp hr
  have hro : r ∈ odds x := mem_erase.mpr ⟨by omega,
    Nat.mem_primesBelow.mpr ⟨by omega,hr'⟩⟩
  exact not_le_of_gt hrq (min'_le S r (mem_inter.mpr
    ⟨mem_Ioo.mpr ⟨hpr,hrq.trans ht.2⟩,hro⟩))

def nextTotal (x H : ℕ) := ∑ d ∈ allowed 0 H, (nextStarts x d).card

/-- The extra H accounts for the right endpoint, including the final prime. -/
theorem next_finite (x H : ℕ) :
    (odds x).card * H ≤ x+H + nextTotal x H * H := by
  have hh : (odds x).card ≤ (isolated x H).card + nextTotal x H :=
    (card_le_card (covered x H)).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have hs := Nat.mul_le_mul_right H hh
  rw [add_mul] at hs
  exact hs.trans (Nat.add_le_add_right (isolated_bound x H) _)

theorem next_lower {w : ℕ → ℕ} {a b : ℝ} (hw : Window w a) (hb : b < a-a^2) :
    ∀ᶠ x : ℕ in atTop, b * w x < (nextTotal x (w x):ℝ) * scale 2 x := by
  have hs := hw.short.const_add 1
  rw [add_zero] at hs
  have ht := (odd_pnt.mul hw.diagonal).sub (hs.mul (hw.diagonal.pow 2))
  rw [one_mul,one_mul] at ht
  filter_upwards [ht.eventually_const_lt hb,hw.positive,eventually_gt_atTop 0]
    with x ht hp hx
  let H := w x
  have hH : (0:ℝ) < H := Nat.cast_pos.mpr hp
  have hx' : (0:ℝ) < x := Nat.cast_pos.mpr hx
  have hf : ((odds x).card:ℝ)*H ≤ x+H + (nextTotal x H:ℝ)*H := by
    exact_mod_cast next_finite x H
  have hu := mul_le_mul_of_nonneg_right hf (sq_nonneg (log x))
  have he : b < ((odds x).card:ℝ)*log x/x*(log x/H) - (1+H/x)*(log x/H)^2 := ht
  rw [show ((odds x).card:ℝ)*log x/x*(log x/H) - (1+H/x)*(log x/H)^2 =
    (((odds x).card:ℝ)*H-(x+H))*log x^2/(x*H^2:ℝ) by field_simp; ring,
    lt_div_iff₀ (by positivity)] at he
  change b * H < (nextTotal x H:ℝ) * (log x ^ 2/x)
  rw [← mul_div_assoc,lt_div_iff₀ hx']
  apply lt_of_mul_lt_mul_left _ hH.le
  linarith only [hu,he]

end
end TupleTransfer.ShortGaps
