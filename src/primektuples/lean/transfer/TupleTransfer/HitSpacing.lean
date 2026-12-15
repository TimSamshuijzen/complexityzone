import TupleTransfer.FactorCount

/-!
# Discard the initial interval and all nearby partners

Every hit in the same offset lies in a single progression of step p.
Only O(B/p) such points fit in an interval of length O(B) when B ≥ p.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

def front (H : Finset ℕ) (x i h : ℕ) (B : ℝ) :=
  (hits H x i h).filter (fun n => n ≤ ⌊B⌋₊)

def bulk (H : Finset ℕ) (x i h : ℕ) (B : ℝ) :=
  (hits H x i h).filter (fun n => ⌊B⌋₊ < n)

def near (H : Finset ℕ) (x i h n : ℕ) (B : ℝ) :=
  (hits H x i h).filter (fun m => n ≤ m + ⌊B⌋₊ ∧ m ≤ n + ⌊B⌋₊)

theorem split_hits (H : Finset ℕ) (x i h : ℕ) (B : ℝ) :
    ((front H x i h B).card:ℝ) + (bulk H x i h B).card = (hits H x i h).card := by
  have he : front H x i h B = hits H x i h \ bulk H x i h B := by
    ext n
    simp only [front,bulk,mem_filter,mem_sdiff,not_and,not_lt]
    tauto
  rw [he]
  exact_mod_cast card_sdiff_add_card_eq_card
    (show bulk H x i h B ⊆ hits H x i h from filter_subset _ _)

theorem front_bound (H : Finset ℕ) (x h : ℕ) (hp : (trial i:ℝ) ≤ B) :
    (trial i:ℝ) * (front H x i h B).card ≤ 2*B := by
  have he := spaced_count (s := front H x i h B) (x := ⌊B⌋₊) (a := trial i) (prm_pos _)
    (fun _ hn => (mem_filter.mp hn).2)
    (fun _ hn _ hm => same_class (mem_hits.mp (mem_filter.mp hn).1).2.2
      (mem_hits.mp (mem_filter.mp hm).1).2.2)
  have ht := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (trial i))
  rw [mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (prm_pos _).ne')] at ht
  linarith only [ht,hp,Nat.floor_le ((Nat.cast_nonneg _).trans hp)]

theorem near_bound (H : Finset ℕ) (x h n : ℕ) (hp : (trial i:ℝ) ≤ B) :
    (trial i:ℝ) * (near H x i h n B).card ≤ 3*B := by
  let S := near H x i h n B
  let f (m : ℕ) := m + ⌊B⌋₊ - n
  have hh (m : ℕ) (hm : m ∈ S) : f m + n = m + ⌊B⌋₊ :=
    Nat.sub_add_cancel (mem_filter.mp hm).2.1
  have hi : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb he
    have := hh a ha
    have := hh b hb
    omega
  have he := spaced_count (s := S.image f) (x := 2*⌊B⌋₊) (a := trial i) (prm_pos _)
  have hr : ∀ m ∈ S.image f, m ≤ 2*⌊B⌋₊ := by
    intro m hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    have := (mem_filter.mp ha).2.2
    unfold f
    omega
  have hc : ∀ a ∈ S.image f, ∀ b ∈ S.image f, a ≡ b [MOD trial i] := by
    intro z hz w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    apply Nat.ModEq.add_right_cancel' n
    rw [hh a ha,hh b hb]
    exact (same_class (mem_hits.mp (mem_filter.mp ha).1).2.2
      (mem_hits.mp (mem_filter.mp hb).1).2.2).add_right _
  have ht := mul_le_mul_of_nonneg_left (he hr hc) (Nat.cast_nonneg (trial i))
  rw [card_image_of_injOn hi,mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (prm_pos _).ne'),
    Nat.cast_mul,Nat.cast_ofNat] at ht
  change (trial i:ℝ) * S.card ≤ _
  linarith only [ht,hp,Nat.floor_le ((Nat.cast_nonneg _).trans hp)]

end
end TupleTransfer.Lower.Collision
