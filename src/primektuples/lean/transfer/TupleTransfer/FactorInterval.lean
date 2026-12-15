import TupleTransfer.Cofactors

/-!
# An interval for the conditional total from partial factorization
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def found (H : Finset ℕ) (u y i j n : ℕ) :=
  (stages u y).filter (fun k => ∃ h ∈ H,
    trial k ∣ knownPart (trial i) (trial j) (n+h))

def capacity (H : Finset ℕ) (u i j n : ℕ) :=
  ∑ h ∈ H, Nat.log (u+1) (unseenPart (trial i) (trial j) (n+h))

theorem found_subset (hne : j ≠ i) (n : ℕ) :
    found H u y i j n ⊆ obstructions H u y n := by
  intro k hk
  obtain ⟨hl,h,hh,hd⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hl,h,hh,hd.trans (Dvd.intro _ (member_product (trial_coprime hne) _))⟩

theorem found_card (hu : 2 ≤ u) (hne : j ≠ i) (hn : n ∈ sifted H u x) (y : ℕ) :
    (obstructions H u y n).card ≤ (found H u y i j n).card + capacity H u i j n := by
  let T (h : ℕ) := partTrials u y (unseenPart (trial i) (trial j) (n+h))
  have hs : obstructions H u y n ⊆ found H u y i j n ∪ H.biUnion T := by
    intro k hk
    obtain ⟨hl,h,hh,hd⟩ := mem_filter.mp hk
    rw [← member_product (trial_coprime hne) (n+h)] at hd
    rcases (prm_succ_prime k).dvd_mul.mp hd with ha|hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,h,hh,ha⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨hl,hb⟩⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans (sum_le_sum fun h hh => part_limit hu hn hh
    (Dvd.intro_left _ (member_product (trial_coprime hne) _)))

theorem found_pair (hne : j ≠ i) (hn : n ∈ cell H x u y i j) :
    2 ≤ (found H u y i j n).card := by
  obtain ⟨hi,hj⟩ := (mem_filter.mp hn).2
  obtain ⟨hi,h,hh,hd⟩ := mem_filter.mp hi
  obtain ⟨hj,g,hg,he⟩ := mem_filter.mp hj
  have ha : i ∈ found H u y i j n := by
    refine mem_filter.mpr ⟨hi,h,hh,dvd_trans ?_ (picked_known (trial_coprime hne) _)⟩
    rw [picked,takePrime,if_pos hd]
    exact dvd_mul_right _ _
  have hb : j ∈ found H u y i j n := by
    refine mem_filter.mpr ⟨hj,g,hg,dvd_trans ?_ (picked_known (trial_coprime hne) _)⟩
    simp only [picked,takePrime,if_pos he]
    exact dvd_mul_left _ _
  have ht : ({i,j} : Finset ℕ) ⊆ found H u y i j n := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact ha
    · exact hb
  simpa [hne.symm] using card_le_card ht

theorem capacity_zero (hu : 2 ≤ u) (hne : j ≠ i) (hn : n ∈ sifted H u x)
    (ht : ∀ h ∈ H, n+h < picked (trial i) (trial j) (n+h) * (u+1)^3) :
    capacity H u i j n = 0 := by
  refine sum_eq_zero fun h hh => ?_
  rw [unseen_one (trial_coprime hne) hu hn hh (ht h hh),Nat.log_one_right]

def pending (H : Finset ℕ) (x u y i j : ℕ) :=
  ∑ n ∈ cell H x u y i j, (capacity H u i j n:ℝ)

theorem factor_interval (hu : 2 ≤ u) (hne : j ≠ i) (H : Finset ℕ) (x y : ℕ) :
    let C := cell H x u y i j
    let L := hitTotal C (found H u y i j)
    let M := hitTotal C (obstructions H u y)
    2*C.card ≤ L ∧ L ≤ M ∧ M ≤ L + pending H x u y i j := by
  intro C L M
  refine ⟨?_,sum_le_sum fun n _ => Nat.cast_le.mpr (card_le_card (found_subset hne n)),?_⟩
  · have hh := sum_le_sum (s := C) fun n hn =>
      (show (2:ℝ) ≤ (found H u y i j n).card by exact_mod_cast found_pair hne hn)
    rw [sum_const,nsmul_eq_mul,mul_comm] at hh
    exact hh
  · unfold M L hitTotal pending
    rw [← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    exact_mod_cast found_card hu hne (mem_filter.mp hn).1 y

end
end TupleTransfer.Lower.Collision
