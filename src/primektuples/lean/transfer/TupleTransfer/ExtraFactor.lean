import TupleTransfer.FirstHits

/-!
# Remove the factor responsible for the first hit

A second shared factor forces another congruence. Even when that
factor is the trial prime itself the spacing improves, to p².
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

def reduced (p h n g : ℕ) := if g = h then (n+g)/p else n+g

def independent (H : Finset ℕ) (p h n m : ℕ) : Prop :=
  ∀ g ∈ H, ∀ t ∈ H, (reduced p h n g).Coprime (reduced p h m t)

theorem reduced_dvd (g : ℕ) (hd : p ∣ n+h) : reduced p h n g ∣ n+g := by
  rw [reduced]
  split
  · rename_i he
    subst g
    exact Nat.div_dvd_of_dvd hd
  exact dvd_refl _

theorem reduced_pos (hn : n ∈ hits H x i h) (hg : g ∈ H) (hp : 2 < trial i) :
    0 < reduced (trial i) h n g := by
  rw [reduced]
  split
  · rename_i he
    subst g
    exact Nat.div_pos (Nat.le_of_dvd (member_pos hn hg hp) (mem_hits.mp hn).2.2)
      (prm_pos _)
  exact member_pos hn hg hp

theorem same_class {a b d c : ℕ} (ha : d ∣ a+c) (hb : d ∣ b+c) :
    a ≡ b [MOD d] :=
  Nat.ModEq.add_right_cancel' c (ha.modEq_zero_nat.trans hb.zero_modEq_nat)

theorem extra_class (hw : width H < trial i) (hh : h ∈ H) (hg : g ∈ H)
    (hn : n ∈ hits H x i h) (hm : m ∈ hits H x i h) (hq : q.Prime)
    (ha : q ∣ reduced (trial i) h n g) (hb : q ∣ reduced (trial i) h m g) :
    n ≡ m [MOD trial i * q] := by
  have hn' := (mem_hits.mp hn).2.2
  have hm' := (mem_hits.mp hm).2.2
  by_cases he : g = h
  · subst g
    simp only [reduced,if_true] at ha hb
    exact same_class ((Nat.dvd_div_iff_mul_dvd hn').mp ha)
      ((Nat.dvd_div_iff_mul_dvd hm').mp hb)
  simp only [reduced,if_neg he] at ha hb
  have hd : trial i ≠ q := by
    rintro rfl
    have hg' : n ∈ hits H x i g := mem_filter.mpr ⟨(mem_filter.mp hn).1,ha⟩
    exact disjoint_left.mp (hits_disjoint hw x hg hh he) hg' hn
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.coprime_primes (prm_succ_prime i) hq).mpr hd)).mp
      ⟨same_class hn' hm',same_class ha hb⟩

theorem spaced_count {s : Finset ℕ} {a : ℕ} (ha : 0 < a)
    (h : ∀ n ∈ s, n ≤ x) (he : ∀ n ∈ s, ∀ m ∈ s, n ≡ m [MOD a]) :
    (s.card : ℝ) ≤ (x:ℝ)/a + 1 := by
  have ht : s.card ≤ x/a + 1 := by
    rw [← card_range (x/a+1)]
    apply card_le_card_of_injOn (fun n => n/a)
    · exact fun n hn => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h n hn)))
    intro n hn m hm hh
    change n/a = m/a at hh
    have hv : n%a = m%a := he n hn m hm
    have hu := Nat.mod_add_div n a
    rwa [hh,hv,Nat.mod_add_div,eq_comm] at hu
  refine le_trans (Nat.cast_le.mpr ht) ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_right ((le_div_iff₀ (Nat.cast_pos.mpr ha)).mpr
    (by exact_mod_cast Nat.div_mul_le_self x a)) _

end
end TupleTransfer.Lower.Collision
