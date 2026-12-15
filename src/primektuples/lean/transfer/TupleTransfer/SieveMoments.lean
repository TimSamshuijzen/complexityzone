import TupleTransfer.FirstHits

/-!
# Ordered intersections on a fixed set of starts

A start is tested against every prime of the band, even after its
first failure. Count a prime only once. Products of the indicators
compute intersections on the original sifted set.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

variable {J : Finset ℕ} {f : ℕ → ℝ}

def obstructions (H : Finset ℕ) (u y n : ℕ) :=
  (stages u y).filter (fun i => ∃ h ∈ H, trial i ∣ n+h)

theorem no_obstruction (hn : n ∈ sifted H u x) :
    obstructions H u y n = ∅ ↔ n ∈ sifted H y x := by
  obtain ⟨hl,hu⟩ := mem_filter.mp hn
  constructor
  · intro he
    refine mem_filter.mpr ⟨hl,fun h hh => coprime_primorial_iff.mpr fun p hp hy hd => ?_⟩
    by_cases hpu : p ≤ u
    · exact coprime_primorial_iff.mp (hu h hh) p hp hpu hd
    obtain ⟨i,rfl⟩ := exists_prm_eq hp
    have hi : Depth.cutoff u ≤ i := by
      rcases Depth.cutoff_le u with hv|hv
      · exact Nat.le_of_lt_succ (prm_strictMono.lt_iff_lt.mp (hv.trans_lt (lt_of_not_ge hpu)))
      omega
    have hj : i < Depth.cutoff y :=
      Nat.lt_of_succ_lt_succ (prm_strictMono.lt_iff_lt.mp (hy.trans_lt (Depth.cutoff_spec y)))
    have hm : i ∈ obstructions H u y n :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hj⟩,h,hh,hd⟩
    simp [he] at hm
  intro hy
  ext i
  refine ⟨fun hi => False.elim ?_,fun hi => by simp at hi⟩
  obtain ⟨hi,h,hh,hd⟩ := mem_filter.mp hi
  have hj := (mem_Ico.mp hi).2
  rcases Depth.cutoff_le y with hv|hv
  · exact coprime_primorial_iff.mp ((mem_filter.mp hy).2 h hh) _ (prm_succ_prime i)
      ((prm_strictMono.monotone hj).trans hv) hd
  omega

/-- Ordered r-tuples of pairwise distinct trials, weighted multiplicatively. -/
def distinctMass (f : ℕ → ℝ) : ℕ → Finset ℕ → ℝ
  | 0, _ => 1
  | r+1, J => ∑ i ∈ J, f i * distinctMass f r (J.erase i)

def hitIndicator (D : Finset ℕ) (i : ℕ) : ℝ := if i ∈ D then 1 else 0

theorem distinct_indicators {D : Finset ℕ} (hD : D ⊆ J) (r : ℕ) :
    distinctMass (hitIndicator D) r J = (D.card.descFactorial r:ℝ) := by
  suffices hh : ∀ S : Finset ℕ, distinctMass (hitIndicator D) r S =
      ((S.filter (· ∈ D)).card.descFactorial r:ℝ) by
    rw [hh,show J.filter (· ∈ D) = D by ext i; simp [and_iff_right_of_imp (hD (a := i))]]
  induction r with
  | zero => simp [distinctMass]
  | succ r ih =>
    intro S
    let A := S.filter (· ∈ D)
    rw [distinctMass]
    simp only [hitIndicator,ite_mul,one_mul,zero_mul,← sum_filter]
    change (∑ i ∈ A, distinctMass (hitIndicator D) r (S.erase i)) =
      (A.card.descFactorial (r+1):ℝ)
    have he (i : ℕ) (hi : i ∈ A) :
        distinctMass (hitIndicator D) r (S.erase i) =
          ((A.card-1).descFactorial r:ℝ) := by
      rw [ih,show (S.erase i).filter (· ∈ D) = A.erase i by
        ext j; simp [A,and_assoc],card_erase_of_mem hi]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    cases ha : A.card with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one,Nat.succ_descFactorial_succ,Nat.cast_mul]

def hitMoment (H : Finset ℕ) (x u y r : ℕ) :=
  ∑ n ∈ sifted H u x, ((obstructions H u y n).card.descFactorial r:ℝ)

theorem moment_intersections (H : Finset ℕ) (x u y r : ℕ) :
    hitMoment H x u y r = ∑ n ∈ sifted H u x,
      distinctMass (hitIndicator (obstructions H u y n)) r (stages u y) :=
  sum_congr rfl fun _ _ => (distinct_indicators (filter_subset _ _) _).symm

end
end TupleTransfer.Lower.Collision
