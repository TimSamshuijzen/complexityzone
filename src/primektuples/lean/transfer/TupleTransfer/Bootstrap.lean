import TupleTransfer.PowerTail

/-!
# Closing a finite system of estimates

The grid at stage N can use every grid estimate at earlier stages and
the power bound through N. Conversely the power bound at N needs only
the grid at N-1. Thus a verified set of inequalities is sufficient.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {S δ C b d e : ℝ}

namespace Setup

variable {P : Setup H S δ C}

theorem bootstrap {State : ℕ → Prop} (hb : 1 < b) (he : 0 < e)
    (hδ : δ ≤ e * (b^H.card)^4) (hed : e ≤ d)
    (hcost : d * ((b/(b-1))^H.card)^4 ≤ 3*e)
    (hu : ∀ i, State i → P.Bound i 1 (b-1) d)
    (hl : ∀ i, State i → P.Bound i (-1) (b-1) d)
    (step : ∀ m, P.N ≤ m → (∀ i, P.N ≤ i → i < m → State i) →
      P.Through m 1 b e → P.Through m (-1) b e → State m) :
    ∀ n ≥ P.N, State n ∧ P.Tail n b (e * (b^H.card)^4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have Ht (i : ℕ) (hi : P.N ≤ i) (hin : i ≤ n) :
        P.Tail i b (e * (b^H.card)^4) := by
      by_cases h : i = P.N
      · rw [h]; exact tail_base hδ
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨hg,ht⟩ := ih i hin (by omega)
        exact tail_step (by omega) hb he hed hcost (hu i hg) (hl i hg) ht
    have hpos : 0 ≤ b := by linarith
    exact ⟨step n hn (fun i hi hi' => (ih i hi' hi).1)
      (fun i hi hi' => tail_bound hpos (Or.inl rfl) he.le (Ht i hi hi'))
      (fun i hi hi' => tail_bound hpos (Or.inr rfl) he.le (Ht i hi hi')),Ht n hn le_rfl⟩

end Setup

end
end TupleTransfer.Lower
