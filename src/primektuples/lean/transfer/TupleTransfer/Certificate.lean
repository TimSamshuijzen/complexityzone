import TupleTransfer.GridRule

/-!
# From integer certificates to uniform bounds in residue classes

Both rows and the junction with the power tail use nonnegative integer
inequalities. The certificates can be checked by kernel reduction.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {C : ℝ}

namespace Grid

variable {M D J E R j k : ℕ} {l u : ℕ → ℕ}

structure Certificate (k M D J E R : ℕ) (l u : ℕ → ℕ) : Prop where
  mp : 0 < M
  dp : 0 < D
  ep : 0 < E
  tall : 3*M ≤ J
  top : l J = E ∧ u J = E
  edge : l (J-M) ≤ R ∧ u (J-M) ≤ R ∧ E ≤ R
  power : R * (J^k)^4 ≤ 3 * E * ((J-M)^k)^4
  rows : ∀ j, 2*M ≤ j → j < J → validRow k M D l u j = true

theorem Certificate.proves (hc : Certificate H.card M D J E R l u)
    (P : Setup H (slack D) (1/D) C) :
    ∀ n ≥ P.N, State P M D J l u n := by
  have hm := hc.mp
  have hd := hc.dp
  have he := hc.ep
  have hj := hc.tall
  have hh := height_lt hm (by omega : 2*M ≤ J)
  have he' : (0:ℝ) < (E:ℝ)/D := by positivity
  have ht : (1:ℝ)/D ≤ (E:ℝ)/D * (height M J ^ H.card)^4 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast he : (1:ℝ) ≤ E) (by positivity)).trans
      (le_mul_of_one_le_right he'.le (one_le_pow₀ (one_le_pow₀ hh.le)))
  have hb : (E:ℝ)/D ≤ (R:ℝ)/D :=
    div_le_div_of_nonneg_right (by exact_mod_cast hc.edge.2.2) (by positivity)
  have hp : (R:ℝ)/D * ((height M J / (height M J - 1))^H.card)^4 ≤ 3 * ((E:ℝ)/D) := by
    have hg : 0 < J-M := by omega
    rw [height_sub hm (by omega),height,height,div_div_div_cancel_right₀ (by positivity : (M:ℝ) ≠ 0),
      div_pow,div_pow,div_mul_div_comm,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hr : (R:ℝ) * ((J:ℝ)^H.card)^4 ≤ 3 * E * ((↑(J-M):ℝ)^H.card)^4 := by
      exact_mod_cast hc.power
    linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) D)]
  suffices hh' : ∀ n ≥ P.N, State P M D J l u n ∧
      P.Tail n (height M J) ((E:ℝ)/D * (height M J ^ H.card)^4) from
    fun n hn => (hh' n hn).1
  apply Setup.bootstrap hh he' ht hb hp
  · intro i hi
    rw [height_sub hm (by omega)]
    exact Setup.Bound.weaken (hi (J-M) (by omega) (by omega)).1
      (div_le_div_of_nonneg_right (by exact_mod_cast hc.edge.2.1) (by positivity))
  · intro i hi
    rw [height_sub hm (by omega)]
    exact Setup.Bound.weaken (hi (J-M) (by omega) (by omega)).2
      (div_le_div_of_nonneg_right (by exact_mod_cast hc.edge.1) (by positivity))
  intro m hN ho hu hl j h₁ h₂
  have hx := run hm hd hc.rows ho (by rwa [hc.top.2]) (by rwa [hc.top.1]) j h₁ h₂
  exact ⟨hx.1 m hN le_rfl,hx.2 m hN le_rfl⟩

def check (p : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => check p start n && p (start+n)

theorem check_spec {p : ℕ → Bool} {start size : ℕ} (h : check p start size = true)
    (hl : start ≤ j) (hu : j < start + size) : p j = true := by
  induction size with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    by_cases hj : j = start+n
    · exact hj.symm ▸ h.2
    exact ih h.1 (by omega)

end Grid

end
end TupleTransfer.Lower
