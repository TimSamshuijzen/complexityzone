import MeanSquare.Resonance
import MeanSquare.LocalEnergy
import MeanSquare.TermEnergy

/-! Energy in a whole band is paid for only once at the resonant
modulus. All other terms are bounded before summing over the band. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {N M J j : ℕ} {K L : ℝ}

lemma model_transform (R N : ℕ) (α : ℝ) :
    ft (model R) N α = ∑ s ∈ family R, ft (term s) N α := by
  simp only [ft,model,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]

lemma residual_split (hl : 1 ≤ L) (hk : L ≤ K) (N : ℕ) (α : ℝ) :
    ft (residual L) N α = ft (residual K) N α +
      ∑ s ∈ family (radius K) \ family (radius L), ft (term s) N α := by
  have hr : radius L ≤ radius K := Nat.floor_mono (pow_le_pow_left₀ (by linarith) hk _)
  rw [sum_sdiff_eq_sub (sub_family hr)]
  unfold residual
  simp only [ft_sub,model_transform]
  abel

private lemma small_terms {S : Finset (Finset ℕ)} (hk : 2 ≤ K)
    (hs : S ⊆ family (radius K)) (hn : ∀ s ∈ S, ¬ Resonates M N J j K s) :
    ∀ i ∈ range J, ‖∑ s ∈ S, ft (term s) N (freq M (j+i))‖ ≤ N/K^16 := by
  intro i hi
  have hp : 0 < K := by linarith
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (N:ℝ)/K^32)
    (fun s ht => le_of_not_gt fun h => hn s ht ⟨i,hi,h⟩)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hu : (#S:ℝ) ≤ K^16 := (Nat.cast_le.mpr ((card_le_card hs).trans (card_family _))).trans
    (radius_le K)
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (N:ℝ)/K^32)).trans_eq (by field_simp)

/-- A single exceptional vector suffices for the entire band. -/
theorem isolate (hN : 0 < N) (hm : N < M) (hj : (J:ℝ) ≤ K^7)
    (hl : 1 ≤ L) (hk : 2 ≤ K) (hu : L ≤ K) (hn : K^132 ≤ N) (j : ℕ) :
    ∃ B : ℕ → ℂ, (∑ i ∈ range J, ‖B i‖^2) ≤ M * (4*((N:ℝ)/L^8)) ∧
      ∀ i ∈ range J, ‖ft (residual L) N (freq M (j+i)) - B i -
          ft (residual K) N (freq M (j+i))‖ ≤ N/K^16 := by
  let S := family (radius K) \ family (radius L)
  have hs : S ⊆ family (radius K) := sdiff_subset
  by_cases he : ∃ t ∈ S, Resonates M N J j K t
  · obtain ⟨t,ht,ht'⟩ := he
    have hg : ∀ s ∈ S.erase t, ¬ Resonates M N J j K s := by
      intro s ha hh
      obtain ⟨h1,h2⟩ := mem_erase.mp ha
      exact h1 (resonance_unique hN hm.le hj hk hn (hs h2) (hs ht) hh ht')
    refine ⟨fun i => ft (term t) N (freq M (j+i)),?_,?_⟩
    · obtain ⟨h1,h2⟩ := mem_family.mp (hs ht)
      have hd : radius L < D t := lt_of_not_ge fun h =>
        (mem_sdiff.mp ht).2 (mem_family.mpr ⟨h1,h⟩)
      have hJM : J ≤ M := by
        have hK : 1 ≤ K := by linarith
        have h3 := hj.trans ((pow_le_pow_right₀ hK (by decide : 7 ≤ 132)).trans hn)
        exact (Nat.cast_le.mp h3).trans hm.le
      exact (localEnergy_le (term t) j hm hJM).trans
        (mul_le_mul_of_nonneg_left (term_energy h1 hl hu hn hd h2) (Nat.cast_nonneg _))
    intro i hi
    dsimp only
    rw [residual_split hl hu,add_sub_assoc,add_sub_cancel_left]
    rw [← sum_erase_eq_sub ht]
    exact small_terms hk ((erase_subset _ _).trans hs) hg i hi
  refine ⟨fun _ => 0,by simp;positivity,?_⟩
  intro i hi
  rw [residual_split hl hu,sub_zero,add_sub_cancel_left]
  exact small_terms hk hs (fun t ht h => he ⟨t,ht,h⟩) i hi

theorem residual_local_energy (hN : 0 < N) (hm : N < M) (hj : (J:ℝ) ≤ K^7)
    (hl : 1 ≤ L) (hk : 2 ≤ K) (hu : L ≤ K) (hn : K^132 ≤ N)
    (hf : ∀ α, ‖ft (residual K) N α‖ ≤ 4000*((N:ℝ)/K^4)) (j : ℕ) :
    localEnergy M N J j (residual L) ≤
      8*M*((N:ℝ)/L^8) + 2*4001^2*(N:ℝ)^2/K := by
  obtain ⟨B,hb,he⟩ := isolate hN hm hj hl hk hu hn j
  have hp : 0 < K := by linarith
  have h1 : (N:ℝ)/K^16 ≤ N/K^4 := div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by linarith) (by decide))
  have hi (i) (hi : i ∈ range J) :
      ‖ft (residual L) N (freq M (j+i))‖^2 ≤
        2*‖B i‖^2 + 2*(4001*((N:ℝ)/K^4))^2 := by
    let a := ft (residual L) N (freq M (j+i))
    let c := ft (residual K) N (freq M (j+i))
    have ht : ‖a-B i‖ ≤ 4001*((N:ℝ)/K^4) := by
      have hh := (norm_le_norm_sub_add (a-B i) c).trans (add_le_add (he i hi) (hf _))
      linarith only [hh,h1]
    have hv := (norm_le_norm_sub_add a (B i)).trans (add_le_add ht le_rfl)
    exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
      (by nlinarith [sq_nonneg (4001*((N:ℝ)/K^4) - ‖B i‖)])
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left hb zero_le_two).trans_eq (by ring)) ?_
  exact (mul_le_mul_of_nonneg_right hj
    (show 0 ≤ 2*(4001*((N:ℝ)/K^4))^2 by positivity)).trans_eq (by field_simp)

end TupleTransfer.MeanSquare
