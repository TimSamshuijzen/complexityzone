import PowerRange.PhaseBlocks

/-! Restore the sharp hyperbolic boundary k ≤ N/m. A translated
boundary of width H involves at most 2R/Z multipliers at any k. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing

variable {N J j H D R : ℕ} {K T Z : ℝ} {S : Finset ℕ}
namespace BlockData
variable (a : BlockData N J j R D H S K T Z)
include a

lemma overlap (k h : ℕ) (hh : h ≤ H) :
    (↑(#(S.filter fun m : ℕ => N/m < k ∧ k ≤ N/m+h)) : ℝ) ≤ 2*R/Z := by
  let C := S.filter fun m : ℕ => N/m < k ∧ k ≤ N/m+h
  have hz : 0 < Z := by linarith [a.split]
  change (#C:ℝ) ≤ _
  rcases C.eq_empty_or_nonempty with hc|hc
  · rw [hc,card_empty,Nat.cast_zero];positivity
  let n := C.min' hc
  let m := C.max' hc
  have hn : n ∈ C := min'_mem _ _
  have hm : m ∈ C := max'_mem _ _
  have hnm : n ≤ m := min'_le C m hm
  obtain ⟨hnS,hnk,_⟩ := mem_filter.mp hn
  obtain ⟨hmS,_,hmk⟩ := mem_filter.mp hm
  obtain ⟨hn₀,hnR⟩ := mem_Ioc.mp (a.rows n hnS).1
  have hmR := (mem_Ioc.mp (a.rows m hmS).1).2
  have hn' : N < k*n := (Nat.div_lt_iff_lt_mul hn₀).mp hnk
  have hm' : k*m ≤ N + H*R := calc
    _ ≤ (N/m+h)*m := Nat.mul_le_mul_right m hmk
    _ ≤ _ := by rw [add_mul];exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.mul_le_mul hh hmR)
  have he : k*(m-n) ≤ H*R := by rw [Nat.mul_sub];omega
  have hk : K ≤ k := by
    apply (mul_le_mul_iff_left₀ (hz.trans_le a.low)).mp
    rw [a.mul]
    exact_mod_cast hn'.le.trans (Nat.mul_le_mul_left k hnR)
  have hkp : 0 < K := by linarith [a.scale]
  have hw : (↑(m-n):ℝ)*Z ≤ R := by
    apply (mul_le_mul_iff_right₀ hkp).mp
    calc
      _ ≤ (k:ℝ)*(↑(m-n):ℝ)*Z := by rw [← mul_assoc];gcongr
      _ ≤ (H:ℝ)*R*Z := mul_le_mul_of_nonneg_right (by exact_mod_cast he) hz.le
      _ ≤ _ := by rw [mul_right_comm];gcongr;exact a.width
  have hc' := card_le_card (show C ⊆ Icc n m from fun i hi =>
    mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩)
  rw [Nat.card_Icc,show m+1-n = m-n+1 by omega] at hc'
  refine (Nat.cast_le.mpr hc').trans ?_
  rw [le_div_iff₀ hz,Nat.cast_add,Nat.cast_one]
  linarith only [a.low,hw]

lemma boundary (w : ℕ × ℕ → ℂ) (h : ℕ) (hh : h ≤ H) :
    ∑ k ∈ Ioc 0 D, ‖∑ m ∈ S, if N/m < k ∧ k ≤ N/m+h then
      packet N J j w m k else 0‖^2 ≤
        (∑ m ∈ S, mass J w m) * (1600*N/Z) := by
  have hz : 0 < Z := by linarith [a.split]
  refine le_trans (b:=∑ k ∈ Ioc 0 D, 2*R/Z * ∑ m ∈ S, ‖packet N J j w m k‖^2) ?_ ?_
  · refine sum_le_sum fun k _ => ?_
    let C := S.filter fun m : ℕ => N/m < k ∧ k ≤ N/m+h
    rw [← sum_filter]
    have he := cauchy C (fun _ => 1) (fun m => packet N J j w m k)
    simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
    exact he.trans (mul_le_mul (a.overlap k h hh) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (by positivity) (by positivity))
  rw [← mul_sum,sum_comm]
  have he (m) (hm : m ∈ S) := (sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc le_rfl (by omega : D ≤ D+H+H)) (fun _ _ _ => sq_nonneg _)).trans
      (a.packet_bound w hm)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum he) (by positivity : 0 ≤ 2*R/Z)).trans_eq ?_
  rw [← sum_mul,← a.mul];ring

omit a in
/-- A common phase rotation recovers each original frequency at
the index k + H - h. Only the upper endpoint changes. -/
lemma translate (w : ℕ × ℕ → ℂ) (h : ℕ) (hh : h ≤ H) :
    ∑ k ∈ Ioc 0 D, ‖∑ m ∈ S, if k ≤ N/m+h then packet N J j w m k else 0‖^2 ≤
     ∑ k ∈ Ioc 0 (D+H), ‖∑ m ∈ S, if k ≤ N/m+H then
      packet N J j (fun x => w x / phase (point N j x) H) m (h+k) else 0‖^2 := by
  let u := fun x => w x / phase (point N j x) H
  let f (z : ℕ) := ‖∑ m ∈ S, if z ≤ H+(N/m+h) then packet N J j u m z else 0‖^2
  have he := shift_sum f (fun _ => sq_nonneg _) D H hh
  have hl (k m : ℕ) : H+k ≤ H+(N/m+h) ↔ k ≤ N/m+h := by omega
  have hr (k m : ℕ) : h+k ≤ H+(N/m+h) ↔ k ≤ N/m+H := by omega
  simpa only [f,u,packet,hl,hr,unshift] using he

/-- Dual bound with the exact cutoff and arbitrary complex weights. -/
theorem sharp (w : ℕ × ℕ → ℂ) :
    ∑ k ∈ Ioc 0 D, ‖∑ m ∈ S, if k ≤ N/m then packet N J j w m k else 0‖^2 ≤
      (∑ m ∈ S, mass J w m) * (1000000*N/Z) := by
  let u := fun x => w x / phase (point N j x) H
  let E (h : ℕ) := ∑ k ∈ Ioc 0 D, ‖∑ m ∈ S,
    if k ≤ N/m+h then packet N J j w m k else 0‖^2
  let M := ∑ m ∈ S, mass J w m
  have he : ∑ h ∈ Ioc 0 H, E h ≤ M * (2*(26000*H*N/Z)) := by
    refine (sum_le_sum fun h hh =>
      translate (S:=S) (j:=j) (N:=N) (J:=J) (D:=D) w h (mem_Ioc.mp hh).2).trans ?_
    simpa only [mass,u,norm_div,phase_norm,div_one,M] using a.averaged u
  have hd (h) (hh : h ∈ Ioc 0 H) : E 0 ≤ 2*E h + 2*(M * (1600*N/Z)) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (a.boundary w h (mem_Ioc.mp hh).2) (by norm_num : (0:ℝ) ≤ 2)))
    unfold E
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have id : (∑ m ∈ S, if k ≤ N/m+0 then packet N J j w m k else 0) =
        (∑ m ∈ S, if k ≤ N/m+h then packet N J j w m k else 0) -
        (∑ m ∈ S, if N/m < k ∧ k ≤ N/m+h then packet N J j w m k else 0) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun m _ => by split_ifs <;> first | omega | simp
    rw [id]
    have aux (b c : ℂ) : ‖b-c‖^2 ≤ 2*‖b‖^2+2*‖c‖^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le b c) 2).trans
        (by nlinarith [sq_nonneg (‖b‖-‖c‖)])
    exact aux _ _
  have hs := sum_le_sum hd
  rw [sum_const,sum_add_distrib,← mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,
    nsmul_eq_mul,nsmul_eq_mul] at hs
  have hz : 0 < Z := by linarith [a.split]
  have hp : (0:ℝ) < H := by
    by_contra! h
    nlinarith [a.large,a.scale]
  have hm : 0 ≤ M := sum_nonneg fun m _ => mass_pos _ _ _
  change E 0 ≤ M * _
  apply (mul_le_mul_iff_right₀ hp).mp
  have hb : 0 ≤ M*H*N/Z := by positivity
  simp only [div_eq_mul_inv] at he hs hb ⊢
  linarith only [hs,he,hb]
end BlockData

end RootBands
end TupleTransfer.MeanSquare
