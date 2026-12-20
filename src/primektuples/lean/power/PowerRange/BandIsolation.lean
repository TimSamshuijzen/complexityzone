import PowerRange.BandVaughan

/-! A narrower test for small denominators leaves a tail in the model.
At most one squarefree product can be large anywhere on the band. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing
set_option linter.unusedSectionVars false
variable [Fact RootBound]

variable {N J j i : ℕ} {L G P : ℝ} {s t : Finset ℕ}

/-- G controls the logarithms in Vaughan's bound. L remains the scale
of the original prime model and of the real-band transfer. -/
structure Plan (N : ℕ) (L G P : ℝ) : Prop where
  pos : 0 < N
  big : 10^10 ≤ G
  logs : log N + 1 ≤ G
  lower : 4*G ≤ L
  upper : L ≤ G^2
  slack : 4096*L ≤ G^2
  contains : G^12 ≤ L^16
  slow : (log (G^12) + 1)^4 ≤ G
  growth : G^220 ≤ √N
  height : P*G^6 = √N

lemma Plan.one (a : Plan N L G P) : 1 ≤ G := by linarith [a.big]
lemma Plan.g (a : Plan N L G P) : 0 < G := zero_lt_one.trans_le a.one
lemma Plan.l (a : Plan N L G P) : 1 ≤ L := by linarith [a.lower,a.one]
lemma Plan.n (a : Plan N L G P) : 1 ≤ √(N:ℝ) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast a.pos)
lemma Plan.p (a : Plan N L G P) : 0 < P := by
  have := a.g
  exact (mul_pos_iff_of_pos_right (show 0 < G^6 by positivity)).mp
    (by rw [a.height];linarith [a.n])
lemma Plan.small (a : Plan N L G P) : P ≤ √N :=
  (le_mul_of_one_le_right a.p.le (one_le_pow₀ a.one)).trans_eq a.height
lemma Plan.top (a : Plan N L G P) : P ≤ N :=
  a.small.trans (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast a.pos)))
lemma Plan.power (a : Plan N L G P) {k : ℕ} (hk : k ≤ 220) :
    G^k ≤ √N := (pow_le_pow_right₀ a.one hk).trans a.growth

lemma Plan.modulus (a : Plan N L G P) (hs : s ∈ family (radius L)) : (D s:ℝ) ≤ G^32 := by
  have hh := (Nat.cast_le.mpr (mem_family.mp hs).2).trans (radius_le L)
  exact hh.trans ((pow_le_pow_left₀ (zero_le_one.trans a.l) a.upper 16).trans_eq
    (by rw [← pow_mul]))

def peak (N J j : ℕ) (G : ℝ) (s : Finset ℕ) :=
  ∃ i ∈ range J, √(N:ℝ)*G^70 < ‖ft (term s) N (freq (N+1) (j+i))‖

private lemma peak_close (a : Plan N L G P) (hs : s ∈ family (radius L))
    {α : ℝ} (hb : √(N:ℝ)*G^70 < ‖ft (term s) N α‖) :
    ‖((α*D s:ℝ) : UnitAddCircle)‖ ≤ P/N := by
  have hg := a.g
  have hn := a.pos
  have hp := a.p
  by_contra! h
  have hx : 2*(P/N) ≤ ‖phase α (D s) - 1‖ := by
    rw [phase,e_step]
    linarith [two_mul_norm_unitAddCircle_le_abs_sin (α*D s),
      norm_nonneg ((α*D s:ℝ):UnitAddCircle)]
  have he := (mul_le_mul_of_nonneg_right hx (norm_nonneg (ft (term s) N α))).trans
    (period_ft (term_per s) (mem_family.mp hs).1.bound N α)
  have he' := (mul_lt_mul_of_pos_left hb (show 0 < 2*(P/N) by positivity)).trans_le he
  have ht : 2*(P/N)*(√(N:ℝ)*G^70) = 2*G^64 := by
    calc
      _ = 2*((P*G^6)*√N/N)*G^64 := by ring
      _ = _ := by rw [a.height,Real.mul_self_sqrt (by positivity),div_self (by positivity)];ring
  linarith only [he',ht,a.modulus hs,pow_le_pow_right₀ a.one (by decide : 32 ≤ 64)]

private lemma subset_of_peaks (a : Plan N L G P) (h : Far N J j G P)
    (hs : s ∈ family (radius L)) (ht : t ∈ family (radius L))
    (hu : peak N J j G s) (hv : peak N J j G t) : s ⊆ t := by
  obtain ⟨u,hu,hu'⟩ := hu
  obtain ⟨v,hv,hv'⟩ := hv
  have hg := a.g
  have hn := a.pos
  have hp := a.p
  have he := peak_close a ht hv'
  rw [UnitAddCircle.norm_eq] at he
  let z := round (freq (N+1) (j+v)*D t)
  have ht' := (mem_family.mp ht).1
  have hd : (1:ℝ) ≤ D t := by exact_mod_cast ht'.pos
  have hd' := zero_lt_one.trans_le hd
  let r := (z:ℝ)/D t
  have ha : |freq (N+1) (j+v) - r| ≤ P/N := by
    unfold r
    rw [← mul_div_cancel_right₀ (freq (N+1) (j+v)) hd'.ne',← sub_div,abs_div,abs_of_pos hd']
    exact (div_le_self (abs_nonneg _) hd).trans he
  have hj := (le_mul_of_one_le_left (Nat.cast_nonneg J) (one_le_pow₀ a.one)).trans h.width
  have hdist : |freq (N+1) (j+u) - r| ≤ 2*(P/N) := by
    rw [two_mul]
    refine (abs_sub_le _ (freq (N+1) (j+v)) _).trans (add_le_add ?_ ha)
    rw [grid_dist]
    have hh := (gap_le hu hv).trans hj
    unfold offset at hh
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (Nat.cast_le.mpr (Nat.le_succ N))
  by_contra hno
  have hs' := (mem_family.mp hs).1
  have hbound (n) : ‖ft (term s) n r‖ ≤ 4*G^64 := by
    refine (term_rational hs' ht'.pos (by rw [ht'.factors];exact hno) z n).trans ?_
    have hh := mul_le_mul (a.modulus ht) (a.modulus hs) (by positivity) (by positivity)
    rw [← pow_add,show 32+32 = 64 by decide] at hh
    linarith only [hh]
  have he' := ft_abel (N:=N) (β:=freq (N+1) (j+u)-r) (by positivity : 0 ≤ 4*G^64)
    (fun n _ => hbound n)
  rw [add_sub_cancel] at he'
  apply hu'.not_ge
  refine he'.trans ?_
  calc
    _ ≤ 4*G^64 + N*(8*(2*(P/N))*(4*G^64)) := by gcongr
    _ = 4*G^64 + 64*P*G^64 := by field_simp;ring
    _ ≤ 68*√(N:ℝ)*G^64 := by
      linarith only [mul_le_mul_of_nonneg_right a.n (show 0 ≤ G^64 by positivity),
        mul_le_mul_of_nonneg_right a.small (show 0 ≤ G^64 by positivity)]
    _ ≤ √(N:ℝ)*G^70 := by
      have hh : 68 ≤ G^6 := le_trans (by linarith [a.big] : 68 ≤ G) (le_self_pow₀ a.one (by decide))
      linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ √(N:ℝ)*G^64 by positivity)]

private lemma variance_cube (hs : Good s) :
    (D s:ℝ)^2 * main s 0 ^ 3 ≤ (if 2 ∈ s then 4 else 1) * (if 3 ∈ s then 2 else 1) := by
  induction s using Finset.induction_on with
  | empty => simp [D,main]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht := ih (hs.sub (subset_insert p s))
    rw [show D (insert p s) = p * D s from prod_insert hn,
      show main (insert p s) 0 = u p 0 * main s 0 from prod_insert hn,Nat.cast_mul,mul_pow,mul_pow,
      mul_mul_mul_comm]
    by_cases he : p = 2
    · subst p
      simp only [if_neg hn] at ht
      norm_num [u,localWeight]
      split_ifs at ht ⊢ <;> linarith
    by_cases he' : p = 3
    · subst p
      simp only [if_neg hn] at ht
      norm_num [u,localWeight]
      split_ifs at ht ⊢ <;> linarith
    have hu : (p:ℝ)^2 * u p 0 ^ 3 ≤ 1 := by
      have h : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p from by have := hp.two_le; omega)
      have hd : 0 < (p:ℝ)-1 := by linarith
      simp only [u,localWeight,dvd_zero,if_true,neg_neg]
      field_simp
      have hy : 0 ≤ (p:ℝ) - 4 := by linarith
      have aux (y : ℝ) (hy : 0 ≤ y) : (y+4)^2 ≤ (y+3)^3 := by
        apply sub_nonneg.mp
        ring_nf
        positivity
      linarith only [aux _ hy]
    simp only [mem_insert,Ne.symm he,Ne.symm he',false_or]
    have hm : 0 ≤ main s 0 := by
      rw [← term_variance (hs.sub (subset_insert p s))]
      positivity
    exact (mul_le_of_le_one_left (by positivity) hu).trans ht

private lemma peak_energy (a : Plan N L G P) (ht : s ∈ family (radius L))
    (hd : splitAt G < D s) : energy N (term s) ≤ 4*((N:ℝ)/G^8) := by
  have hs := (mem_family.mp ht).1
  have hg := a.g
  have h1 : G^12 ≤ (D s:ℝ) := le_of_lt (Nat.lt_of_floor_lt hd)
  have h3 : (D s:ℝ) ≤ N/G^8 := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (a.modulus ht) (by positivity)).trans ?_
    rw [← pow_add]
    exact (a.power (by decide)).trans (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast a.pos)))
  have hm : main s 0 ≤ 2/G^8 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
    rw [mul_pow,← pow_mul,mul_comm]
    have hn : 0 ≤ main s 0 := by rw [← term_variance hs];positivity
    have hu : G^(8*3) ≤ (D s:ℝ)^2 :=
      (pow_le_pow_right₀ a.one (by decide : 8*3 ≤ 12*2)).trans
        (by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) h1 2)
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ((variance_cube hs).trans ?_)
    split_ifs <;> norm_num
  have hf : Per (D s) (fun n => term s n ^ 2) :=
    fun _ _ he => congrArg (· ^ 2) (term_per s he)
  have hb (n) : |term s n ^ 2| ≤ 1 := by
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hs.bound n) 2
  have he := (abs_le.mp (period_error hs.pos hf hb N)).2
  rw [term_variance hs] at he
  rw [energy,sum_one]
  simp only [div_eq_mul_inv] at hm h3 ⊢
  linarith only [he,h3,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)]

/-- Even when J is nearly a square root, there is only one possible
exceptional term. Its product exceeds the smaller Vaughan cutoff. -/
theorem single (a : Plan N L G P) (h : Far N J j G P) :
    ∃ B : ℕ → ℂ, Energy J B ≤ 8*(N:ℝ)^2/G^8 ∧
      ∀ i ∈ range J, ‖ft (model (radius L)) N (freq (N+1) (j+i)) - B i‖ ≤ √(N:ℝ)*G^102 := by
  have hg := a.g
  have hn := a.pos
  have small (S : Finset (Finset ℕ)) (hs : S ⊆ family (radius L))
      (hs' : ∀ s ∈ S, ¬ peak N J j G s) (i) (hi : i ∈ range J) :
      ‖∑ s ∈ S, ft (term s) N (freq (N+1) (j+i))‖ ≤ √(N:ℝ)*G^102 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => √(N:ℝ)*G^70)
      (fun s ht => le_of_not_gt fun hh => hs' s ht ⟨i,hi,hh⟩)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have hc : (#S:ℝ) ≤ G^32 := by
      have hh := (Nat.cast_le.mpr ((card_le_card hs).trans (card_family _))).trans (radius_le L)
      exact hh.trans ((pow_le_pow_left₀ (zero_le_one.trans a.l) a.upper 16).trans_eq
        (by rw [← pow_mul]))
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ √(N:ℝ)*G^70)).trans_eq (by ring)
  by_cases he : ∃ t ∈ family (radius L), peak N J j G t
  · obtain ⟨t,ht,ht'⟩ := he
    have hu (s) (hs : s ∈ (family (radius L)).erase t) : ¬peak N J j G s := by
      obtain ⟨hne,hs⟩ := mem_erase.mp hs
      exact fun hv => hne (Subset.antisymm (subset_of_peaks a h hs ht hv ht')
        (subset_of_peaks a h ht hs ht' hv))
    refine ⟨fun i => ft (term t) N (freq (N+1) (j+i)),?_,?_⟩
    · obtain ⟨i,hi,hb⟩ := ht'
      obtain ⟨htg,_⟩ := mem_family.mp ht
      have hh : splitAt G < D t :=
        lt_of_not_ge fun hd => (h.distant hi htg.pos hd).not_ge (peak_close a ht hb)
      have hc : J ≤ N := by exact_mod_cast h.cap
      have hf := peak_energy a ht hh
      have hm : (↑(N+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show N+1 ≤ 2*N by omega)
      exact (localEnergy_le (term t) j (Nat.lt_succ_self N) (hc.trans (Nat.le_succ N))).trans
        ((mul_le_mul hm hf (by unfold energy;positivity) (by positivity)).trans_eq (by ring))
    intro i hi
    rw [model_transform,← sum_erase_eq_sub ht]
    exact small _ (erase_subset _ _) hu i hi
  refine ⟨fun _ => 0,by simp [Energy];positivity,?_⟩
  intro i hi
  rw [model_transform,sub_zero]
  exact small _ (Subset.refl _) (fun s hs hh => he ⟨s,hs,hh⟩) i hi

theorem far_energy (a : Plan N L G P) (h : Far N J j G P) :
    localEnergy (N+1) N J j (residual L) ≤ (N:ℝ)^2/(4*L^4) := by
  let α := fun i => freq (N+1) (j+i)
  have hg := a.g
  have hn := a.pos
  have hl := zero_lt_one.trans_le a.l
  obtain ⟨B,hb,he⟩ := single a h
  let f := fun i => ft (fun n => Λ n) N (α i)
  let d := fun i => ft (residual L) N (α i) - f i + B i
  have hv (i) (hi : i ∈ range J) : ‖d i‖ ≤ 4*√(N:ℝ)*G^102 := by
    have hh := (powers_error hn (α i)).trans
      (show 2*√(N:ℝ)*log N ≤ 2*√(N:ℝ)*G^102 from mul_le_mul_of_nonneg_left
        (le_trans (by linarith [a.logs] : log N ≤ G) (le_self_pow₀ a.one (by decide))) (by positivity))
    have hr : d i = (ft weight N (α i) - f i) - (ft (model (radius L)) N (α i) - B i) := by
      unfold d residual;rw [ft_sub];abel
    rw [hr]
    refine (norm_sub_le _ _).trans ?_
    have he' : ‖ft (model (radius L)) N (α i) - B i‖ ≤ √(N:ℝ)*G^102 := he i hi
    unfold f
    linarith only [hh,he',show 0 ≤ √(N:ℝ)*G^102 by positivity]
  have hd : Energy J d ≤ 16*(N:ℝ)^2/G^8 := by
    refine (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hv i hi) 2)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_pow,mul_pow,sq_sqrt (by positivity)]
    have hj := ((le_mul_of_one_le_left (Nat.cast_nonneg J) (one_le_pow₀ a.one)).trans
      h.width).trans a.small
    have hh := (mul_le_mul hj (a.power (k:=212) (by decide)) (by positivity)
      (by positivity)).trans_eq (Real.mul_self_sqrt (by positivity))
    field_simp
    nlinarith only [hh]
  have hb' : Energy J (fun i => -B i) ≤ 8*(N:ℝ)^2/G^8 := by simpa [Energy] using hb
  have hh : Energy J f ≤ 10^11*(N:ℝ)^2/G^8 := mangoldt h a.slow
  refine Eq.trans_le ?_ ((combine (combine hd hh) hb').trans ?_)
  · change Energy J (fun i => ft (residual L) N (α i)) = _
    exact congrArg (Energy J) (funext fun i => by dsimp [d];abel)
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg (N:ℝ))
    (by positivity) (show 4*L^4 ≤ 4*(G^2/4096)^4 by gcongr;linarith [a.slack]))
  field_simp
  norm_num

end RootBands
end TupleTransfer.MeanSquare
