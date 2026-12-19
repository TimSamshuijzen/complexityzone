import MeanSquare.Spacing
import MeanSquare.Isolate

/-! Vaughan's estimate with a scale adapted to the grid point.
The square of the bound is summable with only a harmonic loss. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Spacing
variable {N M J j c : ℕ} {P L D₀ : ℝ}

lemma harmonic_offset (hc : c ∈ range J) :
    ∑ i ∈ range J, (offset i c)⁻¹ ≤ 2*(1+log J) := by
  have aux (s : Finset ℕ) (u : ℕ → ℕ) (hu : Set.InjOn u (s : Set ℕ))
      (hs : ∀ i ∈ s, u i ∈ Icc 1 J) (he : ∀ i ∈ s, offset i c = u i) :
      ∑ i ∈ s, (offset i c)⁻¹ ≤ 1+log J := by
    have hh := harmonic_le_one_add_log J
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => (i:ℝ)⁻¹)
      (show s.image u ⊆ Icc 1 J from image_subset_iff.mpr hs) (fun i _ _ => by positivity)
    rw [sum_image hu] at h
    exact (sum_congr rfl fun i hi => congrArg (·⁻¹ : ℝ → ℝ) (he i hi)).trans_le (h.trans hh)
  have hc' := mem_range.mp hc
  rw [← sum_filter_add_sum_filter_not (range J) (· ≤ c),two_mul]
  apply add_le_add
  · refine aux _ (fun i => c-i+1) ?_ ?_ ?_
    · intro a ha b hb hab
      dsimp only at hab
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · simp;omega
    intro i hi
    have h := (mem_filter.mp hi).2
    rw [offset,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
      Nat.cast_add,Nat.cast_one,Nat.cast_sub h,add_comm]
  refine aux _ (fun i => i-c+1) ?_ ?_ ?_
  · intro a ha b hb hab
    dsimp only at hab
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  · simp;omega
  intro i hi
  have h := (lt_of_not_ge (mem_filter.mp hi).2).le
  rw [offset,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
    Nat.cast_add,Nat.cast_one,Nat.cast_sub h,add_comm]

lemma model_off (hN : 0 < N) (hp : L^64 ≤ P) (hl : 1 ≤ L)
    (ho : ∀ r, ¬near M N J j (L^16) P r) {i : ℕ} (hi : i ∈ range J) :
    ‖ft (model (radius L)) N (freq M (j+i))‖ ≤ N/√P := by
  let α := freq M (j+i)
  have hL := zero_lt_one.trans_le hl
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have ht (s) (hs : s ∈ family (radius L)) :
      ‖ft (term s) N α‖ ≤ L^16*(N/P) := by
    obtain ⟨hg,hd⟩ := mem_family.mp hs
    have hle := (Nat.cast_le.mpr hd).trans (radius_le L)
    have hq : (1:ℝ) ≤ D s := by exact_mod_cast hg.pos
    have hpos : (0:ℝ) < D s := by linarith
    have hb : P/N < ‖((α*D s:ℝ) : UnitAddCircle)‖ := by
      rw [UnitAddCircle.norm_eq]
      by_contra! h
      let z := round (α*D s)
      let r := (z:ℚ)/D s
      have hd' : r.den ≤ D s := by
        apply Nat.le_of_dvd hg.pos
        have h := Rat.den_dvd z (D s)
        rw [Rat.divInt_eq_div] at h
        change ((z:ℚ)/D s).den ∣ D s
        push_cast at h
        exact_mod_cast h
      refine ho r ⟨(Nat.cast_le.mpr hd').trans hle,i,hi,?_⟩
      change |α - (r:ℝ)| ≤ _
      have he : α - (r:ℝ) = (α*D s-z)/D s := by unfold r;push_cast;field_simp
      rw [he,abs_div,abs_of_pos hpos]
      exact (div_le_self (abs_nonneg _) hq).trans h
    have hu := two_mul_norm_unitAddCircle_le_abs_sin (α*D s)
    have hx : 2*(P/N) ≤ ‖phase α (D s) - 1‖ := by
      rw [phase,e_step]
      linarith [norm_nonneg ((α*D s:ℝ):UnitAddCircle)]
    have he := (mul_le_mul_of_nonneg_right hx (norm_nonneg (ft (term s) N α))).trans
      (period_ft (term_per s) hg.bound N α)
    apply (mul_le_mul_iff_right₀ (show 0 < 2*(P/N) by positivity)).mp
    rw [show 2*(P/N)*(L^16*(N/P)) = 2*L^16 by field_simp]
    linarith only [he,hle]
  rw [model_transform]
  refine (norm_sum_le _ _).trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hu : (#(family (radius L)):ℝ) ≤ L^16 :=
    (Nat.cast_le.mpr (card_family _)).trans (radius_le _)
  have hv : L^32 ≤ √P := (le_sqrt (by positivity) (by positivity)).mpr (by rwa [← pow_mul])
  calc
    _ ≤ L^16*(L^16*(N/P)) := by gcongr
    _ = L^32*(N/P) := by ring
    _ ≤ √P*(N/P) := by gcongr
    _ = N/√P := by field_simp;rw [Real.sq_sqrt hP.le]

lemma weight_point (hN : 0 < N) (hg : 1 ≤ log N) (hp : 1 ≤ P) (hs : 3*P^3 < N)
    (hd : 0 < D₀) (hu : D₀ ≤ P) {α : ℝ} {r : ℚ}
    (ha : |α-r| ≤ 1/(r.den:ℝ)^2) (hq : D₀ ≤ r.den) (hr : (r.den:ℝ) ≤ N/D₀) :
    ‖ft weight N α‖ ≤ 3999*(N/√D₀)*(log N)^4 := by
  have hc : Int.gcd r.num r.den = 1 := by simpa [Int.gcd] using r.reduced
  rw [Rat.cast_def] at ha
  have hv := norm_sum_vonMangoldt_fourierChar_le hN r.den_pos hc ha
  have hw : ‖ft (fun n => Λ n) N α‖ ≤
      80*((N:ℝ)/√(r.den:ℝ) + (N:ℝ)^(4/5:ℝ) + √((N:ℝ)*r.den))*(log N+1)^4 := by
    rw [ft,← sum_one (fun i => (Λ i : ℂ)*phase α i) N]
    rw [← Icc_succ_left_eq_Ioc] at hv
    exact hv
  have h3 : P^3 ≤ N := by linarith [show 0 ≤ P^3 by positivity]
  have hPN := (le_self_pow₀ hp (by decide : 3 ≠ 0)).trans h3
  have h1 : (N:ℝ)/√(r.den:ℝ) ≤ N/√D₀ := by gcongr
  have h2 : (N:ℝ)^(4/5:ℝ) ≤ N/√D₀ := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ (n:=10) (by decide) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
      show (4/5:ℝ)*(↑(10:ℕ)) = ↑(8:ℕ) by norm_num,Real.rpow_natCast,
      show (√D₀)^10 = D₀^5 by rw [show 10 = 2*5 by decide,pow_mul,Real.sq_sqrt hd.le]]
    have he : D₀^5 ≤ (N:ℝ)^2 := by
      apply (pow_le_pow_left₀ hd.le hu 5).trans
      exact (pow_le_pow_right₀ hp (by decide : 5 ≤ 3*2)).trans
        (by rw [pow_mul];gcongr)
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)^8)).trans_eq (by ring)
  have h4 : √((N:ℝ)*r.den) ≤ N/√D₀ := by
    rw [Real.sqrt_le_left (by positivity),div_pow,Real.sq_sqrt hd.le]
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)).trans_eq (by ring)
  have h5 : √(N:ℝ) ≤ N/√D₀ := by
    rw [Real.sqrt_le_left (by positivity),div_pow,Real.sq_sqrt hd.le,le_div_iff₀ hd,sq]
    gcongr
    exact hu.trans hPN
  have hw' : ‖ft (fun n => Λ n) N α‖ ≤ 80*(N/√D₀ + N/√D₀ + N/√D₀)*(2*log N)^4 :=
    hw.trans (by gcongr;linarith)
  have hb : 2*√(N:ℝ)*log N ≤ 2*(N/√D₀)*(log N)^4 :=
    mul_le_mul (by gcongr) (le_self_pow₀ hg (by decide)) (by linarith) (by positivity)
  have ht := norm_le_norm_sub_add (ft weight N α) (ft (fun n => Λ n) N α)
  linarith only [hw',ht,(powers_error hN α).trans hb,show 0 ≤ N/√D₀*(log N)^4 by positivity]

end Spacing

end TupleTransfer.MeanSquare
