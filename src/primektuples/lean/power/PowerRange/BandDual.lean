import PowerRange.PhaseEndpoints

/-! Duality for the sharply truncated progressions. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing

variable {ι : Type*}

theorem dual (s : Finset ι) (t : Finset ℕ) (v : ι → ℕ → ℂ)
    (B : ℝ) (bound : ∀ w : ι → ℂ,
      ∑ k ∈ t, ‖∑ x ∈ s, w x * v x k‖^2 ≤ (∑ x ∈ s, ‖w x‖^2) * B)
    (b : ℕ → ℂ) (hB : 0 ≤ B) :
    ∑ x ∈ s, ‖∑ k ∈ t, b k * v x k‖^2 ≤ (∑ k ∈ t, ‖b k‖^2) * B := by
  let u := fun x => ∑ k ∈ t, b k * v x k
  let w := fun x => conj (u x)
  let E := ∑ x ∈ s, ‖u x‖^2
  have he : (E:ℂ) = ∑ k ∈ t, b k * ∑ x ∈ s, w x * v x k := by
    unfold E
    rw [Complex.ofReal_sum]
    simp_rw [mul_sum]
    rw [sum_comm (s:=t)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    change (∑ k ∈ t, b k * v x k) * w x = _
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have hn : 0 ≤ E := by unfold E;positivity
  rcases hn.eq_or_lt with h0|hp
  · change E ≤ _
    rw [← h0];positivity
  have hu := bound w
  simp only [w,Complex.norm_conj] at hu
  change E ≤ _
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    E * E = ‖(E:ℂ)‖^2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,sq]
    _ ≤ _ := by
      rw [he]
      exact (cauchy t b (fun k => ∑ x ∈ s, w x * v x k)).trans
        ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by unfold E;ring))

variable {N J j R D : ℕ} {K G P Z : ℝ}

def inner (N j V : ℕ) (b : ℕ → ℝ) (x : ℕ × ℕ) :=
  ∑ k ∈ Ioc V (N/x.1), b k • phase (freq (N+1) (j+x.2)) (x.1*k)

lemma inner_bound (h : Far N J j G P) {S : Finset ℕ}
    (hz : 1 ≤ Z) (hz' : Z ≤ G^12) (hr : Z ≤ R) (hu : (R:ℝ) ≤ G^6*√N)
    (hs : ∀ n ∈ S, n ∈ Ioc 0 R ∧ R ≤ 2*n)
    (hk : K*(R:ℝ) = N) (hd : (D:ℝ) ≤ 2*K) (hc : ∀ n ∈ S, N/n ≤ D)
    (V : ℕ) (b : ℕ → ℝ) :
    ∑ x ∈ S ×ˢ range J, ‖inner N j V b x‖^2 ≤
      (∑ k ∈ Ioc 0 D, b k ^ 2) * (1000000*N/Z) := by
  let v (x : ℕ × ℕ) (k : ℕ) :=
    if k ∈ Ioc V (N/x.1) then phase (point N j x) k else (0:ℂ)
  have he (x) (hx : x ∈ S ×ˢ range J) :
      inner N j V b x = ∑ k ∈ Ioc 0 D, (b k : ℂ)*v x k := by
    have hh := hc x.1 (mem_product.mp hx).1
    simp only [v,mul_ite,mul_zero,← sum_filter]
    refine sum_congr (ext fun k => by simp only [mem_filter,mem_Ioc];omega) fun k _ => ?_
    simp only [point,Complex.real_smul,phase,Nat.cast_mul,mul_assoc]
  have hz0 := zero_lt_one.trans_le hz
  have hj : (1:ℝ) ≤ J := by exact_mod_cast h.band
  obtain ⟨T,ht,hj',ht',hcount⟩ := geometry h hz hz' hr hu hs hk
  let H := ⌊K/Z⌋₊
  have hk' : 1 ≤ K := by nlinarith
  have hw : Z ≤ K := by nlinarith [le_self_pow₀ hz (by decide : 2 ≠ 0)]
  have hw' : 1 ≤ K/Z := (one_le_div hz0).mpr hw
  have hH : (1:ℝ) ≤ H := by exact_mod_cast Nat.floor_pos.mpr hw'
  have hL : K ≤ 2*H*Z := (div_le_iff₀ hz0).mp
    (by linarith [show K/Z < H+1 from Nat.lt_floor_add_one _])
  have data : BlockData N J j R D H S K T Z :=
    ⟨h.band,hk',ht,hj',ht',hz,hr,hk,h.pos,hd,(le_div_iff₀ hz0).mp
      (Nat.floor_le (by linarith : 0 ≤ K/Z)),hL,hs,hc,hcount⟩
  have bound (w : ℕ × ℕ → ℂ) :
      ∑ k ∈ Ioc 0 D, ‖∑ x ∈ S ×ˢ range J, w x * v x k‖^2 ≤
        (∑ x ∈ S ×ˢ range J, ‖w x‖^2) * (1000000*N/Z) := by
    rw [sum_product (s:=S) (t:=range J)]
    refine le_trans ?_ (data.sharp w)
    refine sum_le_sum fun k hk => ?_
    rw [sum_product]
    by_cases hV : V < k
    · simp only [v,mem_Ioc,hV,true_and,mul_ite,mul_zero,← ite_sum_zero,packet]
      exact le_rfl
    simp [v,mem_Ioc,hV]
  rw [sum_congr rfl (fun x hx => congrArg (fun z : ℂ => ‖z‖^2) (he x hx))]
  have hh := dual _ _ _ _ bound (fun k => (b k : ℂ)) (by positivity)
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh

def bilinear (N j V : ℕ) (S : Finset ℕ) (a b : ℕ → ℝ) (i : ℕ) :=
  ∑ m ∈ S, a m • inner N j V b (m,i)

def Moment (N : ℕ) (G : ℝ) (b : ℕ → ℝ) :=
  ∀ D ≤ N, (∑ k ∈ Ioc 0 D, b k ^ 2) ≤ D*G

theorem block (h : Far N J j G P) {S : Finset ℕ}
    (hz : 1 ≤ Z) (hz' : Z ≤ G^12) (hr : Z ≤ R) (hu : (R:ℝ) ≤ G^6*√N)
    (hs : ∀ n ∈ S, n ∈ Ioc 0 R ∧ R ≤ 2*n)
    (V : ℕ) {a b : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ m ∈ S, a m ^ 2 ≤ R*A) (hb : Moment N B b) :
    ∑ i ∈ range J, ‖bilinear N j V S a b i‖^2 ≤ (A*B) * (2000000*(N:ℝ)^2/Z) := by
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have hl := h.positive
  have hz0 := zero_lt_one.trans_le hz
  have hr' : (0:ℝ) < R := lt_of_lt_of_le (by positivity) hr
  let K := (N:ℝ)/R
  let D := min N ⌊2*K⌋₊
  have hk : K*R = N := div_mul_cancel₀ _ hr'.ne'
  have hk' : 0 < K := by unfold K;positivity
  have hd : (D:ℝ) ≤ 2*K := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hc (n) (hn' : n ∈ S) : N/n ≤ D := by
    have ht := hs n hn'
    have hp : (0:ℝ) < n := by exact_mod_cast (mem_Ioc.mp ht.1).1
    refine le_min (Nat.div_le_self _ _) (Nat.le_floor (Nat.cast_div_le.trans ?_))
    rw [div_le_iff₀ hp,← hk]
    linarith only [mul_le_mul_of_nonneg_left (show (R:ℝ) ≤ 2*n by exact_mod_cast ht.2) hk'.le]
  have hv := inner_bound h hz hz' hr hu hs hk hd hc V b
  rw [sum_product,sum_comm] at hv
  have hu' : ∑ m ∈ S, ‖(a m : ℂ)‖^2 ≤ R*A := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using ha
  unfold bilinear
  simp only [Complex.real_smul]
  refine (sum_le_sum fun i _ => (cauchy S (fun m => (a m:ℂ))
    (fun m => inner N j V b (m,i))).trans
      (mul_le_mul_of_nonneg_right hu' (by positivity))).trans ?_
  rw [← mul_sum]
  have hh := (hb D (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  refine (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hh
    (by positivity))) (by positivity)).trans ?_
  exact le_of_eq (by rw [← hk];ring)

end RootBands
end TupleTransfer.MeanSquare
