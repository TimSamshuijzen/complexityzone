import MeanSquare.EndpointCancellation
import PowerRange.Crowding

/-! Local spacing for the product frequencies (j+i)m/(N+1).
A single approximation at the left endpoint controls the number of
nearby multipliers, including for very short frequency bands. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing

variable {N J j R i m n : ℕ} {K G T P Z : ℝ}

def point (N j : ℕ) (x : ℕ × ℕ) : ℝ := freq (N+1) (j+x.2) * x.1

lemma kernel_mul (_h : 0 ≤ K) (z : ℝ) :
    minInvDist K z * ‖(z : UnitAddCircle)‖ ≤ 1 := by
  by_cases hz : (z : UnitAddCircle) = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have ha := (le_div_iff₀ (by positivity)).mp (minInvDist_le_inv (H:=K) hz)
  linarith [mul_nonneg (minInvDist_nonneg _h z) hp.le]

lemma step (j : ℕ) (hk : 0 < K) (hj : 2*(J:ℝ) ≤ K)
    (hu : (n:ℝ)*K ≤ N+1) (hl : (N:ℝ)+1 ≤ 4*K*n)
    {c : ℕ} (hi : i ∈ range J) (hc : c ∈ range J) :
    |(i:ℝ)-c| ≤ 4*K*‖((point N j (n,i)-point N j (n,c) : ℝ) : UnitAddCircle)‖ ∧
    ‖((point N j (n,i)-point N j (n,c) : ℝ) : UnitAddCircle)‖ * K ≤ J := by
  have hg := gap_le hi hc
  unfold offset at hg
  have he : |point N j (n,i)-point N j (n,c)| =
      |(i:ℝ)-c| * n / ((N:ℝ)+1) := by
    simp only [point,← sub_mul,abs_mul,grid_dist,Nat.cast_add,Nat.cast_one,
      Nat.abs_cast,div_mul_eq_mul_div]
  have hb : |point N j (n,i)-point N j (n,c)| * K ≤ J := by
    rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    gcongr;linarith
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by
    rw [abs_one];apply (mul_le_mul_iff_left₀ hk).mp;linarith)]
  refine ⟨?_,hb⟩
  rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg ((i:ℝ)-c))]

lemma short_count {q : ℕ} (hL : 1 ≤ G) (hz : 1 ≤ Z) (hr : Z ≤ R) (ht : Z ≤ T)
    (hq : Z ≤ q) (hu : (q:ℝ)*Z ≤ 8*R*T) :
    (↑(R/q)+1:ℝ)*(5+2*q/T) ≤ 32*R/Z := by
  have hp := zero_lt_one.trans_le hL
  have hg := zero_lt_one.trans_le hz
  have hQ : 0 < (q:ℝ) := lt_of_lt_of_le (by positivity) hq
  have hT : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hd : (↑(R/q):ℝ)*q ≤ R := by exact_mod_cast Nat.div_mul_le_self R q
  have ha : (↑(R/q):ℝ)*Z ≤ R := le_trans (by gcongr) hd
  have hb : (↑(R/q):ℝ) * q * Z ≤ R*T := by gcongr
  have hc : Z * T ≤ R*T := by gcongr
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hT).mp
  rw [mul_right_comm _ (Z),mul_assoc _ (5+_),add_mul 5,div_mul_cancel₀ _ hT.ne']
  linarith only [mul_le_mul_of_nonneg_right ha hT.le,hc,hb,hu,show 0 ≤ R*T by positivity]

/-- Denominator-dependent arcs. In units of the grid spacing, their
half-width is P / q, matching Dirichlet's approximation error. -/
def hits (N J j : ℕ) (G P : ℝ) (r : ℚ) : Prop :=
  (r.den:ℝ) ≤ G^12 ∧ ∃ i ∈ range J, |freq (N+1) (j+i) - r| * r.den ≤ P/N

structure Far (N J j : ℕ) (G P : ℝ) : Prop where
  pos : 0 < N
  band : 0 < J
  big : 10^10 ≤ G
  logs : log N + 1 ≤ G
  size : G^64 ≤ P
  width : G^12*J ≤ P
  room : 8*(J:ℝ)*G^18 ≤ √N
  growth : G^220 ≤ √N
  top : P ≤ N
  away : ∀ r, ¬hits N J j G P r

lemma Far.one (h : Far N J j G P) : 1 ≤ G := by linarith [h.big]
lemma Far.positive (h : Far N J j G P) : 0 < G := zero_lt_one.trans_le h.one
lemma Far.cap (h : Far N J j G P) : (J:ℝ) ≤ N :=
  ((le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h.one)).trans h.width).trans h.top

/-- Widen the band for the count only. This ensures that the squared
kernel on all distant pairs can be summed even by a trivial count. -/
theorem geometry (h : Far N J j G P) {S : Finset ℕ}
    (hz : 1 ≤ Z) (hz' : Z ≤ G^12) (hr : Z ≤ R) (hu : (R:ℝ) ≤ G^6*√N)
    (hs : ∀ n ∈ S, n ∈ Ioc 0 R ∧ R ≤ 2*n)
    (hk : K*(R:ℝ) = N) :
    ∃ T : ℝ, 1 ≤ T ∧ 8*(J:ℝ)*T ≤ K ∧ 8*Z^2*T ≤ K ∧
      ∀ m : ℕ, (↑(#(S.filter fun n : ℕ =>
        ‖((freq (N+1) j * ((m:ℝ)-n) : ℝ) : UnitAddCircle)‖ ≤ 1/T)) : ℝ) ≤ 32*R/Z := by
  let W := max (J:ℝ) (G^24)
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have hj : (0:ℝ) < J := by exact_mod_cast h.band
  have hl := h.positive
  have hJ : (J:ℝ) ≤ W := le_max_left _ _
  have hw := hj.trans_le hJ
  have hZ : Z^2 ≤ W := (pow_le_pow_left₀ (by linarith) hz' 2).trans
    (by rw [← pow_mul];exact le_max_right _ _)
  have width : G^12*W ≤ P := by
    unfold W
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ G^12),max_le_iff]
    exact ⟨h.width,by rw [← pow_add];exact (pow_le_pow_right₀ h.one (by decide)).trans h.size⟩
  have room : 8*W*G^18 ≤ √N := by
    rcases max_choice (J:ℝ) (G^24) with e|e
    · unfold W;rw [e];exact h.room
    unfold W;rw [e]
    calc
      _ ≤ G*G^24*G^18 := by gcongr;linarith [h.big]
      _ ≤ √N := by rw [← pow_succ',← pow_add];exact (pow_le_pow_right₀ h.one (by decide)).trans h.growth
  have hr' : (0:ℝ) < R := lt_of_lt_of_le (by positivity) hr
  let T := K/(8*W)
  have ht : 8*W*T = K := by unfold T;field_simp
  have hT : G^12 ≤ T := by
    apply (le_div_iff₀ (by positivity : 0 < 8*W)).mpr
    apply (mul_le_mul_iff_left₀ hr').mp
    calc
      _ ≤ G^12*(8*W)*(G^6*√N) := by gcongr
      _ = 8*W*G^18 * √N := by ring
      _ ≤ √N * √N := by gcongr
      _ = _ := by rw [Real.mul_self_sqrt hn.le,hk]
  have h1 := (one_le_pow₀ h.one).trans hT
  have ht' := zero_lt_one.trans_le h1
  refine ⟨T,h1,le_trans (by gcongr) ht.le,le_trans (by gcongr) ht.le,?_⟩
  intro m
  let α := freq (N+1) j
  have hd : 0 < G^12*W := by positivity
  obtain ⟨r,ha,hb,hc⟩ := approximation α hd (width.trans h.top)
  have hlow : G^12 ≤ r.den := by
    by_contra! h'
    exact h.away r ⟨h'.le,0,mem_range.mpr h.band,by
      rw [add_zero];exact hc.trans (div_le_div_of_nonneg_right width hn.le)⟩
  have htop : (r.den:ℝ)*G^12 ≤ 8*R*T := by
    apply (mul_le_mul_iff_left₀ hw).mp
    rw [mul_assoc]
    refine ((le_div_iff₀ hd).mp hb).trans_eq ?_
    rw [← hk,← ht];ring
  have hcop : Int.gcd r.num r.den = 1 := by simpa [Int.gcd] using r.reduced
  rw [Rat.cast_def] at ha
  have htop' := (mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg r.den)).trans htop
  refine (crowd ht' r.den_pos hcop ha m ?_ ?_).trans
    (short_count h.one hz hr (hz'.trans hT) (hz'.trans hlow) htop')
  · exact fun n hn => (mem_Ioc.mp (hs n (mem_filter.mp hn).1).1).2
  exact fun n hn => (mem_filter.mp hn).2

end RootBands
end TupleTransfer.MeanSquare
