import PowerRange.PhaseSieve

/-! Compare whole progressions when their centres are close. Only
separated progressions are expanded into individual frequencies. -/

open Cslib.NumberTheory.VaughanIdentity
open scoped ComplexConjugate ArithmeticFunction
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare
namespace RootBands
open Spacing

variable {N J j H D m n R : ℕ} {K T Z : ℝ} {S : Finset ℕ}

def packet (N J j : ℕ) (w : ℕ × ℕ → ℂ) (m k : ℕ) :=
  ∑ i ∈ range J, w (m,i) * phase (point N j (m,i)) k

def mass (J : ℕ) (w : ℕ × ℕ → ℂ) (m : ℕ) := ∑ i ∈ range J, ‖w (m,i)‖^2

lemma mass_pos (J : ℕ) (w : ℕ × ℕ → ℂ) (m : ℕ) : 0 ≤ mass J w m := by
  unfold mass;positivity

def dist0 (N j m n : ℕ) :=
  ‖((freq (N+1) j * ((m:ℝ)-n) : ℝ) : UnitAddCircle)‖

/-- Parameters for a block with K = N/R. Here H is the number of
translations, unrelated to the length of the gap average. -/
structure BlockData (N J j R D H : ℕ) (S : Finset ℕ) (K T Z : ℝ) : Prop where
  band : 0 < J
  scale : 1 ≤ K
  sep : 1 ≤ T
  cost : 8*(J:ℝ)*T ≤ K
  far : 8*Z^2*T ≤ K
  split : 1 ≤ Z
  low : Z ≤ R
  mul : K*R = N
  base : 0 < N
  short : (D:ℝ) ≤ 2*K
  width : (H:ℝ)*Z ≤ K
  large : K ≤ 2*H*Z
  rows : ∀ m ∈ S, m ∈ Ioc 0 R ∧ R ≤ 2*m
  top : ∀ m ∈ S, N/m ≤ D
  count : ∀ m, (↑(#(S.filter fun n => dist0 N j m n ≤ 1/T)) : ℝ) ≤ 32*R/Z

namespace BlockData
variable (a : BlockData N J j R D H S K T Z)
include a

lemma tiny_shift : (H:ℝ) ≤ K :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) a.split).trans a.width

lemma span (hm : m ∈ S) :
    2*(J:ℝ) ≤ K ∧ (m:ℝ)*K ≤ N+1 ∧ (N:ℝ)+1 ≤ 4*K*m := by
  have hk := a.scale
  have hh : (m:ℝ) ≤ R := by exact_mod_cast (mem_Ioc.mp (a.rows m hm).1).2
  have hl : (R:ℝ) ≤ 2*m := by exact_mod_cast (a.rows m hm).2
  refine ⟨?_,?_,?_⟩
  · nlinarith [a.cost,a.sep]
  · nlinarith [a.mul]
  nlinarith [a.mul,show (1:ℝ) ≤ N by exact_mod_cast a.base]

lemma packet_bound (w : ℕ × ℕ → ℂ) (hm : m ∈ S) :
    ∑ k ∈ Ioc 0 (D+H+H), ‖packet N J j w m k‖^2 ≤ mass J w m * (800*K) := by
  obtain ⟨h₁,h₂,h₃⟩ := a.span hm
  exact progression j a.scale h₁ h₂ h₃ (by push_cast;linarith [a.short,a.tiny_shift])
    (fun i => w (m,i))

/-- Separation of the centres persists across both progressions. -/
lemma remote (hm : m ∈ S) (hn : n ∈ S) (hd : ¬ dist0 N j m n ≤ 1/T)
    {i l : ℕ} (hi : i ∈ range J) (hl : l ∈ range J) (L : ℕ) :
    minInvDist L (point N j (m,i)-point N j (n,l)) ≤ 2*T := by
  have hk : 0 < K := by linarith [a.scale]
  have ht : 0 < T := by linarith [a.sep]
  let d := point N j (m,i) - point N j (n,l)
  let u := point N j (m,0) - point N j (m,i)
  let v := point N j (n,l) - point N j (n,0)
  have he : dist0 N j m n ≤ ‖(u : UnitAddCircle)‖ + ‖(d : UnitAddCircle)‖ +
      ‖(v : UnitAddCircle)‖ := by
    unfold dist0
    rw [show freq (N+1) j * ((m:ℝ)-n) = u+d+v by simp only [u,d,v,point,add_zero];ring,
      AddCircle.coe_add,AddCircle.coe_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  obtain ⟨hm₁,hm₂,hm₃⟩ := a.span hm
  obtain ⟨hn₁,hn₂,hn₃⟩ := a.span hn
  have h₀ : 0 ∈ range J := mem_range.mpr a.band
  have hu : ‖(u : UnitAddCircle)‖*K ≤ J := (step j hk hm₁ hm₂ hm₃ h₀ hi).2
  have hv : ‖(v : UnitAddCircle)‖*K ≤ J := (step j hk hn₁ hn₂ hn₃ hl h₀).2
  have hh : 1 ≤ 2*T*‖(d : UnitAddCircle)‖ := by
    apply (mul_le_mul_iff_left₀ hk).mp
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ ht).mp
      (lt_of_not_ge hd)).le hk.le, mul_le_mul_of_nonneg_right he (mul_pos hk ht).le,
      mul_le_mul_of_nonneg_right hu ht.le,mul_le_mul_of_nonneg_right hv ht.le,a.cost,hk]
  have hpos : 0 < ‖(d : UnitAddCircle)‖ := by
    by_contra! h; nlinarith
  exact (mul_le_mul_iff_left₀ hpos).mp ((kernel_mul (Nat.cast_nonneg L) d).trans hh)

lemma separated (w : ℕ × ℕ → ℂ) (hm : m ∈ S) (hn : n ∈ S)
    (hd : ¬ dist0 N j m n ≤ 1/T) (L : ℕ) :
    ‖∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 L,
        packet N J j w m (h+k) * conj (packet N J j w n (h+k))‖ ≤
      (mass J w m + mass J w n) * (4*J*T^2) := by
  let f (i l h k : ℕ) := (w (m,i) * phase (point N j (m,i)) (h+k)) *
    conj (w (n,l) * phase (point N j (n,l)) (h+k))
  have he : ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 L,
      packet N J j w m (h+k) * conj (packet N J j w n (h+k)) =
      ∑ i ∈ range J, ∑ l ∈ range J, ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 L, f i l h k := by
    simp only [packet,map_sum,sum_mul,mul_sum]
    simp_rw [sum_comm (s:=Ioc 0 L) (t:=range J), sum_comm (s:=Ioc 0 H) (t:=range J)]
    rw [sum_comm]
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans
    (b:=∑ i ∈ range J, ∑ l ∈ range J, (‖w (m,i)‖^2+‖w (n,l)‖^2)*(2*T)*(2*T)) ?_ ?_)
  · refine sum_le_sum fun i hi => (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
    unfold f
    refine (rectangle _ _ _ _ _ _).trans ?_
    have ht : 0 < T := by linarith [a.sep]
    have hw : ‖w (m,i)‖ * ‖w (n,l)‖ ≤ ‖w (m,i)‖^2 + ‖w (n,l)‖^2 :=
      by nlinarith [sq_nonneg (‖w (m,i)‖-‖w (n,l)‖)]
    exact mul_le_mul (mul_le_mul hw (a.remote hm hn hd hi hl H)
      (minInvDist_nonneg (by positivity) _) (by positivity)) (a.remote hm hn hd hi hl L)
      (minInvDist_nonneg (by positivity) _) (by positivity)
  simp only [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,mass]
  exact le_of_eq (by ring)

lemma together (w : ℕ × ℕ → ℂ) (hm : m ∈ S) (hn : n ∈ S)
    {L : ℕ} (hl : L ≤ D+H) :
    ‖∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 L,
        packet N J j w m (h+k) * conj (packet N J j w n (h+k))‖ ≤
      (mass J w m + mass J w n) * (800*K*H) := by
  have aux r (hr : r ∈ S) h (hh : h ∈ Ioc 0 H) :
      ∑ k ∈ Ioc 0 L, ‖packet N J j w r (h+k)‖^2 ≤ mass J w r * (800*K) := by
    have hs : (Ioc 0 L).image (h+·) ⊆ Ioc 0 (D+H+H) := by
      apply image_subset_iff.mpr
      intro k hk
      simp only [mem_Ioc] at *;omega
    have he := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
      (a.packet_bound w hr)
    rwa [sum_image (by exact (add_right_injective h).injOn)] at he
  refine (norm_sum_le _ _).trans (le_trans
    (b:=∑ _h ∈ Ioc 0 H, (mass J w m * (800*K) + mass J w n * (800*K))) ?_ ?_)
  · refine sum_le_sum fun h hh => (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (add_le_add (aux m hm h hh) (aux n hn h hh))
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖packet N J j w m (h+k)‖-‖packet N J j w n (h+k)‖)]
  rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The first term pays for nearby pairs. The second pays the
rectangular kernel bound even if every multiplier is distant. -/
def matrix (N J j H : ℕ) (K T : ℝ) (m n : ℕ) :=
  (if dist0 N j m n ≤ 1/T then 800*K*H else 0) + 4*J*T^2

lemma row_sum (m : ℕ) :
    ∑ n ∈ S, matrix N J j H K T m n ≤ 26000*H*N/Z := by
  have hz : 0 < Z := by linarith [a.split]
  have hk : 0 < K := by linarith [a.scale]
  have ht : 0 < T := by linarith [a.sep]
  have hs : (#S:ℝ) ≤ R := by
    have hh := card_le_card (show S ⊆ Ioc 0 R from fun n hn => (a.rows n hn).1)
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact_mod_cast hh
  have hfar : 4*(J:ℝ)*T^2*Z ≤ H*K := by
    have hu : 4*Z^2*T ≤ H*Z := by linarith [a.far,a.large]
    have hb : 4*Z*T ≤ H := (mul_le_mul_iff_left₀ hz).mp (by linarith only [hu])
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (J:ℝ)*T by positivity),
      mul_le_mul_of_nonneg_left a.cost (Nat.cast_nonneg H),show 0 ≤ (H:ℝ)*K by positivity]
  unfold matrix
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (a.count m) (by positivity))
    (mul_le_mul_of_nonneg_right hs (by positivity))).trans ?_
  rw [← a.mul,div_mul_eq_mul_div,le_div_iff₀ hz,add_mul,div_mul_cancel₀ _ hz.ne']
  linarith only [mul_le_mul_of_nonneg_left hfar (Nat.cast_nonneg R),
    show 0 ≤ (H:ℝ)*K*R by positivity]

/-- Translate by h and impose each row's cutoff on the unshifted
variable k. The intersection length is then independent of h. -/
theorem averaged (w : ℕ × ℕ → ℂ) :
    ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 (D+H),
      ‖∑ m ∈ S, if k ≤ N/m+H then packet N J j w m (h+k) else 0‖^2 ≤
        (∑ m ∈ S, mass J w m) * (2*(26000*H*N/Z)) := by
  let v (m : ℕ) (x : ℕ × ℕ) :=
    if x.2 ≤ N/m+H then packet N J j w m (x.1+x.2) else 0
  let A := matrix N J j H K T
  have sym (m n) : A m n = A n m := by
    have he : dist0 N j m n = dist0 N j n m := by
      unfold dist0
      rw [← neg_sub (n:ℝ) m,mul_neg,AddCircle.coe_neg,norm_neg]
    unfold A matrix;rw [he]
  rw [← sum_product']
  refine gram_energy S _ v (mass J w) A _ sym (mass_pos _ _) ?_ (fun m _ => a.row_sum m)
  intro m hm n hn
  let L := min (N/m+H) (N/n+H)
  have hl : L ≤ D+H := le_trans (min_le_left _ _) (Nat.add_le_add_right (a.top m hm) _)
  have he (h) : ∑ k ∈ Ioc 0 (D+H), v m (h,k) * conj (v n (h,k)) =
      ∑ k ∈ Ioc 0 L, packet N J j w m (h+k) * conj (packet N J j w n (h+k)) := by
    rw [← sum_subset (show Ioc 0 L ⊆ Ioc 0 (D+H) from Ioc_subset_Ioc le_rfl hl)
      (f:=fun k => v m (h,k) * conj (v n (h,k))) ?_]
    · refine sum_congr rfl fun k hk => ?_
      obtain ⟨hl,hr⟩ := le_min_iff.mp (mem_Ioc.mp hk).2
      simp [v,hl,hr]
    intro k hk hk'
    simp only [mem_Ioc,L,le_min_iff] at hk hk'
    by_cases h₁ : k ≤ N/m+H
    · have h₂ : ¬k ≤ N/n+H := by tauto
      simp [v,h₂]
    simp [v,h₁]
  rw [sum_product]
  simp_rw [he]
  unfold A matrix
  split
  · exact (a.together w hm hn hl).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (add_nonneg (mass_pos _ _ _) (mass_pos _ _ _)))
  next hd =>
    rw [zero_add]
    exact a.separated w hm hn hd L
end BlockData

end RootBands
end TupleTransfer.MeanSquare
