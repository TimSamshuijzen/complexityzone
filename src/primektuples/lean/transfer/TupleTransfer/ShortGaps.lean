import TupleTransfer.Convergence
import TupleTransfer.Squares

/-!
# A lower bound averaged over short even gaps

A gap d between 1 and H-1 occurs 2(H-d) times in the double sum.
Use only odd primes in the translates. This removes every odd gap
exactly and leaves an explicit diagonal of H times the prime count.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
noncomputable section

def odds (x : ℕ) := (x+1).primesBelow.erase 2
def shifted (x i : ℕ) := (odds x).image (fun n => n+i)
def gap (i j : ℕ) := i-j + (j-i)
def pairs (x d : ℕ) : ℝ :=
  if 0 < d ∧ Even d then (tupleCount {0,d} x:ℝ) else 0
def sumPairs (x H : ℕ) := ∑ i ∈ range H, ∑ j ∈ range H, pairs x (gap i j)
def mean (x H : ℕ) := sumPairs x H * (log x)^2 / x / (H:ℝ)^2

variable {x H i j n : ℕ}

theorem mem_shift (hn : n ∈ shifted x i) :
    i ≤ n ∧ n-i ≤ x ∧ (n-i).Prime ∧ Odd (n-i) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  obtain ⟨hl,hp⟩ := Nat.mem_primesBelow.mp hp
  rw [Nat.add_sub_cancel]
  exact ⟨by omega,by omega,hp,hp.odd_of_ne_two hne⟩

theorem ordered (hij : i < j) (x : ℕ) :
    ((shifted x i ∩ shifted x j).card:ℝ) ≤ pairs x (gap i j) := by
  have he (n : ℕ) (hn : n ∈ shifted x i ∩ shifted x j) :
      n-j ≤ x ∧ (n-j).Prime ∧ (n-j+gap i j).Prime ∧ Even (gap i j) := by
    obtain ⟨hi,hj⟩ := mem_inter.mp hn
    obtain ⟨_,_,hp,ho⟩ := mem_shift hi
    obtain ⟨hu,hl,hq,ho'⟩ := mem_shift hj
    have hg : n-j+gap i j = n-i := by unfold gap; omega
    refine ⟨hl,hq,hg.symm ▸ hp,?_⟩
    rw [show gap i j = (n-i)-(n-j) by unfold gap; omega,Nat.even_sub (by omega)]
    simp [Nat.not_even_iff_odd.mpr ho,Nat.not_even_iff_odd.mpr ho']
  by_cases hn : (shifted x i ∩ shifted x j).Nonempty
  · obtain ⟨n,hn⟩ := hn
    rw [pairs,if_pos ⟨by unfold gap; omega,(he n hn).2.2.2⟩,Nat.cast_le,tupleCount]
    refine card_le_card_of_injOn (fun m => m-j) ?_ ?_
    · intro m hm
      obtain ⟨hl,hp,hq,_⟩ := he m hm
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by simp [hp,hq]⟩
    · intro m hm k hk heq
      have := (mem_shift (mem_inter.mp hm).2).1
      have := (mem_shift (mem_inter.mp hk).2).1
      dsimp at heq
      omega
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  unfold pairs
  split <;> positivity

theorem intersection (x i j : ℕ) :
    ((shifted x i ∩ shifted x j).card:ℝ) ≤
      (if i = j then ((odds x).card:ℝ) else 0) + pairs x (gap i j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [if_neg h.ne,zero_add]
    exact ordered h x
  · simp [gap,pairs,shifted,card_image_of_injective _ (fun a b => Nat.add_right_cancel)]
  rw [if_neg h.ne',zero_add,inter_comm,show gap i j = gap j i by unfold gap; omega]
  exact ordered h x

def mark (x i n : ℕ) : ℝ := if n ∈ shifted x i then 1 else 0

theorem fits (hi : i ∈ range H) (x : ℕ) : shifted x i ⊆ range (x+H) := by
  intro n hn
  obtain ⟨hl,hu,_⟩ := mem_shift hn
  rw [mem_range] at hi ⊢
  omega

theorem first (x H : ℕ) :
    (∑ n ∈ range (x+H), ∑ i ∈ range H, mark x i n) = (H:ℝ) * (odds x).card := by
  rw [sum_comm]
  have he (i : ℕ) (hi : i ∈ range H) :
      (∑ n ∈ range (x+H), mark x i n) = ((odds x).card:ℝ) := by
    have h : (range (x+H)).filter (· ∈ shifted x i) = shifted x i :=
      Finset.ext fun n => mem_filter.trans (and_iff_right_of_imp (fun hn => fits hi x hn))
    unfold mark
    rw [sum_boole,h,shifted,card_image_of_injective _ (fun a b => Nat.add_right_cancel)]
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul]

theorem second (x H : ℕ) :
    (∑ n ∈ range (x+H), (∑ i ∈ range H, mark x i n)^2) ≤
      (H:ℝ) * (odds x).card + sumPairs x H := by
  have he (i j : ℕ) (hi : i ∈ range H) :
      (∑ n ∈ range (x+H), mark x i n * mark x j n) =
        ((shifted x i ∩ shifted x j).card:ℝ) := by
    have h : (range (x+H)).filter (· ∈ shifted x i ∩ shifted x j) = shifted x i ∩ shifted x j :=
      Finset.ext fun n => mem_filter.trans
        (and_iff_right_of_imp (fun hn => fits hi x (mem_inter.mp hn).1))
    rw [← h,← sum_boole]
    exact sum_congr rfl fun n _ => by
      by_cases hn : n ∈ shifted x i <;> simp [mark,hn]
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  have hh : (H:ℝ)*(odds x).card = ∑ i ∈ range H,
      ∑ j ∈ range H, if i = j then ((odds x).card:ℝ) else 0 := by
    have ht (i : ℕ) (hi : i ∈ range H) :
        (∑ j ∈ range H, if i = j then ((odds x).card:ℝ) else 0) = (odds x).card := by
      rw [sum_ite_eq,if_pos hi]
    rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,card_range]
  rw [hh,sumPairs,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm,← sum_add_distrib]
  exact sum_le_sum fun j _ => (he i j hi).le.trans (intersection x i j)

theorem finite (x H : ℕ) :
    ((H:ℝ)*(odds x).card)^2 ≤ (x+H:ℝ)*((H:ℝ)*(odds x).card + sumPairs x H) := by
  have h := sum_mul_sq_le_sq_mul_sq (range (x+H)) (fun _ => (1:ℝ))
    (fun n => ∑ i ∈ range H, mark x i n)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,first] at h
  exact h.trans (mul_le_mul_of_nonneg_left (second x H) (by positivity))

theorem odd_pnt :
    Tendsto (fun x : ℕ => ((odds x).card:ℝ)*log x/x) atTop (𝓝 1) := by
  have h := Mertens.prime_count.sub (scale_zero 1)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hm : 2 ∈ (x+1).primesBelow := Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_two⟩
  simp only [odds,card_erase_of_mem hm,Nat.cast_sub (card_pos.mpr ⟨_,hm⟩),
    Nat.cast_one,scale,pow_one]
  ring

/-- Admissible lengths include H about c log x and all larger sublinear lengths. -/
structure Window (H : ℕ → ℕ) (a : ℝ) : Prop where
  positive : ∀ᶠ x in atTop, 0 < H x
  short : Tendsto (fun x : ℕ => (H x:ℝ)/x) atTop (𝓝 0)
  diagonal : Tendsto (fun x : ℕ => log x / H x) atTop (𝓝 a)

theorem lower {w : ℕ → ℕ} {a b : ℝ} (hw : Window w a) (hb : b < 1-a) :
    ∀ᶠ x in atTop, b < mean x (w x) := by
  have hd := hw.short.const_add 1
  rw [add_zero] at hd
  have ht := ((odd_pnt.pow 2).div hd one_ne_zero).sub (odd_pnt.mul hw.diagonal)
  rw [one_pow,div_one,one_mul] at ht
  filter_upwards [ht.eventually_const_lt hb,hw.positive,eventually_gt_atTop 1] with x hx hu hv
  have hp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hq : (0:ℝ) < w x := Nat.cast_pos.mpr hu
  refine hx.trans_le ?_
  simp only [mean,Pi.div_apply]
  have hh := mul_le_mul_of_nonneg_right (finite x (w x)) (sq_nonneg (log x))
  rw [show 1+(w x:ℝ)/x = (x+w x:ℝ)/x by field_simp]
  apply sub_nonneg.mp
  have hr := div_nonneg (sub_nonneg.mpr hh)
    (by positivity : 0 ≤ (x:ℝ)*(x+w x:ℝ)*(w x:ℝ)^2)
  convert hr using 1
  field_simp
  ring

end
end TupleTransfer.ShortGaps
