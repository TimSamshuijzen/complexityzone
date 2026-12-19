import MeanSquare.Model

/-! A finite two-residue test for prime pairs. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace PairTest

def extra (h p : ℕ) : ℝ := if p ∣ h then 0 else 1 / (p:ℝ)
def density (h p : ℕ) : ℝ := 1 / (p:ℝ) + extra h p
def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
def test (h p n : ℕ) : ℝ :=
  density h p - (hit p n + if p ∣ h then 0 else hit p (n+h))
def row (h : ℕ) (s : Finset ℕ) (n : ℕ) := ∏ p ∈ s, test h p n
def value (h : ℕ) (s : Finset ℕ) := ∏ p ∈ s, density h p
def normalizer (R h : ℕ) := ∑ s ∈ family R, value h s
def detector (R h n : ℕ) := ∑ s ∈ family R, row h s n

variable {p R : ℕ} {s t : Finset ℕ}

lemma extra_nn (h p : ℕ) : 0 ≤ extra h p := by unfold extra; split <;> positivity
lemma density_nn (h p : ℕ) : 0 ≤ density h p := add_nonneg (by positivity) (extra_nn _ _)
lemma value_nn (h : ℕ) (s : Finset ℕ) : 0 ≤ value h s :=
  prod_nonneg fun p _ => density_nn h p
lemma normalizer_one (h : ℕ) (hR : 0 < R) : 1 ≤ normalizer R h := by
  have he : ∅ ∈ family R := mem_family.mpr ⟨by simp [Good],by simpa [D] using (show 1 ≤ R from hR)⟩
  simpa [value,normalizer] using single_le_sum (f:=value h) (fun s _ => value_nn h s) he

lemma test_per (h p : ℕ) : Per p (test h p) := by
  intro i j he
  simp only [test,hit,he.dvd_iff (dvd_refl p),(he.add_right h).dvd_iff (dvd_refl p)]

lemma test_sum (h : ℕ) (hp : p.Prime) : ∑ i ∈ range p, test h p i = 0 := by
  have h0 : ∑ i ∈ range p, hit p i = 1 := by
    have he (i) (hi : i ∈ range p) : hit p i = if i = 0 then 1 else 0 := by
      simp only [hit,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [sum_congr rfl he];simp [hp.pos]
  have h1 : ∑ i ∈ range p, hit p (i+h) = 1 := by
    have ht : Per p (hit p) := fun _ _ he => by simp only [hit,he.dvd_iff (dvd_refl p)]
    simpa only [add_comm h] using (shift_sum ht h).trans h0
  have hn : (0:ℝ) < p := by exact_mod_cast hp.pos
  by_cases hd : p ∣ h <;>
    simp [test,density,extra,hd,sum_sub_distrib,sum_add_distrib,h0,h1] <;> field_simp <;> ring

lemma test_cases (h p n : ℕ) : test h p n = density h p ∨ test h p n = density h p - 1 := by
  have hn : p ∣ n → p ∣ n+h → p ∣ h := fun ha hb => (Nat.dvd_add_right ha).mp hb
  unfold test hit
  split_ifs <;> simp_all

lemma test_abs (h : ℕ) (hp : p.Prime) (n : ℕ) : |test h p n| ≤ 1 := by
  have hu : density h p ≤ 1 := by
    have ht := prime_two hp
    have ha : (0:ℝ) < p := by linarith
    unfold density extra
    split <;> field_simp <;> linarith
  have hl := density_nn h p
  rw [abs_le]
  rcases test_cases h p n with he|he <;> constructor <;> linarith

lemma test_second (h : ℕ) (hp : p.Prime) :
    (∑ i ∈ range p, test h p i ^ 2) / p ≤ density h p := by
  have he (i : ℕ) : test h p i ^ 2 =
      (2*density h p-1)*test h p i + density h p - density h p ^ 2 := by
    rcases test_cases h p i with e|e <;> rw [e] <;> ring
  rw [div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
  simp_rw [he,sum_sub_distrib,sum_add_distrib,← mul_sum,test_sum h hp,sum_const,
    card_range,nsmul_eq_mul]
  linarith [mul_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p) (sq_nonneg (density h p))]

lemma row_per (h : ℕ) (s : Finset ℕ) : Per (D s) (row h s) := prod_per fun p _ => test_per h p

lemma row_abs (h : ℕ) (hs : Good s) (n : ℕ) : |row h s n| ≤ 1 := by
  rw [row,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun p hp => test_abs _ (hs _ hp) _

lemma cross (h : ℕ) (hs : Good s) (ht : Good t) (hn : ¬s ⊆ t) :
    ∑ i ∈ range (D t*D s), row h s i * row h t i = 0 := by
  obtain ⟨p,hp,ha⟩ := not_subset.mp hn
  have hl := hs p hp
  let a := s.erase p
  have hnp : p ∉ a := notMem_erase _ _
  have hc := (coprime_rest ht hl ha).mul_right (coprime_rest (hs.sub (erase_subset p s)) hl hnp)
  have hg : Per (D t*D a) (fun i => row h a i * row h t i) :=
    fun _ _ he => congrArg₂ (· * ·) (row_per h a (he.of_dvd (dvd_mul_left _ _)))
      (row_per h t (he.of_dvd (dvd_mul_right _ _)))
  have he : s = insert p a := (insert_erase hp).symm
  have hd : D s = p*D a := by
    conv_lhs => rw [he,D,prod_insert hnp]
    rfl
  have hw (i) : row h s i = test h p i * row h a i := by
    conv_lhs => rw [he,row,prod_insert hnp]
    rfl
  simp_rw [hw,mul_assoc]
  rw [split_sum hl.pos hc (test_per h p) hg
    (by rw [hd]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    (by rw [hd]; exact mul_dvd_mul_left _ (dvd_mul_left _ _)),test_sum h hl,zero_div,zero_mul]

lemma row_mean (h : ℕ) (hs : Good s) (ht : Good t) :
    (∑ i ∈ range (D t*D s), row h s i * row h t i) / ↑(D t*D s) ≤
      if t = s then value h s else 0 := by
  split_ifs with he
  · subst t
    let F := fun p i => test h p i ^ 2
    have hf (p) (_ : p ∈ s) : Per p (F p) := fun _ _ he => congrArg (· ^ 2) (test_per h p he)
    have ht : (0:ℝ) < ↑(D s*D s) := by exact_mod_cast Nat.mul_pos hs.pos hs.pos
    simp only [row,← prod_mul_distrib]
    simp only [← sq (test h _ _)]
    change (∑ i ∈ range (D s*D s), ∏ p ∈ s, F p i) / ↑(D s*D s) ≤ _
    rw [prod_mean hs hf (dvd_mul_left _ _),mul_div_cancel_left₀ _ ht.ne']
    exact prod_le_prod (fun p _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      fun p hp => test_second _ (hs _ hp)
  by_cases hn : s ⊆ t
  · have hh : ¬t ⊆ s := fun ha => he (Subset.antisymm ha hn)
    simp_rw [mul_comm (D t),mul_comm (row h s _),cross h ht hs hh,zero_div]
    exact le_rfl
  rw [cross h hs ht hn,zero_div]

end PairTest

end TupleTransfer.MeanSquare
