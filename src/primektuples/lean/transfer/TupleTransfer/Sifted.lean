import TupleTransfer.WindowLaw
import BitstringSieve.DepthTransfer

/-!
# One cutoff for the entire interval

Count actual starts up to x using a single sieve through z. For each
additional prime q up to √x, charge the starts first lost at q to their
forbidden residue classes. The class bound is applicable since x/q ≥ q.
The costs telescope with the changes in the sieve density.
-/

open Filter Topology Finset BitstringSieve

namespace TupleTransfer

noncomputable section

def sifted (H : Finset ℕ) (z x : ℕ) :=
  (range (x+1)).filter (Candidate (primorial z) H)

def roughCount (H : Finset ℕ) (z x : ℕ) := ((sifted H z x).card:ℝ)

variable {H : Finset ℕ} {x y z : ℕ}

theorem cutoff_primorial (z : ℕ) : primorial (prm (Depth.cutoff z)) = primorial z := by
  have he : (range (prm (Depth.cutoff z)+1)).filter Nat.Prime =
      (range (z+1)).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨hl,hp⟩
      rcases Depth.cutoff_le z with h|h
      · exact ⟨hl.trans h,hp⟩
      rw [h,prm_zero] at hl
      exact False.elim (not_le_of_gt hp.one_lt hl)
    rintro ⟨hl,hp⟩
    refine ⟨le_of_not_gt fun h => ?_,hp⟩
    exact (not_le_of_gt (Depth.cutoff_spec z)) ((prm_succ_le_of_prime hp h).trans hl)
  unfold primorial
  rw [he]

theorem cutoff_mono (h : z ≤ y) : Depth.cutoff z ≤ Depth.cutoff y := by
  by_contra! h'
  have hl := prm_strictMono.monotone (show Depth.cutoff y + 1 ≤ Depth.cutoff z from h')
  rcases Depth.cutoff_le z with he|he
  · have := Depth.cutoff_spec y
    omega
  omega

theorem sifted_anti (H : Finset ℕ) (x : ℕ) (h : z ≤ y) :
    sifted H y x ⊆ sifted H z x := by
  intro a ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,fun i hi => coprime_primorial_iff.mpr fun p hp hl =>
    coprime_primorial_iff.mp (hc i hi) p hp (hl.trans h)⟩

/-- Only the forbidden classes at the primes in the sieved range need an upper bound. -/
def ClassUpperAt (H : Finset ℕ) (K : ℝ) (i : ℕ) : Prop :=
  ∀ x : ℕ, prm (i+1) ≤ x.sqrt → ∀ s : ZMod (prm (i+1)),
    (classCount H i (prm (i+1)) s (x+1):ℝ) ≤
      K * (↑(x+1:ℕ)/prm (i+1) * rho H (prm i))

theorem default_upper (hadm : Admissible H) (i : ℕ) :
    ClassUpperAt H (Depth.upperFactor H) i := by
  intro x hi s
  let q := prm (i+1)
  have hq : q.Prime := prm_succ_prime _
  have ht : (prm i:ℝ) ≤ (↑(x+1:ℕ):ℝ)/q := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hq.pos)]
    exact_mod_cast (Nat.mul_le_mul_right q (prm_lt_succ i).le).trans
      ((Nat.le_sqrt.mp hi).trans (Nat.le_succ x))
  exact Depth.class_upper hadm hq.pos i (coprime_prm_succ_primorial i) s (x+1) ht

theorem rough_step_with {K : ℝ} (i : ℕ) (hc : ClassUpperAt H K i) (hi : prm (i+1) ≤ x.sqrt) :
    roughCount H (prm i) x - roughCount H (prm (i+1)) x ≤
      K * (x+1:ℝ) * (rho H (prm i) - rho H (prm (i+1))) := by
  let q := prm (i+1)
  have hq : q.Prime := prm_succ_prime _
  let F := H.image (fun h : ℕ => -(h : ZMod q))
  let T (s : ZMod q) := (range (x+1)).filter fun a : ℕ =>
    (a : ZMod q) = s ∧ Candidate (primorial (prm i)) H a
  have hs : sifted H (prm i) x \ sifted H (prm (i+1)) x ⊆ F.biUnion T := by
    intro a ha
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    obtain ⟨hb,hc⟩ := mem_filter.mp ha
    refine mem_biUnion.mpr ⟨(a:ZMod q),?_,mem_filter.mpr ⟨hb,rfl,hc⟩⟩
    apply Classical.byContradiction
    intro ha'
    apply hn
    rw [sifted,mem_filter,primorial_prm_succ,candidate_step hq,forall_not_dvd_iff]
    exact ⟨hb,hc,ha'⟩
  have hb (s : ZMod q) (_ : s ∈ F) : ((T s).card:ℝ) ≤
      K * (↑(x+1:ℕ)/q * rho H (prm i)) :=
    hc x hi s
  have he := card_sdiff_add_card_eq_card (sifted_anti H x (prm_lt_succ i).le)
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_add] at he'
  rw [roughCount,roughCount,← he',add_sub_cancel_right]
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hb).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,show F.card = nu H q from forbidden_card hq.pos H,
    ← Depth.dropAt,Depth.drop_formula]
  unfold q
  push_cast
  ring

theorem rough_step (hadm : Admissible H) (i : ℕ) (hi : prm (i+1) ≤ x.sqrt) :
    roughCount H (prm i) x - roughCount H (prm (i+1)) x ≤
      Depth.upperFactor H * (x+1:ℝ) * (rho H (prm i) - rho H (prm (i+1))) :=
  rough_step_with i (default_upper hadm i) hi

theorem rough_loss_with {K : ℝ} (hc : ∀ i ≥ Depth.cutoff z, ClassUpperAt H K i)
    (hzy : z ≤ y) (hy : y ≤ x.sqrt) :
    roughCount H z x - roughCount H y x ≤
      K * (x+1:ℝ) * (rho H z - rho H y) := by
  have hb (j : ℕ) (hl : Depth.cutoff z ≤ j) (hu : j ≤ Depth.cutoff y) :
      roughCount H (prm (Depth.cutoff z)) x - roughCount H (prm j) x ≤
        K * (x+1:ℝ) * (rho H (prm (Depth.cutoff z)) - rho H (prm j)) := by
    induction j, hl using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have he : prm (i+1) ≤ x.sqrt := by
        rcases Depth.cutoff_le y with h|h
        · exact (prm_strictMono.monotone hu).trans (h.trans hy)
        omega
      linarith only [ih (by omega),rough_step_with i (hc i hi) he]
  simpa only [roughCount,sifted,rho,cutoff_primorial] using
    hb (Depth.cutoff y) (cutoff_mono hzy) le_rfl

theorem rough_loss (hadm : Admissible H) (hzy : z ≤ y) (hy : y ≤ x.sqrt) :
    roughCount H z x - roughCount H y x ≤
      Depth.upperFactor H * (x+1:ℝ) * (rho H z - rho H y) :=
  rough_loss_with (fun i _ => default_upper hadm i) hzy hy

theorem small_starts (H : Finset ℕ) (z x : ℕ) :
    (tupleCount H x:ℝ) ≤ roughCount H z x + (z+1:ℝ) := by
  have hs : ((range (x+1)).filter fun a => ∀ h ∈ H, (a+h).Prime) ⊆
      sifted H z x ∪ range (z+1) := by
    intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    by_cases h : a < z+1
    · exact mem_union.mpr (Or.inr (mem_range.mpr h))
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,fun i hi => ?_⟩))
    rw [(hp i hi).coprime_iff_not_dvd,prime_dvd_primorial_iff (hp i hi)]
    omega
  have hb := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hb
  unfold tupleCount roughCount
  exact_mod_cast hb

theorem large_ends (H : Finset ℕ) (x : ℕ) :
    roughCount H x.sqrt x ≤ (tupleCount H x:ℝ) + (width H + 2:ℕ) := by
  have hs : sifted H x.sqrt x ⊆
      ((range (x+1)).filter fun a => ∀ h ∈ H, (a+h).Prime) ∪
        (range 2 ∪ Ioc (x-width H) x) := by
    intro a ha
    obtain ⟨hb,hc⟩ := mem_filter.mp ha
    have hu := mem_range.mp hb
    by_cases hl : a < 2
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_range.mpr hl))))
    by_cases he : x-width H < a
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_Ioc.mpr ⟨he,by omega⟩))))
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb,fun h hh => ?_⟩))
    have hw := le_width hh
    by_contra hn
    have hp := Nat.minFac_prime (by omega : a+h ≠ 1)
    have hq := Nat.minFac_sq_le_self (by omega : 0 < a+h) hn
    rw [pow_two] at hq
    exact coprime_primorial_iff.mp (hc h hh) _ hp (Nat.le_sqrt.mpr (hq.trans (by omega)))
      (Nat.minFac_dvd _)
  have hb := (card_le_card hs).trans (card_union_le _ _)
  have ht := card_union_le (range 2) (Ioc (x-width H) x)
  rw [card_range,Nat.card_Ioc] at ht
  have hu : (sifted H x.sqrt x).card ≤ tupleCount H x + (width H + 2) := by
    unfold tupleCount
    omega
  unfold roughCount
  exact_mod_cast hu

end
end TupleTransfer
