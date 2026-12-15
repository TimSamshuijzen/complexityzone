import BitstringSieve.AbsentDivisors

/-!
Finite steps of the upper bound in HIT_SPLITS.md. A cut records the
subsets dropped at the first failed odd prefix in the Rosser sieve.
The analytic estimates for the resulting weights are on paper.
-/

open Finset
namespace BitstringSieve.HitSplits

/-- All completions of a fixed prefix b by an arbitrary subset of t. -/
def completions (b t : Finset ℕ) : Finset (Finset ℕ) :=
  t.powerset.image (fun s => b ∪ s)

/-- The first failed prefix is unique. Its length is odd in the upper sieve. -/
structure Cut where
  primes : Finset ℕ
  stop : Finset (Finset ℕ)
  tail : Finset ℕ → Finset ℕ
  inside : ∀ b ∈ stop, b ∪ tail b ⊆ primes
  sep : ∀ b ∈ stop, Disjoint b (tail b)
  parity : ∀ b ∈ stop, Odd b.card
  unique : (stop : Set (Finset ℕ)).PairwiseDisjoint (fun b => completions b (tail b))

def kept (C : Cut) : Finset (Finset ℕ) :=
  C.primes.powerset \ C.stop.biUnion (fun b => completions b (C.tail b))

/-- A prefix lists the largest elements of a finite set. -/
def Prefix (b s : Finset ℕ) : Prop :=
  b ⊆ s ∧ ∀ x ∈ s, x ∉ b → ∀ y ∈ b, x < y

def below (P b : Finset ℕ) : Finset ℕ :=
  P.filter fun x => ∀ y ∈ b, x < y

theorem prefix_completions {P b s : Finset ℕ} (hb : b ⊆ P) :
    s ∈ completions b (below P b) ↔ s ⊆ P ∧ Prefix b s := by
  constructor
  · intro hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    have hh := mem_powerset.mp ht
    refine ⟨union_subset hb (hh.trans (filter_subset _ _)), subset_union_left, ?_⟩
    intro x hx hn
    exact (mem_filter.mp (hh ((mem_union.mp hx).resolve_left hn))).2
  · rintro ⟨hs,hbs,h⟩
    refine mem_image.mpr ⟨s \ b,mem_powerset.mpr ?_,union_sdiff_of_subset hbs⟩
    intro x hx
    obtain ⟨hxs,hxb⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨hs hxs,h x hxs hxb⟩

theorem comparable {b c s : Finset ℕ} (hb : Prefix b s) (hc : Prefix c s) :
    Prefix b c ∨ Prefix c b := by
  by_cases h : b ⊆ c
  · exact Or.inl ⟨h,fun x hx => hb.2 x (hc.1 hx)⟩
  have hc' : c ⊆ b := by
    obtain ⟨x,hx,hn⟩ := not_subset.mp h
    intro y hy
    by_contra hn'
    exact (lt_asymm (hc.2 x (hb.1 hx) hn y hy)) (hb.2 y (hc.1 hy) hn' x hx)
  exact Or.inr ⟨hc',fun x hx => hc.2 x (hb.1 hx)⟩

theorem prefix_trans {a b s : Finset ℕ} (ha : Prefix a b) (hb : Prefix b s) :
    Prefix a s := by
  refine ⟨ha.1.trans hb.1, ?_⟩
  intro x hx hn y hy
  by_cases h : x ∈ b
  · exact ha.2 x h hn y hy
  · exact hb.2 x hx h y (ha.1 hy)

/-- On a nonempty prefix the test uses its product times the square
of its smallest prime. -/
def fails (D : ℕ) (b : Finset ℕ) : Prop :=
  Odd b.card ∧ ∀ p ∈ b, D < (∏ q ∈ b, q) * p^2

open Classical in
noncomputable def rosser (P : Finset ℕ) (D : ℕ) : Cut where
  primes := P
  stop := P.powerset.filter fun b =>
    fails D b ∧ ∀ c, Prefix c b → fails D c → b = c
  tail := below P
  inside := by
    intro b hb
    exact union_subset (mem_powerset.mp (mem_filter.mp hb).1) (filter_subset _ _)
  sep := by
    intro b _
    exact disjoint_left.mpr fun x hx ht => lt_irrefl x ((mem_filter.mp ht).2 x hx)
  parity := fun _ hb => (mem_filter.mp hb).2.1.1
  unique := by
    intro b hb c hc hne
    obtain ⟨hb',hb''⟩ := mem_filter.mp hb
    obtain ⟨hc',hc''⟩ := mem_filter.mp hc
    apply disjoint_left.mpr
    intro s hsb hsc
    have h1 := ((prefix_completions (mem_powerset.mp hb')).mp hsb).2
    have h2 := ((prefix_completions (mem_powerset.mp hc')).mp hsc).2
    rcases comparable h1 h2 with h|h
    · exact hne (hc''.2 b h hb''.1).symm
    · exact hne (hb''.2 c h hc''.1)

theorem kept_rosser {P s : Finset ℕ} {D : ℕ} :
    s ∈ kept (rosser P D) ↔ s ⊆ P ∧ ∀ b, Prefix b s → ¬ fails D b := by
  classical
  rw [kept, mem_sdiff, mem_powerset]
  change s ⊆ P ∧ _ ↔ _
  constructor
  · rintro ⟨hs,hn⟩
    refine ⟨hs,?_⟩
    intro b hb hf
    let B := s.powerset.filter fun c => Prefix c s ∧ fails D c
    have hh : b ∈ B := mem_filter.mpr ⟨mem_powerset.mpr hb.1,hb,hf⟩
    obtain ⟨c,hc,hmin⟩ := exists_min_image B card ⟨b,hh⟩
    obtain ⟨_,hcs,hfc⟩ := mem_filter.mp hc
    have hcp := hcs.1.trans hs
    apply hn
    refine mem_biUnion.mpr ⟨c,?_,(prefix_completions hcp).mpr ⟨hs,hcs⟩⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr hcp,hfc,?_⟩
    intro d hd hfd
    have hds := prefix_trans hd hcs
    have hd' : d ∈ B := mem_filter.mpr ⟨mem_powerset.mpr hds.1,hds,hfd⟩
    exact (eq_of_subset_of_card_le hd.1 (hmin d hd')).symm
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro hn
    obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp hn
    obtain ⟨hbP,hfb,_⟩ := mem_filter.mp hb
    exact h b ((prefix_completions (mem_powerset.mp hbP)).mp hb').2 hfb

noncomputable section

def V (g : ℕ → ℝ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - g p)

def term (g : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, -g p

def upper (C : Cut) (g : ℕ → ℝ) : ℝ := ∑ s ∈ kept C, term g s

variable (C : Cut) (g h : ℕ → ℝ)

theorem full (P : Finset ℕ) : ∑ s ∈ P.powerset, term g s = V g P := by
  simp only [V, sub_eq_add_neg, prod_one_add, term]

theorem stopped (b : Finset ℕ) (hb : b ∈ C.stop) :
    ∑ s ∈ completions b (C.tail b), term g s =
      -((∏ p ∈ b, g p) * V g (C.tail b)) := by
  have hd : ∀ s ∈ (C.tail b).powerset, Disjoint b s :=
    fun s hs => (C.sep b hb).mono_right (mem_powerset.mp hs)
  unfold completions
  rw [sum_image]
  · have hn : term g b = -(∏ p ∈ b, g p) := by
      unfold term
      rw [prod_neg, (C.parity b hb).neg_one_pow, neg_one_mul]
    rw [← full, ← neg_mul, ← hn, mul_sum]
    exact sum_congr rfl fun s hs => prod_union (hd s hs)
  · intro s hs t ht heq
    have eq : b ∪ s = b ∪ t := heq
    ext a
    have hs' : a ∈ b → a ∉ s := fun ha => disjoint_left.mp (hd s hs) ha
    have ht' : a ∈ b → a ∉ t := fun ha => disjoint_left.mp (hd t ht) ha
    have hi : a ∈ b ∪ s ↔ a ∈ b ∪ t := by rw [eq]
    simp only [mem_union] at hi
    tauto

/-- Each cut adds a nonnegative correction to the full product. -/
theorem prefix_identity :
    upper C g = V g C.primes + ∑ b ∈ C.stop, (∏ p ∈ b, g p) * V g (C.tail b) := by
  have hs : C.stop.biUnion (fun b => completions b (C.tail b)) ⊆ C.primes.powerset := by
    intro s h
    obtain ⟨b,hb,hs⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr ((union_subset_union (Subset.refl _) (mem_powerset.mp ht)).trans
      (C.inside b hb))
  unfold upper kept
  rw [sum_sdiff_eq_sub hs, full, sum_biUnion C.unique,
    sum_congr rfl (fun b hb => stopped C g b hb), sum_neg_distrib, sub_neg_eq_add]

theorem majorant (hg : ∀ p, g p ∈ Set.Icc (0 : ℝ) 1) :
    V g C.primes ≤ upper C g := by
  rw [prefix_identity]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun b _ => mul_nonneg (prod_nonneg fun p _ => (hg p).1)
    (prod_nonneg fun p _ => sub_nonneg.mpr (hg p).2)

/-- Deleting any set of prime tests can only reduce the normalized
upper main term. The statement avoids dividing by a local product. -/
theorem restrict_main (hh : ∀ p, 0 ≤ h p) (hle : ∀ p, h p ≤ g p)
    (hg : ∀ p, g p ≤ 1) :
    V g C.primes * upper C h ≤ V h C.primes * upper C g := by
  have hv : ∀ P, 0 ≤ V g P := fun _ => prod_nonneg fun p _ => sub_nonneg.mpr (hg p)
  have hw : ∀ P, 0 ≤ V h P := fun _ =>
    prod_nonneg fun p _ => sub_nonneg.mpr ((hle p).trans (hg p))
  rw [prefix_identity, prefix_identity, mul_add, mul_add, mul_comm (V g C.primes) (V h C.primes),
    mul_sum, mul_sum]
  apply add_le_add_left
  apply sum_le_sum
  intro b hb
  have ht : C.tail b ⊆ C.primes := subset_union_right.trans (C.inside b hb)
  have hx : V g C.primes * V h (C.tail b) ≤ V h C.primes * V g (C.tail b) := by
    have he (f : ℕ → ℝ) : V f C.primes = V f (C.primes \ C.tail b) * V f (C.tail b) :=
      (prod_sdiff ht).symm
    rw [he g, he h, mul_assoc, mul_assoc, mul_comm (V h (C.tail b)) (V g (C.tail b))]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod (fun p _ => sub_nonneg.mpr (hg p)) fun p _ => sub_le_sub_left (hle p) 1)
      (mul_nonneg (hv _) (hw _))
  rw [mul_left_comm, mul_left_comm (V h C.primes)]
  exact mul_le_mul (prod_le_prod (fun p _ => hh p) fun p _ => hle p)
    hx (mul_nonneg (hv _) (hw _)) (prod_nonneg fun p _ => (hh p).trans (hle p))

variable {ι : Type*} (T : Finset ι) (w : ι → Finset ℕ)

/-- Count each eligible split with nonempty witness set once, even
when several divisors work. Outside the eligible set take w empty. -/
def live := (T.filter fun i => w i ≠ ∅).card

theorem once : live T w + (T.filter fun i => w i = ∅).card = T.card := by
  unfold live
  rw [card_filter, card_filter, ← sum_add_distrib]
  exact (sum_congr rfl fun i _ => show (if w i ≠ ∅ then 1 else 0) +
    (if w i = ∅ then 1 else 0) = (1 : ℕ) by split_ifs <;> simp_all).trans (by simp)

/-- The diagonal correction counts all witnesses beyond the first. -/
theorem multiplicity : live T w + ∑ i ∈ T, ((w i).card - 1) = ∑ i ∈ T, (w i).card := by
  unfold live
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    omega
  · simp [not_ne_iff.mp h]

variable (A B : Cut) (l r : ι → ℕ → ℝ)

/-- The upper sieve in each of two disjoint prime ranges is nonnegative.
Only nonempty rows have to pass the two tests. -/
theorem live_le (hl : ∀ i ∈ T, ∀ p, l i p ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ i ∈ T, ∀ p, r i p ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ i ∈ T, w i ≠ ∅ → l i = 0 ∧ r i = 0) :
    (live T w : ℝ) ≤ ∑ i ∈ T, upper A (l i) * upper B (r i) := by
  unfold live
  rw [card_filter, Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  have h1 := majorant A (l i) (hl i hi)
  have h2 := majorant B (r i) (hr i hi)
  have h0 : 0 ≤ V (l i) A.primes := prod_nonneg fun p _ => sub_nonneg.mpr (hl i hi p).2
  have h0' : 0 ≤ V (r i) B.primes := prod_nonneg fun p _ => sub_nonneg.mpr (hr i hi p).2
  refine le_trans ?_ (mul_le_mul h1 h2 h0' (h0.trans h1))
  split_ifs with h
  · obtain ⟨hl',hr'⟩ := hz i hi h
    simp [V, hl', hr']
  · simpa only [Nat.cast_zero] using mul_nonneg h0 h0'

/-- The sign of each summand is retained. The distribution theorem
bounds this sum as a whole. -/
def discrepancy (g h : ℕ → ℝ) : ℝ :=
  ∑ s ∈ kept A, ∑ t ∈ kept B,
    ((∑ i ∈ T, term (l i) s * term (r i) t) - T.card * (term g s * term h t))

theorem transfer :
    ∑ i ∈ T, upper A (l i) * upper B (r i) =
      T.card * (upper A g * upper B h) + discrepancy T A B l r g h := by
  have expand (f k : ℕ → ℝ) :
      upper A f * upper B k = ∑ s ∈ kept A, ∑ t ∈ kept B, term f s * term k t := by
    unfold upper
    rw [sum_mul]
    simp only [mul_sum]
  unfold discrepancy
  simp only [expand, sum_sub_distrib, mul_sum]
  rw [sum_comm, add_comm, sub_add_cancel]
  exact sum_congr rfl fun _ _ => sum_comm

/-- An eligible neighbor has no successful small-prime test. -/
def test (P : Finset ℕ) (m p : ℕ) : ℝ := if p ∈ P ∧ p ∣ m then 1 else 0

theorem test_range (P : Finset ℕ) (m p : ℕ) :
    test P m p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold test
  split_ifs <;> simp

theorem test_zero {u m : ℕ} (hm : OvertoneLedger.eligible u m) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ u) : test P m = 0 := by
  ext p
  refine if_neg fun h => ?_
  have hmem := Nat.mem_primeFactors.mpr ⟨(hp p h.1).1,h.2,hm.2.1.ne_zero⟩
  exact (not_lt.mpr (hp p h.1).2) (hm.2.2.2 p hmem)

open Classical in
def witnesses (X u : ℕ) (K M : ι → ℕ) (i : ι) : Finset ℕ :=
  if OvertoneLedger.eligible u (M i) then AbsentDivisors.choices X (K i) (M i) else ∅

/-- K is the product of the two small parts. T is indexed by splits
before testing the neighbor M. No divisor multiplicity enters the bound. -/
theorem hit_bound (X u : ℕ) (K M : ι → ℕ)
    (ha : ∀ p ∈ A.primes, p.Prime ∧ p ≤ u) (hb : ∀ p ∈ B.primes, p.Prime ∧ p ≤ u) :
    (live T (witnesses X u K M) : ℝ) ≤
      T.card * (upper A g * upper B h) +
        discrepancy T A B (test A.primes ∘ M) (test B.primes ∘ M) g h := by
  rw [← transfer]
  apply live_le
  · exact fun _ _ _ => test_range _ _ _
  · exact fun _ _ _ => test_range _ _ _
  intro i _ hi
  by_cases hm : OvertoneLedger.eligible u (M i)
  · exact ⟨test_zero hm _ ha, test_zero hm _ hb⟩
  · simp [witnesses,hm] at hi

/-- The arithmetic for a full-region replacement with a sharper estimate
on a disjoint band. Epsilon collects the analytic errors after rescaling. -/
theorem signed_cost {cost J band hits err : ℝ}
    (hu : cost ≤ 2*((10/3)*(J-band)+hits)+err)
    (hj : J ≤ 0.36359) (hs : 0.00755 ≤ (10/3)*band - hits) :
    cost ≤ 2.409 + err := by
  linarith

theorem wide_target {cost W err : ℝ}
    (hu : cost ≤ (10/3)*W + err) (hw : W ≤ 0.188099) :
    cost ≤ 0.627 + err := by
  linarith

/-- Adding a small-prime modulus of exponent at most δ/2 in the first
factor preserves Pascadi's three inequalities in logarithmic coordinates. -/
theorem modulus_slack {n q₁ q₂ q₃ b δ ε : ℝ} (hd : 0 < δ) (he : 40*ε ≤ δ)
    (h1 : q₁ ≤ n-δ) (h2 : 2*n+q₂+2*q₃ ≤ 1-δ)
    (h3 : 2*n+5*q₂+2*q₃ ≤ 2-δ) (hb : b ≤ δ/2) :
    q₁+b ≤ n-ε ∧ 2*n+q₂+2*q₃ ≤ 1-15*ε ∧ 2*n+5*q₂+2*q₃ ≤ 2-40*ε := by
  constructor
  · linarith
  constructor <;> linarith

/-- The least part supplies the short prime variable on every ordered split. -/
theorem short_factor {c d e X : ℕ} (hcd : c < d) (hde : d < e) (ht : c*d*e ≤ X) :
    c^3 ≤ X := by
  rw [pow_succ, sq]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) hcd.le) (hcd.trans hde).le).trans ht

end
end BitstringSieve.HitSplits
