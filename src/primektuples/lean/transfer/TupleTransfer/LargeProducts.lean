import TupleTransfer.OffsetCredits

/-!
# Large products on a single member

If pq(u+1) exceeds the largest shifted integer, a sifted multiple
of pq has cofactor one. There is at most one start per offset.
Keep all intersections where the primes hit different members.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

def omitTogether (H : Finset ℕ) (x u i j n : ℕ) :=
  x + width H < trial i * trial j * (u+1) ∧
    ∃ h ∈ H, trial i ∣ n+h ∧ trial j ∣ n+h

instance (H : Finset ℕ) (x u i j : ℕ) : DecidablePred (omitTogether H x u i j) :=
  fun _ => by unfold omitTogether; infer_instance

theorem forced_product (hu : 2 ≤ u) (hn : n ∈ sifted H u x) (hij : j ≠ i)
    {h : ℕ} (hh : h ∈ H) (hi : trial i ∣ n+h) (hj : trial j ∣ n+h)
    (ht : x + width H < trial i * trial j * (u+1)) :
    n+h = trial i * trial j := by
  obtain ⟨hl,hc⟩ := mem_filter.mp hn
  have hd : trial i ≠ trial j := fun he => hij (Nat.succ.inj (prm_strictMono.injective he)).symm
  have hp := (Nat.coprime_primes (prm_succ_prime i) (prm_succ_prime j)).mpr hd
  obtain ⟨m,hm⟩ := hp.mul_dvd_of_dvd_of_dvd hi hj
  have hm' : m < u+1 := by
    refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le (prm (i+1) * prm (j+1)))
    rw [← hm]
    exact (Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hl)) (le_width hh)).trans_lt ht
  have he : m = 1 := by
    by_contra hm1
    have hz : m ≠ 0 := by
      intro hz
      exact coprime_primorial_iff.mp (hc h hh) 2 Nat.prime_two hu (by simp [hm,hz])
    have hv : m.minFac ≤ u := (Nat.minFac_le (by omega)).trans (Nat.le_of_lt_succ hm')
    refine coprime_primorial_iff.mp (hc h hh) _ (Nat.minFac_prime hm1) hv ?_
    rw [hm]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
  rwa [he,mul_one] at hm

theorem omitted_card (hu : 2 ≤ u) (hij : j ≠ i) (hs : S ⊆ sifted H u x) :
    (S.filter (omitTogether H x u i j)).card ≤ H.card := by
  have he : S.filter (omitTogether H x u i j) ⊆
      H.image (fun h => trial i * trial j - h) := by
    intro n hn
    obtain ⟨hn,ht,h,hh,hi,hj⟩ := mem_filter.mp hn
    exact mem_image.mpr ⟨h,hh,by rw [← forced_product hu (hs hn) hij hh hi hj ht,
      Nat.add_sub_cancel]⟩
  exact (card_le_card he).trans card_image_le

theorem stages_card (u y : ℕ) : (stages u y).card ≤ y := by
  rw [stages,Nat.card_Ico]
  rcases Depth.cutoff_le y with h|h
  · exact (Nat.sub_le _ _).trans ((prm_strictMono.id_le _).trans h)
  omega

end
end TupleTransfer.Lower.Collision
