import TupleTransfer.CollisionTest

/-!
# Two useful choices of the buffer

Through √x use (x+1)/u. At the incomplete cutoff use the much
larger M/√log x, where M is the sieve prediction at u.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

def fullBuffer (z : ℕ → ℕ) (x : ℕ) := ((x:ℝ)+1) / z x

def nearBuffer (H : Finset ℕ) (z : ℕ → ℕ) (x : ℕ) :=
  expectedStarts H x (z x) / rootLog x

theorem loglog_small :
    Tendsto (fun x : ℕ => log (log x) / log x) atTop (𝓝 0) := by
  have hh : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact hh.comp Mertens.log_grows

theorem log_density_small (s : Start H z α K d) :
    Tendsto (fun x : ℕ => log (rho H (z x)) / log x) atTop (𝓝 0) := by
  have ht := ((depth_density H s.depth s.ap).log (main_pos s.adm s.ap).ne').div_atTop
    Mertens.log_grows
  have hh := ht.sub (loglog_small.const_mul (H.card:ℝ))
  rw [mul_zero,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [Mertens.log_grows.eventually_gt_atTop 0] with x hx
  rw [log_mul (rho_pos s.adm _).ne' (pow_pos hx _).ne',log_pow,add_div,
    mul_div_assoc,add_sub_cancel_right]

theorem full_scale (s : Start H z α K d) :
    Tendsto (fun x : ℕ => log (expectedStarts H x (z x) / fullBuffer z x) / log x)
      atTop (𝓝 α) := by
  have hz := s.depth
  unfold LogDepth at hz
  have he := (log_density_small s).add hz
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [(s.depth.grows s.ap).eventually (eventually_gt_atTop 0)] with x hx
  have hp : (0:ℝ) < z x := by exact_mod_cast hx
  simp only [Pi.add_apply,expectedStarts,fullBuffer]
  rw [show ((x:ℝ)+1) * rho H (z x) / (((x:ℝ)+1)/z x) = rho H (z x) * z x
    by field_simp; ring,log_mul (rho_pos s.adm _).ne' hp.ne',add_div]

theorem near_scale (s : Start H z α K d) :
    Tendsto (fun x : ℕ => log (expectedStarts H x (z x) / nearBuffer H z x) / log (log x))
      atTop (𝓝 (1/2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [s.segments,Mertens.log_grows.eventually_gt_atTop 1] with x seg hx
  have hp := seg.initial
  have hh := log_pos hx
  rw [nearBuffer,div_div_cancel₀ hp.ne',rootLog,log_sqrt (by linarith : 0 ≤ log x)]
  field_simp

theorem buffer_order (s : Start H z α K d) :
    ∀ᶠ x in atTop, fullBuffer z x ≤ nearBuffer H z x := by
  have ht := (full_scale s).eventually_const_lt (half_lt_self s.ap)
  have he := loglog_small.eventually_lt_const s.ap
  filter_upwards [ht,he,s.segments,Mertens.log_grows.eventually_gt_atTop 0,
    (s.depth.grows s.ap).eventually (eventually_gt_atTop 0)] with x hh hl seg hp hz
  have hb : 0 < fullBuffer z x := div_pos (by positivity) (Nat.cast_pos.mpr hz)
  have hr : 0 < rootLog x := Real.sqrt_pos.mpr hp
  have hu : log (rootLog x) ≤ log (expectedStarts H x (z x) / fullBuffer z x) := by
    rw [rootLog,log_sqrt hp.le]
    linarith only [(div_lt_iff₀ hp).mp hl,(lt_div_iff₀ hp).mp hh]
  have hg := (log_le_log_iff hr (div_pos seg.initial hb)).mp hu
  rw [nearBuffer,le_div_iff₀ hr,mul_comm]
  exact (le_div_iff₀ hb).mp hg

end
end TupleTransfer.Lower.Collision
