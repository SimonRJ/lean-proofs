import AllDominateCount

/-! Both families of coordinate exceptions have density tending to zero.
Only finitely many small parts are tested at the finer threshold. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Singletons Limit
variable {n : ℕ}


theorem exponential_tail {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => exp (-(c*log (n:ℝ)))) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
    (Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

def spikeError (n : ℕ) :=
  2*exp (-(5/4*log (n:ℝ))) + (8*10^10)*exp (-(3/(4*10^6)*log (n:ℝ)))

theorem spikeError_limit : Tendsto spikeError atTop (𝓝 0) := by
  have u := (exponential_tail (by norm_num : (0:ℝ) < 5/4)).const_mul 2
  have v := (exponential_tail (by norm_num : (0:ℝ) < 3/(4*10^6))).const_mul (8*10^10)
  simpa only [mul_zero,zero_add] using u.add v

theorem spikeError_eq (hn : 0 < n) :
    (n:ℝ) * (2 * exp (-(1-1/4)*(3*lengthScale n*log (n:ℝ))/lengthScale n)) +
      ((↑(4*10^10:ℕ)):ℝ) * (2 * exp (-(1-1/4)*(lengthScale n*log (n:ℝ)/10^6)/lengthScale n)) =
      spikeError n := by
  have lp : 0 < (lengthScale n:ℝ) := by exact_mod_cast length_positive hn
  have x : -(1-1/4)*(3*lengthScale n*log (n:ℝ))/lengthScale n =
      -(5/4*log (n:ℝ)) + -(log (n:ℝ)) := by field_simp; ring
  have y : -(1-1/4)*(lengthScale n*log (n:ℝ)/10^6)/lengthScale n =
      -(3/(4*10^6)*log (n:ℝ)) := by field_simp; ring
  rw [x,y,exp_add,exp_neg (log (n:ℝ)),exp_log (by positivity),spikeError]
  push_cast
  field_simp
  ring

theorem spike_share (hn : 3 ≤ n) (rat : RatioBound n) :
    badShare spikeBad n ≤ spikeError n := by
  have h := log_natCast_nonneg n
  have np : 0 < n := by omega
  have u := manyOver_count np rat
    (by positivity : 0 ≤ 3*lengthScale n*log (n:ℝ)) n
  have v := manyOver_count np rat
    (by positivity : 0 ≤ lengthScale n*log (n:ℝ)/10^6) (4*10^10)
  have e := union_length (n:=n) (manyOver (3*lengthScale n*log (n:ℝ)) n)
    (manyOver (lengthScale n*log (n:ℝ)/10^6) (4*10^10))
  have r := (Nat.cast_le (α:=ℝ)).mpr e
  rw [Nat.cast_add] at r
  have pp : 0 < (p n:ℝ) := by
    exact_mod_cast (show 0 < p n by have := SignRow.sign_lt_half n hn;omega)
  rw [badShare,pct,div_le_iff₀ pp,← spikeError_eq np,mul_comm,mul_add]
  exact r.trans (add_le_add u v)

#print axioms spikeError_limit
#print axioms spike_share
end OPAC038.Tilt.ExactDegree
