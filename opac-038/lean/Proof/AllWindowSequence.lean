import AllSubsequence

/-! Moving-window theorem along arbitrary increasing degree sequences. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter

variable {N : ℕ → ℕ} {e : ℕ → List ℕ} {x : ℝ}

def Along (N : ℕ → ℕ) (e : ℕ → List ℕ) : Prop :=
  ∃ (bad : ℕ → P → Bool) (ε : ℕ → ℝ),
    Tendsto (missed N bad) atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ k f, Profile (N k) f → bad k f = false →
      1 ≤ f 1 ∧ CentralComparison (N k) (e k) f (ε k)

theorem along_limits (hs : StrictMono N) (hx : 0 < x)
    (last : ∀ k, (e k).getLast? = some 1)
    (hr : Tendsto (fun k => square e k / √(N k:ℝ)) atTop (𝓝 x))
    (h : Along N e) :
    Tendsto (fun k => rawShare (N k) (e k)) atTop (𝓝 (predicted x)) ∧
    Tendsto (fun k => (vanishing (N k) (e k):ℝ) / Nat.card (Classes (N k))) atTop (𝓝 0) := by
  obtain ⟨bad,ε,hb,hε,good⟩ := h
  let δ (k : ℕ) := 2*(|ε k| * √(N k:ℝ))
  have hn := hs.tendsto_atTop
  have er : Tendsto (fun k => δ k / √(N k:ℝ)) atTop (𝓝 0) := by
    have a := hε.abs.const_mul 2
    rw [abs_zero,mul_zero] at a
    apply a.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk
    change 2*|ε k| = δ k / √(N k:ℝ)
    rw [eq_div_iff (by positivity),mul_assoc]
  have l : Tendsto (fun k => (square e k-δ k)/√(N k:ℝ)) atTop (𝓝 x) := by
    simpa only [sub_div,sub_zero] using hr.sub er
  have u : Tendsto (fun k => (square e k+δ k)/√(N k:ℝ)) atTop (𝓝 x) := by
    simpa only [add_div,add_zero] using hr.add er
  obtain ⟨L,eqL,tL⟩ := complete_scale hs _ l
  obtain ⟨U,eqU,tU⟩ := complete_scale hs _ u
  obtain ⟨hl,tl,_⟩ := rounding hx tL
  obtain ⟨hu,_,tu⟩ := rounding hx tU
  refine subseq_squeeze hn (l:=fun n => lower (L n)) (u:=fun n => upper (U n)) tl tu hb ?_
  filter_upwards [hn.eventually hl,hn.eventually hu,
      hε.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))] with k lo hi he
  refine ⟨last k,?_⟩
  intro f hf ok
  obtain ⟨one,b⟩ := good k f hf ok
  obtain ⟨pos,c⟩ := (b.ratios he.le).cancel (by positivity)
  change |(B (N k) (e k) f:ℝ)-square e k*(A (N k) (e k) f:ℝ)| ≤ δ k * (A (N k) (e k) f:ℝ) at c
  have v := mul_lt_mul_of_pos_right (lower_bounds lo).2 pos
  have w := mul_le_mul_of_nonneg_right (upper_bounds hi).1 pos.le
  rw [eqL] at v
  rw [eqU] at w
  obtain ⟨left,right⟩ := abs_le.mp c
  refine ⟨one,by exact_mod_cast pos,?_,?_⟩
  · have a : (lower (L (N k)):ℝ)*A (N k) (e k) f < B (N k) (e k) f := by
      rw [eqL];linarith only [left,v]
    exact_mod_cast a
  · have a : (B (N k) (e k) f:ℝ) ≤ (upper (U (N k)):ℝ)*A (N k) (e k) f := by
      rw [eqU];linarith only [right,w]
    exact_mod_cast a

#print axioms along_limits
end OPAC038.Limit
