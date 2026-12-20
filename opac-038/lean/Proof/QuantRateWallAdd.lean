import EmpiricalKernels

/-! Budgets for empirical kernel representations add. Summability is
proved from the two-axis coefficient estimates before interchanging the
sum and the two series. -/
noncomputable section
namespace OPAC038.Torus.Iterated.Fitted.Spin.Empirical
open Shift

variable {a : Sample} {R K L : ℝ} {i j : Block a} {x : Coord a i} {y : Coord a j} {u v : ℂ}

theorem Represented.nonneg (h : Represented R K i j x y u) (hR : 1 ≤ R) : 0 ≤ K := by
  obtain ⟨c,hc,_⟩ := h
  have h₀ := (norm_nonneg _).trans (hc 1 1 one_pos one_pos)
  rw [le_div_iff₀ (by positivity : 0 < (4*R)^(1+1:ℕ))] at h₀
  linarith only [h₀]

theorem Represented.mono (h : Represented R K i j x y u) (hR : 1 ≤ R) (hK : K ≤ L) :
    Represented R L i j x y u := by
  obtain ⟨c,hc,e⟩ := h
  refine ⟨c,fun p q hp hq => (hc p q hp hq).trans ?_,e⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) (by positivity)

theorem Represented.add (h : Represented R K i j x y u) (g : Represented R L i j x y v)
    (hR : 1 ≤ R) : Represented R (K+L) i j x y (u+v) := by
  have hK := h.nonneg hR
  have hL := g.nonneg hR
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := g
  obtain ⟨sa,_⟩ := fluctAt_norm hR i x
  obtain ⟨sb,_⟩ := fluctAt_norm hR j y
  have hr : 0 < R := by linarith
  have sc := (KernelPair.bound hr (by positivity : 0 ≤ 4*K)
    (fluctAt_zero a R i x) (fluctAt_zero a R j y) sa sb hc).1
  have sd := (KernelPair.bound hr (by positivity : 0 ≤ 4*L)
    (fluctAt_zero a R i x) (fluctAt_zero a R j y) sa sb hd).1
  refine ⟨fun p q => c p q + d p q,?_,?_⟩
  · intro p q hp hq
    rw [mul_add,add_div]
    exact (norm_add_le _ _).trans (add_le_add (hc _ _ hp hq) (hd _ _ hp hq))
  · rw [← Summable.tsum_add sc.of_norm sd.of_norm]
    exact tsum_congr (fun p => by simp only [KernelPair.term,add_mul])

#print axioms Represented.mono
#print axioms Represented.add
end OPAC038.Torus.Iterated.Fitted.Spin.Empirical
