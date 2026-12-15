import SparseComparison
import TwoStage

/-!
# The actual density, for any pair of lists differing on a subset

No logarithm of a possibly zero trace is taken. The square root of the
paid low product is taken by positivity. The touched top factor is
cancelled only after dealing with its zero set.
-/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Bands
open Tilt Tilt.Sweep Tilt.Growth Shift WindowLaw Character Reflection EqualBlock

variable {r K : ℕ} {ρ σ : Radii} {x y : T r} {f : ℕ → ℕ}

def tracePart (ρ : Radii) (x : T r) (f : ℕ → ℕ) (K : ℕ) :=
  ∏ i ∈ range K, ‖S ρ (i+1:ℕ) x‖ ^ cycles f (i+1)

theorem trace_nonneg : 0 ≤ tracePart ρ x f K :=
  prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

theorem trace_formula (hk : 1 ≤ K) :
    tracePart ρ x f K = ‖S ρ 1 x‖ ^ (f 1 - 1) * ‖highProduct ρ f (K-1) x‖ := by
  have q : tracePart ρ x f K = ∏ i ∈ Ico 1 (K+1), ‖S ρ (i:ℤ) x‖ ^ cycles f i := by
    rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel]
    simp only [tracePart,add_comm 1]
  rw [q,trace_range,show K-1+2=K+1 by omega,
    ← prod_Ico_consecutive _ (by decide : 1 ≤ 2) (by omega : 2 ≤ K+1),
    show Ico 1 2 = ({1} : Finset ℕ) by decide,prod_singleton]
  congr 1
  exact prod_congr rfl (fun k hk => by
      have h := (mem_Ico.mp hk).1
      simp [cycles,show k ≠ 1 by omega])

theorem trace_positive (ref : reference (Pairs.power σ y) K r) :
    0 < tracePart σ y f K :=
  prod_pos fun i hi => pow_pos (ref _ (by omega) (mem_range.mp hi)).1 _

theorem low_eq :
    Pairs.low ρ x f (Pairs.power σ y) K = (tracePart ρ x f K / tracePart σ y f K)^2 := by
  unfold Pairs.low tracePart Pairs.power
  rw [← prod_div_distrib,← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← div_pow,← pow_mul,← pow_mul,Nat.mul_comm]

theorem drop_square {a b v w : ℝ} (hb : 0 < b)
    (h : (a/b)^2 * v^2 ≤ exp w) :
    a*v ≤ exp (w/2)*b := by
  have e : (a*v/b)^2 ≤ exp (w/2)^2 := by
    rw [← exp_nat_mul,show ((2:ℕ):ℝ)*(w/2) = w by push_cast; ring]
    rw [show a*v/b = a/b*v by ring,mul_pow]
    exact h
  apply (div_le_iff₀ hb).mp
  by_contra! hlt
  exact (not_lt_of_ge e) (pow_lt_pow_left₀ hlt (exp_pos _).le (by decide))

variable (a : Sample)
theorem sharp_rank : 200*(rank a.row)^2 ≤ 129*a.M := by
  have z : a.ks = 2^firstIndex a.M :: second a.M :: a.L := by
    simp [Sample.ks,Sample.tail,Sample.fittedPlan,plan,Heights.shape,Saddle.startBlock]
  rw [← a.len,z,List.sum_cons,List.sum_cons,← Nat.add_assoc]
  exact a.g.upper

theorem cutoff_pos : 1 ≤ standard a.M := by
  have mp : 0 < a.M := by have := big_M a.S.toSampling;omega
  have z : 0 < standard a.M^5 := lt_of_lt_of_le (by positivity) (standard_range (big_M a.S.toSampling)).1
  by_contra! c
  rw [show standard a.M = 0 by omega] at z
  norm_num at z

abbrev Rank := rank a.row
abbrev Edges := Pairs.Edge (Rank a)
variable {a}
structure Change (a : Sample) (ρ : Radii) (x : T (Rank a)) where
  σ : Radii
  y : T (Rank a)
  labels : Finset (Fin (Rank a))
  kept : ∀ i ∉ labels, Damping.node ρ x i = Damping.node σ y i
  ref : reference (Pairs.power σ y) (standard a.M) (Rank a)
  P : Finset (Edges a)
  orient : Disjoint P (P.image Prod.swap)
  scaleExp : Edges a → ℝ
  earlier : Edges a → ℝ
  geometry : ∀ e ∈ P, Pairs.Charged a.M ρ x (Pairs.power σ y) e (scaleExp e) (earlier e)

namespace Change
variable {ρ : Radii} {x : T (Rank a)} (d : Change a ρ x)

def cross := ∏ e ∈ d.P, Pairs.factor ρ x e
def gain := ∑ e ∈ d.P, surplus (Pairs.angle ρ x e) ((a.M:ℝ)^(d.scaleExp e)) a.M (d.earlier e)
def bill (f : ℕ → ℕ) :=
  Pairs.remainder ρ d.σ x d.y f (standard a.M) d.labels d.P / 2 - d.gain

theorem paid (h : Sweep.Regular (index a.u) a.M f) :
    0 < d.cross ∧ tracePart ρ x f (standard a.M) * d.cross ≤
      exp (d.bill f) * tracePart d.σ d.y f (standard a.M) := by
  constructor
  · apply prod_pos
    intro e he
    have t := Pairs.charged_edge h.paid a.rank_pos (sharp_rank a) d.ref (d.geometry e he)
    rw [Pairs.factor_eq ρ x e t.1]
    apply exp_pos
  · have t := Pairs.charged_product h.paid a.rank_pos (sharp_rank a)
      d.ref d.P d.orient d.scaleExp d.earlier d.geometry
    rw [low_eq,Pairs.remainder_exact ρ d.σ x d.y f _ a.rank_pos d.labels d.kept d.P d.orient] at t
    have g := drop_square (trace_positive d.ref) t
    unfold bill gain cross
    rw [sub_div, show ∀ v : ℝ, 2*v/2 = v from fun v => by ring] at g
    exact g
end Change


section recombine
variable {H : ℝ} {m : ℕ} {ρ : Radii} {x : T (Rank a)}
  (p : Frame a.M H m) (d : Change a ρ x)

/-- The factors of the original integrand other than the trace powers. -/
def outsidePart (a : Sample) (ρ : Radii) (x : T (Rank a)) (z : ℂ) : ℝ :=
  ‖mon ρ (target a.row) x‖ * ‖discriminant ρ (reverseAll 0 a.ks) x‖ *
    ‖discriminant ρ (roots (Rank a)) x‖ * ‖z‖

def touchedPart :=
  touched a.M p.X p.s p.a p.I * exp (-(a.x:ℝ) * ∑ i, p.s i)

def rest (z : ℂ) := outsidePart a ρ x z / (touchedPart p * d.cross)

def refMass (f : ℕ → ℕ) (z : ℂ) :=
  rest p d z * tracePart d.σ d.y f (standard a.M) * p.reference (index a.u) f a.x

def highBill := -((p.m:ℝ)*Saddle.startBlock a.M*H^2)/10737418240 +
        1/(a.M:ℝ) + p.m*Saddle.startBlock a.M*H

theorem exact_density (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (split : Split ρ x p.X p.s p.a p.A) (z : ℂ) :
    ‖weight ρ a.n f a.row a.ks x * z‖ =
      rest p d z * (tracePart ρ x f (standard a.M) * d.cross) *
        p.actual (index a.u) f a.x := by
  have eq : ‖weight ρ a.n f a.row a.ks x * z‖ =
      outsidePart a ρ x z * tracePart ρ x f (standard a.M) *
        rawProduct (index a.u) (standard a.M) f p.X p.s p.a p.A := by
    rw [trace_formula (cutoff_pos a)]
    simp only [outsidePart,weight,polynomial,norm_mul,norm_pow,split.high a.S.toSampling hf reg.estimates]
    unfold Rank
    ring
  rw [eq]
  by_cases h : touched a.M p.X p.s p.a p.I = 0
  · have mp : 0 < a.M := by have := big_M a.S.toSampling;omega
    have e := split.vanish mp h
    simp only [outsidePart,Rank,e,norm_zero,mul_zero,zero_mul,Frame.actual,h]
  have nz := (d.paid reg).1.ne'
  have t : touchedPart p ≠ 0 := mul_ne_zero h (exp_pos _).ne'
  have u : p.actual (index a.u) f a.x =
      touchedPart p * rawProduct (index a.u) (standard a.M) f p.X p.s p.a p.A := by
    rw [Frame.actual,topWeight,touchedPart,mul_assoc]
  rw [u, rest]
  generalize outsidePart a ρ x z = B
  generalize tracePart ρ x f (standard a.M) = L
  generalize rawProduct (index a.u) (standard a.M) f p.X p.s p.a p.A = Z
  field_simp
  ring

/-- This bound holds for every sampled regular column and every Jacobian.
    The reference is allowed to change on all of the deleted labels.
    It also covers the case where only later labels change. -/
theorem paid_with (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    {b : ℝ} (v : p.actual (index a.u) f a.x ≤ exp b * p.reference (index a.u) f a.x)
    (split : Split ρ x p.X p.s p.a p.A) (z : ℂ) :
    ‖weight ρ a.n f a.row a.ks x * z‖ ≤
      exp (b + d.bill f) * refMass p d f z := by
  obtain ⟨pp,q⟩ := d.paid reg
  have h : 0 ≤ rest p d z := by
    have nn := touched_nonneg a.M p.X p.s p.a p.I
    unfold rest touchedPart outsidePart
    positivity
  have pn : 0 ≤ tracePart d.σ d.y f (standard a.M) := trace_nonneg
  rw [exact_density p d hf reg split z]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left q h) v
    (p.actual_nn _ _ _) (by positivity)).trans ?_
  unfold refMass
  rw [Real.exp_add b]
  exact le_of_eq (by ring)

theorem combined (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M)
    (split : Split ρ x p.X p.s p.a p.A) (z : ℂ) :
    ‖weight ρ a.n f a.row a.ks x * z‖ ≤
      exp (highBill p + d.bill f) * refMass p d f z :=
  paid_with p d hf reg (Frame.fitted a.h a.S.toSampling a.g a.fit hf reg large size p) split z

/-- No outside density comparison is assumed. Only the residual factors
    have to fit the budget remaining after both frequency estimates. -/
theorem allowance (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (split : Split ρ x p.X p.s p.a p.A) (z : ℂ)
    {b w V : ℝ} (v : p.actual (index a.u) f a.x ≤ exp b * p.reference (index a.u) f a.x)
    (remaining : exp (b + d.bill f + 6*w) * refMass p d f z ≤ V) :
    ‖weight ρ a.n f a.row a.ks x * z‖ ≤ exp (-6*w)*V := by
  refine (paid_with p d hf reg v split z).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left remaining (exp_pos _).le)
  rw [← mul_assoc, ← exp_add, show -6*w+(b+d.bill f+6*w)= b+d.bill f by ring]

end recombine

end OPAC038.Torus.Iterated.Bands
