import FirstFailure
import SparseComparison

/-!
# Embedding the exceptional-label energy in the selected torus edges

All labels have global ordinals. A later outlier contributes exactly once
for each earlier endpoint. The normalisation 10^16 is the one in
Tilt.Sweep.surplus.
-/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Later
open Tilt Tilt.Sweep Tilt.Pairs Tilt.Damping

variable {N M r L : ℕ} {n : ℕ → ℕ} {b : Labels}
    {ρ : Radii} {x : T r} {d : ℕ → ℝ} {P : Finset (Edge r)}
    {a R : Edge r → ℝ} {idx : ℕ → Fin r}

abbrev Tag := Σ _l : ℕ, ℕ × ℕ

def tags (N L : ℕ) (n : ℕ → ℕ) (b : Labels) : Finset Tag :=
  (range L).sigma (fun l => b l ×ˢ range (prior N n l))

def edgeOf (idx : ℕ → Fin r) (q : Tag) : Edge r := (idx q.2.1,idx q.2.2)

def nodes (ρ : Radii) (x : T r) (idx : ℕ → Fin r) (i : ℕ) : ℂ :=
  (directions ρ x (idx i)).val

theorem tags_mem (l i j : ℕ) :
    (⟨l,(i,j)⟩ : Tag) ∈ tags N L n b ↔ l < L ∧ i ∈ b l ∧ j < prior N n l := by
  simp [tags]

/-- Only the later coordinate determines the block. -/
theorem distinct_tags (rank : prior N n L ≤ r)
    (localLabel : ∀ l < L, ∀ i ∈ b l, prior N n l ≤ i ∧ i < prior N n (l+1))
    (indexing : ∀ i < r, (idx i).val = i) :
    Set.InjOn (edgeOf idx) (tags N L n b : Set Tag) := by
  rintro ⟨l,i,j⟩ hl ⟨k,u,v⟩ hk eq
  obtain ⟨hl,hi,hj⟩ := (tags_mem l i j).mp hl
  obtain ⟨hk,hu,hv⟩ := (tags_mem k u v).mp hk
  obtain ⟨il,ir⟩ := localLabel l hl i hi
  obtain ⟨ul,ur⟩ := localLabel k hk u hu
  have lcap : prior N n (l+1) ≤ r := (prior_mono hl).trans rank
  have kcap : prior N n (k+1) ≤ r := (prior_mono hk).trans rank
  have first : idx i = idx u := congrArg Prod.fst eq
  have second : idx j = idx v := congrArg Prod.snd eq
  have ei : i = u := (indexing i (by omega)).symm.trans
    ((congrArg Fin.val first).trans (indexing u (by omega)))
  have ej : j = v := (indexing j (by omega)).symm.trans
    ((congrArg Fin.val second).trans (indexing v (by omega)))
  have el : l = k := by
    rcases lt_trichotomy l k with lt|e|gt
    · have p : prior N n (l+1) ≤ prior N n k := prior_mono lt
      omega
    · exact e
    · have p : prior N n (k+1) ≤ prior N n l := prior_mono gt
      omega
  subst k
  subst u
  subst v
  rfl

theorem edge_weight (ρ : Radii) (x : T r) (idx : ℕ → Fin r) (l i j : ℕ)
    (hδ : (M:ℝ)^(a (idx i,idx j)) = d l)
    (hR : R (idx i,idx j) = (prior N n l : ℝ)) :
    angular N n M d (nodes ρ x idx) l i j / 10^16 =
      surplus (angle ρ x (idx i,idx j)) ((M:ℝ)^(a (idx i,idx j))) M (R (idx i,idx j)) := by
  have eq := Damping.dist (directions ρ x) (idx i) (idx j) 1
  simp only [Chord.D,pow_one] at eq
  simp only [angular,nodes,surplus,V,U,angle,hδ,hR,eq,div_pow]

theorem surplus_nonnegative (z : Chord.Circle) (δ : ℝ) (m : ℕ) (c : ℝ) :
    0 ≤ surplus z δ m c := by
  have h : 0 ≤ ‖z.val-1‖^2 / δ^2 := by positivity
  unfold surplus V U
  exact div_nonneg (add_nonneg (Real.log_nonneg (le_add_of_nonneg_right h))
    (mul_nonneg (by positivity) (le_min zero_le_one h))) (by positivity)

theorem subenergy (ρ : Radii) (x : T r)
    (rank : prior N n L ≤ r)
    (localLabel : ∀ l < L, ∀ i ∈ b l, prior N n l ≤ i ∧ i < prior N n (l+1))
    (indexing : ∀ i < r, (idx i).val = i)
    (links : ∀ l < L, ∀ i ∈ b l, ∀ j < prior N n l, (idx i,idx j) ∈ P ∧
      (M:ℝ)^(a (idx i,idx j)) = d l ∧ R (idx i,idx j) = (prior N n l : ℝ)) :
    total N n (angular N n M d (nodes ρ x idx)) b L / 10^16 ≤
      ∑ e ∈ P, surplus (angle ρ x e) ((M:ℝ)^(a e)) M (R e) := by
  let w (e : Edge r) := surplus (angle ρ x e) ((M:ℝ)^(a e)) M (R e)
  have sub : (tags N L n b).image (edgeOf idx) ⊆ P := by
    intro e he
    obtain ⟨⟨l,i,j⟩,ht,rfl⟩ := mem_image.mp he
    obtain ⟨hl,hi,hj⟩ := (tags_mem l i j).mp ht
    exact (links l hl i hi j hj).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := w) sub
    (fun e _ _ => surplus_nonnegative _ _ _ _))
  rw [sum_image (distinct_tags rank localLabel indexing)]
  unfold tags total
  rw [sum_sigma,sum_div]
  refine le_of_eq (sum_congr rfl (fun l hl => ?_))
  rw [sum_product,sum_div]
  refine sum_congr rfl (fun i hi => ?_)
  unfold cost
  rw [sum_div]
  refine sum_congr rfl (fun j hj => ?_)
  have h := links l (mem_range.mp hl) i hi j (mem_range.mp hj)
  exact edge_weight ρ x idx l i j h.2.1 h.2.2

/-- Finite fitted parameters and geometric tests on actual phases.
The maps a,R are the exponents and earlier counts in Pairs.sparse. -/
structure Plan (M N L : ℕ) (n : ℕ → ℕ) (b s : Labels) (far : Finset ℕ)
    (D B : ℝ) (ρ : Radii) (x : T r) (P : Finset (Edge r)) (a R : Edge r → ℝ) where
  idx : ℕ → Fin r
  d : ℕ → ℝ
  σ : ℕ → ℝ
  J : ℕ → ℝ
  t : ℝ
  v : ℝ
  c : ℂ
  rank : prior N n L ≤ r
  localLabel : ∀ l < L, ∀ i ∈ b l, prior N n l ≤ i ∧ i < prior N n (l+1)
  indexing : ∀ i < r, (idx i).val = i
  links : ∀ l < L, ∀ i ∈ b l, ∀ j < prior N n l, (idx i,idx j) ∈ P ∧
      (M:ℝ)^(a (idx i,idx j)) = d l ∧ R (idx i,idx j) = (prior N n l : ℝ)
  hN : 0 < N
  ht : 0 ≤ t
  htop : t ≤ M
  hv : 0 ≤ v
  hD : 0 ≤ D
  he : 0 ≤ B
  gap : (prior N n L : ℝ)^2 + (1+4*D^2)*v*M ≤ t
  small : 40*D^2*v ≤ 1
  error : 160*B*prior N n L ≤ M
  sizes : ∀ l < L, 0 < n l ∧ (n l : ℝ) ≤ v * prior N n l
  params : ∀ l < L, 0 < d l ∧ 0 ≤ σ l ∧
      (1-v)*(n l : ℝ) ≤ prior N n l * J l ∧ prior N n l * J l ≤ n l ∧
      (t*J l-(prior N n l : ℝ)*n l)*σ l^2 = (n l : ℝ)^2
  hf : far.card ≤ N
  hb : ∀ l < L, (b l).card ≤ n l
  sub : ∀ l < L, s l ⊆ b l
  top : ∀ l < L, ∀ j < N, j ∉ far → ‖nodes ρ x idx j - c‖ ≤ D*(d l*σ l)
  separation : ∀ l < L, ∀ k < l, d k ≤ D*(d l*σ l)
  complete : ∀ k < L, ∀ i, prior N n k ≤ i → i < prior N n (k+1) →
      d k ≤ ‖nodes ρ x idx i - c‖ → i ∈ s k
  out : ∀ l < L, ∀ i ∈ b l, 2*(D*(d l*σ l)) ≤ ‖nodes ρ x idx i - c‖
  severe : ∀ l < L, ∀ i ∈ s l, d l ≤ ‖nodes ρ x idx i - c‖

variable {s : Labels} {far : Finset ℕ} {D B : ℝ}

/-- Normalised lower bound after allowing for distant top labels. -/
def net (M N L : ℕ) (n : ℕ → ℕ) (b s : Labels) (far : Finset ℕ) (D B : ℝ) :=
  (D^2/4 * budget n b L + B*((far.card : ℝ) + count s L)
       - ((M:ℝ)/8)/N * far.card) / 10^16

theorem weighted (p : Plan M N L n b s far D B ρ x P a R) :
    net M N L n b s far D B ≤
    ∑ e ∈ P, surplus (angle ρ x e) ((M:ℝ)^(a e)) M (R e) := by
  have h := canonical (nodes ρ x p.idx) p.c p.d p.σ p.J p.hN (Nat.cast_nonneg M)
    p.ht p.htop p.hv p.hD p.he p.gap p.small p.error p.sizes p.params
    p.hf p.hb p.sub p.top p.separation p.complete p.out p.severe
  exact (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr h)
    (by norm_num : (0:ℝ) ≤ 10^16)).trans (subenergy ρ x p.rank p.localLabel p.indexing p.links)

/-- Reserve one half of the factor 2 in the sparse exponent for
within-block pair costs. The other half already yields the net gain. -/
theorem sparse_weighted (q : Shift.Sample) (f : ℕ → ℕ) (reg : Regular (index q.u) q.M f)
    (σ : Radii) (y : T r) (hr : 0 < r) (rk : 200*r^2 ≤ 129*q.M)
    (J : Finset (Fin r)) (kept : ∀ i ∉ J, node ρ x i = node σ y i)
    (bound : cap σ y (standard q.M))
    (core : ∀ k, 1 ≤ k → k ≤ standard q.M → cluster σ y k)
    (orient : Disjoint P (P.image Prod.swap))
    (ch : ∀ e ∈ P, Geometry q.M ρ x σ y e (a e) (R e))
    (p : Plan q.M N L n b s far D B ρ x P a R) :
    low ρ x f (power σ y) (standard q.M) * (∏ e ∈ P, factor ρ x e)^2 ≤
      exp (remainder ρ σ x y f (standard q.M) J P -
        (∑ e ∈ P, surplus (angle ρ x e) ((q.M:ℝ)^(a e)) q.M (R e)) -
          net q.M N L n b s far D B) := by
  apply (Pairs.sparse ρ σ x y f q reg hr rk J kept bound core P orient a R ch).trans
  exact Real.exp_le_exp.mpr (by linarith only [weighted p])

#print axioms distinct_tags
#print axioms edge_weight
#print axioms subenergy
#print axioms weighted
#print axioms sparse_weighted

end OPAC038.Torus.Iterated.Later
