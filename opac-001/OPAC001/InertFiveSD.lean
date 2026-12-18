/-
`Res5` is exactly `starPerm` fixedness for `m = 5` (draft, local only).
-/
import OPAC001.CarryFive
import OPAC001.InertFive

namespace OPAC001
namespace InertFive

/-- **Exact residual criterion.** For a partition with Durfee data `(d, a, b)`, `starPerm`
(`m = 5`) fixes it iff the data satisfies `Res5`. -/
theorem not_sd5_iff {n d : ℕ} {a b : ℕ → ℕ} (p : Nat.Partition n)
    (hp : sortedParts p = dlist d a b) (ha : Supp d a) (hb : Supp d b) :
    ¬ SD5 p ↔ Res5 d a b := by
  constructor
  · intro h
    unfold SD5 StarDomain BlockDomain GDomainS CrystalDomainO GSAny at h
    rw [hp, durf_dlist, armOf_dlist _ ha, legOf_dlist _ hb] at h
    simp only [not_or] at h
    obtain ⟨hB, h2, h3, hC⟩ := h
    have hnb : ∀ i < d, ¬ InBlock 5 (a i + b i) (a i) := fun i hi hin => hB ⟨i, hi, hin⟩
    have h2' : ∀ q, cand2 d q → ¬ sTable52.CM (gMs 5 2 (sz a b) q) (gE0 5 2 a b q) :=
      fun q hq hQ => h2 ⟨hnb, trivial, q, hq, hQ⟩
    have h3' : ∀ q, cand3 d q → ¬ sTable53.CM (gMs 5 3 (sz a b) q) (gE0 5 3 a b q) := by
      intro q hq hQ
      refine h3 ⟨hnb, ?_, q, hq, hQ⟩
      rintro ⟨r, -, hr, hR⟩
      exact h2' r hr hR
    refine ⟨hnb, h2', h3', fun hc => hC ⟨hc, ?_⟩⟩
    unfold GDomainS
    rw [hp, durf_dlist, armOf_dlist _ ha, legOf_dlist _ hb]
    exact ⟨fun ⟨_, _, q, hq, hQ⟩ => h2' q hq hQ, fun ⟨_, _, q, hq, hQ⟩ => h3' q hq hQ⟩
  · rintro ⟨hnb, h2, h3, hc⟩
    exact not_sd5_of p hp ha hb hnb h2 h3 hc

end InertFive
end OPAC001
