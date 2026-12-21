import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitBijection
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterHEBurnside

open Finset
open scoped Classical BigOperators

namespace StarterTwoLayer

open StarterResearch StarterEquivTransport

private theorem HE2_act (p : ℕ) [Fact p.Prime]
    (D : Finset (Fin p)) (hD : D.card ≤ p-1) :
    LecCross.Act (Subtype.val : Edge p → Sym2 (Vert p)) (HE2 p D) = Finset.univ := by
  classical
  ext v
  obtain ⟨u, rfl⟩ := (finToLayers p).surjective v
  rw [act_iff (finToLayers p) (edgeEquiv p) (feEnds p)
    (Subtype.val : Edge p → Sym2 (Vert p)) (fun _ => rfl)]
  rw [deletedGraph_act p D hD]
  simp only [mem_univ]

private theorem HE2_pm_iff (p : ℕ) [Fact p.Prime]
    (D : Finset (Fin p)) (hD : D.card ≤ p-1) (M : Finset (Edge p)) :
    LecCross.PM (Subtype.val : Edge p → Sym2 (Vert p)) (HE2 p D) M ↔
      perfect M ∧ M ⊆ HE2 p D := by
  classical
  constructor
  · rintro ⟨hsub, hdis, hcover⟩
    refine ⟨fun v => ?_, hsub⟩
    have hv : v ∈ LecCross.Act (Subtype.val : Edge p → Sym2 (Vert p)) (HE2 p D) := by
      rw [HE2_act p D hD]
      exact mem_univ _
    obtain ⟨e, he, hv'⟩ := hcover v hv
    refine ⟨e, ⟨he, hv'⟩, fun f hf => ?_⟩
    by_contra hne
    exact hdis f hf.1 e he ⟨hne, v, hf.2, hv'⟩
  · rintro ⟨hperfect, hsub⟩
    refine ⟨hsub, ?_, ?_⟩
    · rintro e he f hf ⟨hne, v, hv, hv'⟩
      exact hne (perfect_edge_unique hperfect he hf hv hv')
    · intro v _
      obtain ⟨e, ⟨he, hv⟩, _⟩ := hperfect v
      exact ⟨e, he, hv⟩

/-- A fixed member of the actual frozen Pfaffian sum is exactly a valid
diagonally invariant one-factorization in the orbit classification. -/
theorem HE2_fixed_iff_valid (p : ℕ) [Fact p.Prime] (D : Finset (Fin p))
    (hD : D.card ≤ p-1) (F : Finset (Finset (Edge p))) :
    F ∈ HE2Facts p D ∧ familyImage (1,1) F = F ↔ validDiagonalFamily p D F := by
  classical
  unfold HE2Facts validDiagonalFamily
  rw [LecCross.facts_iff]
  have huEq :
      @Finset.biUnion _ (Edge p) (fun a b => Classical.propDecidable (a = b)) F id =
      @Finset.biUnion _ (Edge p) (Subtype.instDecidableEq) F id := by
    ext e
    simp only [Finset.mem_biUnion]
  rw [huEq]
  constructor
  · rintro ⟨⟨hc, hu, hm, hd⟩, h1⟩
    exact ⟨hc, hu, fun M hM => (HE2_pm_iff p D hD M).mp (hm M hM), hd,
      family_diag_generate F 1 one_ne_zero h1⟩
  · rintro ⟨hc, hu, hm, hd, hdiag⟩
    exact ⟨⟨hc, hu, fun M hM => (HE2_pm_iff p D hD M).mpr (hm M hM), hd⟩, hdiag 1⟩


end StarterTwoLayer
