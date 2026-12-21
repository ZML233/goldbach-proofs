import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitBijection

open Finset
open scoped BigOperators Classical
namespace StarterTwoLayer

theorem survivingOffsets_card (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) :
    Fintype.card (SurvivingOffsets p Eset) = p-Eset.card := by
  have h : ∀ a : ZMod p, a ∈ ((univ : Finset (ZMod p)) \ Eset.image (ZMod.finEquiv p)) ↔
      a ∉ Eset.image (ZMod.finEquiv p) := by simp
  rw [Fintype.card_of_subtype _ h,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,
    card_image_of_injective _ (ZMod.finEquiv p).injective]

theorem starter_sum_eq_coe (p : ℕ) {R : Type*} [AddCommMonoid R]
    (w : Finset (Sym2 (Fin (p-1))) → R) :
    (∑ A : StarterSet p, w A.val) = ∑ A ∈ StarterResearch.starters p, w A := by
  classical
  let P := StarterResearch.starters p
  let e : StarterSet p ≃ P := Equiv.subtypeEquivRight (fun A => by simp [P,StarterResearch.starters])
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans (Finset.sum_coe_sort P w)

theorem diagonal_trace_factor (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (Eset : Finset (Fin p)) (hE : Eset.card ≤ p-1) {R : Type*} [CommSemiring R]
    (w : Finset (Finset (Edge p)) → R)
    (g : Finset (Sym2 (Fin (p-1))) → R) (c : R)
    (hw : ∀ D : StarterData p Eset,
      w (rebuildFamily p Eset D.1 D.2.1 D.2.2) =
        c * g D.2.1.val * g D.2.2.val) :
    (∑ F : DiagonalFamilies p Eset, w F.val) =
      c * ((p-Eset.card : ℕ) : R) * (∑ A ∈ StarterResearch.starters p, g A)^2 := by
  classical
  let O := SurvivingOffsets p Eset
  let ψ := diagonalFamilyEquiv p ho Eset hE
  calc
    _ = ∑ D : StarterData p Eset, c * g D.2.1.val * g D.2.2.val := by
      symm
      exact Fintype.sum_equiv ψ _ _ (fun D => (hw D).symm)
    _ = ∑ (_ : O), ∑ A : StarterSet p, ∑ B : StarterSet p, c * g A.val * g B.val := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type
        (fun E : StarterSet p × StarterSet p => c * g E.1.val * g E.2.val))
    _ = _ := by
      let z := ∑ A : StarterSet p, g A.val
      have hh : (∑ A : StarterSet p, ∑ B : StarterSet p, (c * g A.val) * g B.val) = c * z^2 := by
        calc
          _ = ∑ A : StarterSet p, (c*g A.val)*z :=
            Finset.sum_congr rfl (fun A _ => (Finset.mul_sum _ _ _).symm)
          _ = (∑ A : StarterSet p, c*g A.val)*z := (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [← Finset.mul_sum]; change (c*z)*z = _; ring
      have hO : Fintype.card O = p-Eset.card := survivingOffsets_card p Eset
      rw [hh,Finset.sum_const,card_univ,hO,nsmul_eq_mul]
      have hz : z = ∑ A ∈ StarterResearch.starters p, g A := starter_sum_eq_coe p g
      rw [hz]
      ring

set_option maxHeartbeats 1200000 in
theorem diagonal_trace_factor_finset (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (Eset : Finset (Fin p)) (hE : Eset.card ≤ p-1) {R : Type*} [CommSemiring R]
    (w : Finset (Finset (Edge p)) → R)
    (g : Finset (Sym2 (Fin (p-1))) → R) (c : R)
    (hw : ∀ D : StarterData p Eset,
      w (rebuildFamily p Eset D.1 D.2.1 D.2.2) =
        c * g D.2.1.val * g D.2.2.val) :
    (∑ F ∈ univ.filter (validDiagonalFamily p Eset), w F) =
      c * ((p-Eset.card : ℕ) : R) * (∑ A ∈ StarterResearch.starters p, g A)^2 := by
  classical
  let P := univ.filter (validDiagonalFamily p Eset)
  let e : DiagonalFamilies p Eset ≃ P :=
    Equiv.subtypeEquivRight (fun F => ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,
      fun h => (mem_filter.mp h).2⟩)
  have h₁ : (∑ F : DiagonalFamilies p Eset, w F.val) = ∑ F : P, w F.val :=
    Fintype.sum_equiv e (fun F : DiagonalFamilies p Eset => w F.val) (fun F : P => w F.val) (fun _ => rfl)
  have h : (∑ F : DiagonalFamilies p Eset, w F.val) = ∑ F ∈ P, w F :=
    h₁.trans (Finset.sum_coe_sort P w)
  change (∑ F ∈ P, w F) = _
  exact h.symm.trans (diagonal_trace_factor p ho Eset hE w g c hw)

end StarterTwoLayer
