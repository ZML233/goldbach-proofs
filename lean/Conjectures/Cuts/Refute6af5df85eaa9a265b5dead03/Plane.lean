import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Basis

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

theorem plane_embedding {M : Type} [Field M] [CharZero M]
    (x : Fin 2 → M) (hx : AlgebraicIndependent ℚ x) :
    ∃ φ : K →ₐ[ℚ] M, ∀ f : B ℚ, φ (emb f) = MvPolynomial.aeval x f := by
  have hi : Function.Injective (MvPolynomial.aeval x : B ℚ →ₐ[ℚ] M) := hx
  refine ⟨IsFractionRing.liftAlgHom hi, ?_⟩
  intro f
  rw [IsFractionRing.liftAlgHom_apply]
  exact IsFractionRing.lift_algebraMap _ _

theorem closed_pull {M : Type} [Field M] [CharZero M]
    (φ : K →ₐ[ℚ] M) (w : K) (h : RelClosed (φ w)) : RelClosed w := by
  intro z hz
  let k := IntermediateField.adjoin ℚ {w}
  have hmap : k.map φ = IntermediateField.adjoin ℚ {φ w} := by
    rw [show k = IntermediateField.adjoin ℚ {w} from rfl,
      IntermediateField.adjoin_map, Set.image_singleton]
  have ha : IsAlgebraic (k.map φ) (φ z) := by
    exact (IsIntegral.map_of_comp_eq (k.equivMap φ).toRingHom φ.toRingHom rfl
      hz.isIntegral).isAlgebraic
  rw [hmap] at ha
  have hm := h _ ha
  rw [← hmap] at hm
  obtain ⟨u, hu, e⟩ := hm
  rw [← φ.injective e]
  exact hu

private theorem eval_plane (f : B ℚ) : MvPolynomial.aeval ![XX,YY] f = emb f := by
  let e := IsScalarTower.toAlgHom ℚ (B ℚ) K
  have he : e = MvPolynomial.aeval ![XX,YY] := by
    ext i
    rw [MvPolynomial.aeval_X]
    fin_cases i <;> rfl
  rw [← he]
  rfl

theorem unique_generic {M : Type} [Field M] [CharZero M]
    (φ : K →ₐ[ℚ] M) (f : B ℚ) (hf : OverBij M f)
    (p : Fin 2 → K) (hp : MvPolynomial.aeval p f = emb f) : p = ![XX,YY] := by
  have he := congrArg φ (hp.trans (eval_plane f).symm)
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply] at he
  have hv := hf.injective he
  exact funext fun i => φ.injective (congrFun hv i)

end Paired
