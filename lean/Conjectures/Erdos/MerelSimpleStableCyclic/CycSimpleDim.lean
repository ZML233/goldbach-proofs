import Conjectures.Goldbach.Ogp15Cyclic.CycScalar
import Conjectures.Erdos.MerelSimpleStableCyclic.MoreDefs

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj Limits
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]

open MonoidalCategory CartesianMonoidalCategory

theorem preserves_mon {B : AbelianVariety F} {w : B.toOver ⟶ B.toOver}
    (h : Preserves (A := B) w) : IsMonHom w where
  one_hom := by
    rw [one_eq_one]
    have eq := h (𝟙_ (Over (Spec (.of F)))) 1 1
    simp at eq
    exact eq
  mul_hom := by rw [mul_eq_mul, h, comp_mul, tensorHom_fst, tensorHom_snd]

theorem dim_integral {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  let _ : Algebra R S := f.toAlgebra
  have : Algebra.IsIntegral R S := algebraMap_isIntegral_iff.mp hf
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro x y h
  exact Ideal.IsIntegral.under_lt_under (R := R) (I := x.asIdeal) (J := y.asIdeal) h

theorem chart_dimension (A : AbelianVariety K) (U : A.toOver.left.Opens)
    [Nonempty U] (hU : IsAffineOpen U) :
    ringKrullDim Γ(A.toOver.left, U) = A.dim := by
  have := finiteType_sections (A := A) hU
  have := functionField_isFractionRing_of_isAffineOpen _ _ hU
  exact ringKrullDim_eq_of_trdeg_eq
    ((Algebra.trdeg_eq_of_isFractionRing K Γ(A.toOver.left, U) A.functionField).trans
      A.trdeg_functionField)

theorem dim_change_le (A : AbelianVariety K) (F : Type) [Field F] [Algebra K F]
    [Algebra.IsIntegral K F] : topologicalKrullDim (changeField A F).toOver.left ≤ A.dim := by
  let B := changeField A F
  have : IsIntegralHom (proj K F) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  let p : B.toOver.left ⟶ A.toOver.left := pullback.fst A.toOver.hom (proj K F)
  have : IsIntegralHom p := inferInstanceAs (IsIntegralHom (pullback.fst A.toOver.hom (proj K F)))
  let x := genericPoint B.toOver.left
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ := A.toOver.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (p x)) isOpen_univ
  have : Nonempty U := ⟨⟨p x,hx⟩⟩
  have : Nonempty (p ⁻¹ᵁ U) := ⟨⟨x,hx⟩⟩
  exact (B.isModel_functionField.topologicalKrullDim_eq B.trdeg_functionField).le.trans <|
    (chart_dimension B _ (hU.preimage p)).symm.le.trans <|
      (dim_integral _ (p.isIntegral_app U hU)).trans (chart_dimension A U hU).le

theorem dim_intermediate {x : WithBot ℕ∞} {n : ℕ} (hx : 0 < x) (hn : x < n) :
    ∃ d : ℕ, 1 ≤ d ∧ d < n ∧ x = d := by
  cases x using WithBot.recBotCoe with
  | bot => exact (not_lt_bot hx).elim
  | coe d =>
    rw [← WithBot.coe_natCast, WithBot.coe_lt_coe] at hn
    cases d using ENat.recTopCoe with
    | top => exact (not_top_lt hn).elim
    | coe m =>
      have hm : 0 < m := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hx)
      exact ⟨m, hm, ENat.natCast_lt_natCast.mp hn, WithBot.coe_natCast m⟩

end Cyc
end
