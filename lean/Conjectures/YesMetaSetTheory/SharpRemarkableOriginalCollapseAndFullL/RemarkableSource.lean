import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaCollapse
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableBits

/-! # A cofinal remarkable realization of the pure formula real -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- The same real, term labels and cofinal coordinates in a transitive Jensen realization.
    The uncountable source enumeration supplies the rank for the original term quotients. -/
structure Sharp_remarkable_source_m (ω κ : M.Domain) where
  a : M.Domain
  X : M.Domain
  c : M.Domain
  R : M.Domain
  B : M.Domain
  C : M.Domain
  S : M.Domain
  T : M.Domain
  D : M.Domain
  G : M.Domain
  H : M.Domain
  θ : M.Domain
  E : M.Domain
  J : M.Domain
  Δ : M.Domain
  real : M.Domain
  omega : M.IsOmega ω
  layer : J_d a X
  height : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x
  empty : ∀ x, ¬ M.mem x B
  src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R
  weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D G
  cardinal : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ
  enumeration : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H
  increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ
  cofinal : M.IsCofinalSubset H κ
  indiscernible : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H
  remarkable : Sharp_em_tail_preservation_d (ZFC.models_zf_l ZC) (ω := ω) (T := T)
    (nx := ⟨⟨B, weak.point⟩⟩) H ⟨B, weak.point⟩
  family : ∃ Cf Q Sf P Tf Af Ff, Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q Sf P Tf J Af Ff
  blueprint : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ
  code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R H real

variable {ZC}

namespace Sharp_remarkable_source_m

variable {ω κ : M.Domain} (source : Sharp_remarkable_source_m ZC ω κ)

theorem ordinals (x : M.Domain) (hx : M.mem x κ) : M.mem x source.X :=
  ((source.height x).mp hx).1

theorem inside (x : M.Domain) (hx : M.mem x source.H) : M.mem x source.X :=
  source.ordinals x (source.cofinal.2.1 x hx)

theorem cover : M.MemberSubset ω source.θ :=
  source.cardinal.1.1.transitive ω source.cardinal.2

end Sharp_remarkable_source_m

variable (ZC)

/-- Form the original EM blueprint from the pure real's cofinal remarkable realization.
    The task family and truth set are obtained by the existing internal constructions. -/
theoremₛ Sharp_pure_real_d.remarkable_source_l
    {ω κ a X c R B C S T D G H θ E real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R H real) (hw : M.IsOmega ω)
    (layer : J_d a X) (height : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (empty : ∀ x, ¬ M.mem x B) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D G)
    (cardinal : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ) (cofinal : M.IsCofinalSubset H κ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
    (remarkable : Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T real) :
    ∃ source : Sharp_remarkable_source_m ZC ω κ,
      source.real = real ∧ source.X = X ∧ source.H = H ∧ source.T = T := by
  let nx : Nonempty ((fun a : M.Domain => {x : M.Domain // M.mem x a}) X) := ⟨⟨B, weak.point⟩⟩
  have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer.2
  have κX : M.MemberSubset κ X := fun x hx => ((height x).mp hx).1
  have sub : M.MemberSubset H X := fun x hx => κX x (cofinal.2.1 x hx)
  have cover : M.MemberSubset ω θ := cardinal.1.1.transitive ω cardinal.2
  have tail : Sharp_em_tail_preservation_d (ZFC.models_zf_l ZC) (ω := ω) (T := T) (nx := nx) H ⟨B, weak.point⟩ :=
    code.tail_preservation_of_remarkable_code_l (hn := nx) (ZFC.models_zf_l ZC) remarkable hw src tr sub
      weak.point empty ind cofinal.1.1 cofinal.2.1 κX cover en inc
  obtain_dep ⟨Cf, Q, Sf, P, Tf, J, Af, Ff, family⟩ := mc_family_exists_l (ZFC.models_zf_l ZC) hw κ c X B B
  obtain_dep ⟨Δ, blueprint⟩ := bp_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ω c X B B H J
  exact ⟨{
    a := a
    X := X
    c := c
    R := R
    B := B
    C := C
    S := S
    T := T
    D := D
    G := G
    H := H
    θ := θ
    E := E
    J := J
    Δ := Δ
    real := real
    omega := hw
    layer := layer
    height := height
    empty := empty
    src := src
    weak := weak
    cardinal := cardinal
    enumeration := en
    increasing := inc
    cofinal := cofinal
    indiscernible := ind
    remarkable := tail
    family := ⟨Cf, Q, Sf, P, Tf, Af, Ff, family⟩
    blueprint := blueprint
    code := code
  }, rfl, rfl, rfl, rfl⟩

end YesMetaZFC.SetTheory.InnerModel
