import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.BlueprintLocalTruth
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.Nonconstructibility
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.PureFormulaConstructibleCollapse

theorem Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC) {ω κ : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let ordinalIndex := {i : M.Domain // M.IsOrdinal i}
  let Name := fun U : M.Domain => {v : M.Domain // M.mem v U}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ (a X B c R D H E T J Δ real : M.Domain)
    (hw : M.IsOmega ω) (cardinal : M.IsCardinal I κ) (aboveOmega : M.mem ω κ)
    (sourceLayer : YesMetaZFC.SetTheory.InnerModel.J_d a X) (ordinals : M.MemberSubset κ X)
    (empty : ∀ v, ¬ M.mem v B) (sourceModel : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ D) (large : M.mem H D)
    (enumeration : M.IsSetBijectionFromTo I E κ H) (increasing : M.IsIncreasingOrdinalSequence I E κ)
    (indiscernible : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B B H)
    (weak : ∃ C S Q F, YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T Q F)
    (family : ∃ C Q S P T' A F, YesMetaZFC.SetTheory.Internal.Mc_family_d Kp ω κ c X B B C Q S P T' J A F)
    (blueprint : YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B B H J Δ)
    (code : YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω X R H real)
    (wf : WellFounded M.mem) (height : ∀ v, M.mem v κ ↔ M.mem v X ∧ M.IsOrdinal v),
    ¬ YesMetaZFC.SetTheory.InnerModel.L_d real := by
  intro M ZC ω κ
  dsimp only
  intro a X B c R D H E T J Δ real hw cardinal aboveOmega sourceLayer ordinals empty sourceModel
    measure large enumeration increasing indiscernible weak family blueprint code wf height
  let source : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m ZC ω κ := {
    a := a
    X := X
    B := B
    c := c
    R := R
    U := D
    H := H
    E := E
    T := T
    J := J
    Δ := Δ
    real := real
    omega := hw
    cardinal := cardinal
    above := aboveOmega
    layer := sourceLayer
    ordinals := ordinals
    empty := empty
    src := sourceModel
    measure := measure
    large := large
    enumeration := enumeration
    increasing := increasing
    indiscernible := indiscernible
    weak := weak
    family := family
    blueprint := blueprint
    code := code
  }
  exact YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m.pure_real_not_constructible_l ZC source wf height
