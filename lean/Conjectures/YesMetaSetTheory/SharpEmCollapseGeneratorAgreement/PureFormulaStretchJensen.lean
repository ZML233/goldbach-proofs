import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.JensenWitness
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaStretch

/-! # 从实际 Jensen 层伸展零锐锋的原公式图表 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际 Jensen 层给出伸展所需的唯一见证公式。 -/
theoremₛ Sharp_pure_real_d.stretch_jensen_l
    {a ω B α T Δ real c X R C S D K H θ E κ J Cf Q S₀ P Tf A Ff : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H real)
    (ha : M.IsOrdinal a) (layer : Jh_value_d a X)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (infinite : M.MemberSubset ω α)
    (ord : M.IsOrdinal κ) (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) :
    ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ),
      Extensional qM.model ∧ Sharp_em_diagram_d Z (real := real) qM :=
  code.stretch_l Z src (jh_value_transitive_l (ZF.models_kpi_l Z) layer)
    weak BX HX hw oa ord κX cap ind family bp cover en inc
    (jh_smem_bl_witness_l Z (kp_pair_l (ZF.modelsKP Z)) ha layer src) infinite

end YesMetaZFC.SetTheory.InnerModel
