import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapower
import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalMeasureSeed

theorem Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (hZFC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ U V X : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l hZFC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ (_hw : M.IsOmega ω) (_wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U)
    (_rank : YesMetaZFC.SetTheory.V_d I κ V) (_xV : M.mem X V),
    ∃ (S : M.Domain) (tc : YesMetaZFC.SetTheory.Tc_d (M := M) X S),
      let K := YesMetaZFC.SetTheory.ZF.models_kpi_l Z
      let L := YesMetaZFC.SetTheory.InnerModel.Relative.la_model_l S K
      let Q := YesMetaZFC.SetTheory.LargeCardinal.nu_structure_l I measure.ultra.1 Z
      let a : L.Domain := ⟨κ, YesMetaZFC.SetTheory.InnerModel.Relative.la_ordinal_l S K tc.1 hκ⟩
      ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain) (e : L.Domain → L.Domain),
        YesMetaZFC.SetTheory.Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
        (∀ q y, M.mem y (i q) ↔ ∃ r, Q.mem r q ∧ i r = y) ∧
        (∀ α, M.IsOrdinal α → ∃ q, M.mem α (i q)) ∧
        YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) e ∧
        (∀ x, (e x).val = i (f x.val)) ∧ M.mem κ (e a).val ∧
        ∀ x : L.Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val κ → e x = x := by
  exact @YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lx_normal_measure_l
