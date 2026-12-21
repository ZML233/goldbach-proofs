import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapower
import Conjectures.YesMetaSetTheory.SharpLrealSelfEmbeddingFromNormalMeasure.NormalMeasureReal

theorem Conjectures.YesMetaSetTheory.SharpLrealSelfEmbeddingFromNormalMeasure :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (hZFC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ U : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l hZFC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let R := YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z
  ∀ (_hw : M.IsOmega ω) (_wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U),
    let Q := YesMetaZFC.SetTheory.LargeCardinal.nu_structure_l I measure.ultra.1 Z
    let a : R.Domain := ⟨κ, YesMetaZFC.SetTheory.InnerModel.Relative.lr_ordinal_l Z hκ⟩
    ∃ B S, YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S ∧
      ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain) (e : R.Domain → R.Domain),
        YesMetaZFC.SetTheory.Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
        (∀ q y, M.mem y (i q) ↔ ∃ r, Q.mem r q ∧ i r = y) ∧
        (∀ α, M.IsOrdinal α → ∃ q, M.mem α (i q)) ∧
        YesMetaZFC.SetTheory.Pe_d (M := R) (N := R) e ∧
        (∀ x, (e x).val = i (f x.val)) ∧ M.mem κ (e a).val ∧
        (∀ x : R.Domain, M.mem x.val B → e x = x) ∧
        ∀ x : R.Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val κ → e x = x := by
  exact @YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_normal_measure_l
