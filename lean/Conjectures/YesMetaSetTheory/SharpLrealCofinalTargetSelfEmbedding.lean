import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import Conjectures.YesMetaSetTheory.SharpLrealCofinalTargetSelfEmbedding.RealCofinalTarget

theorem Conjectures.YesMetaSetTheory.SharpLrealCofinalTargetSelfEmbedding :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {N : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  N.Models YesMetaZFC.SetTheory.ZF →
    ∀ (f : M.Domain → N.Domain),
      YesMetaZFC.SetTheory.Pe_d f →
        ∀ (b : N.Domain → M.Domain),
          Function.Injective b →
            (∀ (a : N.Domain) (y : M.Domain), M.mem y (b a) ↔ ∃ t, N.mem t a ∧ b t = y) →
              (∀ (a : M.Domain), M.IsOrdinal a → ∃ t, M.mem a (b t)) →
                ∀ {ω B S : M.Domain},
                  YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S →
                    b (f S) = S →
                      (∀ (x : M.Domain), M.mem x S → b (f x) = x) →
                        (∃ a, M.IsOrdinal a ∧ b (f a) ≠ a) →
                          let LR := YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z
                          ∃ (j : LR.Domain → LR.Domain),
                            YesMetaZFC.SetTheory.Pe_d j ∧
                              (∀ (x : (YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z).Domain), (j x).val = b (f x.val)) ∧
                                (∀ (x : (YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z).Domain), M.mem x.val B → j x = x) ∧ ∃ (a : LR.Domain), M.IsOrdinal a.val ∧ j a ≠ a := by
  exact @YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_background_self_l
