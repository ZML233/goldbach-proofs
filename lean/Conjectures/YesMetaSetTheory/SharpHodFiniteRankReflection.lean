import YesMetaZFC.SetTheory.InnerModel.HOD.Choice
import Conjectures.YesMetaSetTheory.SharpHodFiniteRankReflection.ClassReflection

theorem Conjectures.YesMetaSetTheory.SharpHodFiniteRankReflection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  WellFounded M.mem →
    ∀ {β : M.Domain},
      M.IsOrdinal β →
        ∀ (Φ : List YesMetaZFC.SetTheory.Lr_formula),
          ∃ δ V X,
            YesMetaZFC.SetTheory.V_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) δ V ∧
              M.IsLimitOrdinal δ ∧
                M.mem β δ ∧
                  YesMetaZFC.SetTheory.InnerModel.Hod_d X ∧
                    ∃ cut : ∀ x, M.mem x X ↔ M.mem x V ∧ YesMetaZFC.SetTheory.InnerModel.Hod_d x,
                      ∀ (ne : Nonempty { x // M.mem x X }) (q : YesMetaZFC.SetTheory.Lr_formula),
                        q ∈ Φ →
                          ∀ (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l X ne) q.fst),
                            YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ q.snd.val ↔
                              YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies (YesMetaZFC.SetTheory.image_env_l (N := YesMetaZFC.SetTheory.InnerModel.hod_model_l Z) (fun (x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X ne).Domain) => ⟨x.val, ((cut x.val).mp x.property).right⟩) ρ) q.snd.val := by
  exact @YesMetaZFC.SetTheory.InnerModel.hod_finite_rank_reflection_l
