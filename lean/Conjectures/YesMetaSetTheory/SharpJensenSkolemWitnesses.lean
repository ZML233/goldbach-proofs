import YesMetaZFC.Model.SetTheory.EM.StandardSkolem
import YesMetaZFC.SetTheory.InnerModel.Jensen.Hierarchy
import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.JensenWitness

theorem Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses :
  ∀ {M : YesMetaZFC.SetTheory.Structure},
  M.Models YesMetaZFC.SetTheory.ZF →
    ∀ {a X : M.Domain},
      M.IsOrdinal a →
        YesMetaZFC.SetTheory.InnerModel.Jh_value_d a X →
          ∀ (hn : Nonempty { x // M.mem x X }) {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 (n + 1)),
            YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed φ →
              ∃ ψ,
                YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed ψ ∧
                  ∀ (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l X hn) n),
                    (∃ x, YesMetaZFC.SetTheory.Definitional.Semantics.satisfies YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation (ρ.push x) φ) →
                      ∃ x, YesMetaZFC.SetTheory.Internal.St_unique_d ψ ρ.free ρ.bound x ∧ YesMetaZFC.SetTheory.Definitional.Semantics.satisfies YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation (ρ.push x) φ := by
  exact @YesMetaZFC.SetTheory.InnerModel.jh_bl_witness_l
