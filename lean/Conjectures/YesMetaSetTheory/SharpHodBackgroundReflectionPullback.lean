import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula
import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.BackgroundGraphPullback

theorem Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {N : YesMetaZFC.SetTheory.Structure} {e : M.Domain → N.Domain}, YesMetaZFC.SetTheory.Pe_d e → ∀ {W G : M.Domain}, N.mem (e G) (e W) → N.TransitiveSet (e W) → ∀ (ne' : Nonempty { x // N.mem x (e W) }), YesMetaZFC.SetTheory.Pe_d (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l (e W) ne') (N := N) Subtype.val → M.TransitiveSet W ∧ M.mem G W ∧ ∃ (ne : Nonempty {x : M.Domain // M.mem x W}), ∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n), YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed φ → ∀ (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l W ne) n), (∀ (i : Fin n), (∀ (a : M.Domain), ¬M.mem a (ρ.bound i).val) ∨ ∃ a, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a (ρ.bound i).val G) → (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies (YesMetaZFC.SetTheory.image_env_l Subtype.val ρ) φ) := by
  exact @YesMetaZFC.SetTheory.InnerModel.hod_background_graph_pullback_l
