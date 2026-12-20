import Conjectures.YesMetaSetTheory.ClassPredicateRankCut
import Conjectures.YesMetaSetTheory.ClassPredicateCollection.Proof

theorem Conjectures.YesMetaSetTheory.ClassPredicateCollection :
    ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {k m : Nat}
    (P : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema k)
    (π : YesMetaZFC.SetTheory.Env M k) (D : M.Domain)
    (hD : YesMetaZFC.SetTheory.InnerModel.Lp_d P π D),
  let S : YesMetaZFC.SetTheory.Structure := {
    Domain := {x : M.Domain // YesMetaZFC.SetTheory.InnerModel.Lp_d P π x}
    nonempty := ⟨⟨D, hD⟩⟩
    mem := fun x y => M.mem x.val y.val ∨ x.val = y.val ∧ P.denote π x.val
  }
  ∀ (p : YesMetaZFC.SetTheory.Definitional.Project.BinarySchema m)
    (η : YesMetaZFC.SetTheory.Env S m),
    (∀ (x : S.Domain), M.mem x.val D → ∃ (y : S.Domain), p.denote η x y) →
    ∃ (B : S.Domain), ∀ (x : S.Domain), M.mem x.val D →
      ∃ (y : S.Domain), M.mem y.val B.val ∧ p.denote η x y := by
  intro M Z k m P π D hD S p η total
  exact YesMetaZFC.SetTheory.InnerModel.lp_predicate_collection_l Z P π p η ⟨D, hD⟩ total
