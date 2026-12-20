import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassRankReflection
import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.RankSeparation

/-! # 类谓词并类的一阶分离 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {k : Nat} (P : UnarySchema k) (π : Env M k)


/-- 全类带谓词真值决定的子集属于 Jensen 并类。 -/
theoremₛ lp_predicate_separation_l {m} (p : UnarySchema m) (η : Env ((lp_predicate_structure_l Z P π)) m)
    (D : ((lp_model_l Z P π)).Domain) :
    ∃ E : ((lp_model_l Z P π)).Domain, ∀ x : ((lp_model_l Z P π)).Domain,
      ((lp_model_l Z P π)).mem x E ↔ ((lp_model_l Z P π)).mem x D ∧ p.denote η x := by
  let zf := lp_model_zf_l Z (φ := P) (ρ := π)
  let I := kp_pair_l (ZF.modelsKP zf)
  obtain_dep ⟨r, V, W, rank, _, dW, params, tr, cutW, close⟩ :=
    lp_predicate_closed_rank_l Z P π (lr_queries_l p.code.erase p.code.closed) η.bound D
  have dV : M.mem D.val V := (cutW D).mp dW
  obtain_dep ⟨U, T, c, R, spec, cutU, marked, separate⟩ :=
    lp_rank_predicate_separation_l Z P π rank D dV
  have same : W = U := zf.1.eq_of_same_members W U (fun x => (cutW x).trans (cutU x).symm)
  subst W
  let C := smdl_structure_l I (R := R) spec.1.2.1
  let θ : Env C m := ⟨fun i => ⟨η.bound i, params i⟩, fun _ => ⟨D, dW⟩⟩
  have read (x : ((lp_model_l Z P π)).Domain) (hx : ((lp_model_l Z P π)).mem x U) :
      p.denote θ ⟨x, hx⟩ ↔ p.denote η x := by
    refine (UnarySchema.denote_iff p θ _).trans ?_
    refine (lp_predicate_slice_formula_l Z P π spec tr marked p.code.erase p.code.closed close
      (θ.push ⟨x, hx⟩)).trans ?_
    exact (Formula.closed_env_l _ p.code.closed (funext (Fin.cases rfl (fun _ => rfl)))).trans
      (UnarySchema.denote_iff p η x).symm
  obtain ⟨E, memE⟩ := separate p θ
  refine ⟨E, ?_⟩
  intro x
  refine (memE x).trans ?_
  constructor
  · rintro ⟨xd, h, sat⟩
    exact ⟨xd, (read x h).mp sat⟩
  · rintro ⟨xd, sat⟩
    have hx : ((lp_model_l Z P π)).mem x U := tr D dW x xd
    exact ⟨xd, hx, (read x hx).mpr sat⟩

end YesMetaZFC.SetTheory.InnerModel
