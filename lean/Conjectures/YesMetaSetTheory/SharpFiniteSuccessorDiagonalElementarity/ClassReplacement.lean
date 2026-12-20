import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassRankReflection
import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.RankReplacement

/-! # 类谓词并类的一阶替代 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {k : Nat} (P : UnarySchema k) (π : Env M k)


/-- 在源集上全定义且单值的全类带谓词公式给出实际函数图和精确像集。 -/
theoremₛ lp_predicate_replacement_l {m} (p : BinarySchema m) (η : Env ((lp_predicate_structure_l Z P π)) m)
    (D : ((lp_model_l Z P π)).Domain)
    (total : ∀ x : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem x D → ∃ y, p.denote η x y)
    (unique : ∀ x : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem x D → ∀ y z,
      p.denote η x y → p.denote η x z → y = z) :
    ∃ f B : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).IsSetFunctionFromTo ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) f D B ∧ ((lp_model_l Z P π)).IsRangeOf ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) B f ∧
      (∀ x y : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).PairMember ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) x y f ↔ ((lp_model_l Z P π)).mem x D ∧ p.denote η x y) ∧
      ∀ y : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem y B ↔ ∃ x : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem x D ∧ p.denote η x y := by
  let zf := lp_model_zf_l Z (φ := P) (ρ := π)
  let q : UnarySchema (m + 1) := ⟨p.code⟩
  let Φ : Lr_family := ⟨m + 1, q⟩ :: lr_queries_l p.code.erase p.code.closed
  obtain_dep ⟨r, V, W, rank, _, dW, params, tr, cutW, close⟩ :=
    lp_predicate_closed_rank_l Z P π Φ η.bound D
  have dV : M.mem D.val V := (cutW D).mp dW
  obtain_dep ⟨U, T, c, R, spec, cutU, marked, replace⟩ :=
    lp_rank_predicate_replacement_l Z P π rank D dV
  have same : W = U := zf.1.eq_of_same_members W U (fun x => (cutW x).trans (cutU x).symm)
  subst W
  let C := smdl_structure_l ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) (R := R) spec.1.2.1
  let θ : Env C m := ⟨fun i => ⟨η.bound i, params i⟩, fun _ => ⟨D, dW⟩⟩
  have qread (x y : ((lp_model_l Z P π)).Domain) : q.denote (η.push x) y ↔ p.denote η x y :=
    (UnarySchema.denote_iff q (η.push x) y).trans (BinarySchema.denote_iff p η x y).symm
  have bound (x : ((lp_model_l Z P π)).Domain) (xd : ((lp_model_l Z P π)).mem x D) :
      ∃ y : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem y U ∧ p.denote η x y := by
    obtain ⟨y, sat⟩ := total x xd
    have slots : ∀ i, ((lp_model_l Z P π)).mem ((η.push x).bound i) U := Fin.cases (tr D dW x xd) params
    obtain ⟨z, hz, test⟩ := close ⟨m + 1, q⟩ (List.mem_cons_self ..) (η.push x) slots
      ⟨y, (qread x y).mpr sat⟩
    exact ⟨z, hz, (qread x z).mp test⟩
  have read (x y : C.Domain) : p.denote θ x y ↔ p.denote η x.val y.val := by
    refine (BinarySchema.denote_iff p θ x y).trans ?_
    refine (lp_predicate_slice_formula_l Z P π spec tr marked p.code.erase p.code.closed
      (fun f hf => close f (List.mem_cons_of_mem _ hf)) ((θ.push x).push y)).trans ?_
    exact (Formula.closed_env_l _ p.code.closed (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))).trans
      (BinarySchema.denote_iff p η x.val y.val).symm
  have totalCut (x : C.Domain) (xd : ((lp_model_l Z P π)).mem x.val D) : ∃ y, p.denote θ x y := by
    obtain ⟨y, hy, sat⟩ := bound x.val xd
    exact ⟨⟨y, hy⟩, (read x ⟨y, hy⟩).mpr sat⟩
  have uniqueCut (x : C.Domain) (xd : ((lp_model_l Z P π)).mem x.val D) (y z : C.Domain)
      (hy : p.denote θ x y) (hz : p.denote θ x z) : y = z :=
    Subtype.ext (unique x.val xd y.val z.val ((read x y).mp hy) ((read x z).mp hz))
  obtain_dep ⟨f, B, fn, range, graph, _⟩ := replace p θ totalCut uniqueCut
  have graphFull (x y : ((lp_model_l Z P π)).Domain) :
      ((lp_model_l Z P π)).PairMember ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) x y f ↔ ((lp_model_l Z P π)).mem x D ∧ p.denote η x y := by
    refine (graph x y).trans (and_congr_right fun xd => ?_)
    constructor
    · rintro ⟨hx, hy, sat⟩
      exact (read ⟨x, hx⟩ ⟨y, hy⟩).mp sat
    · intro sat
      obtain ⟨z, hz, test⟩ := bound x xd
      have hy : ((lp_model_l Z P π)).mem y U := (unique x xd z y test sat) ▸ hz
      have hx := tr D dW x xd
      exact ⟨hx, hy, (read ⟨x, hx⟩ ⟨y, hy⟩).mpr sat⟩
  refine ⟨f, B, ⟨fn.1, fn.2.1, ?_⟩, range, graphFull, ?_⟩
  · intro x xd
    obtain ⟨y, sat⟩ := total x xd
    have edge := (graphFull x y).mpr ⟨xd, sat⟩
    exact ⟨y, (range y).mpr ⟨x, edge⟩, edge⟩
  · intro y
    exact (range y).trans (exists_congr fun x => graphFull x y)

end YesMetaZFC.SetTheory.InnerModel
