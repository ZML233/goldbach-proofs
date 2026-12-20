import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchCanonical
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPredicateReply
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition

/-! # 带谓词选枝的规范应答

谓词标在商的对角线上。读回剔除对角的隶属坍塌，从同一投影得到
原根到应答的过渡图。这些数据可在对象模型中用替代收集。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_pred_limit_move_d / it_weak_pred_limit_move_m (T Q G B z d f) in M using hE, I :=
  ⟪∃ L A p H R q C S E Y F V W,
    (∀ i j, rd_entry0_sat_l(i, j, L) ↔ i ∈ B ∧ j ∈ B ∧ rd_entry0_sat_l(i, j, T)) ∧
    it_system_sat_l(B, L, Q, G, A, p, H, R) ∧ di_limit_sat_l(A, p, H, R, q, C, S) ∧
    Di_classes_d(A, H, q) ∧ Di_mem_d(C, S, E) ∧ wc_iso_sat_l(C, E, Y, F) ∧
    Di_mark_d(S, Y, F, V) ∧ Spred_d(d, Y, V, W) ∧
    (∀ t ∈ f, ∃ x y, kpair_sat_l(t, x, y)) ∧
    (∀ x y, rd_entry0_sat_l(x, y, f) ↔ ∃ a b, kpair_sat_l(a, z, x) ∧
      rd_entry0_sat_l(a, b, q) ∧ rd_entry0_sat_l(b, y, F))⟫

variable (Z : M.Models ZF)

/-- 固定原树、选枝和根后，实际带谓词应答码和根图唯一。 -/
theorem It_weak_pred_limit_move_d.unique_l {T Q G B z d f d' f' : M.Domain}
    (left : It_weak_pred_limit_move_d (kp_pair_l (ZF.modelsKP Z)) T Q G B z d f)
    (right : It_weak_pred_limit_move_d (kp_pair_l (ZF.modelsKP Z)) T Q G B z d' f') : d = d' ∧ f = f' := by
  obtain ⟨L, A, p, H, R, q, C, S, E, Y, F, V, W, order, system, limit, classes, pure,
    iso, mark, model, graph, read⟩ := left
  obtain ⟨L', A', p', H', R', q', C', S', E', Y', F', V', W', order', system', limit', classes',
    pure', iso', mark', model', graph', read'⟩ := right
  obtain ⟨rfl, rfl, rfl⟩ := it_branch_canonical_quotient_l Z
    (fun i j => (order i j).trans (order' i j).symm) system system' limit limit' classes classes'
  have eE := pure.unique_l (ZF.modelsKP Z) pure'
  subst E'
  have eY := iso.unique_l Z iso'
  have eF := iso.graph_unique_l Z iso'
  subst Y' F'
  have eV := Z.1.eq_of_same_members V V' fun y => (mark y).trans (mark' y).symm
  subst V'
  refine ⟨(spred_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model model').1, Z.1.eq_of_same_members f f' fun t => ?_⟩
  have edge (x y : M.Domain) : Rd_entry_d x y f ↔ Rd_entry_d x y f' :=
    (read x y).trans (read' x y).symm
  constructor
  · intro ht
    obtain ⟨x, y, pair⟩ := graph t ht
    obtain ⟨a, tag, ha⟩ := (edge x y).mp ⟨t, pair, ht⟩
    exact ((kp_pair_l (ZF.modelsKP Z))).unique tag pair ▸ ha
  · intro ht
    obtain ⟨x, y, pair⟩ := graph' t ht
    obtain ⟨a, tag, ha⟩ := (edge x y).mpr ⟨t, pair, ht⟩
    exact ((kp_pair_l (ZF.modelsKP Z))).unique tag pair ▸ ha

end YesMetaZFC.SetTheory.LargeCardinal
