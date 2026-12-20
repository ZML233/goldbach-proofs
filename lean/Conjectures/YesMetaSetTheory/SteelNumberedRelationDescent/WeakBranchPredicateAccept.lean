import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.MaximalBranch
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPredicateAtoms
import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelCheck
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemSyntax

/-! # 带谓词的弱迭代接受走法

拟树的末模型用原关系和对角标记给出。接受时检验末模型的纯隶属良基性，
取传递呈现，并把原根到末模型的边接到实际坍塌图上。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate It_weak_pred_accept_move_d / it_weak_pred_accept_move_m (α Q G z j d f) in M using k, k.1, (kp_pair_l k) :=
  ⟪KP.succ0_sat_l(α, j) ∧ ∃ t Y S E X F V W g,
    rd_entry0_sat_l(j, t, Q) ∧ Smdl0_d(t, Y, S) ∧ Di_mem_d(Y, S, E) ∧
    wc_iso_sat_l(Y, E, X, F) ∧ Di_mark_d(S, X, F, V) ∧ Spred_d(d, X, V, W) ∧
    It_map_d(G, z, j, g) ∧ (∀ p ∈ f, ∃ x y, kpair_sat_l(p, x, y)) ∧
    (∀ x y, rd_entry0_sat_l(x, y, f) ↔ ∃ a, rd_entry0_sat_l(x, a, g) ∧ rd_entry0_sat_l(a, y, F))⟫

variable (Z : M.Models ZF)

/-- 末模型及根边均来自原表。纯隶属呈现和谓词由同一末模型唯一确定，
    所以接受走法的应答码和过渡图也唯一。 -/
theorem It_weak_pred_accept_move_d.unique_of_tables_l {α Q G z j d f d' f' : M.Domain}
    (modelTable : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (mapTable : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (left : It_weak_pred_accept_move_d (ZF.modelsKP Z) α Q G z j d f)
    (right : It_weak_pred_accept_move_d (ZF.modelsKP Z) α Q G z j d' f') : d = d' ∧ f = f' := by
  obtain ⟨_, t, Y, S, E, X, F, V, W, g, jt, model, pure, iso, mark, target, edge, graph, read⟩ := left
  obtain ⟨_, t', Y', S', E', X', F', V', W', g', jt', model', pure', iso', mark', target',
    edge', graph', read'⟩ := right
  have et := modelTable.2 j t t' jt jt'
  subst t'
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) ((smdl0_iff_l (ZF.modelsKP Z)).mp model) ((smdl0_iff_l (ZF.modelsKP Z)).mp model')
  have eE := pure.unique_l (ZF.modelsKP Z) pure'
  subst E'
  have eX := iso.unique_l Z iso'
  have eF := iso.graph_unique_l Z iso'
  subst X' F'
  have eV := Z.1.eq_of_same_members V V' fun y => (mark y).trans (mark' y).symm
  subst V'
  have eg : g = g' := by
    obtain ⟨a, tag, ag⟩ := edge
    obtain ⟨a', tag', ag'⟩ := edge'
    have ea := ((kp_pair_l (ZF.modelsKP Z))).unique tag' tag
    subst a'
    exact mapTable.2 a g g' ag ag'
  subst g'
  exact ⟨(spred_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 target target').1,
    Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := (kp_pair_l (ZF.modelsKP Z))) Z.1 graph graph'
      (fun x y => (read x y).trans (read' x y).symm)⟩

theorem It_weak_pred_accept_move_d.unique_l {α T Q G z j d f d' f' : M.Domain}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G)
    (left : It_weak_pred_accept_move_d (ZF.modelsKP Z) α Q G z j d f)
    (right : It_weak_pred_accept_move_d (ZF.modelsKP Z) α Q G z j d' f') : d = d' ∧ f = f' :=
  left.unique_of_tables_l Z diagram.model_function diagram.map_function right

/-- 树若有一个外延的拟末模型，接受的充要条件就是它的纯隶属关系良基。
    应答保留末模型的谓词，整轮根映射为原根边与末模型坍塌图的复合。 -/
theorem it_weak_pred_accept_l {α T Q G z j c X A R t Y S : M.Domain}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (last : M.SuccessorOf α j)
    (empty : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (tip : Rd_entry_d j t Q) (raw : Smdl_d (kp_pair_l (ZF.modelsKP Z)) t Y S)
    (extensional : ∀ E, Di_mem_d Y S E → Wc_ext_d Y E) :
    ∃ E B, Di_mem_d Y S E ∧ Wc_ext_d Y E ∧
      It_maximal_branch_d α T B ∧ (∀ i, M.mem i B ↔ Rd_entry_d i j T) ∧
      (Wf_rel_d Y E ↔ ∃ d X' V W f, It_weak_pred_accept_move_d (ZF.modelsKP Z) α Q G z j d f ∧
        Spred_d (kp_pair_l (ZF.modelsKP Z)) d X' V W ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X X' ∧
        (∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (M.mem x y ↔ M.mem u v)) ∧
        (∀ x y, Rd_entry_d x y f → (M.mem x A ↔ M.mem y V))) := by
  obtain ⟨E, pure⟩ := di_mem_exists_l (ZF.modelsKP Z) Y S
  have ext := extensional E pure
  obtain ⟨B, branch, branchRead⟩ := it_last_maximal_branch_l Z diagram.order last
  refine ⟨E, B, pure, ext, branch, branchRead, ⟨?_, ?_⟩⟩
  · intro wf
    obtain ⟨X', F, V, d, W, iso, mark, target, collapse⟩ :=
      di_pred_collapse_l Z raw.2.1 pure ext wf
    obtain ⟨a, za, atT⟩ := diagram.order.root_l Z empty j last.predecessor_mem
    obtain ⟨g, ag⟩ := (diagram.map_domain a).mp atT
    have edge : It_map_d G z j g := ⟨a, za, ag⟩
    obtain ⟨inj, atom⟩ := diagram.relation z j g c X R t Y S edge root tip source.1 raw
    obtainₛ f, fn, read := ⟪F ∘ g⟫ via inj.1, (fn0_function_l (ZF.modelsKP Z) iso.function)
    have fRead (x v : M.Domain) : Rd_entry_d x v f ↔ ∃ y, Rd_entry_d x y g ∧ Rd_entry_d y v F := by
      refine (read x v).trans ⟨And.right, ?_⟩
      rintro ⟨y, xy, yv⟩
      exact ⟨inj.1.input_mem_of_pairMember xy, y, xy, yv⟩
    have injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X X' := by
      refine ⟨fn, ?_⟩
      intro x y v xv yv
      obtain ⟨a, xa, av⟩ := (fRead x v).mp xv
      obtain ⟨b, yb, bv⟩ := (fRead y v).mp yv
      have eq := (iso.bijection_l (ZF.modelsKP Z)).1.2 a b v av bv
      exact inj.2 x y b (eq ▸ xa) yb
    have relation (x y u v : M.Domain) (xu : Rd_entry_d x u f) (yv : Rd_entry_d y v f) :
        Rd_entry_d x y R ↔ Rd_entry_d u v W := by
      obtain ⟨a, xa, au⟩ := (fRead x u).mp xu
      obtain ⟨b, yb, bv⟩ := (fRead y v).mp yv
      exact (atom x y a b xa yb).trans (collapse a b u v au bv)
    obtain ⟨member, predicate⟩ := it_predicate_graph_atoms_l (ZF.modelsKP Z) source target injection relation
    exact ⟨d, X', V, W, f, ⟨last, t, Y, S, E, X', F, V, W, g, tip, (smdl0_iff_l (ZF.modelsKP Z)).mpr raw,
      pure, iso, mark, target, edge, injection.1.1.1, fRead⟩, target, injection, member, predicate⟩
  · rintro ⟨d, _, _, _, f, move, _⟩
    obtain ⟨_, t', Y', S', E', _, _, _, _, _, jt', model', pure', iso, _, _, _, _, _⟩ := move
    have et := diagram.model_function.2 j t t' tip jt'
    subst t'
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) raw ((smdl0_iff_l (ZF.modelsKP Z)).mp model')
    have eE := pure.unique_l (ZF.modelsKP Z) pure'
    subst E'
    exact iso.well_founded_l (ZF.modelsKP Z)

end YesMetaZFC.SetTheory.LargeCardinal
