import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchRootTransition
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemSyntax

/-! # 选中分支的规范应答及其根映射

将商、坍塌和根映射写为同一个对象语言公式。不同的内部构造
决定同一个应答码和同一张根映射图，可据此用替代收集轮次表。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_limit_move_d / it_weak_limit_move_m (T Q G B z d f) in M using hE, I :=
  ⟪∃ L A p H R q C S Y F V,
    (∀ i j, rd_entry0_sat_l(i, j, L) ↔ i ∈ B ∧ j ∈ B ∧ rd_entry0_sat_l(i, j, T)) ∧
    it_system_sat_l(B, L, Q, G, A, p, H, R) ∧ di_limit_sat_l(A, p, H, R, q, C, S) ∧
    Di_classes_d(A, H, q) ∧ wc_iso_sat_l(C, S, Y, F) ∧ Smem_d(d, Y, V) ∧
    (∀ t ∈ f, ∃ x y, kpair_sat_l(t, x, y)) ∧
    (∀ x y, rd_entry0_sat_l(x, y, f) ↔ ∃ a b, kpair_sat_l(a, z, x) ∧
      rd_entry0_sat_l(a, b, q) ∧ rd_entry0_sat_l(b, y, F))⟫

variable (Z : M.Models ZF)

private theorem it_reindex_branch_l {B L Q G A p H R L' : M.Domain}
    (system : It_system_d B L Q G A p H R) (order : Di_order_d B L')
    (same : ∀ i j, Rd_entry_d i j L ↔ Rd_entry_d i j L') :
    It_system_d B L' Q G A p H R := by
  have s := system.system
  refine ⟨system.tags, ⟨order, s.index, s.bound, ?_, s.identity, s.comp, ?_,
    s.unique, s.injective, s.locality, s.relation⟩, system.arrows⟩
  · intro x y i j xi yj xy
    exact (same i j).mp (s.forward x y i j xi yj xy)
  · intro x i j xi ij
    exact s.total x i j xi ((same i j).mpr ij)

include Z in
/-- 两个实现若取同一分支的边，就给出相同的实际规范商。 -/
theorem it_branch_canonical_quotient_l {B L L' Q G A p H R q C S A' p' H' R' q' C' S' : M.Domain}
    (same : ∀ i j, Rd_entry_d i j L ↔ Rd_entry_d i j L')
    (system : It_system_d B L Q G A p H R) (system' : It_system_d B L' Q G A' p' H' R')
    (limit : Di_limit_d A p H R q C S) (limit' : Di_limit_d A' p' H' R' q' C' S')
    (classes : Di_classes_d A H q) (classes' : Di_classes_d A' H' q') :
    q = q' ∧ C = C' ∧ S = S' := by
  have aligned := it_reindex_branch_l system' system.system.order (fun i j => (same i j).symm)
  obtain ⟨rfl, rfl, arrows, relations⟩ := system.same_l (ZF.modelsKP Z) aligned
  have eq x y : Di_eq_d H x y ↔ Di_eq_d H' x y :=
    exists_congr fun u => and_congr (arrows x u) (arrows y u)
  have rel x y : Di_rel_d p H R x y ↔ Di_rel_d p H' R' x y := by
    simp only [Di_rel_d, arrows, relations]
  exact di_canonical_unique_l (ZF.modelsKP Z) limit limit' classes classes' eq rel

/-- 固定原树图和被选分支。即使两次构造使用不同的限制关系图，
    规范商、传递应答和根映射的实际集合均唯一。 -/
theorem It_weak_limit_move_d.unique_l {T Q G B z d f d' f' : M.Domain}
    (left : It_weak_limit_move_d (kp_pair_l (ZF.modelsKP Z)) T Q G B z d f)
    (right : It_weak_limit_move_d (kp_pair_l (ZF.modelsKP Z)) T Q G B z d' f') : d = d' ∧ f = f' := by
  obtain ⟨L, A, p, H, R, q, C, S, Y, F, V, order, system, limit, classes,
    iso, model, graph, read⟩ := left
  obtain ⟨L', A', p', H', R', q', C', S', Y', F', V', order', system', limit', classes',
    iso', model', graph', read'⟩ := right
  obtain ⟨rfl, rfl, rfl⟩ := it_branch_canonical_quotient_l Z
    (fun i j => (order i j).trans (order' i j).symm) system system' limit limit' classes classes'
  have eY := iso.unique_l Z iso'
  have eF := iso.graph_unique_l Z iso'
  subst Y' F'
  refine ⟨(smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model model').1, Z.1.eq_of_same_members f f' fun t => ?_⟩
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

/-- 良基的选枝应答产生唯一的对象语言应答码和实际根图。
    这张图的定义域是原根的整个载体，逐边保持和反映隶属。 -/
theorem it_weak_limit_move_exists_l {α T Q G B L A p H R q C S raw z c X W : M.Domain}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (branch : It_maximal_branch_d α T B)
    (empty : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X W)
    (order : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T)
    (system : It_system_d B L Q G A p H R) (limit : Di_limit_d A p H R q C S)
    (classes : Di_classes_d A H q) (reply : Smdl_d (kp_pair_l (ZF.modelsKP Z)) raw C S) (wf : Wf_rel_d C S)
    (stages : ∀ i b Y V, M.mem i B → Rd_entry_d i b Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) b Y V → Wc_ext_d Y V) :
    ∃ d Y V f, It_weak_limit_move_d (kp_pair_l (ZF.modelsKP Z)) T Q G B z d f ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y V ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
      ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (M.mem x y ↔ M.mem u v) := by
  obtain ⟨Y, F, d, V, _, f, iso, target, _, injection, read, atomic, _⟩ :=
    it_weak_limit_root_transition_l Z diagram branch empty root source system limit reply wf stages
  exact ⟨d, Y, V, f,
    ⟨L, A, p, H, R, q, C, S, Y, F, V, order, system, limit, classes, iso, target,
      injection.1.1.1, read⟩, target, injection, atomic⟩

end YesMetaZFC.SetTheory.LargeCardinal
