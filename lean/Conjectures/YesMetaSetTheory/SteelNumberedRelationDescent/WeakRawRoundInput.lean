import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawMoveTables
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRoundMove

/-! # 原实数与带谓词的实际轮次请求 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
/-- 请求的每个字段均与原实数的相应位置对应。阶段的外部集合码与阶段
    自己的隶属关系分开，后者的良基性由走法规则检查。 -/
set_predicate It_weak_raw_request_d / it_weak_raw_request_m (ω J z v r) in M
    using I, (Extensional M) :=
  ⟪∃ w l t q g a X A R c α T Q G e b,
    It_weak_raw_round_rows_d(J,v,w,l,t,q,g,a) ∧
    Rc_read_d(ω,w,X) ∧ Spred_d(c,X,A,R) ∧ Rc_read_d(ω,l,α) ∧
    rd_entry0_sat_l(z,c,Q) ∧ It_weak_raw_tables_d(ω,J,l,α,t,q,g,T,Q,G) ∧
    It_weak_raw_answer_d(ω,J,a,e,b) ∧ It_weak_pred_round_input_d(r,w,c,e,b,α,T,Q,G)⟫

variable (Z : M.Models ZF)

/-- 逐个从数字行构造树序、阶段表和定义在所声明树边上的过渡图。
    把同一个根实码和应答的读值装入对象模型中的实际请求。 -/
theorem it_weak_raw_request_l {ω J z v w l t q g a X A R c α e b : M.Domain}
    (pair : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (rows : It_weak_raw_round_rows_d (kp_pair_l (ZF.modelsKP Z)) J v w l t q g a)
    (rootCode : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X) (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (lengthCode : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α) (rootStage : It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q z c)
    (answer : It_weak_raw_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e b)
    (models : ∀ i, M.mem i α → ∃ d, It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q i d)
    (edges : ∀ i j s, It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j →
      It_weak_raw_edge_row_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j s →
      ∃ f, It_weak_raw_edge_map_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j f) :
    ∃ r T Q G, It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r ∧
      It_weak_pred_round_input_d r w c e b α T Q G ∧
      It_weak_raw_tables_d (kp_pair_l (ZF.modelsKP Z)) ω J l α t q g T Q G ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Q ∧ Rd_entry_d z c Q ∧
      ∀ i j, (∃ f, It_map_d G i j f) ↔
        It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j ∧ ∃ s, It_weak_raw_edge_row_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j s := by
  obtain ⟨T, Q, G, table, modelDomain, edgeDomain⟩ := it_weak_raw_tables_l Z pair models edges
  have root := (table.2.2.2.1 z c).mpr rootStage
  obtain ⟨s, data⟩ := rd_quad_exists_l (ZF.modelsKP Z) w c e b
  obtain ⟨t', tree⟩ := rd_quad_exists_l (ZF.modelsKP Z) α T Q G
  obtain ⟨r, pack⟩ := ((kp_pair_l (ZF.modelsKP Z))).total s t'
  have input : It_weak_pred_round_input_d r w c e b α T Q G := ⟨s, t', pack, data, tree⟩
  exact ⟨r, T, Q, G, ⟨w, l, t, q, g, a, X, A, R, c, α, T, Q, G, e, b, rows,
    rootCode, source, lengthCode, root, table, answer, input⟩,
    input, table, modelDomain, root, edgeDomain⟩

/-- 同一个合并实数给出同一请求，故可在内部自然数上使用替代。 -/
theorem It_weak_raw_request_d.unique_l {ω J z v r r' : M.Domain}
    (left : It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r)
    (right : It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r') : r = r' := by
  obtain ⟨w, l, t, q, g, a, _, _, _, c, α, T, Q, G, e, b, rows, _, _, length, root, table,
    answer, input⟩ := left
  obtain ⟨w', l', t', q', g', a', _, _, _, c', α', T', Q', G', e', b', rows', _, _, length',
    root', table', answer', input'⟩ := right
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := rows.unique_l Z rows'
  have sameLength := length.unique_l Z length'
  subst α'
  obtain ⟨rfl, rfl, rfl⟩ := table.unique_l Z table'
  have sameRoot := table.2.2.1.2 z c c' root root'
  subst c'
  obtain ⟨rfl, rfl⟩ := answer.unique_l Z answer'
  obtain ⟨s, t₀, pack, data, tree⟩ := input
  obtain ⟨s', t₁, pack', data', tree'⟩ := input'
  obtain ⟨p, hp, q₀, hq, hs⟩ := data
  obtain ⟨p', hp', q₀', hq', hs'⟩ := data'
  have sameLast := ((kp_pair_l (ZF.modelsKP Z))).unique hp hp'
  subst p'
  have sameMiddle := ((kp_pair_l (ZF.modelsKP Z))).unique hq hq'
  subst q₀'
  have sameData := ((kp_pair_l (ZF.modelsKP Z))).unique hs hs'
  subst s'
  obtain ⟨p, hp, q₁, hq, ht⟩ := tree
  obtain ⟨p', hp', q₁', hq', ht'⟩ := tree'
  have sameEdge := ((kp_pair_l (ZF.modelsKP Z))).unique hp hp'
  subst p'
  have sameTable := ((kp_pair_l (ZF.modelsKP Z))).unique hq hq'
  subst q₁'
  have sameTree := ((kp_pair_l (ZF.modelsKP Z))).unique ht ht'
  subst t₁
  exact ((kp_pair_l (ZF.modelsKP Z))).unique pack pack'

/-- 旧局史的读回要求阶段表和箭头表为函数。这两张函数表来自原始实码
    的唯一解读，供同一实际请求的接受和选枝应答共同使用。 -/
theorem It_weak_raw_request_d.table_functions_l {ω J z v r w c e b α T Q G : M.Domain}
    (raw : It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r)
    (input : It_weak_pred_round_input_d r w c e b α T Q G) :
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, table, _, data⟩ := raw
  obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := data.unique_l input
  exact ⟨table.2.2.1, table.2.2.2.2.1⟩

end YesMetaZFC.SetTheory.LargeCardinal
