import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawMoveRows
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # 从原实数中的数字行构造实际阶段表和过渡图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate It_weak_raw_map_key_d / it_weak_raw_map_key_m (ω J l α g p f) in M
    using I, (Extensional M) :=
  ⟪∃ i j, KPair_d(p,i,j) ∧ It_weak_raw_edge_map_d(ω,J,l,α,g,i,j,f)⟫

/-- 每张表保存原数字行的精确读法。过渡图只收集原实数在实际树边上声明的箭头。 -/
set_predicate It_weak_raw_tables_d / it_weak_raw_tables_m (ω J l α t q g T Q G) in M
    using I, (Extensional M) :=
  ⟪Formula.satisfies_isRelation_iff(T) ∧
    (∀ i j, Rd_entry_d(i,j,T) ↔ It_weak_raw_tree_edge_d(ω,l,α,t,i,j)) ∧
    Formula.satisfies_isFunction_iff(Q) ∧
    (∀ i c, Rd_entry_d(i,c,Q) ↔ It_weak_raw_stage_d(ω,J,l,α,q,i,c)) ∧
    Formula.satisfies_isFunction_iff(G) ∧
    (∀ p f, Rd_entry_d(p,f,G) ↔ p ∈ T ∧ It_weak_raw_map_key_d(ω,J,l,α,g,p,f))⟫

end

variable (Z : M.Models ZF)

/-- 在树边上分离出声明了箭头的内部集合，再用替代形成实际过渡图。
    每个声明存在的箭头都必须有一个图码的实际解读。 -/
theorem it_weak_raw_tables_l {ω J l α t q g : M.Domain}
    (pair : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (models : ∀ i, M.mem i α → ∃ c, It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q i c)
    (edges : ∀ i j s, It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j →
      It_weak_raw_edge_row_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j s →
      ∃ f, It_weak_raw_edge_map_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j f) :
    ∃ T Q G, It_weak_raw_tables_d (kp_pair_l (ZF.modelsKP Z)) ω J l α t q g T Q G ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Q ∧
      ∀ i j, (∃ f, It_map_d G i j f) ↔
        It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j ∧ ∃ s, It_weak_raw_edge_row_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j s := by
  obtainₛ T, rel, Tread := ⟪i, j ∈ α | It_weak_raw_tree_edge_d(ω,l,α,t,i,j)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have tree (i j : M.Domain) : Rd_entry_d i j T ↔ It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j := by
    refine (Tread i j).trans ⟨fun h => h.2.2, ?_⟩
    rintro ⟨a, b, ai, bj, bit⟩
    exact ⟨ai.2.1, bj.2.1, a, b, ai, bj, bit⟩
  obtainₛ V, _vrange, Q, Qfn, Qread := ⟪i ∈ α ↦ c | It_weak_raw_stage_d(ω,J,l,α,q,i,c)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    intro i _ c d hc hd
    exact hc.unique_l Z hd
  have stage (i c : M.Domain) : Rd_entry_d i c Q ↔ It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q i c := by
    refine (Qread i c).trans ⟨And.right, ?_⟩
    rintro ⟨a, s, ai, row, read⟩
    exact ⟨ai.2.1, a, s, ai, row, read⟩
  obtainₛ E, declared := ⟪p ∈ T |
    ∃ i j s, KPair_d(p,i,j) ∧ It_weak_raw_edge_row_d(ω,J,l,α,g,i,j,s)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ U, _urange, G, Gfn, Gread := ⟪p ∈ E ↦ f | It_weak_raw_map_key_d(ω,J,l,α,g,p,f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain ⟨pT, i, j, s, tag, row⟩ := (declared p).mp hp
    obtain ⟨f, value⟩ := edges i j s ((tree i j).mp ⟨p, tag, pT⟩) row
    exact ⟨f, i, j, tag, value⟩
  case unique =>
    rintro p _ f h ⟨i, j, tag, left⟩ ⟨i', j', tag', right⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    exact left.unique_l Z pair right
  have maps (p f : M.Domain) : Rd_entry_d p f G ↔
      M.mem p T ∧ It_weak_raw_map_key_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g p f := by
    refine (Gread p f).trans ⟨fun ⟨pE, data⟩ => ⟨((declared p).mp pE).1, data⟩, ?_⟩
    rintro ⟨pT, h⟩
    rcases h with ⟨i, j, tag, s, o, r, row, one, subrow, decode⟩
    exact ⟨(declared p).mpr ⟨pT, i, j, s, tag, row⟩,
      i, j, tag, s, o, r, row, one, subrow, decode⟩
  refine ⟨T, Q, G, ⟨rel.1, tree, Qfn.1, stage, Gfn.1, maps⟩, Qfn.2.1, ?_⟩
  intro i j
  constructor
  · rintro ⟨f, p, tag, pf⟩
    obtain ⟨pT, i', j', tag', s, _, _, row, _⟩ := (maps p f).mp pf
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨(tree i j).mp ⟨p, tag, pT⟩, s, row⟩
  · rintro ⟨edge, s, row⟩
    obtain ⟨p, tag, pT⟩ := (tree i j).mpr edge
    obtain ⟨f, value⟩ := edges i j s edge row
    exact ⟨f, p, tag, (maps p f).mpr ⟨pT, i, j, tag, value⟩⟩

/-- 实际过渡图沿用迭代图的键，并逐条记录原实数给出的箭头。 -/
theorem It_weak_raw_tables_d.map_iff_l {ω J l α t q g T Q G i j f : M.Domain}
    (read : It_weak_raw_tables_d (kp_pair_l (ZF.modelsKP Z)) ω J l α t q g T Q G) :
    It_map_d G i j f ↔
      It_weak_raw_tree_edge_d (kp_pair_l (ZF.modelsKP Z)) ω l α t i j ∧ It_weak_raw_edge_map_d (kp_pair_l (ZF.modelsKP Z)) ω J l α g i j f := by
  obtain ⟨_, tree, _, _, _, maps⟩ := read
  constructor
  · rintro ⟨p, tag, pf⟩
    obtain ⟨hp, i', j', tag', value⟩ := (maps p f).mp pf
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨(tree i j).mp ⟨p, tag, hp⟩, value⟩
  · rintro ⟨edge, value⟩
    obtain ⟨p, tag, hp⟩ := (tree i j).mpr edge
    exact ⟨p, tag, (maps p f).mpr ⟨hp, i, j, tag, value⟩⟩

theorem It_weak_raw_tables_d.unique_l {ω J l α t q g T Q G T' Q' G' : M.Domain}
    (left : It_weak_raw_tables_d (kp_pair_l (ZF.modelsKP Z)) ω J l α t q g T Q G)
    (right : It_weak_raw_tables_d (kp_pair_l (ZF.modelsKP Z)) ω J l α t q g T' Q' G') : T = T' ∧ Q = Q' ∧ G = G' := by
  obtain ⟨tr, tree, qf, stage, gf, maps⟩ := left
  obtain ⟨tr', tree', qf', stage', gf', maps'⟩ := right
  have te := tr.eq_of_pairMember_iff Z.1 tr' (fun i j => (tree i j).trans (tree' i j).symm)
  subst T'
  exact ⟨rfl,
    qf.1.eq_of_pairMember_iff Z.1 qf'.1 (fun i c => (stage i c).trans (stage' i c).symm),
    gf.1.eq_of_pairMember_iff Z.1 gf'.1 (fun p f => (maps p f).trans (maps' p f).symm)⟩

end YesMetaZFC.SetTheory.LargeCardinal
