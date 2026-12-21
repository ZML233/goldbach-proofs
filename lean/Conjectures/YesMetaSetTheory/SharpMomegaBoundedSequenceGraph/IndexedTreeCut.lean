import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # Steel 2.2 的原树扩张子长度

所属序列表和选用行表均以原操作阶段为键，并保留该阶段的原模型码。
序列行的三个坐标是 Jensen 索引、临界点和完整测度图。
原操作可以使用完整图，也可以使用它在较短有限支撑上的同一测度图。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从指定的原操作、所属模型和选用行一起读出完成后的索引长度。 -/
set_predicate Steel_indexed_application_d / steel_indexed_application_m (ω Q E S P i lam) in M
    using Z.1 :=
  ⟪∃ c A r p κ L F H,
    rd_entry0_sat_l(i,c,Q) ∧ rd_entry0_sat_l(i,A,S) ∧ rd_entry0_sat_l(i,r,P) ∧ r ∈ A ∧
    Rd_triple_d(r,lam,κ,H) ∧ rd_entry0_sat_l(i,p,E) ∧ It_payload_d(p,κ,L,F) ∧
    Formula.satisfies_isOrdinal_iff(lam) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(L,lam) ∧ Formula.satisfies_extensionalEq_iff_eq(F,H)) ∨
      (L ∈ lam ∧ ∀ a U, rd_entry0_sat_l(a,U,F) ↔
        (∃ n ∈ ω, Fn0_d(n,L,a)) ∧ rd_entry0_sat_l(a,U,H)))⟫

/-- 预鼠序列呈示为每个原活动载荷提供所选的原序列行。 -/
structure Steel_indexed_moves_d (ω Q E S P : M.Domain) : Prop where
  row_function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P
  total : ∀ i p κ L F, Rd_entry_d i p E → It_payload_d p κ L F →
    ∃ lam, Steel_indexed_application_d ω Q E S P i lam

/-- 截点是原树所用完成扩张子之长度的上确界。 -/
structure Steel_indexed_cut_d (ω Q E S P δ : M.Domain) : Prop where
  limit : M.IsLimitOrdinal δ
  read : ∀ x, M.mem x δ ↔ ∃ i lam, Steel_indexed_application_d ω Q E S P i lam ∧ M.mem x lam

private theoremₛ steel_indexed_length_unique_l {ω Q E S P i l m}
    (table : Steel_indexed_moves_d Z ω Q E S P)
    (left : Steel_indexed_application_d ω Q E S P i l)
    (right : Steel_indexed_application_d ω Q E S P i m) : l = m := by
  obtain_dep ⟨_, _, r, _, _, _, _, _, _, _, row, _, code, _⟩ := left
  obtain_dep ⟨_, _, s, _, _, _, _, _, _, _, row', _, code', _⟩ := right
  have same := table.row_function.2 i r s row row'
  subst s
  exact (code.unique_l code').1

private theoremₛ steel_indexed_application_ordinal_l {ω Q E S P i lam}
    (row : Steel_indexed_application_d ω Q E S P i lam) : M.IsOrdinal lam := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordinal, _⟩ := row
  exact ordinal

/-- 每个所取长度都读回同一树的原活动步、所属行、前驱、目标和实际超幂箭头。 -/
theoremₛ Steel_indexed_application_d.original_step_l {ω c₀ α T Q G E S P i lam}
    (row : Steel_indexed_application_d ω Q E S P i lam)
    (tree : It_tree_core_d Z ω c₀ α T Q G E) :
    ∃ j k c d b f p κ L F A r H,
      M.mem j α ∧ M.SuccessorOf j i ∧ It_pred_d T k j ∧
      Rd_entry_d i c Q ∧ Rd_entry_d k d Q ∧ Rd_entry_d j b Q ∧ It_map_d G k j f ∧
      Rd_entry_d i p E ∧ It_payload_d p κ L F ∧ It_active_d Z ω c d b f p ∧
      Rd_entry_d i A S ∧ Rd_entry_d i r P ∧ M.mem r A ∧ Rd_triple_d r lam κ H ∧
      ((L = lam ∧ F = H) ∨ (M.mem L lam ∧ ∀ a U, Rd_entry_d a U F ↔
        (∃ n, M.mem n ω ∧ Fn0_d n L a) ∧ Rd_entry_d a U H)) := by
  obtain_dep ⟨c, A, r, p, κ, L, F, H, hc, hA, hr, rA, indexed, hp, payload, _, restriction⟩ := row
  obtain_dep ⟨j, hj, hj'⟩ := (tree.move_domain i).mp ⟨p, hp⟩
  obtain_dep ⟨k, owner, d, b, f, q, pred, ownerRow, hd, hb, arrow, hq, step⟩ :=
    tree.steps i j hj hj'
  have samePayload := tree.move_function.2 i q p hq hp
  subst q
  have sameOwner := tree.diagram.model_function.2 i owner c ownerRow hc
  subst owner
  have active : It_active_d Z ω c d b f p := by
    rcases step with ⟨empty, _⟩ | active
    · obtain_dep ⟨u, pair, _⟩ := payload
      obtain_dep ⟨t, tp, _⟩ := (kpair_union_l M pair κ).mpr (Or.inl rfl)
      exact (empty t tp).elim
    · exact active
  exact ⟨j, k, c, d, b, f, p, κ, L, F, A, r, H, hj, hj', pred, hc, hd, hb, arrow, hp,
    payload, active, hA, hr, rA, indexed, restriction⟩

/-- 分离原树的活动阶段，构造索引长度函数，并取其实际值域的并。
    每个长度之上还有原活动长度时，所有索引都严格低于这个极限。 -/
theoremₛ It_tree_core_d.indexed_cut_l {ω c₀ α T Q G E S P}
    (tree : It_tree_core_d Z ω c₀ α T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E S P) (length : M.IsLimitOrdinal α)
    (cofinal : ∀ i, M.mem i α → ∃ j lam, (i = j ∨ M.mem i j) ∧
      Steel_indexed_application_d ω Q E S P j lam)
    (increasing : ∀ i j l m, M.mem i j → Steel_indexed_application_d ω Q E S P i l →
      Steel_indexed_application_d ω Q E S P j m → M.mem l m) :
    ∃ D H V δ, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) D H ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) V H ∧
      (∀ i, M.mem i D ↔ ∃ p κ L F, Rd_entry_d i p E ∧ It_payload_d p κ L F) ∧
      (∀ i lam, Rd_entry_d i lam H ↔ Steel_indexed_application_d ω Q E S P i lam) ∧
      M.IsUnionOf δ V ∧ Steel_indexed_cut_d ω Q E S P δ ∧ M.MemberSubset V δ := by
  obtainₛ D, dom := ⟪i ∈ α | ∃ p κ L F, rd_entry0_sat_l(i,p,E) ∧ It_payload_d(p,κ,L,F)⟫
  have activeStage i : M.mem i D ↔ ∃ p κ L F, Rd_entry_d i p E ∧ It_payload_d p κ L F := by
    refine (dom i).trans ⟨And.right, ?_⟩
    rintro ⟨p, κ, L, F, hp, h⟩
    obtain_dep ⟨j, hj, hs⟩ := (tree.move_domain i).mp ⟨p, hp⟩
    exact ⟨tree.diagram.order.ordinal.transitive j hj i hs.predecessor_mem, p, κ, L, F, hp, h⟩
  have inTree i lam (row : Steel_indexed_application_d ω Q E S P i lam) : M.mem i α := by
    obtain_dep ⟨j, _, _, _, _, _, _, _, _, _, _, _, _, hj, hs, _⟩ := row.original_step_l Z tree
    exact length.1.transitive j hj i hs.predecessor_mem
  have later i l (row : Steel_indexed_application_d ω Q E S P i l) :
      ∃ j m, Steel_indexed_application_d ω Q E S P j m ∧ M.mem l m := by
    obtain_dep ⟨k, hk, ik⟩ := length.2.2 i (inTree i l row)
    obtain_dep ⟨j, m, kj, next⟩ := cofinal k hk
    have ij : M.mem i j := kj.elim (fun eq => eq ▸ ik)
      (fun lt => (length.1.mem (inTree j m next)).transitive k lt i ik)
    exact ⟨j, m, next, increasing i j l m ij row next⟩
  obtainₛ V, values, H, hf, entries := ⟪i ∈ D ↦ lam | Steel_indexed_application_d(ω,Q,E,S,P,i,lam)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨p, κ, L, F, hp, h⟩ := (activeStage i).mp hi
    exact moves.total i p κ L F hp h
  case unique =>
    intro i _ l m hl hm
    exact steel_indexed_length_unique_l Z moves hl hm
  have read i lam : Rd_entry_d i lam H ↔ Steel_indexed_application_d ω Q E S P i lam := by
    refine (entries i lam).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain_dep ⟨_, _, _, p, κ, L, F, _, _, _, _, _, _, hp, payload, _⟩ := h
    exact (activeStage i).mpr ⟨p, κ, L, F, hp, payload⟩
  have rangeOf : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) V H := fun lam =>
    (values lam).trans (exists_congr fun i => (entries i lam).symm)
  have range lam : M.mem lam V ↔ ∃ i, Steel_indexed_application_d ω Q E S P i lam :=
    (rangeOf lam).trans (exists_congr fun i => read i lam)
  obtain_dep ⟨δ, union⟩ := KP.exists_union (ZF.modelsKP Z) V
  have ordinal : M.IsOrdinal δ := Structure.IsOrdinal.of_union (ZF.modelsKP Z) union (by
    intro lam h
    obtain_dep ⟨i, row⟩ := (range lam).mp h
    exact steel_indexed_application_ordinal_l row)
  have inside : M.MemberSubset V δ := by
    intro l hl
    obtain_dep ⟨i, row⟩ := (range l).mp hl
    obtain_dep ⟨j, m, next, lm⟩ := later i l row
    exact (union l).mpr ⟨m, (range m).mpr ⟨j, next⟩, lm⟩
  have limit : M.IsLimitOrdinal δ := by
    obtain_dep ⟨k, hk⟩ := length.2.1
    obtain_dep ⟨i, l, _, row⟩ := cofinal k hk
    refine ⟨ordinal, ⟨l, inside l ((range l).mpr ⟨i, row⟩)⟩, ?_⟩
    intro x hx
    obtain_dep ⟨l, hl, xl⟩ := (union x).mp hx
    exact ⟨l, inside l hl, xl⟩
  have cut : Steel_indexed_cut_d ω Q E S P δ := ⟨limit, fun x => (union x).trans ⟨
    fun ⟨l, hl, xl⟩ => by
      obtain_dep ⟨i, h⟩ := (range l).mp hl
      exact ⟨i, l, h, xl⟩,
    fun ⟨i, l, h, xl⟩ => ⟨l, (range l).mpr ⟨i, h⟩, xl⟩⟩⟩
  exact ⟨D, H, V, δ, hf.1, hf.2.1, rangeOf, activeStage, read, union, cut, inside⟩

end YesMetaZFC.SetTheory.LargeCardinal
