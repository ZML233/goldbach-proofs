import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderLimitMeasure

/-! # 原顶迭代的支撑界 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原活动载荷的支撑受后继临界点约束，并严格低于极限临界点。 -/
theoremₛ Nd_top_predicate_history_d.prior_support_l
    {ω c₀ α T Q G E C ν i p κ L F}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν)
    (ip : Rd_entry_d i p E) (payload : It_payload_d p κ L F) :
    M.IsOrdinal κ ∧ M.IsOrdinal L ∧ M.mem κ L ∧ M.mem L ν ∧
      ∀ k a, M.mem i k → Rd_entry_d k a C → M.MemberSubset L a := by
  obtain_dep ⟨j, hj, succ⟩ := (h.tree.move_domain i).mp ⟨p, ip⟩
  have diagram := h.tree.diagram
  have hi := diagram.order.ordinal.transitive j hj i succ.predecessor_mem
  obtain_dep ⟨κ₀, iκ⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨a, ja⟩ := (h.criticals.1.2.2 j).mp hj
  obtain_dep ⟨c, ic⟩ := (diagram.model_domain i).mp hi
  obtain_dep ⟨d, jd⟩ := (diagram.model_domain j).mp hj
  obtain_dep ⟨X, R, src, _, _⟩ := h.stages i κ₀ c iκ ic
  obtain_dep ⟨Y, S, dst, _, _⟩ := h.stages j a d ja jd
  obtain_dep ⟨f, edge⟩ :=
    diagram.map_l Z (h.linear.forward_l diagram.order hi hj (Or.inr succ.predecessor_mem))
  obtain_dep ⟨J, L₀, F₀, q, iq, used, source, family, coherent, atoms, normal, _, oL, κL, ultra⟩ :=
    h.top i j κ₀ c d X R f succ iκ ic jd src edge
  have eq := h.tree.move_function.2 i q p iq ip
  subst q
  obtain ⟨ek, eL, eF⟩ := used.unique_l payload
  subst κ₀ L₀ F₀
  have oκ := h.criticals.2 i hi κ iκ
  have oa := h.criticals.2 j hj a ja
  have support : M.MemberSubset L a :=
    It_ultra_d.support_l Z source family coherent atoms normal oκ oL src dst ultra
      (h.critical_image Z edge iκ ja)
  have strict : M.mem L ν := by
    have aν := cof.value_mem hj ja
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oL oa with eq | lt | gt
    · exact eq.symm ▸ aν
    · exact cof.1.1.transitive a aν L lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (support a gt)).elim
  refine ⟨oκ, oL, κL, strict, ?_⟩
  intro k b ik kb
  have hk := (h.criticals.1.2.2 k).mpr ⟨b, kb⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (diagram.order.ordinal.mem hj) (diagram.order.ordinal.mem hk) with
    eq | lt | gt
  · subst k
    exact h.criticals.1.2.1.2 j a b ja kb ▸ support
  · have ab := cof.isIncreasing.2 j hj k hk lt a b ja kb
    exact fun x hx => (h.criticals.2 k hk b kb).transitive a ab x (support x hx)
  · rcases (succ k).mp gt with ki | eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((diagram.order.ordinal.mem hi).transitive k ki i ik)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members k i eq ▸ ik)).elim

end YesMetaZFC.SetTheory.LargeCardinal
