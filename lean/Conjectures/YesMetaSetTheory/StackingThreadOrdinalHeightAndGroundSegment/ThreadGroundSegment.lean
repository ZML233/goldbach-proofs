import Conjectures.YesMetaSetTheory.StackingThreadOrdinalHeightAndGroundSegment.ThreadOrdinalReadback

/-! # 原栈的传递载体与扩张子谓词在贯穿极限中的截口

从各壳固定的传递初段拼回原栈。阶段谓词采用关系的对角边，
故可用同一极限投影读取原栈谓词在该传递载体上的精确截口。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 若原栈由壳的传递初段穷尽，且各初段被后续过渡图逐点固定，
    则原栈是极限的传递子结构，且原扩张子谓词恰为极限谓词的截口。 -/
theorem stacking_thread_ground_segment_l (Z : M.Models ZF)
    {ν B L A p T R Y H P U G V : M.Domain}
    (height : M.IsOrdinal ν) (club : Oc_club_d ν B)
    (index : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (system : Di_system_d B L A p T R) (limit : Di_limit_d A p T R H Y P)
    (transitive : M.TransitiveSet Y)
    (read : ∀ i x y u v, Rd_entry_d x i p → Rd_entry_d y i p →
      Rd_entry_d x u H → Rd_entry_d y v H →
      (M.mem u v ↔ Rd_entry_d x y R ∧ x ≠ y) ∧ (M.mem u U ↔ Rd_entry_d x x R))
    (stages : ∀ i, M.mem i B → ∃ X E Q F, Thread_stage_d A p R i X E Q F)
    (groundPredicate : M.MemberSubset V G)
    (pieces : ∀ a, M.mem a G → ∃ i X E Q F C,
      Thread_stage_d A p R i X E Q F ∧ M.mem a C ∧ M.TransitiveSet C ∧
      M.MemberSubset C G ∧ M.MemberSubset C Q ∧
      (∀ j X' E' Q' F' x y b, M.mem i j → Thread_stage_d A p R j X' E' Q' F' →
        Rd_entry_d x y T → Rd_entry_d y j p → Rd_entry_d x b F → M.mem b C → Rd_entry_d y b F') ∧
      (∀ x b, M.mem b C → Rd_entry_d x b F → (Rd_entry_d x x R ↔ M.mem b V))) :
    M.TransitiveSet G ∧ M.MemberSubset G Y ∧ ∀ a, M.mem a V ↔ M.mem a G ∧ M.mem a U := by
  have subTrans : M.TransitiveSet G := by
    intro a aG b ba
    obtain ⟨i, X, E, Q, F, C, row, aC, transC, subG, _⟩ := pieces a aG
    exact subG b (transC a aC b ba)
  have recover a (aG : M.mem a G) : M.mem a Y ∧ (M.mem a U ↔ M.mem a V) := by
    obtain ⟨i, X, E, Q, F, C, row, aC, transC, subG, subQ, moves, marked⟩ := pieces a aG
    obtain ⟨x, xX, xa⟩ := row.collapse.onto a (subQ a aC)
    obtain ⟨xA, xi⟩ := (row.carrier x).mp xX
    obtain ⟨u, uY, xu⟩ := limit.projection.2.1 x xA
    have low := stacking_thread_fix_transitive_l Z height club index system limit transitive
      (fun i x y u v xi yi xu yv => (read i x y u v xi yi xu yv).1) stages row transC subQ
      (fun ij row' xy yj xb bC => moves _ _ _ _ _ _ _ _ ij row' xy yj xb bC) a x u aC xa xu
    have xaH : Rd_entry_d x a H := low ▸ xu
    exact ⟨low ▸ uY, (read i x x a a xi xi xaH xaH).2.trans (marked x a aC xa)⟩
  refine ⟨subTrans, fun a aG => (recover a aG).1, fun a => ⟨?_, ?_⟩⟩
  · intro aV
    have aG := groundPredicate a aV
    exact ⟨aG, (recover a aG).2.mpr aV⟩
  · rintro ⟨aG, aU⟩
    exact (recover a aG).2.mp aU

end YesMetaZFC.SetTheory.Ideal
