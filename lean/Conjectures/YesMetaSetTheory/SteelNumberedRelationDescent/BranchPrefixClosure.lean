import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import YesMetaZFC.Tactic.DSL.SetTheory

/-! # 树上共同后继的极限前驱 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

theorem It_order_d.not_reverse_l {α T : M.Domain} (order : It_order_d α T)
    (K : M.Models KP) {i j : M.Domain} (ij : M.mem i j) : ¬ Rd_entry_d j i T := by
  intro ji
  rcases order.forward j i ji with same | ji'
  · exact KP.mem_irrefl_d K i (same ▸ ij)
  · exact KP.mem_irrefl_d K j ((order.ordinal.mem (order.bound j i ji).1).transitive i ij j ji')

/-- 若极限 δ 以下的共尾节点全在 j 的前驱链上，δ 及这些节点
    在同一原树上相接。证明从对象模型的前驱链中取 δ 以上的最小节点。 -/
theorem It_order_d.limit_ancestor_l {α T : M.Domain} (order : It_order_d α T)
    (Z : M.Models ZF) {δ B j : M.Domain}
    (limit : M.IsLimitOrdinal δ) (inside : M.MemberSubset B δ)
    (cofinal : ∀ i, M.mem i δ → ∃ b, M.mem b B ∧ (i = b ∨ M.mem i b))
    (hj : M.mem j α) (past : δ = j ∨ M.mem δ j)
    (common : ∀ b, M.mem b B → Rd_entry_d b j T) :
    Rd_entry_d δ j T ∧ ∀ b, M.mem b B → Rd_entry_d b δ T := by
  let K := ZF.modelsKP Z
  obtainₛ P, read := ⟪i ∈ α | Rd_entry_d(i, j, T) ∧ (δ = i ∨ δ ∈ i)⟫
  have started : M.mem j P := (read j).mpr ⟨hj, order.refl j hj, past⟩
  obtain ⟨k, hk, first⟩ := KP.mem_minimal_exists_d K ⟨j, started⟩
  obtain ⟨hkα, kj, δk⟩ := (read k).mp hk
  have earlier (b : M.Domain) (hb : M.mem b B) : M.mem b k := by
    rcases δk with eq | lt
    · exact eq ▸ inside b hb
    · exact (order.ordinal.mem hkα).transitive δ lt b (inside b hb)
  have ancestors (b : M.Domain) (hb : M.mem b B) : Rd_entry_d b k T := by
    rcases order.chain b k j (common b hb) kj with bk | kb
    · exact bk
    · exact (order.not_reverse_l K (earlier b hb) kb).elim
  rcases δk with eq | lt
  · subst k
    exact ⟨kj, ancestors⟩
  · exfalso
    have hδα := order.ordinal.transitive k hkα δ lt
    have exclude (i : M.Domain) (hi : M.mem i k) (ik : Rd_entry_d i k T)
        (above : δ = i ∨ M.mem δ i) : False :=
      first i ((read i).mpr ⟨order.ordinal.transitive k hkα i hi,
        order.trans i k j ik kj, above⟩) hi
    rcases (order.ordinal.mem hkα).classify Z.1 with empty | ⟨p, _, successor⟩ | lim
    · exact empty δ lt
    · obtain ⟨i, hi, pred⟩ := order.predecessor p k hkα successor
      have hiα := order.ordinal.transitive k hkα i hi
      have ik := (pred i).mpr (Or.inr (order.refl i hiα))
      have iδ : M.mem i δ := by
        rcases KP.ordinal_trichotomy_l K (order.ordinal.mem hiα) (order.ordinal.mem hδα)
          with eq | small | above
        · exact (exclude i hi ik (Or.inl eq.symm)).elim
        · exact small
        · exact (exclude i hi ik (Or.inr above)).elim
      obtain ⟨v, hv, iv⟩ := limit.2.2 i iδ
      obtain ⟨b, hb, vb⟩ := cofinal v hv
      have ib : M.mem i b := vb.elim (fun eq => eq ▸ iv)
        (fun small => (limit.1.mem (inside b hb)).transitive v small i iv)
      rcases (pred b).mp (ancestors b hb) with eq | bi
      · exact KP.mem_irrefl_d K k (eq ▸ earlier b hb)
      · exact order.not_reverse_l K ib bi
    · obtain ⟨i, hi, ik, above⟩ := order.cofinal k hkα lim δ lt
      exact exclude i hi ik above

end YesMetaZFC.SetTheory.LargeCardinal
