import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderCutpoint
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.MembershipCases

/-! # Stacking 引理 2.12 的最早缺失片段

在缺失截取图的切点集合中添入长度 lam，取基础极小元。
在所得截取界以下，每个切点都有实际片段属于目标载体。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 若有缺失片段则取最小切点，否则取整个长度。 -/
theorem je_first_missing_cutpoint_l (k : M.Models KP)
    {S T κ lam P U X Y F : M.Domain}
    (length : M.IsOrdinal lam)
    (map : Fn0_d S T P)
    (imageFn : ∀ f g, Rd_entry_d f g P → Fn0_d κ κ f → Fn0_d lam lam g)
    (fn : Fn0_d X Y F) :
    ∃ α, M.IsOrdinal α ∧
      (α = lam ∨ Je_cutpoint_d S κ lam P α ∧ ∃ G, Je_fragment_d α F G ∧ ¬ M.mem G U) ∧
      ∀ ξ, M.mem ξ α → Je_cutpoint_d S κ lam P ξ →
        ∃ G, M.mem G U ∧ Je_fragment_d ξ F G := by
  obtain ⟨D, missing⟩ := je_missing_cutpoints_set_l k (U := U) map imageFn fn
  obtainₛ W, reads := ⟪D ∪ {lam}⟫
  obtain ⟨α, aW, least⟩ := KP.mem_minimal_anchored_l k ⟨lam, (reads lam).mpr (Or.inr rfl)⟩
  have atCutoff : α = lam ∨
      Je_cutpoint_d S κ lam P α ∧ ∃ G, Je_fragment_d α F G ∧ ¬ M.mem G U := by
    rcases (reads α).mp aW with aD | eq
    · exact Or.inr ((missing α).mp aD)
    · exact Or.inl eq
  have ord : M.IsOrdinal α := atCutoff.elim (fun eq => eq.symm ▸ length)
    (fun bad => length.mem bad.1.1)
  refine ⟨α, ord, atCutoff, ?_⟩
  intro ξ ξα cutpoint
  obtain ⟨G, cut⟩ := Je_fragment_d.exists_l k fn ξ
  rcases KP.mem_or_not_l k G U with gU | outside
  · exact ⟨G, gU, cut⟩
  · have ξD := (missing ξ).mpr ⟨cutpoint, G, cut, outside⟩
    exact (least ξ ((reads ξ).mpr (Or.inl ξD)) ξα).elim

end YesMetaZFC.SetTheory.InnerModel
