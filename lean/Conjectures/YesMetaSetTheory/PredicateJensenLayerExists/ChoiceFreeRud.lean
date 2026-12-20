import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Step
import Conjectures.YesMetaSetTheory.PredicateJensenLayerExists.MembershipCases

/-! # Jensen 有限基一步扩张的无选择语义 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 原有的有界公式刻画一步 rud 扩张。成员析取在给定的 KP 模型中得到。 -/
theorem rd_step_sat_choice_free_l (hKP : M.Models KP) {n : Nat} (ρ : Env M n) (U V : Term n) :
    Formula.satisfies ρ (rd_step_m U V) ↔ Rd_step_d (U.eval ρ) (V.eval ρ) := by
  rw [rd_step_read_l hKP, Rd_step_bounds_d]
  constructor
  · rintro ⟨hsub, hbound, hmenu⟩ t
    refine ⟨hbound t, fun ht => ht.elim (hsub t) ?_⟩
    rintro ⟨k, a, b, c, ha, hb, hc, ht⟩
    rcases KP.mem_or_not_l hKP t (V.eval ρ) with hmem | hmiss
    · exact hmem
    · exfalso
      refine hmenu ⟨k, rd_menu_mem_l k, ?_⟩
      intro htotal
      obtain ⟨w, hw, hgraph⟩ := htotal a ha b hb c hc
      exact hmiss ((rd_fun_unique_l hKP.1 hgraph ht) ▸ hw)
  · intro h
    refine ⟨fun t ht => (h t).mpr (Or.inl ht), fun t => (h t).mp, ?_⟩
    rintro ⟨k, _, hnot⟩
    apply hnot
    intro a ha b hb c hc
    obtain ⟨w, hw⟩ := rd_fun_exists_l hKP k a b c
    exact ⟨w, (h w).mpr (Or.inr ⟨k, a, b, c, ha, hb, hc, hw⟩), hw⟩

end YesMetaZFC.SetTheory.InnerModel
