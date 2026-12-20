import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative
import YesMetaZFC.SetTheory.Card.OrdinalImage
import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakLimitPayoff

/-! # 从实际迭代直极限到实数收益 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

/-- 用可数代表域的自然数编号识别直极限商。指定的同一实数逐边读取
    共同后继处的关系，且属于良基收益当且仅当实际商关系良基。 -/
theoremₛ di_limit_real_payoff_l {ω B J z o A p T R q C S U}
    (hB : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B) (hJ : Npair_d (kp_pair_l (ZF.modelsKP hZF)) ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (limit : Di_limit_d A p T R q C S) (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP hZF)) A ω)
    (payoff : ∀ w, M.mem w U ↔ M.mem w B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP hZF)) ω B J z o w) :
    ∃ e w, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) e C ω ∧ M.mem w B ∧
      (∀ i, Wlp_field_d (kp_pair_l (ZF.modelsKP hZF)) ω J z o w i ↔ ∃ a c, Rd_entry_d a c q ∧ Rd_entry_d c i e) ∧
      (∀ a b c d i j, Rd_entry_d a c q → Rd_entry_d b d q → Rd_entry_d c i e → Rd_entry_d d j e →
        (Wlp_edge_d (kp_pair_l (ZF.modelsKP hZF)) ω J o w i j ↔ Di_rel_d p T R a b)) ∧
      (Wf_rel_d C S ↔ M.mem w U) := by
  have projection := fn0_function_l (ZF.modelsKP hZF) limit.projection
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP hZF)) q A C := by
    intro c hc
    obtain_dep ⟨a, aq⟩ := (limit.range c).mp hc
    exact ⟨a, (limit.projection.bound_l aq).1, aq⟩
  have countQuotient := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP hZF)) hZF (hB.1.isOrdinal (ZF.modelsKP hZF)) count projection onto
  obtain_dep ⟨e, w, inject, real, field, edges, wf⟩ :=
    wlp_countable_rel_payoff_l hZF hB hJ hz ho different countQuotient payoff
  refine ⟨e, w, inject, real, ?_, ?_, wf⟩
  · intro i
    refine (field i).trans ⟨?_, fun ⟨_, c, _, eci⟩ => ⟨c, eci⟩⟩
    rintro ⟨c, eci⟩
    obtain_dep ⟨a, aq⟩ := (limit.range c).mp (inject.1.input_mem_of_pairMember eci)
    exact ⟨a, c, aq, eci⟩
  · intro a b c d i j aq bq eci edj
    exact (edges c d i j eci edj).trans (limit.relation a b c d aq bq)

end YesMetaZFC.SetTheory.LargeCardinal
