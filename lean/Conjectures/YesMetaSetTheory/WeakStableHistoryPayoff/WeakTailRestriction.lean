import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.Cofinal
import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakTailLimitPayoff

/-! # 弱迭代的共尾续局与实际收益码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 任意实际共尾限制使用同一实数。原图与限制图分别从各自代表读回边。 -/
theorem di_cofinal_real_payoff_l {ω B J z o A p T R q C S U D L H : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (system : Di_system_d D L A p T R) (limit : Di_limit_d A p T R q C S)
    (inside : M.MemberSubset H D)
    (cofinal : ∀ i, M.mem i D → ∃ j, M.mem j H ∧ Rd_entry_d i j L)
    (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A ω)
    (payoff : ∀ w, M.mem w U ↔ M.mem w B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J z o w) :
    ∃ L₀ A₀ p₀ T₀ R₀ q₀ e w, Di_system_d H L₀ A₀ p₀ T₀ R₀ ∧
      Di_limit_d A₀ p₀ T₀ R₀ q₀ C S ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C ω ∧ M.mem w B ∧
      (∀ i, (Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J z o w i ↔ ∃ a c, Rd_entry_d a c q ∧ Rd_entry_d c i e) ∧
        (Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J z o w i ↔ ∃ a c, Rd_entry_d a c q₀ ∧ Rd_entry_d c i e)) ∧
      (∀ a b c d i j, Rd_entry_d c i e → Rd_entry_d d j e →
        (Rd_entry_d a c q → Rd_entry_d b d q →
          (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J o w i j ↔ Di_rel_d p T R a b)) ∧
        (Rd_entry_d a c q₀ → Rd_entry_d b d q₀ →
          (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J o w i j ↔ Di_rel_d p₀ T₀ R₀ a b))) ∧
      (Wf_rel_d C S ↔ M.mem w U) := by
  obtain ⟨L₀, A₀, p₀, T₀, R₀, q₀, restriction, tail, _, read⟩ :=
    di_cofinal_limit_l Z system limit inside cofinal
  obtain ⟨e, w, inject, real, field, edges, wf⟩ :=
    di_limit_real_payoff_l Z space pairing hz ho different limit count payoff
  refine ⟨L₀, A₀, p₀, T₀, R₀, q₀, e, w, restriction, tail, inject, real, ?_, ?_, wf⟩
  · intro i
    refine ⟨field i, (field i).trans ⟨?_, ?_⟩⟩
    · rintro ⟨a, c, ac, ci⟩
      obtain ⟨b, bc⟩ := (tail.range c).mp (limit.projection.bound_l ac).2
      exact ⟨b, c, bc, ci⟩
    · rintro ⟨a, c, ac, ci⟩
      exact ⟨a, c, ((read a c).mp ac).2, ci⟩
  · intro a b c d i j ci dj
    refine ⟨fun ac bd => edges a b c d i j ac bd ci dj, ?_⟩
    intro ac bd
    have ac' := ((read a c).mp ac).2
    have bd' := ((read b d).mp bd).2
    exact (edges a b c d i j ac' bd' ci dj).trans
      ((limit.relation a b c d ac' bd').symm.trans (tail.relation a b c d ac bd))

end YesMetaZFC.SetTheory.LargeCardinal
