import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix

/-! # Jensen–Steel 4.8 的原多根高度归纳

在对象模型内分离原模型表的溢出行并取最小者。原根用稳定 phalanx 的高度条件。
非根的后继步取同一原树前驱、扩张子和精确先行表，极限步取同一原树前缀。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_phalanx_high_row_d / js_phalanx_high_row_m (i Q Ω) in M :=
  ⟪∃ c X R, rd_entry0_sat_l(i, c, Q) ∧ KPair_d(c, X, R) ∧ Ω ∈ X⟫

/-- 以原模型表的第一个超过背景的载体为反证。后继反证读取完整原树中的
    当前载荷，及前缀中的拥有者、实际前驱和严格较早前驱的交换点。 -/
theoremₛ js_phalanx_prefix_height_induction_l {a α T Q G E A K N L D Ω : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (roots : ∀ i c X R, (M.mem i a ∨ i = a) → Rd_entry_d i c Q → KPair_d M c X R → ¬ M.mem Ω X)
    (successor : ∀ {i s k c b d p U Q' G' E' A' K' N' L' D'},
      M.mem s α → M.mem a s → M.SuccessorOf s i →
      Js_phalanx_tables_d Z a s U Q' G' E' A' K' N' L' D' →
      Js_phalanx_restriction_d s T Q G E A K N L D U Q' G' E' A' K' N' L' D' →
      It_pred_d T k s → Rd_entry_d i c Q' → Rd_entry_d k b Q' → Rd_entry_d s d Q → Rd_entry_d i p E →
      (∀ x, ¬ Rd_entry_d i x E') → (k = i ∨ M.mem k i) →
      (M.mem k i → ∀ ν lambdaValue, Rd_entry_d k ν N → Rd_entry_d k lambdaValue L →
        Rd_entry_d k ν N' ∧ Rd_entry_d k lambdaValue L') →
      (∀ h e P V, M.mem h s → Rd_entry_d h e Q → KPair_d M e P V → ¬ M.mem Ω P) →
      ∀ X R, KPair_d M d X R → ¬ M.mem Ω X)
    (limit : ∀ {s U Q' G' E' A' K' N' L' D'}, M.mem s α → M.mem a s → M.IsLimitOrdinal s →
      Js_phalanx_tables_d Z a s U Q' G' E' A' K' N' L' D' →
      Js_phalanx_restriction_d s T Q G E A K N L D U Q' G' E' A' K' N' L' D' →
      (∀ h e P V, M.mem h s → Rd_entry_d h e Q → KPair_d M e P V → ¬ M.mem Ω P) →
      ∀ d X R, Rd_entry_d s d Q → KPair_d M d X R → ¬ M.mem Ω X) :
    ∀ i c X R, Rd_entry_d i c Q → KPair_d M c X R → ¬ M.mem Ω X := by
  intro i c X R ic hp ΩX
  obtainₛ B, read := ⟪s ∈ α | js_phalanx_high_row_sat_l(s, Q, Ω)⟫
  have inside j (hj : M.mem j B) := ((read j).mp hj).1
  have iB : M.mem i B := (read i).mpr ⟨(tree.model_domain i).mpr ⟨c, ic⟩, c, X, R, ic, hp, ΩX⟩
  obtain_dep ⟨s, sB, least⟩ := tree.order.ordinal.wellOrder.least B inside ⟨i, iB⟩
  obtain_dep ⟨hs, d, Y, S, sd, tag, ΩY⟩ := (read s).mp sB
  have os := tree.order.ordinal.mem hs
  have earlier h e P V (hh : M.mem h s) (he : Rd_entry_d h e Q) (hpair : KPair_d M e P V)
      (overflow : M.mem Ω P) : False := by
    have hα := tree.order.ordinal.transitive s hs h hh
    have hB := (read h).mpr ⟨hα, e, P, V, he, hpair, overflow⟩
    rcases least h hB with eq | sh
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) s ((Z.1.eq_of_same_members s h eq).symm ▸ hh)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (os.transitive h hh s sh)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) os (tree.order.ordinal.mem tree.last_root) with eq | sa | as
  · exact roots s d Y S (Or.inr eq) sd tag ΩY
  · exact roots s d Y S (Or.inl sa) sd tag ΩY
  rcases os.classify Z.1 with empty | ⟨i, _, succ⟩ | lim
  · exact empty a as
  · obtain_dep ⟨U, Q', G', E', A', K', N', L', D', k, c, b, d', p, prefixTree, cut, pred, owner, parent,
      target, move, missing, beforeOwner, exchanges⟩ := tree.successor_prefix_l Z hs as succ
    have same := tree.models.2 s d' d target sd
    subst d'
    exact successor hs as succ prefixTree cut pred owner parent target move missing beforeOwner exchanges earlier Y S tag ΩY
  · obtain_dep ⟨U, Q', G', E', A', K', N', L', D', prefixTree, cut⟩ := tree.prefix_l Z hs as
    exact limit hs as lim prefixTree cut earlier d Y S sd tag ΩY

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
