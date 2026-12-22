import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxHeightInduction.PhalanxPrefixHeightInduction

theorem Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxHeightInduction :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let restriction := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_restriction_d (M := M)
  let predecessor := YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (M := M)
  ∀ {a α T Q G E A K N L D Ω : M.Domain}
    (tree : tables a α T Q G E A K N L D)
    (roots : ∀ i c X R, (M.mem i a ∨ i = a) → entry i c Q → pair c X R → ¬ M.mem Ω X)
    (successor : ∀ {i s k c b d p U Q' G' E' A' K' N' L' D'},
      M.mem s α → M.mem a s → M.SuccessorOf s i →
      tables a s U Q' G' E' A' K' N' L' D' →
      restriction s T Q G E A K N L D U Q' G' E' A' K' N' L' D' →
      predecessor T k s → entry i c Q' → entry k b Q' → entry s d Q → entry i p E →
      (∀ x, ¬ entry i x E') → (k = i ∨ M.mem k i) →
      (M.mem k i → ∀ ν lambdaValue, entry k ν N → entry k lambdaValue L →
        entry k ν N' ∧ entry k lambdaValue L') →
      (∀ h e P V, M.mem h s → entry h e Q → pair e P V → ¬ M.mem Ω P) →
      ∀ X R, pair d X R → ¬ M.mem Ω X)
    (limit : ∀ {s U Q' G' E' A' K' N' L' D'}, M.mem s α → M.mem a s → M.IsLimitOrdinal s →
      tables a s U Q' G' E' A' K' N' L' D' →
      restriction s T Q G E A K N L D U Q' G' E' A' K' N' L' D' →
      (∀ h e P V, M.mem h s → entry h e Q → pair e P V → ¬ M.mem Ω P) →
      ∀ d X R, entry s d Q → pair d X R → ¬ M.mem Ω X),
    ∀ i c X R, entry i c Q → pair c X R → ¬ M.mem Ω X := by
  intro M Z
  dsimp only
  intro a α T Q G E A K N L D Ω
  intro tree roots successor limit
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_prefix_height_induction_l Z tree roots successor limit
