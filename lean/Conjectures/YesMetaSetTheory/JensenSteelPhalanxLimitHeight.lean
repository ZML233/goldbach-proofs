import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxLimitHeight.PhalanxLimitHeight

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxLimitHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let treeCore := YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z
  let transitiveNode := YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I
  let membershipModel := YesMetaZFC.SetTheory.Internal.Smem_d I
  let pair := YesMetaZFC.SetTheory.KPair_d M
  ∀ {ω Ω α T Q G E c₀ β : M.Domain}
    (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω) (short : M.mem β Ω)
    (tree : treeCore ω c₀ α T Q G E) (hβ : M.mem β α) (lim : M.IsLimitOrdinal β)
    (literal : ∀ i c, entry i c Q → transitiveNode c)
    (earlier : ∀ i c X R, M.mem i β → entry i c Q → pair c X R → ¬ M.mem Ω X),
    ∃ c X R δ, entry β c Q ∧ membershipModel c X R ∧ M.TransitiveSet X ∧
      M.IsOrdinal δ ∧ M.MemberSubset δ Ω ∧ (∀ x, M.mem x δ ↔ M.mem x X ∧ M.IsOrdinal x) := by
  intro M C
  dsimp only
  intro ω Ω α T Q G E c₀ β wΩ regular short tree hβ lim literal earlier
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_limit_node_height_le_l
    C wΩ regular short tree hβ lim literal earlier
