import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.IndexedTreeCut
import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.IndexedTreeProjectingCut
import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.ComparisonBranchFixation
import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.ProjectingCutLowAgreement
import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.ProjectingCutComparisonBranches

theorem Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω c₀ β T Q G E S P A α Y B c R ξ W i₀ lam₀ : M.Domain},
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let indexed := fun (i lam : M.Domain) => ∃ c A r p κ L F H,
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q ∧
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i A S ∧
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i r P ∧ M.mem r A ∧
    YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r lam κ H ∧
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E ∧
    YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F ∧ M.IsOrdinal lam ∧
    ((L = lam ∧ F = H) ∨ (M.mem L lam ∧ ∀ a U,
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F ↔
        (∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n L a) ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U H))
  let sound := fun (U Q' σ q : M.Domain) => ∃ seeds i L,
    (∀ x, M.mem x seeds ↔ M.mem x σ ∨ x = q) ∧ M.IsOrdinal i ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d Q' i U L ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d k ω Q' U L seeds U
  let projecting := fun (δ a U Q' d S' σ q : M.Domain) =>
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a U ∧ M.MemberSubset δ U ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A U Q' ∧
    YesMetaZFC.SetTheory.Internal.Spred_d I d U Q' S' ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω d U σ q ∧ M.mem σ δ ∧ sound U Q' σ q
  let first := fun (δ a U Q' d S' σ q : M.Domain) =>
    M.IsOrdinal a ∧ projecting δ a U Q' d S' σ q ∧
    ∀ i, M.mem i a → ∀ V H h J ρ p, ¬ projecting δ i V H h J ρ p
  YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ β T Q G E →
  (M.IsSetFunction I P ∧ ∀ i p κ L F,
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E →
    YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F → ∃ lam, indexed i lam) →
  M.IsLimitOrdinal β →
  (∀ i, M.mem i β → ∃ j lam, (i = j ∨ M.mem i j) ∧ indexed j lam) →
  (∀ i j l m, M.mem i j → indexed i l → indexed j m → M.mem l m) →
  M.IsOrdinal α → YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α Y →
  (∀ i lam, indexed i lam → M.MemberSubset lam Y) →
  YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A Y B →
  YesMetaZFC.SetTheory.Internal.Spred_d I c Y B R →
  indexed i₀ lam₀ → M.mem ξ lam₀ → ¬ M.mem W Y →
  YesMetaZFC.SetTheory.InnerModel.Ra_s1_subset_d I ω c Y ξ W →
  (∀ r p, YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω c Y r p → sound Y B r p) →
  ∃ δ a U P' c' R' ρ p b V B' D,
    (M.IsLimitOrdinal δ ∧ (∀ x, M.mem x δ ↔ ∃ i lam, indexed i lam ∧ M.mem x lam)) ∧
    (a = α ∨ M.mem a α) ∧ (U = Y ∨ M.mem U Y) ∧ first δ a U P' c' R' ρ p ∧
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d A b V ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_height_d δ V ∧ (b = a ∨ M.mem b a) ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A V B' ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d P' V B' ∧
    M.MemberSubset D ρ ∧ M.MemberSubset D δ ∧ ¬ M.mem D U ∧ ¬ M.mem D V ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_s1_p_subset_d k ω c' U ρ p D ∧
    ∀ x, M.IsOrdinal x → (M.mem x V ↔ ∃ i lam, indexed i lam ∧ M.mem x lam)) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω A B δ a U P c R ρ p b V d S C Q e T f g : M.Domain},
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let sound := fun (X H σ q : M.Domain) => ∃ seeds i L,
    (∀ x, M.mem x seeds ↔ M.mem x σ ∨ x = q) ∧ M.IsOrdinal i ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d H i X L ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d k ω H X L seeds X
  let projecting := fun (i X H h J σ q : M.Domain) =>
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d A i X ∧ M.MemberSubset δ X ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A X H ∧
    YesMetaZFC.SetTheory.Internal.Spred_d I h X H J ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω h X σ q ∧ M.mem σ δ ∧ sound X H σ q
  let first := M.IsOrdinal a ∧ projecting a U P c R ρ p ∧
    ∀ i, M.mem i a → ∀ X H h J σ q, ¬ projecting i X H h J σ q
  let leg := fun (X C f : M.Domain) => ∃ c₀ α T Q G E B a c R d W P,
    YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ α T Q G E ∧
    YesMetaZFC.SetTheory.LargeCardinal.It_branch_d α T B ∧ M.mem a B ∧
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c Q ∧
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R ∧ M.TransitiveSet X ∧
    (∀ i q, M.mem i α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i q Q →
      ∃ Y S, YesMetaZFC.SetTheory.Internal.Smem_d I q Y S ∧
        M.TransitiveSet Y ∧ YesMetaZFC.SetTheory.Internal.Sc_power_d Y) ∧
    (∀ i j n p κ L F, M.mem i B → M.mem j B → (a = i ∨ M.mem a i) →
      M.SuccessorOf j n → YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T i j →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E →
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F →
      M.MemberSubset δ κ) ∧
    YesMetaZFC.SetTheory.Internal.Smem_d I d C W ∧ M.TransitiveSet C ∧
    YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω B Q G d C W P ∧
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a f P
  M.IsOmega ω → M.IsLimitOrdinal δ → M.IsOrdinal b → first →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d B b V → M.MemberSubset δ V →
  ∀ (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c U P R)
    (sy : YesMetaZFC.SetTheory.Internal.Spred_d I d V B S)
    (st : YesMetaZFC.SetTheory.Internal.Spred_d I e C Q T),
    YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d I c R e T f sx.left st.left →
    YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d I d S e T g sy.left st.left →
    M.TransitiveSet C → leg U C f → leg V C g →
    ∃ β L D q W,
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d A β L ∧
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d B β L ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_height_d δ L ∧
      (L = U ∨ M.mem L U) ∧ (L = V ∨ M.mem L V) ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A L D ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d B L D ∧
      M.IsSetInjectionFromTo I q L C ∧
      M.IsRestrictionOf I q f L ∧ M.IsRestrictionOf I q g L ∧
      M.MemberSubset W ρ ∧ M.MemberSubset W δ ∧ ¬ M.mem W L ∧ ¬ M.mem W U ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_s1_p_subset_d k ω c U ρ p W) := by
  constructor
  · intro M Z ω c₀ β T Q G E S P A α Y B c R ξ W i₀ lam₀ k I indexed sound projecting first
      tree moves length cofinal increasing oa level cover trace src used below absent defined hull
    have table : YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_moves_d Z ω Q E S P :=
      ⟨moves.1, moves.2⟩
    obtain ⟨δ,a,U,P',c',R',ρ,p,b,V,B',D,cut,bound,initial,hfirst,bottom,height,ba,cutA,cutP,
      smallρ,smallδ,noU,noV,code,read⟩ :=
      YesMetaZFC.SetTheory.InnerModel.steel_projection_cut_of_indexed_omission_l Z tree table
        length cofinal increasing oa level cover trace src used below absent defined hull
    exact ⟨δ,a,U,P',c',R',ρ,p,b,V,B',D,⟨cut.limit,cut.read⟩,bound,initial,
      ⟨hfirst.ordinal,hfirst.layer,hfirst.earlier⟩,bottom,height,ba,cutA,cutP,smallρ,smallδ,noU,noV,code,read⟩
  · intro M Z ω A B δ a U P c R ρ p b V d S C Q e T f g k I sound projecting first leg
      hw limit ob candidate right rightLow sx sy st hf hg target left rightBranch
    have firstLayer : YesMetaZFC.SetTheory.InnerModel.Steel_first_projecting_layer_d k ω A δ a U P c R ρ p :=
      ⟨candidate.1, candidate.2.1, candidate.2.2⟩
    exact firstLayer.common_cut_of_comparison_branches_l Z hw limit ob right rightLow sx sy st hf hg target
      left rightBranch
