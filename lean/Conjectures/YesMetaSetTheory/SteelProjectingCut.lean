import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInitialAgreement
import Conjectures.YesMetaSetTheory.SteelProjectingCut.ProjectingCut
import Conjectures.YesMetaSetTheory.SteelProjectingCut.ProjectingCutAgreement

theorem Conjectures.YesMetaSetTheory.SteelProjectingCut :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω A δ α Y P c R ξ W : M.Domain},
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let sound := fun (U Q σ q : M.Domain) => ∃ seeds i L,
    (∀ x, M.mem x seeds ↔ M.mem x σ ∨ x = q) ∧ M.IsOrdinal i ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d Q i U L ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d k ω Q U L seeds U
  let projecting := fun (a U Q d S σ q : M.Domain) =>
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a U ∧ M.MemberSubset δ U ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A U Q ∧
      YesMetaZFC.SetTheory.Internal.Spred_d I d U Q S ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω d U σ q ∧ M.mem σ δ ∧ sound U Q σ q
  let first := fun (a U Q d S ρ p : M.Domain) =>
    M.IsOrdinal a ∧ projecting a U Q d S ρ p ∧
      ∀ i, M.mem i a → ∀ V Q' d' S' σ q, ¬ projecting i V Q' d' S' σ q
  M.IsOmega ω → M.IsLimitOrdinal δ → M.IsOrdinal α →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α Y → M.MemberSubset δ Y →
  YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A Y P →
  YesMetaZFC.SetTheory.Internal.Spred_d I c Y P R →
  M.mem ξ δ → ¬ M.mem W Y →
  YesMetaZFC.SetTheory.InnerModel.Ra_s1_subset_d I ω c Y ξ W →
  (∀ r p, YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω c Y r p → sound Y P r p) →
  ∃ a U Q d S ρ p b V B D,
    (a = α ∨ M.mem a α) ∧ (U = Y ∨ M.mem U Y) ∧ first a U Q d S ρ p ∧
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d A b V ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_height_d δ V ∧ (b = a ∨ M.mem b a) ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A V B ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_cut_d Q V B ∧
    M.MemberSubset D ρ ∧ M.MemberSubset D δ ∧ ¬ M.mem D U ∧ ¬ M.mem D V ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_s1_p_subset_d k ω d U ρ p D) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω A B δ a U P c R ρ p b V d S C Q e T f g : M.Domain},
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let sound := fun (X H σ q : M.Domain) => ∃ seeds i L,
    (∀ x, M.mem x seeds ↔ M.mem x σ ∨ x = q) ∧ M.IsOrdinal i ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d H i X L ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d k ω H X L seeds X
  let projecting := fun (D i X H h J σ q : M.Domain) =>
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d D i X ∧ M.MemberSubset δ X ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d D X H ∧
      YesMetaZFC.SetTheory.Internal.Spred_d I h X H J ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω h X σ q ∧ M.mem σ δ ∧ sound X H σ q
  let first := fun (D : M.Domain) =>
    M.IsOrdinal a ∧ projecting D a U P c R ρ p ∧
      ∀ i, M.mem i a → ∀ X H h J σ q, ¬ projecting D i X H h J σ q
  M.IsOmega ω → M.IsLimitOrdinal δ → M.IsOrdinal b → first A →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d B b V →
  ∀ (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c U P R)
    (sy : YesMetaZFC.SetTheory.Internal.Spred_d I d V B S)
    (st : YesMetaZFC.SetTheory.Internal.Spred_d I e C Q T),
    YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d I c R e T f sx.left st.left →
    YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d I d S e T g sy.left st.left →
    M.TransitiveSet C →
    (∀ i y, M.IsOrdinal i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y f →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y g) →
    ∃ β L D q W, first B ∧
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d A β L ∧
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d B β L ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_height_d δ L ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A L D ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d B L D ∧
      M.IsSetInjectionFromTo I q L C ∧ M.IsRestrictionOf I q f L ∧ M.IsRestrictionOf I q g L ∧
      M.MemberSubset W ρ ∧ ¬ M.mem W L ∧ ¬ M.mem W U ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_s1_p_subset_d k ω c U ρ p W) := by
  constructor
  · intro M Z ω A δ α Y P c R ξ W k I sound projecting first hw limit oa level sub trace src below absent defined hull
    obtain ⟨a,U,Q,d,S,ρ,p,b,V,B,D,bound,initial,candidate,bottom,height,ba,cut,localCut,small,belowCut,noU,noV,code⟩ :=
      YesMetaZFC.SetTheory.InnerModel.steel_projection_cut_of_omission_l Z
        hw limit oa level sub trace src below absent defined hull
    exact ⟨a,U,Q,d,S,ρ,p,b,V,B,D,bound,initial,⟨candidate.ordinal,candidate.layer,candidate.earlier⟩,
      bottom,height,ba,cut,localCut,small,belowCut,noU,noV,code⟩
  · intro M Z ω A B δ a U P c R ρ p b V d S C Q e T f g k I sound projecting first
      hw limit ob candidate right sx sy st hf hg target ord
    have hA : YesMetaZFC.SetTheory.InnerModel.Steel_first_projecting_layer_d
      k ω A δ a U P c R ρ p := ⟨candidate.1,candidate.2.1,candidate.2.2⟩
    obtain ⟨β,L,D,q,W,matched,lower,lowerB,height,cutA,cutB,injection,left,right,small,noL,noU,defined⟩ :=
      hA.common_cut_of_initial_agreement_l Z hw limit ob right sx sy st hf hg target ord
    exact ⟨β,L,D,q,W,⟨matched.ordinal,matched.layer,matched.earlier⟩,lower,lowerB,height,
      cutA,cutB,injection,left,right,small,noL,noU,defined⟩
