import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderCutImage
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveIscWindow
import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderAtom
import Conjectures.YesMetaSetTheory.SharpMomegaIscActiveAtoms.ActiveExtenderFragmentTransfer
import Conjectures.YesMetaSetTheory.SharpMomegaIscActiveAtoms.ActiveIscPredicate

theorem Conjectures.YesMetaSetTheory.SharpMomegaIscActiveAtoms :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let edge := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let fragmentOf := YesMetaZFC.SetTheory.InnerModel.Momega_extender_fragment_d (M := M)
  let atom := YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d Kp
  let jensenLevel := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let functionGraph := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let membershipModel := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementaryGraph := YesMetaZFC.SetTheory.Internal.Smap_d I
  let sourceCode := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let familyCode := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let rankWindow := YesMetaZFC.SetTheory.InnerModel.Momega_isc_rank_window_d Z
  let iscFactor := YesMetaZFC.SetTheory.InnerModel.Momega_top_isc_factor_d Z
  let supportCut := YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d (M := M)
  let system := YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I
  let shortLimit := YesMetaZFC.SetTheory.Internal.Di_limit_d (M := M)
  let wellFounded := YesMetaZFC.SetTheory.Wf_rel_d (M := M)
  let realize := YesMetaZFC.SetTheory.LargeCardinal.Ep_realizer_d Z
  let critical := YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I
  let evaluate := YesMetaZFC.SetTheory.LargeCardinal.Ee_node_d (M := M)
  let activeAtoms (ω κ α X F ξ η G H N₀ N₁ i₀ i₁ e κ₀ κ₁ : M.Domain) : Prop :=
    ∀ g ζ, M.mem g X → M.mem ζ ξ → M.IsSetFunction I g → M.IsDomainOf I κ g →
      ∃ D L₀ L₁ F₀ F₁ D₀ D₁ g₀ g₁ ζ₀ ζ₁,
        M.mem D X ∧ edge ξ L₀ i₀ ∧ edge η L₁ i₁ ∧
        edge G F₀ i₀ ∧ edge H F₁ i₁ ∧
        edge D D₀ i₀ ∧ edge D D₁ i₁ ∧
        edge g g₀ i₀ ∧ edge g g₁ i₁ ∧
        edge ζ ζ₀ i₀ ∧ edge ζ ζ₁ i₁ ∧
        edge D₀ D₁ e ∧ edge g₀ g₁ e ∧ edge ζ₀ ζ₁ e ∧
        atom ω κ α X F D g ζ ∧
        atom ω κ₀ L₀ N₀ F₀ D₀ g₀ ζ₀ ∧
        atom ω κ₁ L₁ N₁ F₁ D₁ g₁ ζ₁ ∧
        ∀ a₀ a₁, edge a₀ a₁ e →
          (atom ω κ₀ L₀ N₀ F₀ a₀ g₀ ζ₀ ↔
            atom ω κ₁ L₁ N₁ F₁ a₁ g₁ ζ₁)
  (∀ {ω b d X N R S i κ κ' L L' ξ ξ' C C' F F' D D' U U' g g' : M.Domain}
      (hw : M.IsOmega ω) (tX : M.TransitiveSet X) (tN : M.TransitiveSet N)
      (src : membershipModel b X R) (dst : membershipModel d N S) (map : elementaryGraph ω b d X N i)
      (ww : edge ω ω i) (kk : edge κ κ' i) (ll : edge L L' i)
      (xx : edge ξ ξ' i) (cc : edge C C' i) (ff : edge F F' i)
      (dd : edge D D' i) (uu : edge U U' i) (gg : edge g g' i)
      (ξL : M.mem ξ L) (tu : M.TransitiveSet U) (fU : M.mem F U)
      (fn : functionGraph κ C g) (range : M.IsRangeOf I C g)
      (fragment : fragmentOf ω ξ C F D),
      atom ω κ' L' N F' D' g' ξ') ∧
  (∀ {E α X Y ω κ K R j k ξ η F G H q c C W r δ₀ δ₁ v₀ v₁ U₀ U₁ T₀ T₁ : M.Domain}
      (oa : M.IsOrdinal α) (level : jensenLevel E α X) (src : sourceCode ω κ K X R)
      (ξη : M.mem ξ η) (ηα : M.mem η α) (family : familyCode ω κ α X F)
      (window₀ : rankWindow E α X δ₀ ω κ ξ r G v₀ U₀ T₀)
      (window₁ : rankWindow E α X δ₁ ω κ η r H v₁ U₁ T₁)
      (cut₀ : supportCut ω ξ F G) (cut₁ : supportCut ω η F H)
      (left : iscFactor ω X Y R j κ k ξ G q c C W)
      (right : iscFactor ω X Y R j κ k η H q c C W),
      ∃ q₀ c₀ C₀ W₀ q₁ c₁ C₁ W₁ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ p₀ p₁ e κ₀ κ₁,
        (∃ J O P D v T V, system ω κ ξ X R G J O P D v T V ∧
          shortLimit D v T V q₀ C₀ W₀ ∧ wellFounded C₀ W₀) ∧
        (∃ J O P D v T V, system ω κ η X R H J O P D v T V ∧
          shortLimit D v T V q₁ C₁ W₁ ∧ wellFounded C₁ W₁) ∧
        realize ω X q₀ b₀ c₀ C₀ W₀ d₀ N₀ i₀ ∧
        realize ω X q₁ b₁ c₁ C₁ W₁ d₁ N₁ i₁ ∧
        critical X i₀ κ κ₀ ∧ critical X i₁ κ κ₁ ∧
        M.IsSetInjectionFromTo I p₀ N₀ Y ∧ M.IsSetInjectionFromTo I p₁ N₁ Y ∧
        (∀ z, (∃ x, edge x z p₀) ↔ ∃ A u, M.mem A C₀ ∧ edge u A q₀ ∧ evaluate j u z) ∧
        (∀ z, (∃ x, edge x z p₁) ↔ ∃ A u, M.mem A C₁ ∧ edge u A q₁ ∧ evaluate j u z) ∧
        M.IsSetInjectionFromTo I e N₀ N₁ ∧
        (∀ x y, edge x y e ↔ ∃ z, edge x z p₀ ∧ edge y z p₁) ∧
        (∀ x x' y y', edge x y e → edge x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
        (∀ x y z, edge x y i₀ → (edge y z e ↔ edge x z i₁)) ∧
        activeAtoms ω κ α X F ξ η G H N₀ N₁ i₀ i₁ e κ₀ κ₁) := by
  intro M Z
  dsimp only
  constructor
  · exact @YesMetaZFC.SetTheory.InnerModel.momega_extender_atom_from_fragment_image_l M Z
  · exact @YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_isc_active_atoms_l M Z
