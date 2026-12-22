import Conjectures.YesMetaSetTheory.SharpMomegaIscShortWindowCompatibility.TopExtenderShortCompatibility
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortRepresentativeFactor.TopExtenderIscRepresentation

theorem Conjectures.YesMetaSetTheory.SharpMomegaIscShortRepresentativeFactor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let sourceCode := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let shift := YesMetaZFC.SetTheory.Internal.Spred_emb_d I
  let critical := YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I
  let derived := YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I
  let familyCode := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let cutGraph := YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d (M := M)
  let iscFactor := YesMetaZFC.SetTheory.InnerModel.Momega_top_isc_factor_d Z
  let system := YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I
  let shortLimit := YesMetaZFC.SetTheory.Internal.Di_limit_d (M := M)
  let wellFounded := YesMetaZFC.SetTheory.Wf_rel_d (M := M)
  let realize := YesMetaZFC.SetTheory.LargeCardinal.Ep_realizer_d Z
  let collapse := YesMetaZFC.SetTheory.Wc_graph_d (M := M)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let represent := YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d (M := M)
  ∀ {E B α β X Y P Q ω κ k K R j ξ η L S F G H q c C W : M.Domain}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : level E α X) (target : level B β Y)
    (src : sourceCode ω κ K X R) (emb : shift ω X P Y Q j)
    (crit : critical X j κ k) (oL : M.IsOrdinal L) (ξη : M.mem ξ η) (ηL : M.mem η L)
    (bound : M.MemberSubset L k)
    (top : derived j κ L S F) (family : familyCode ω κ L X F)
    (leftCut : cutGraph ω ξ F G) (rightCut : cutGraph ω η F H)
    (left : iscFactor ω X Y R j κ k ξ G q c C W)
    (right : iscFactor ω X Y R j κ k η H q c C W),
    ∃ q₀ c₀ C₀ W₀ q₁ c₁ C₁ W₁,
      (∃ J O P D p T V, system ω κ ξ X R G J O P D p T V ∧
        shortLimit D p T V q₀ C₀ W₀ ∧ wellFounded C₀ W₀) ∧
      (∃ J O P D p T V, system ω κ η X R H J O P D p T V ∧
        shortLimit D p T V q₁ C₁ W₁ ∧ wellFounded C₁ W₁) ∧
      ∃ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ g₀ g₁ h₀ h₁ e r,
        realize ω X q₀ b₀ c₀ C₀ W₀ d₀ N₀ i₀ ∧
        realize ω X q₁ b₁ c₁ C₁ W₁ d₁ N₁ i₁ ∧
        collapse C₀ W₀ h₀ ∧ M.IsSetBijectionFromTo I h₀ C₀ N₀ ∧
        collapse C₁ W₁ h₁ ∧ M.IsSetBijectionFromTo I h₁ C₁ N₁ ∧
        M.IsSetInjectionFromTo I g₀ N₀ Y ∧ M.IsSetInjectionFromTo I g₁ N₁ Y ∧
        M.IsSetInjectionFromTo I e N₀ N₁ ∧
        (∀ x y, entry x y e ↔ ∃ z, entry x z g₀ ∧ entry y z g₁) ∧
        (∀ x x' y y', entry x y e → entry x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
        (∀ x y, entry x y e ↔ ∃ a f A B,
          represent q₀ a f A ∧ represent q₁ a f B ∧ entry A x h₀ ∧ entry B y h₁) ∧
        M.IsSetInjectionFromTo I r C₀ C₁ ∧
        (∀ A B, entry A B r ↔ ∃ a f, represent q₀ a f A ∧ represent q₁ a f B) ∧
        (∀ A B x y, entry A x h₀ → entry B y h₁ → (entry A B r ↔ entry x y e)) ∧
        ∀ A A' B B', entry A B r → entry A' B' r → (entry A A' W₀ ↔ entry B B' W₁) := by
  intro M Z
  dsimp only
  intro E B α β X Y P Q ω κ k K R j ξ η L S F G H q c C W
  intro oa ob source target src emb crit oL ξη ηL bound top family leftCut rightCut left right
  exact YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_short_isc_representation_factor_l
    Z oa ob source target src emb crit oL ξη ηL bound top family leftCut rightCut left right
