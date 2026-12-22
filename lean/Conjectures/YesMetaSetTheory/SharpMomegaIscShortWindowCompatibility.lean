import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveIscWindow
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderCutImage
import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderFragment
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortWindowCompatibility.TopExtenderShortCompatibility
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortWindowCompatibility.ActiveIscWindowCompatibility

theorem Conjectures.YesMetaSetTheory.SharpMomegaIscShortWindowCompatibility :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let seq := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let source := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let critical := YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I
  let cutpoint := YesMetaZFC.SetTheory.InnerModel.Je_cutpoint_d (M := M)
  let cutGraph := YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d (M := M)
  let system := YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I
  let limit := YesMetaZFC.SetTheory.Internal.Di_limit_d (M := M)
  let realize := YesMetaZFC.SetTheory.LargeCardinal.Ep_realizer_d Z
  let evaluate := YesMetaZFC.SetTheory.LargeCardinal.Ee_node_d (M := M)
  let fragment := YesMetaZFC.SetTheory.InnerModel.Momega_extender_fragment_d (M := M)
  let restrict := YesMetaZFC.SetTheory.InnerModel.Res0_d (M := M)
  ∀ {E E' α β X Y P Q j ω κ k K R S₀ F J O L D p T₀ V q c U W : M.Domain}
    {ξ η A one r δ₀ δ₁ G H v₀ v₁ C₀ C₁ U₀ U₁ : M.Domain}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (lev : level E α X) (target : level E' β Y)
    (src : source ω κ K X R) (shift : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X P Y Q j)
    (crit : critical X j κ k) (bound : M.MemberSubset α k)
    (κξ : M.mem κ ξ) (ξη : M.mem ξ η) (ηα : M.mem η α)
    (cutξ : cutpoint X κ k j ξ) (cutη : cutpoint X κ k j η)
    (top : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I j κ α S₀ F)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ α X F)
    (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ α X F)
    (sys : system ω κ α X R F J O L D p T₀ V) (lim : limit D p T₀ V q U W)
    (long : YesMetaZFC.SetTheory.LargeCardinal.Ep_length_d Z ω κ α X R j Y q c U W)
    (window₀ : YesMetaZFC.SetTheory.InnerModel.Momega_isc_rank_window_d Z E α X δ₀ ω κ ξ r G v₀ C₀ U₀)
    (window₁ : YesMetaZFC.SetTheory.InnerModel.Momega_isc_rank_window_d Z E α X δ₁ ω κ η r H v₁ C₁ U₁)
    (small : cutGraph ω ξ F G) (large : cutGraph ω η F H)
    (measure₀ : YesMetaZFC.SetTheory.InnerModel.Momega_active_measure_d ω C₀ A one ξ G)
    (measure₁ : YesMetaZFC.SetTheory.InnerModel.Momega_active_measure_d ω C₁ A one η H),
    (cutGraph ω ξ H G ∧
      ∃ q₀ c₀ Q₀ W₀ q₁ c₁ Q₁ W₁ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ g₀ g₁ h,
        (∃ J₀ O₀ P₀ D₀ p₀ T₀ V₀, system ω κ ξ X R G J₀ O₀ P₀ D₀ p₀ T₀ V₀ ∧
          limit D₀ p₀ T₀ V₀ q₀ Q₀ W₀ ∧ YesMetaZFC.SetTheory.Wf_rel_d Q₀ W₀) ∧
        (∃ J₁ O₁ P₁ D₁ p₁ T₁ V₁, system ω κ η X R H J₁ O₁ P₁ D₁ p₁ T₁ V₁ ∧
          limit D₁ p₁ T₁ V₁ q₁ Q₁ W₁ ∧ YesMetaZFC.SetTheory.Wf_rel_d Q₁ W₁) ∧
        realize ω X q₀ b₀ c₀ Q₀ W₀ d₀ N₀ i₀ ∧ realize ω X q₁ b₁ c₁ Q₁ W₁ d₁ N₁ i₁ ∧
        critical X i₀ κ ξ ∧ critical X i₁ κ η ∧
        M.IsSetInjectionFromTo I g₀ N₀ Y ∧ M.IsSetInjectionFromTo I g₁ N₁ Y ∧
        (∀ z, (∃ x, entry x z g₀) ↔ ∃ B u, M.mem B Q₀ ∧ entry u B q₀ ∧ evaluate j u z) ∧
        (∀ z, (∃ x, entry x z g₁) ↔ ∃ B u, M.mem B Q₁ ∧ entry u B q₁ ∧ evaluate j u z) ∧
        (∀ x y z, entry x y i₀ → (entry y z g₀ ↔ entry x z j)) ∧
        (∀ x y z, entry x y i₁ → (entry y z g₁ ↔ entry x z j)) ∧
        M.IsSetInjectionFromTo I h N₀ N₁ ∧
        (∀ x y, entry x y h ↔ ∃ z, entry x z g₀ ∧ entry y z g₁) ∧
        (∀ x y z, entry x y h → (entry x z g₀ ↔ entry y z g₁)) ∧
        (∀ x x' y y', entry x y h → entry x' y' h → (M.mem x x' ↔ M.mem y y')) ∧
        (∀ x y z, entry x y i₀ → (entry y z h ↔ entry x z i₁)) ∧ critical N₀ h ξ η) ∧
    ∃ C B B₀ B₁ S, M.mem C X ∧ M.mem B X ∧ M.mem B₀ X ∧ M.mem B₁ X ∧ M.mem S X ∧
      (∀ T, M.mem T C ↔ M.mem T C₀ ∧ M.mem T C₁) ∧
      YesMetaZFC.SetTheory.Fseq_space_d I ω ξ S ∧
      fragment ω ξ C F B ∧ fragment ω ξ C₀ F B₀ ∧ fragment ω η C₁ F B₁ ∧
      restrict B B₀ S C ∧ restrict B B₁ S C ∧
      ∀ n a T, M.mem n ω → seq n ξ a → M.mem T C →
        ∃ U p v, M.mem U C₀ ∧ M.mem U C₁ ∧ entry a U G ∧ entry a U H ∧ entry a U F ∧
          (∀ U', (entry a U' G ∨ entry a U' H) → U' = U) ∧
          pair p one v ∧ pair v a T ∧ (entry a T B ↔ M.mem p A) ∧
          (entry a T B₀ ↔ M.mem p A) ∧ (entry a T B₁ ↔ M.mem p A) ∧
          (M.mem p A ↔ M.mem T U) ∧
          (M.mem T U ↔ (∀ s, M.mem s T → seq n κ s) ∧ ∃ T', entry T T' j ∧ M.mem a T') := by
  intro M Z
  dsimp only
  intro E E' α β X Y P Q j ω κ k K R S₀ F J O L D p T₀ V q c U W ξ η A one r δ₀ δ₁ G H v₀ v₁ C₀ C₁ U₀ U₁
  intro oa ob lev target src shift crit bound κξ ξη ηα cutξ cutη top family coherent sys lim long
    window₀ window₁ small large measure₀ measure₁
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  have oη := oa.mem ηα
  have ξα := oa.transitive η ηα ξ ξη
  have κη := oη.transitive ξ ξη κ κξ
  have ξsub := oa.transitive ξ ξα
  have ηsub := oa.transitive η ηα
  have ty := YesMetaZFC.SetTheory.InnerModel.ja_value_trans_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z) target
  have short₀ := YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_top_short_factor_l Z oa ob lev target src shift crit
    oa bound κξ ξα cutξ top family coherent small sys lim long
  have short₁ := YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_top_short_factor_l Z oa ob lev target src shift crit
    oa bound κη ηα cutη top family coherent large sys lim long
  have factor₀ := YesMetaZFC.SetTheory.InnerModel.Momega_top_short_factor_d.critical_cut_l
    Z oa lev src ty shift crit cutξ κξ family ξsub small short₀
  have factor₁ := YesMetaZFC.SetTheory.InnerModel.Momega_top_short_factor_d.critical_cut_l
    Z oa lev src ty shift crit cutη κη family ηsub large short₁
  obtain ⟨comparison, C, B, B₀, B₁, S, cX, bX, b₀X, b₁X, sX, tests, space, fragment, fragment₀, fragment₁,
    restrict₀, restrict₁, labels⟩ := YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_active_isc_windows_compatible_l
      Z oa lev src ξη ηα top family window₀ window₁ small large factor₀ factor₁ measure₀ measure₁
  obtain ⟨_, tc₀, _, _, _, _, _, gC₀, _, _⟩ := window₀
  obtain ⟨_, tc₁, _, _, _, _, _, hC₁, _, _⟩ := window₁
  have shortFamily := small.source_family_l Z family ξsub
  have nested := comparison.1
  refine ⟨comparison, C, B, B₀, B₁, S, cX, bX, b₀X, b₁X, sX, tests, space, fragment, fragment₀, fragment₁,
    restrict₀, restrict₁, ?_⟩
  intro n a T hn ha hT
  obtain ⟨U, aG⟩ := shortFamily.total n a hn ha
  have aH := (nested.entry_l.mp aG).2
  have aF := (large.entry_l.mp aH).2
  have uC₀ := (YesMetaZFC.SetTheory.InnerModel.rd_entry_transitive_l tc₀ gC₀ aG).2
  have uC₁ := (YesMetaZFC.SetTheory.InnerModel.rd_entry_transitive_l tc₁ hC₁ aH).2
  have unique U' (row : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U' G ∨
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U' H) : U' = U :=
    family.function a U' U (row.elim (fun edge => (small.entry_l.mp edge).2)
      (fun edge => (large.entry_l.mp edge).2)) aF
  obtain ⟨p, v, pv, va, label, label₀, label₁⟩ := labels n a T hn ha hT
  have answer : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a T B ↔ M.mem T U := by
    refine (fragment.entry_l Kp).trans ⟨?_, ?_⟩
    · rintro ⟨_, _, U', aF', hit⟩
      exact family.function a U' U aF' aF ▸ hit
    · intro hit
      exact ⟨⟨n, hn, ha⟩, hT, U, aF, hit⟩
  obtain ⟨_, m, A₀, fm, domain, read⟩ := (top.2.2 a U).mp aF
  have eq := fm.domain_eq_l Z.1 (ha.mono_target_l ξsub)
  subst m
  refine ⟨U, p, v, uC₀, uC₁, aG, aH, aF, unique, pv, va, label, label₀, label₁, label.symm.trans answer, ?_⟩
  exact (read T).trans (and_congr
    ⟨fun h s hs => (domain s).mp (h s hs), fun h s hs => (domain s).mpr (h s hs)⟩ Iff.rfl)
