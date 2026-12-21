import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderSeedBound
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderCutImage
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.ActiveIscCutImage

theorem Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let seq := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let source := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let emb := YesMetaZFC.SetTheory.Internal.Spred_emb_d I
  let critical := YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I
  let cutpoint := YesMetaZFC.SetTheory.InnerModel.Je_cutpoint_d (M := M)
  let family := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let space := YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d (M := M)
  let system := YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I
  let limit := YesMetaZFC.SetTheory.Internal.Di_limit_d (M := M)
  let lengthAt := YesMetaZFC.SetTheory.LargeCardinal.Ep_length_d Z
  let realize := YesMetaZFC.SetTheory.LargeCardinal.Ep_realizer_d Z
  let cutGraph := YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d (M := M)
  let value := YesMetaZFC.SetTheory.LargeCardinal.Ee_value_d (M := M)
  let nodeValue := YesMetaZFC.SetTheory.LargeCardinal.Ee_node_d (M := M)
  let cutFactor := fun (ω X Y R j κ k ξ G q c C W : M.Domain) =>
    M.IsLimitOrdinal ξ ∧
    ∃ J₀ O₀ H₀ D₀ p₀ T₀ V₀ q₀ c₀ U₀ W₀,
      system ω κ ξ X R G J₀ O₀ H₀ D₀ p₀ T₀ V₀ ∧ limit D₀ p₀ T₀ V₀ q₀ U₀ W₀ ∧
      YesMetaZFC.SetTheory.Wf_rel_d U₀ W₀ ∧ lengthAt ω κ ξ X R j Y q₀ c₀ U₀ W₀ ∧
      ∃ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ κ₁ g₀ g₁ h,
        realize ω X q₀ b₀ c₀ U₀ W₀ d₀ N₀ i₀ ∧ realize ω X q b₁ c C W d₁ N₁ i₁ ∧
        critical X i₀ κ ξ ∧ critical X i₁ κ κ₁ ∧
        M.IsSetInjectionFromTo I g₀ N₀ Y ∧ M.IsSetInjectionFromTo I g₁ N₁ Y ∧
        (∀ y, (∃ x, entry x y g₀) ↔ ∃ E u, M.mem E U₀ ∧ entry u E q₀ ∧ nodeValue j u y) ∧
        (∀ y, (∃ x, entry x y g₁) ↔ ∃ E u, M.mem E C ∧ entry u E q ∧ nodeValue j u y) ∧
        M.IsSetInjectionFromTo I h N₀ N₁ ∧
        (∀ x y, entry x y h ↔ ∃ z, entry x z g₀ ∧ entry y z g₁) ∧
        (∀ x x' y y', entry x y h → entry x' y' h → (M.mem x x' ↔ M.mem y y')) ∧
        (∀ x y z, entry x y i₀ → (entry y z h ↔ entry x z i₁)) ∧
        (∀ x, M.mem x ξ → entry x x h) ∧ entry ξ κ₁ h ∧ M.mem ξ κ₁ ∧
        (∀ y, M.mem y k → ((∃ x, entry x y g₀) ↔ M.mem y ξ))
  (∀ {ω A α X P Y Q j κ k ξ K R n a D f y : M.Domain}
    (oa : M.IsOrdinal α) (lev : level A α X)
    (src : source ω κ K X R) (ty : M.TransitiveSet Y)
    (shift : emb ω X P Y Q j) (crit : critical X j κ k)
    (cut : cutpoint X κ k j ξ) (κξ : M.mem κ ξ) (limξ : M.IsLimitOrdinal ξ)
    (hn : M.mem n ω) (ha : seq n ξ a) (domain : space κ n D)
    (fX : M.mem f X) (fn : seq D X f) (ev : value j a f y) (yk : M.mem y k),
    M.mem y ξ) ∧
  (∀ {ω A α X P Y Q j κ k ξ K R L F G q c C W : M.Domain}
    (oa : M.IsOrdinal α) (lev : level A α X)
    (src : source ω κ K X R) (ty : M.TransitiveSet Y)
    (shift : emb ω X P Y Q j) (crit : critical X j κ k)
    (cut : cutpoint X κ k j ξ) (κξ : M.mem κ ξ)
    (fam : family ω κ L X F) (sub : M.MemberSubset ξ L) (rows : cutGraph ω ξ F G)
    (factor : YesMetaZFC.SetTheory.InnerModel.Momega_top_short_factor_d Z ω X Y R j κ k ξ G q c C W),
    cutFactor ω X Y R j κ k ξ G q c C W) ∧
  (∀ {N : YesMetaZFC.SetTheory.Structure} (W : N.Models YesMetaZFC.SetTheory.ZF)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (image : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y)
    {ν c cplus α : N.Domain}
    {E E' X Y ω k K₀ R S F j P Q zero one A r l H ξ β J O H₀ D p₀ T₀ V₀ q₀ c₀ U₀ W₀ : M.Domain},
    let I₀ := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP W)
    ∀ (wn : N.IsOmega ν) (inf : N.IsInfiniteCardinal I₀ ν c)
      (first : N.IsCardinalSuccessor I₀ cplus c) (second : N.IsCardinalSuccessor I₀ α cplus)
      (lev : level E (e α) X) (ob : M.IsOrdinal β) (target : level E' β Y)
      (src : source ω (e c) K₀ X R) (shift : emb ω X P Y Q j) (crit : critical X j (e c) k)
      (cξ : M.mem (e c) ξ) (ξα : M.mem ξ (e α)) (cut : cutpoint X (e c) k j ξ)
      (top : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I j (e c) (e α) S F)
      (fam : family ω (e c) (e α) X F)
      (active : YesMetaZFC.SetTheory.InnerModel.Momega_active_predicate_d X E F zero one A)
      (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
      (rX : M.mem r X) (rE : M.mem r E)
      (row : YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r l (e c) H)
      (ol : M.IsOrdinal l) (ξl : M.mem ξ l)
      (seed : YesMetaZFC.SetTheory.InnerModel.Momega_window_seed_d I ω (e c) ξ X j H)
      (bound : M.MemberSubset (e α) k)
      (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω (e c) (e α) X F)
      (sys : system ω (e c) (e α) X R F J O H₀ D p₀ T₀ V₀)
      (lim : limit D p₀ T₀ V₀ q₀ U₀ W₀) (long : lengthAt ω (e c) (e α) X R j Y q₀ c₀ U₀ W₀),
      M.IsLimitOrdinal ξ ∧
        ∃ ξ₀ δ₀, e ξ₀ = ξ ∧ e ν = ω ∧ N.IsOrdinalAddition I₀ δ₀ ξ₀ ν ∧
          M.IsLimitOrdinal (e δ₀) ∧ M.mem ξ (e δ₀) ∧ M.mem (e δ₀) (e α) ∧
          ∃ C U G v t,
            YesMetaZFC.SetTheory.InnerModel.Momega_isc_rank_window_d Z E (e α) X (e δ₀) ω (e c) ξ r G v C U ∧
            M.mem G X ∧ YesMetaZFC.SetTheory.LargeCardinal.It_payload_d v (e c) ξ G ∧
            pair t zero r ∧ M.mem t A ∧ cutGraph ω ξ F G ∧ cutGraph ω ξ H G ∧
            (∀ G', cutGraph ω ξ F G' → G = G') ∧ cutFactor ω X Y R j (e c) k ξ G q₀ c₀ U₀ W₀ ∧
            YesMetaZFC.SetTheory.InnerModel.Momega_active_measure_d ω C A one ξ G ∧
            (∀ i f B₀ Q₀ P₀ S₀ E₀, entry i f Q₀ → entry i B₀ S₀ → entry i r P₀ →
              M.mem r B₀ → entry i v E₀ →
              YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_application_d ω Q₀ E₀ S₀ P₀ i l) ∧
            ∀ n a T, M.mem n ω → seq n ξ a → M.mem T C →
              ∃ B p q, M.mem B C ∧ entry a B G ∧ entry a B F ∧ entry a B H ∧
                (∀ B', entry a B' G → B' = B) ∧ pair p one q ∧ pair q a T ∧
                (M.mem p A ↔ M.mem T B) ∧
                (M.mem T B ↔ (∀ s, M.mem s T → seq n (e c) s) ∧ ∃ T', entry T T' j ∧ M.mem a T')) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro ω A α X P Y Q j κ k ξ K R n a D f y oa lev src ty shift crit cut κξ limξ
      hn ha domain fX fn ev yk
    exact YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_cut_seed_value_l
      Z oa lev src ty shift crit cut κξ limξ hn ha domain fX fn ev yk
  · intro ω A α X P Y Q j κ k ξ K R L F G q c C W oa lev src ty shift crit cut κξ fam sub rows factor
    exact YesMetaZFC.SetTheory.InnerModel.Momega_top_short_factor_d.critical_cut_l
      Z oa lev src ty shift crit cut κξ fam sub rows factor
  · intro N W e inj image ν c cplus α
    intro E E' X Y ω k K₀ R S F j P Q zero one A r l H ξ β J O H₀ D p₀ T₀ V₀ q₀ c₀ U₀ W₀
    intro wn inf first second lev ob target src shift crit cξ ξα cut top fam active ne
      zeroX oneX rX rE row ol ξl seed bound coherent sys lim long
    obtain ⟨limξ, ξ₀, δ₀, same, sameOmega, plus, limδ, ξδ, δα, C, U, G, v, t, windowCert,
      gX, payload, tag, marked, topCut, rowCut, canonical, factor, localMeasure, applies⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_active_isc_critical_window_l Z W e inj image
        wn inf first second lev ob target src shift crit cξ ξα cut top fam active ne zeroX oneX
        rX rE row ol ξl seed bound coherent sys lim long
    refine ⟨limξ, ξ₀, δ₀, same, sameOmega, plus, limδ, ξδ, δα, C, U, G, v, t, windowCert,
      gX, payload, tag, marked, topCut, rowCut, canonical, factor, localMeasure, applies, ?_⟩
    intro n a T hn ha tC
    let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
    have oα := (YesMetaZFC.SetTheory.KP.kp_ord_image_l (YesMetaZFC.SetTheory.ZF.modelsKP W)
      Kp e inj image).mp second.1.1
    have sub := oα.transitive ξ ξα
    have short := YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d.source_family_l Z fam sub topCut
    obtain ⟨B, aG⟩ := short.total n a hn ha
    have aF := (topCut.entry_l.mp aG).2
    have aH := (rowCut.entry_l.mp aG).2
    obtain ⟨_, tc, _, _, _, _, _, gC, _, _⟩ := windowCert
    have bC := (YesMetaZFC.SetTheory.InnerModel.rd_entry_transitive_l tc gC aG).2
    have unique B' (aB' : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a B' G) : B' = B :=
      short.function a B' B aB' aG
    obtain ⟨p, q, tagP, pairQ, tagRead⟩ := localMeasure n a T hn ha tC
    obtain ⟨_, m, D', hm, space, measure⟩ := (top.2.2 a B).mp aF
    have eq := hm.domain_eq_l Z.1 (ha.mono_target_l sub)
    subst m
    refine ⟨B, p, q, bC, aG, aF, aH, unique, tagP, pairQ, tagRead.trans ?_, ?_⟩
    · exact ⟨fun ⟨B', _, aB', hit⟩ => unique B' aB' ▸ hit, fun hit => ⟨B, bC, aG, hit⟩⟩
    · exact (measure T).trans (and_congr
        ⟨fun h s hs => (space s).mp (h s hs), fun h s hs => (space s).mpr (h s hs)⟩ Iff.rfl)
