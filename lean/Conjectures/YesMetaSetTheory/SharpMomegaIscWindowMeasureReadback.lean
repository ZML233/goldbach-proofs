import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.ActivePredicate
import Conjectures.YesMetaSetTheory.SharpMomegaBoundedSequenceGraph.IndexedTreeCut
import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderCutpoint
import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderShortCollapse
import Conjectures.YesMetaSetTheory.StackingKunenClaimThreeFromHull.ShortHullStages
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveIscWindow
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveTopCut
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveTopCompletedCut
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.TopExtenderShortFactor

theorem Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let seq := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let evalNode := YesMetaZFC.SetTheory.LargeCardinal.Ee_node_d (M := M)
  let critAt := YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I
  let rowOf := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let limitOf := YesMetaZFC.SetTheory.Internal.Di_limit_d (M := M)
  let sourceFamily := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let lengthAt := YesMetaZFC.SetTheory.LargeCardinal.Ep_length_d Z
  let realizer := YesMetaZFC.SetTheory.LargeCardinal.Ep_realizer_d Z
  let sourceOf := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let systemOf := YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I
  let derived := YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let entry := fun (x y G : M.Domain) => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y G
  let window := fun (E α X δ ω κ ξ r G v C U : M.Domain) =>
    M.mem C X ∧ M.TransitiveSet C ∧ YesMetaZFC.SetTheory.InnerModel.Rd_closed_d C ∧
      (∃ d, YesMetaZFC.SetTheory.Internal.Smem_d I d C U) ∧
      M.mem ω C ∧ M.mem κ C ∧ M.mem ξ C ∧ M.mem G C ∧ M.mem v C ∧
      ∃ b T V, M.mem b α ∧ level E b T ∧ M.mem T X ∧
        M.mem r T ∧ YesMetaZFC.SetTheory.V_d I δ V ∧ ∀ x, M.mem x C ↔ M.mem x V ∧ M.mem x T
  let seeded := fun (ω κ ξ C i H : M.Domain) =>
    ∃ μ P f g, YesMetaZFC.SetTheory.Fseq_space_d I ω μ P ∧
      derived f κ μ P H ∧
      M.IsSetFunction I f ∧ M.MemberSubset ξ μ ∧
      (∀ x x' y y', M.PairMember I x x' g → M.PairMember I y y' g → (M.mem x y ↔ M.mem x' y')) ∧
      (∀ x y z, M.PairMember I x y f → M.PairMember I y z g → M.PairMember I x z i) ∧
      ∀ n a T, M.mem n ω → seq n ξ a → M.mem T C →
        (∀ s, M.mem s T → seq n κ s) →
        ∃ Y Y', M.PairMember I T Y f ∧ M.PairMember I Y Y' g ∧ M.PairMember I a a g
  let supportCut := fun (ω ξ H G : M.Domain) =>
    M.MemberSubset G H ∧ ∀ p, M.mem p H →
      (M.mem p G ↔ ∃ b, M.mem b p ∧ ∃ a, M.mem a b ∧ ∃ c, M.mem c p ∧ ∃ U, M.mem U c ∧
        pair p a U ∧ ∃ n, M.mem n ω ∧ seq n ξ a)
  let activeMeasure := fun (ω C A one ξ G : M.Domain) =>
    ∀ n a T, M.mem n ω → seq n ξ a → M.mem T C →
      ∃ p q, pair p one q ∧ pair q a T ∧
        (M.mem p A ↔ ∃ U, M.mem U C ∧ entry a U G ∧ M.mem T U)
  let shortFactor := fun (ω X Y R j κ k ξ G q c C W : M.Domain) =>
    M.IsLimitOrdinal ξ ∧
      ∃ J₀ O₀ H₀ D₀ p₀ T₀ V₀ q₀ c₀ U₀ W₀,
        systemOf ω κ ξ X R G J₀ O₀ H₀ D₀ p₀ T₀ V₀ ∧
        limitOf D₀ p₀ T₀ V₀ q₀ U₀ W₀ ∧
        YesMetaZFC.SetTheory.Wf_rel_d U₀ W₀ ∧
        lengthAt ω κ ξ X R j Y q₀ c₀ U₀ W₀ ∧
        ∃ b₀ d₀ N₀ i₀ κ₀ b₁ d₁ N₁ i₁ κ₁ g₀ g₁ e,
          realizer ω X q₀ b₀ c₀ U₀ W₀ d₀ N₀ i₀ ∧
          realizer ω X q b₁ c C W d₁ N₁ i₁ ∧
          critAt X i₀ κ κ₀ ∧
          critAt X i₁ κ κ₁ ∧
          M.IsSetInjectionFromTo I g₀ N₀ Y ∧ M.IsSetInjectionFromTo I g₁ N₁ Y ∧
          (∀ y, (∃ x, entry x y g₀) ↔
            ∃ A u, M.mem A U₀ ∧ entry u A q₀ ∧
              evalNode j u y) ∧
          (∀ y, (∃ x, entry x y g₁) ↔
            ∃ A u, M.mem A C ∧ entry u A q ∧
              evalNode j u y) ∧
          M.IsSetInjectionFromTo I e N₀ N₁ ∧
          (∀ x y, entry x y e ↔
            ∃ z, entry x z g₀ ∧
              entry y z g₁) ∧
          (∀ x x' y y', entry x y e →
            entry x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
          (∀ x y z, entry x y i₀ →
            (entry y z e ↔
              entry x z i₁)) ∧
          (∀ x, M.mem x ξ → entry x x e) ∧
          entry κ₀ κ₁ e ∧ M.mem ξ κ₁ ∧
          (κ₀ = ξ ↔ ∀ z, M.mem z k →
            (∃ A u, M.mem A U₀ ∧ entry u A q₀ ∧
              evalNode j u z) → M.mem z ξ)
  (∀ {N : YesMetaZFC.SetTheory.Structure} (W : N.Models YesMetaZFC.SetTheory.ZF)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (image : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y)
    {ν c cplus α : N.Domain}
    {E E' X Y ω k K₀ R S F j P Q zero one A r l H ξ β J O H₀ D p₀ T₀ V₀ q₀ c₀ U₀ W₀ : M.Domain},
    let I₀ := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP W)
    ∀ (wn : N.IsOmega ν) (inf : N.IsInfiniteCardinal I₀ ν c)
      (first : N.IsCardinalSuccessor I₀ cplus c) (second : N.IsCardinalSuccessor I₀ α cplus)
      (lev : level E (e α) X) (ob : M.IsOrdinal β)
      (target : level E' β Y)
      (src : sourceOf ω (e c) K₀ X R)
      (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X P Y Q j)
      (crit : critAt X j (e c) k)
      (cξ : M.mem (e c) ξ) (ξα : M.mem ξ (e α)) (cut : YesMetaZFC.SetTheory.InnerModel.Je_cutpoint_d X (e c) k j ξ)
      (top : derived j (e c) (e α) S F)
      (family : sourceFamily ω (e c) (e α) X F)
      (active : YesMetaZFC.SetTheory.InnerModel.Momega_active_predicate_d X E F zero one A)
      (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
      (rX : M.mem r X) (rE : M.mem r E) (row : rowOf r l (e c) H)
      (ol : M.IsOrdinal l) (ξl : M.mem ξ l) (seed : seeded ω (e c) ξ X j H)
      (bound : M.MemberSubset (e α) k) (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω (e c) (e α) X F)
      (system : systemOf ω (e c) (e α) X R F J O H₀ D p₀ T₀ V₀)
      (limit : limitOf D p₀ T₀ V₀ q₀ U₀ W₀)
      (long : lengthAt ω (e c) (e α) X R j Y q₀ c₀ U₀ W₀),
      M.IsLimitOrdinal ξ ∧
        ∃ ξ₀ δ₀, e ξ₀ = ξ ∧ e ν = ω ∧ N.IsOrdinalAddition I₀ δ₀ ξ₀ ν ∧
          M.IsLimitOrdinal (e δ₀) ∧ M.mem ξ (e δ₀) ∧ M.mem (e δ₀) (e α) ∧
          ∃ C U G v t, window E (e α) X (e δ₀) ω (e c) ξ r G v C U ∧
            M.mem G X ∧ payload v (e c) ξ G ∧
            pair t zero r ∧ M.mem t A ∧
            supportCut ω ξ F G ∧ supportCut ω ξ H G ∧
            (∀ G', supportCut ω ξ F G' → G = G') ∧
            shortFactor ω X Y R j (e c) k ξ G q₀ c₀ U₀ W₀ ∧ activeMeasure ω C A one ξ G ∧
            (∀ i f B₀ Q₀ P₀ S₀ E₀, entry i f Q₀ →
              entry i B₀ S₀ → entry i r P₀ → M.mem r B₀ →
              entry i v E₀ →
              YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_application_d ω Q₀ E₀ S₀ P₀ i l) ∧
            ∀ n a T, M.mem n ω → seq n ξ a → M.mem T C →
              ∃ B p q, M.mem B C ∧ entry a B G ∧ entry a B F ∧ entry a B H ∧
                (∀ B', entry a B' G → B' = B) ∧
                pair p one q ∧ pair q a T ∧
                (M.mem p A ↔ M.mem T B) ∧
                (M.mem T B ↔ (∀ s, M.mem s T → seq n (e c) s) ∧
                  ∃ T', entry T T' j ∧ M.mem a T')) ∧
  (∀ {E α X δ ω κ ξ r l H L K₀ R : M.Domain}
    (limα : M.IsLimitOrdinal α) (lev : level E α X)
    (src : sourceOf ω κ K₀ X R)
    (ωκ : M.mem ω κ) (κξ : M.mem κ ξ) (limδ : M.IsLimitOrdinal δ)
    (ξδ : M.mem ξ δ) (δα : M.mem δ α) (rX : M.mem r X)
    (row : rowOf r l κ H) (ol : M.IsOrdinal l) (ξl : M.mem ξ l)
    (full : sourceFamily ω κ L X H) (sub : M.MemberSubset ξ L),
    ∃ C U G v, window E α X δ ω κ ξ r G v C U ∧ supportCut ω ξ H G ∧
      payload v κ ξ G ∧
      (∀ G', supportCut ω ξ H G' → G = G') ∧
      ∀ n a, M.mem n ω → seq n ξ a →
        ∃ B, M.mem B C ∧ entry a B G ∧ entry a B H ∧
          ∀ B', entry a B' G → B' = B) := by
  intro M Z
  dsimp only
  constructor
  · intro N W e inj image ν c cplus α
    intro E E' X Y ω k K₀ R S F j P Q zero one A r l H ξ β J O H₀ D p₀ T₀ V₀ q₀ c₀ U₀ W₀
    intro wn inf first second lev ob target src emb crit cξ ξα cut top family active ne
      zeroX oneX rX rE row ol ξl seed bound coherent system limit long
    obtain ⟨limξ, ξ₀, δ₀, same, sameOmega, plus, limδ, ξδ, δα, C, U, G, v, t, windowCert,
      gX, payload, tag, marked, topCut, rowCut, canonical, factor, localMeasure, applies⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_active_isc_window_l Z W e inj image
        wn inf first second lev ob target src emb crit cξ ξα cut top family active ne zeroX oneX
        rX rE row ol ξl seed bound coherent system limit long
    refine ⟨limξ, ξ₀, δ₀, same, sameOmega, plus, limδ, ξδ, δα, C, U, G, v, t, windowCert,
      gX, payload, tag, marked, topCut, rowCut, canonical, factor, localMeasure, applies, ?_⟩
    intro n a T hn ha tC
    let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
    have oα := (YesMetaZFC.SetTheory.KP.kp_ord_image_l (YesMetaZFC.SetTheory.ZF.modelsKP W)
      Kp e inj image).mp second.1.1
    have sub := oα.transitive ξ ξα
    have short := YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d.source_family_l Z family sub topCut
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
  · intro E α X δ ω κ ξ r l H L K₀ R limα lev src ωκ κξ limδ ξδ δα rX row ol ξl full sub
    obtain ⟨C, U, G, v, windowCert, rowCut, payload⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_completed_row_rank_window_l
        Z limα lev src ωκ κξ limδ ξδ δα rX row ol ξl full sub
    refine ⟨C, U, G, v, windowCert, rowCut, payload, fun G' cut' => rowCut.unique_l Z.1 cut', ?_⟩
    obtain ⟨_, tc, _, _, _, _, _, gC, _, _⟩ := windowCert
    have short := YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d.source_family_l Z full sub rowCut
    intro n a hn ha
    obtain ⟨B, aG⟩ := short.total n a hn ha
    exact ⟨B, (YesMetaZFC.SetTheory.InnerModel.rd_entry_transitive_l tc gC aG).2,
      aG, (rowCut.entry_l.mp aG).2, fun B' aB' => short.function a B' B aB' aG⟩
