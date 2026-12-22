import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularCertifiedCutpointRestriction
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPredicatePullback
import Conjectures.YesMetaSetTheory.StackingRegularCutpointCommonPassivePrefix.ExtenderPredicateFactor
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.ExtenderPredicatePrincipal

/-! # 非严格幂集界下的共同被动初段

短支撑上方的环境幂集基数可等于 `γ`。目标内部后继的实际单射仍迫使
其高度包含于 `γ`，足以逐行识别两套序列的同一被动初段与谓词迹。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- α < δ ≤ γ 的原幂集基数界足以控制目标中 α 的后继高度。 -/
theoremₛ stacking_regular_cutpoint_successor_subset_l
    {ω κ γ α A E H η : M.Domain}
    (cert : Stacking_collapse_cert_2_2_d Z ω κ γ α A E H)
    (cut : M.mem α γ) (oη : M.IsOrdinal η)
    (below : ∀ δ, M.mem α δ → M.mem δ η → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ α) :
    M.MemberSubset η γ := by
  have binary := cert.2.2.2.1
  obtain_dep ⟨U, δ, pow, card, αδ⟩ := binary.2 α cut
  have δγ : M.MemberSubset δ γ := by
    rcases binary.1 α U δ cut pow card with same | less
    · exact same.symm ▸ fun _ h => h
    · exact cert.2.1.isCardinal.1.transitive δ less
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oη card.1.1 with same | ηδ | δη
  · exact same.symm ▸ δγ
  · exact fun x hx => δγ x (card.1.1.transitive η ηδ x hx)
  · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card.1 αδ (below δ αδ δη)).elim

/-- 同一张认证短图保持共同被动初段的实际序列谓词。 -/
theoremₛ stacking_regular_certified_short_map_to_core_prefix_l
    {ω κ γ α η A E ECert Full H D V T a b E₀ E₁ C c R d S p q e : M.Domain}
    (cert : Stacking_collapse_cert_2_2_d Z ω κ γ α A ECert H)
    (cut : M.mem α γ) (oη : M.IsOrdinal η)
    (below : ∀ δ, M.mem α δ → M.mem δ η → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ α)
    (oa : M.IsOrdinal a) (levA : Ja_value_d E a A)
    (ob : M.IsOrdinal b) (levV : Ja_value_d E₀ b V) (height : Ra_height_d η V)
    (indexed₀ : Je_seq_indexed_d E₀) (indexed₁ : Je_seq_indexed_d E₁)
    (agree : ∀ i x y t, M.mem i γ → Rd_triple_d t i x y → (M.mem t E₀ ↔ M.mem t E₁))
    (trT : M.TransitiveSet T) (fullTrace : Ra_cut_d E₀ T C)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (full : Spred_d (kp_pair_l (ZF.modelsKP Z)) d T C S)
    (qMap : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S q src.1 full.1)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p A V) (factor : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T)
    (commute : ∀ {x u v}, Rd_entry_d x u p → Rd_entry_d x v q → Rd_entry_d u v e)
    (eMem : ∀ {x u y v}, Rd_entry_d x y e → Rd_entry_d u v e → (M.mem x u ↔ M.mem y v))
    (eMark : ∀ x y, Rd_entry_d x y e → (M.mem x E₀ ↔ M.mem y E₀))
    (delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed →
      ∀ (ρ σ : Env M n),
        (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) p) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ))
    (critical : Rd_entry_d κ α p) (fixed : ∀ x, M.mem x κ → Rd_entry_d x x p)
    (dom : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H p D) (fragment : Je_fragment_d α Full H) :
    ∃ P B c' S', ∃ dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) c' V B S',
      M.MemberSubset η γ ∧ Ja_value_d E₁ b V ∧
      Je_seq_passive_cut_d E₀ η P ∧ Je_seq_passive_cut_d E₁ η P ∧ Ra_cut_d P V B ∧
      Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R c' S' p src.1 dst.1 ∧
      Rd_entry_d κ α p ∧ (∀ x, M.mem x κ → Rd_entry_d x x p) ∧
      (∀ x y, Rd_entry_d x y H ↔ M.mem x A ∧ M.MemberSubset x κ ∧ Rd_entry_d x y p) ∧
      Je_fragment_d α Full H ∧ Stacking_collapse_cert_2_2_d Z ω κ γ α A ECert H := by
  have sub := stacking_regular_cutpoint_successor_subset_l Z cert cut oη below
  obtain_dep ⟨P, B, cut₀, cut₁, prefixTrace, stackTrace, _, _, levW⟩ :=
    stacking_shared_passive_prefix_l Z ob levV height sub indexed₀ indexed₁ agree
  have trV := ja_value_trans_l (ZF.models_kpi_l Z) levV
  obtain_dep ⟨B', c', S', dst, pMap, pullback⟩ := stacking_short_predicate_pullback_l Z oa levA trV trT
    src full qMap inj factor commute eMem delta
  have same : B' = B := Z.1.eq_of_same_members B' B fun x => by
    rw [pullback x, (ra_cut_iff_l.mp stackTrace) x]
    apply and_congr_right
    intro hx
    constructor
    · rintro ⟨y, xy, hy⟩
      exact (eMark x y xy).mpr (((ra_cut_iff_l.mp fullTrace) y).mp hy).2
    · intro hxE
      obtain_dep ⟨y, hy, xy⟩ := factor.1.2.2 x hx
      exact ⟨y, xy, ((ra_cut_iff_l.mp fullTrace) y).mpr ⟨hy, (eMark x y xy).mp hxE⟩⟩
  subst B'
  have rows x y : Rd_entry_d x y H ↔ M.mem x A ∧ M.MemberSubset x κ ∧ Rd_entry_d x y p :=
    (restrict.2 x y).trans ((and_congr (dom x) Iff.rfl).trans and_assoc)
  exact ⟨P, B, c', S', dst, sub, levW, cut₀, cut₁, prefixTrace, pMap, critical, fixed,
    rows, fragment, cert⟩

/-- 先从原长坍塌一次构造短主图和认证截取，再在识别同一个短载体的
    后继层与序列迹时，把该主图用于共同被动初段。 -/
theoremₛ stacking_regular_cutpoint_from_seed_l
    {ω κ X γ lam α Y j A E ECert G T L Full D U Q B a E₀ E₁ C c R : M.Domain}
    {Pool : M.Domain → Prop}
    (long : Dj_real_d (ZF.modelsKP Z) κ X γ γ Y j A G T L) (oκ : M.IsOrdinal κ)
    (cut : Je_cutpoint_d X κ γ j α) (above : M.mem κ α)
    (joint : Dj_directed_d κ α j) (choice : Dj_choice_d κ X G)
    (pool : Dj_stock_d κ A G Pool) (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q κ κ)
    (cq : Pool Q) (fullRel : ∀ R, M.MemberSubset R Q → Pool R → M.mem R X)
    (cover : Pool B) (atB : M.MemberSubset A B) (κA : M.mem κ A)
    (inside : M.MemberSubset κ A) (const : ∀ x, M.mem x A → Pool x)
    (fixed : ∀ x, M.mem x κ → Rd_entry_d x x j)
    (bound : α = lam ∨ M.mem α lam)
    (cert : Stacking_collapse_cert_2_2_d Z ω κ γ lam A ECert Full)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Full D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (rows : ∀ x v, Rd_entry_d x v Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t v ↔ M.mem t y ∧ M.mem t lam)
    (oa : M.IsOrdinal a) (levA : Ja_value_d E a A)
    (indexed₀ : Je_seq_indexed_d E₀) (indexed₁ : Je_seq_indexed_d E₁)
    (agree : ∀ i x y t, M.mem i γ → Rd_triple_d t i x y → (M.mem t E₀ ↔ M.mem t E₁))
    (traces : Dj_ext_pred_traces_d κ X G E) (large : Dj_ext_predicate_d γ G T L j E C)
    (longTrace : Ra_cut_d E₀ T C) (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) :
    ∃ V F e p q H, Dj_real_d (ZF.modelsKP Z) κ X γ α Y j A G V F ∧
      Dj_principal_d κ α A G V F p ∧ Dj_principal_d κ γ A G T L q ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T ∧
      (∀ x u v, Rd_entry_d x u p → Rd_entry_d x v q → Rd_entry_d u v e) ∧
      (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ e) ∧ Rd_entry_d α γ e ∧
      Rd_entry_d κ α p ∧ (∀ x, M.mem x κ → Rd_entry_d x x p) ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H p D ∧ Je_fragment_d α Full H ∧
      Stacking_collapse_cert_2_2_d Z ω κ γ α A ECert H ∧
      ∀ {η b B₀}, M.IsOrdinal η →
        (∀ δ, M.mem α δ → M.mem δ η → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ α) →
        M.IsOrdinal b → Ja_value_d E₀ b V → Ra_height_d η V →
        Dj_ext_predicate_d α G V F j E B₀ → Ra_cut_d E₀ V B₀ →
        ∃ P B' c' S', ∃ dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) c' V B' S',
          M.MemberSubset η γ ∧ Ja_value_d E₁ b V ∧
          Je_seq_passive_cut_d E₀ η P ∧ Je_seq_passive_cut_d E₁ η P ∧ Ra_cut_d P V B' ∧
          Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R c' S' p src.1 dst.1 := by
  have sub := cert.2.1.isCardinal.1.transitive α cut.1
  obtain_dep ⟨V, F, e, p, q, H, short, pMain, qMain, factor, read, eMem, commute, eFixed,
    eMove, inj, critical, pFixed, delta, restriction, fragment, shortCert⟩ :=
    stacking_regular_certified_cutpoint_factor_l Z long oκ cut above joint choice pool sq cq fullRel
      cover atB κA inside const fixed bound cert graph domain rows
  refine ⟨V, F, e, p, q, H, short, pMain, qMain, factor, commute, eFixed, eMove,
    critical, pFixed, restriction, fragment, shortCert, ?_⟩
  intro η b B₀ oη below ob levV height small shortTrace
  have eMark x y (xy : Rd_entry_d x y e) : M.mem x E₀ ↔ M.mem y E₀ := by
    have xV := factor.1.input_mem_of_pairMember xy
    have yT := factor.1.output_mem_of_pairMember xy
    have hx := ((ra_cut_iff_l.mp shortTrace) x).trans (and_iff_right xV)
    have hy := ((ra_cut_iff_l.mp longTrace) y).trans (and_iff_right yT)
    exact hx.symm.trans ((short.support_factor_predicate_l Z long sub read traces small large xy).trans hy)
  obtain_dep ⟨x, xA⟩ := src.1.2.1
  obtain_dep ⟨y, yT, _⟩ := qMain.1.2.1 x xA
  obtain_dep ⟨d, S, full⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨y, yT⟩
    (fun t ht => ((ra_cut_iff_l.mp longTrace t).mp ht).1)
  have qMap := long.principal_predicate_s0_l Z qMain traces large choice oa levA src full
  obtain_dep ⟨P, B', c', S', dst, bounded, levW, cut₀, cut₁, trace, pMap, _⟩ :=
    stacking_regular_certified_short_map_to_core_prefix_l Z shortCert cut.1 oη below oa levA
      ob levV height indexed₀ indexed₁ agree (long.trans_l Z) longTrace src full qMap
      inj factor (fun xu xv => commute _ _ _ xu xv) (fun xy uv => eMem _ _ _ _ xy uv)
      eMark delta critical pFixed domain restriction fragment
  exact ⟨P, B', c', S', dst, bounded, levW, cut₀, cut₁, trace, pMap⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
