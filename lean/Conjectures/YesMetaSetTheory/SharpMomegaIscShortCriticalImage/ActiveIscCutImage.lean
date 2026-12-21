import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveIscWindow
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderCutImage

/-! # 原活动层 ISC 的秩窗与短超幂临界点像

原完成行、原秩窗和原迭代载荷共享同一短测度图。该图的短超幂在
同一支撑界取临界点像，保留原索引应用供活动迭代步读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原活动层中同一规范短图的秩窗、临界点像及索引应用。 -/
theoremₛ sharp4MOmega_active_isc_critical_window_l {N : Structure.{v}} (W : N.Models ZF)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (image : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y)
    {ν c cplus α : N.Domain} {E E' X Y ω k K₀ R S F j P Q zero one A r l H ξ β J O H₀ D p₀ T₀ V₀ q₀ c₀ U₀ W₀ : M.Domain}
    (wn : N.IsOmega ν) (inf : N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) ν c)
    (first : N.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP W)) cplus c)
    (second : N.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP W)) α cplus)
    (lev : Ja_value_d E (e α) X) (ob : M.IsOrdinal β) (target : Ja_value_d E' β Y)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω (e c) K₀ X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j (e c) k) (cξ : M.mem (e c) ξ)
    (ξα : M.mem ξ (e α)) (cut : Je_cutpoint_d X (e c) k j ξ)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j (e c) (e α) S F) (family : Em_source_d ω (e c) (e α) X F)
    (active : Momega_active_predicate_d X E F zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (rX : M.mem r X) (rE : M.mem r E) (row : Rd_triple_d r l (e c) H)
    (ol : M.IsOrdinal l) (ξl : M.mem ξ l) (seed : Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω (e c) ξ X j H)
    (bound : M.MemberSubset (e α) k) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω (e c) (e α) X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω (e c) (e α) X R F J O H₀ D p₀ T₀ V₀)
    (limit : Di_limit_d D p₀ T₀ V₀ q₀ U₀ W₀) (long : Ep_length_d Z ω (e c) (e α) X R j Y q₀ c₀ U₀ W₀) :
    M.IsLimitOrdinal ξ ∧
    ∃ ξ₀ δ₀, e ξ₀ = ξ ∧ e ν = ω ∧ N.IsOrdinalAddition (kp_pair_l (ZF.modelsKP W)) δ₀ ξ₀ ν ∧
      M.IsLimitOrdinal (e δ₀) ∧ M.mem ξ (e δ₀) ∧ M.mem (e δ₀) (e α) ∧
      ∃ C U G v t, Momega_isc_rank_window_d Z E (e α) X (e δ₀) ω (e c) ξ r G v C U ∧
        M.mem G X ∧ It_payload_d v (e c) ξ G ∧ KPair_d M t zero r ∧ M.mem t A ∧
        Momega_support_cut_d ω ξ F G ∧ Momega_support_cut_d ω ξ H G ∧
        (∀ G', Momega_support_cut_d ω ξ F G' → G = G') ∧
        Momega_top_isc_factor_d Z ω X Y R j (e c) k ξ G q₀ c₀ U₀ W₀ ∧
        Momega_active_measure_d ω C A one ξ G ∧
        ∀ i f B₀ Q₀ P₀ S₀ E₀, Rd_entry_d i f Q₀ → Rd_entry_d i B₀ S₀ → Rd_entry_d i r P₀ →
          M.mem r B₀ → Rd_entry_d i v E₀ → Steel_indexed_application_d ω Q₀ E₀ S₀ P₀ i l := by
  obtain_dep ⟨limξ, ξ₀, δ₀, same, wSame, plus, limδ, ξδ, δα, C, U, G, v, t, window, gX, payload,
    tag, marked, topCut, rowCut, canonical, factor, localMeasure, applies⟩ :=
    sharp4MOmega_active_isc_window_l Z W e inj image wn inf first second lev ob target src emb crit
      cξ ξα cut top family active ne zeroX oneX rX rE row ol ξl seed bound coherent system limit long
  have oα := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj image).mp second.1.1
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have cutFactor := factor.critical_cut_l Z oα lev src ty emb crit cut cξ family
    (oα.transitive ξ ξα) topCut
  exact ⟨limξ, ξ₀, δ₀, same, wSame, plus, limδ, ξδ, δα, C, U, G, v, t, window, gX, payload,
    tag, marked, topCut, rowCut, canonical, cutFactor, localMeasure, applies⟩

end YesMetaZFC.SetTheory.InnerModel

