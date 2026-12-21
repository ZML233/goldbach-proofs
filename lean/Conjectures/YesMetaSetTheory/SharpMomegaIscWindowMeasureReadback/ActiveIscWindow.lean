import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRankCut
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveTopCompletedCut
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.TopExtenderShortFactor

/-! # Steel Lemma 3.2 的原活动层中的相对秩窗

在计算双后继基数的同一模型中取 ξ+ω。完成行提供原层内的规范支撑截取。
在容纳该截取的较早 Jensen 层取秩切片，得到原活动层中的传递、基运算封闭的窗口。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_succ_succ_rank_bound_l {ω c cplus α : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω c)
    (first : M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP Z)) cplus c) (second : M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP Z)) α cplus) :
    M.IsLimitOrdinal α ∧ ∀ ξ, M.mem ξ α → ∃ δ,
      M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) δ ξ ω ∧ M.IsLimitOrdinal δ ∧ M.mem ξ δ ∧ M.mem δ α := by
  have larger {a b} (ia : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω a)
      (sb : M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP Z)) b a) : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω b := by
    obtain_dep ⟨f, fi⟩ := ia.2
    obtain_dep ⟨g, gi⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (sb.1.1.transitive a sb.2.1)
    exact ⟨sb.1, ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) fi gi⟩
  have infPlus := larger inf first
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z (kp_pair_l (ZF.modelsKP Z)) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw)
    (larger infPlus second)
  refine ⟨lim, fun ξ ξα => ?_⟩
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨δ, plus, _⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ξ ow
  have hδ := (ZF.ordinalAddition_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) (lim.1.mem ξα)).limit_value
    (hw.isLimitOrdinal (ZF.modelsKP Z)) plus
  obtain_dep ⟨z, empty, zω⟩ := hw.1.1
  have ξδ := (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow plus).mpr
    (.inr ⟨z, zω, (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) empty).mpr rfl⟩)
  have size := ZF.oa_omega_size_l Z (kp_pair_l (ZF.modelsKP Z)) hw infPlus (ZF.cardinal_succ_bound_l (kp_pair_l (ZF.modelsKP Z)) Z second ξα) plus
  exact ⟨δ, plus, hδ, ξδ, ZF.cardinal_succ_mem_l (kp_pair_l (ZF.modelsKP Z)) Z second hδ.1 size⟩

/-- 较早 Jensen 层与给定极限秩的交，连同短图和其作用码。 -/
noncomputable def Momega_isc_rank_window_d
    (E α X δ ω κ ξ r G v C U : M.Domain) : Prop :=
  M.mem C X ∧ M.TransitiveSet C ∧ Rd_closed_d C ∧ (∃ d, Smem_d (kp_pair_l (ZF.modelsKP Z)) d C U) ∧
    M.mem ω C ∧ M.mem κ C ∧ M.mem ξ C ∧ M.mem G C ∧ M.mem v C ∧
    ∃ b T V, M.mem b α ∧ Ja_value_d E b T ∧ M.mem T X ∧ M.mem r T ∧ V_d (kp_pair_l (ZF.modelsKP Z)) δ V ∧
      ∀ x, M.mem x C ↔ M.mem x V ∧ M.mem x T

private theoremₛ momega_isc_rank_window_of_short_l
    {E α X δ ω κ ξ r G v : M.Domain} (limα : M.IsLimitOrdinal α) (lev : Ja_value_d E α X)
    (hw : M.IsOmega ω) (oξ : M.IsOrdinal ξ) (ωκ : M.mem ω κ) (κξ : M.mem κ ξ)
    (limδ : M.IsLimitOrdinal δ) (ξδ : M.mem ξ δ) (δα : M.mem δ α)
    (rX : M.mem r X) (vX : M.mem v X) (payload : It_payload_d v κ ξ G)
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) G) (short : Em_source_d ω κ ξ X G) :
    ∃ C U, Momega_isc_rank_window_d Z E α X δ ω κ ξ r G v C U := by
  have δX := ja_value_ordinals_l (ZF.models_kpi_l Z) limα.1 lev δ δα
  obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total r v
  have pX := (ja_value_closed_l (ZF.models_kpi_l Z) limα.1 lev).1 .opair r v r rX vX rX p (rd_opair_value_l Z.1 pair)
  obtain_dep ⟨b, bα, T, level, pT⟩ := (ja_limit_l (ZF.models_kpi_l Z) limα lev p).mp pX
  have tt := ja_value_trans_l (ZF.models_kpi_l Z) level
  have rT := (pair.mem_l M tt pT).1
  have vT := (pair.mem_l M tt pT).2
  obtain_dep ⟨w, pw, wg⟩ := payload
  have cT := (pw.mem_l M tt vT).1
  have ⟨ξT, gT⟩ := wg.mem_l M tt (pw.mem_l M tt vT).2
  have wT := tt κ cT ω ωκ
  obtain_dep ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z limδ.1
  have tv := v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank
  have ξV := ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank ξδ
  have cV := tv ξ ξV κ κξ
  have wV := tv κ cV ω ωκ
  have gV := momega_short_graph_rank_mem_l Z hw oξ κξ rank limδ wV ξV graph short
  have vV := ZF.v_kpair_mem_l Z limδ rank cV (ZF.v_kpair_mem_l Z limδ rank ξV gV wg) pw
  have tX := ja_value_mem_l (ZF.models_kpi_l Z) bα level lev
  obtain_dep ⟨C, cX, read⟩ := ja_rank_cut_l Z limα.1 lev tX δX rank
  have tc : M.TransitiveSet C := fun x hx y hy =>
    (read y).mpr ⟨tv x ((read x).mp hx).1 y hy, tt x ((read x).mp hx).2 y hy⟩
  have clT := (ja_value_closed_l (ZF.models_kpi_l Z) (limα.1.mem bα) level).1
  have clV := rd_v_limit_closed_l Z limδ rank
  have cl : Rd_closed_d C := by
    intro op x y z hx hy hz result rule
    have ⟨xV, xT⟩ := (read x).mp hx
    have ⟨yV, yT⟩ := (read y).mp hy
    have ⟨zV, zT⟩ := (read z).mp hz
    exact (read result).mpr ⟨clV op x y z xV yV zV result rule, clT op x y z xT yT zT result rule⟩
  have ξC := (read ξ).mpr ⟨ξV, ξT⟩
  have gC := (read G).mpr ⟨gV, gT⟩
  obtain_dep ⟨d, U, code⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨ξ, ξC⟩
  exact ⟨C, U, cX, tc, cl, ⟨d, code⟩, (read ω).mpr ⟨wV, wT⟩, (read κ).mpr ⟨cV, cT⟩,
    ξC, gC, (read v).mpr ⟨vV, vT⟩, b, T, V, bα, level, tX, rT, rank, read⟩

/-- 原完成行给出同一测度短图。由内部双后继下面的 ξ+ω 得到原 Jensen 层中的实际秩窗。 -/
theoremₛ sharp4MOmega_active_isc_window_l {N : Structure.{v}} (W : N.Models ZF)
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
        Momega_top_short_factor_d Z ω X Y R j (e c) k ξ G q₀ c₀ U₀ W₀ ∧
        Momega_active_measure_d ω C A one ξ G ∧
        ∀ i f B₀ Q₀ P₀ S₀ E₀, Rd_entry_d i f Q₀ → Rd_entry_d i B₀ S₀ → Rd_entry_d i r P₀ →
          M.mem r B₀ → Rd_entry_d i v E₀ → Steel_indexed_application_d ω Q₀ E₀ S₀ P₀ i l := by
  have hw := src.omega
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have jfun : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, shift⟩ := emb
    exact shift.1.1
  have omegaC := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty crit
  obtain_dep ⟨limα₀, room⟩ := momega_succ_succ_rank_bound_l W wn inf first second
  have limα := (KP.kp_limit_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj image).mp limα₀
  have limξ := sharp4MOmega_original_cutpoint_limit_l Z hw limα.1 lev ty emb crit cut ⟨e c, cξ⟩
  obtain_dep ⟨ξ₀, inside, same⟩ := (image α ξ).mp ξα
  obtain_dep ⟨δ₀, plus, lim₀, less, below⟩ := room ξ₀ inside
  have limδ := (KP.kp_limit_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj image).mp lim₀
  have ξδ := (image δ₀ ξ).mpr ⟨ξ₀, less, same⟩
  have δα := (image α (e δ₀)).mpr ⟨δ₀, below, rfl⟩
  have wSame := KP.kp_omega_image_eq_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj image wn hw
  have ξX := ja_value_ordinals_l (ZF.models_kpi_l Z) limα.1 lev ξ ξα
  obtain_dep ⟨G, v, t, gX, topCut, rowCut, canonical, _, vX, payload, tag, marked, test, applies⟩ :=
    sharp4MOmega_active_completed_cut_l Z limα.1 lev src jfun top family active ne zeroX oneX
      limα.1 cξ ξα ξX rX rE row ol ξl seed
  have graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) G := fun q hq => top.1.1 q (topCut.1 q hq)
  have short := topCut.source_family_l Z family (limα.1.transitive ξ ξα)
  obtain_dep ⟨C, U, window⟩ := momega_isc_rank_window_of_short_l Z limα lev hw limξ.1 omegaC cξ
    limδ ξδ δα rX vX payload graph short
  have factor := sharp4MOmega_top_short_factor_l Z limα.1 ob lev target src emb crit limα.1 bound
    cξ ξα cut top family coherent topCut system limit long
  refine ⟨limξ, ξ₀, δ₀, same, wSame, plus, limδ, ξδ, δα, C, U, G, v, t, window, gX, payload, tag,
    marked, topCut, rowCut, canonical, factor, ?_, applies⟩
  obtain_dep ⟨cX, tc, _, _, _, _, _, gC, _, _⟩ := window
  intro n a D hn ha dC
  obtain_dep ⟨p, q, hp, hq, test'⟩ := test n a D hn ha (tx C cX D dC)
  exact ⟨p, q, hp, hq, test'.trans
    ⟨fun ⟨B, _, edge, hit⟩ => ⟨B, (rd_entry_transitive_l tc gC edge).2, edge, hit⟩,
      fun ⟨B, bC, edge, hit⟩ => ⟨B, tx C cX B bC, edge, hit⟩⟩⟩

/-- 完成行自身的测度族已给定时，原层内的相对秩窗可直接生成。 -/
theoremₛ sharp4MOmega_completed_row_rank_window_l
    {E α X δ ω κ ξ r l H L K₀ R : M.Domain}
    (limα : M.IsLimitOrdinal α) (lev : Ja_value_d E α X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R) (ωκ : M.mem ω κ) (κξ : M.mem κ ξ)
    (limδ : M.IsLimitOrdinal δ) (ξδ : M.mem ξ δ) (δα : M.mem δ α)
    (rX : M.mem r X) (row : Rd_triple_d r l κ H) (ol : M.IsOrdinal l) (ξl : M.mem ξ l)
    (full : Em_source_d ω κ L X H) (sub : M.MemberSubset ξ L) :
    ∃ C U G v, Momega_isc_rank_window_d Z E α X δ ω κ ξ r G v C U ∧
      Momega_support_cut_d ω ξ H G ∧ It_payload_d v κ ξ G := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) limα.1 lev).1
  have ξX := ja_value_ordinals_l (ZF.models_kpi_l Z) limα.1 lev ξ (limα.1.transitive δ δα ξ ξδ)
  have hX : M.mem H X := by
    obtain_dep ⟨w, inner, outer⟩ := row
    exact (inner.mem_l M tx (outer.mem_l M tx rX).2).2
  obtain_dep ⟨G, gX, graph, cut⟩ := momega_completed_cut_in_jensen_l Z limα.1 lev src ξX hX
  obtain_dep ⟨w, wg⟩ := (kp_pair_l (ZF.modelsKP Z)).total ξ G
  have wX := cl .opair ξ G ξ ξX gX ξX w (rd_opair_value_l Z.1 wg)
  obtain_dep ⟨v, vw⟩ := (kp_pair_l (ZF.modelsKP Z)).total κ w
  have κX := tx ξ ξX κ κξ
  have vX := cl .opair κ w κ κX wX κX v (rd_opair_value_l Z.1 vw)
  have payload : It_payload_d v κ ξ G := ⟨w, vw, wg⟩
  obtain_dep ⟨C, U, window⟩ := momega_isc_rank_window_of_short_l Z limα lev src.omega (ol.mem ξl)
    ωκ κξ limδ ξδ δα rX vX payload graph (cut.source_family_l Z full sub)
  exact ⟨C, U, G, v, window, cut, payload⟩

end YesMetaZFC.SetTheory.InnerModel

