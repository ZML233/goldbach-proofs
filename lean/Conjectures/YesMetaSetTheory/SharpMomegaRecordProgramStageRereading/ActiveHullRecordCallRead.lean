import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordCall
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordSelection

/-! # 最早真记录码的调用证书 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ momega_record_call_initial_l {E α β X F zero one A W}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (zeroX : M.mem zero X)
    (L S₀ b q T D L₀ Q : {y // M.mem y X})
    (hist : Ra_momega_order_d A zero b.val q.val T.val D.val L₀.val Q.val L.val S₀.val) :
    Rw_end_d L.val S₀.val X W := by
  obtain_dep ⟨d, od, seg⟩ :=
    (ra_momega_order_mat_read_l Z (S := S₀.val) oa source active ne zeroX L.property).mp
      ⟨b, q, T, D, L₀, Q, hist⟩
  exact ra_order_inside_l (ZF.models_kpi_l Z) od ob seg whole L.property

/-- 每个通过核验的局部证书读出真记录操作图的同一键。 -/
theoremₛ momega_record_call_entry_l {E α β X F zero one A W T S Gr p t s a i x}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (zeroX : M.mem zero X) (xX : M.mem x X)
    (read : ∀ p y, Rd_entry_d p y Gr ↔ Momega_record_select_d (ZF.modelsKP Z) X A zero W T S p y)
    (tT : M.mem t T) (sS : M.mem s S) (tag : KPair_d M p t s) (label : KPair_d M t a i)
    {w L S₀ b q U D L₀ Q : {y // M.mem y X}}
    (check : Momega_record_call_check_d (ZF.modelsKP Z) A zero a i s x w.val L.val S₀.val b.val q.val U.val D.val L₀.val Q.val) :
    Rd_entry_d p x Gr := by
  obtain ⟨hist, wL, value, first⟩ := momega_record_call_check_iff_l.mp check
  have init := momega_record_call_initial_l Z oa source ob whole active ne zeroX L S₀ b q U D L₀ Q hist
  apply (read p x).mpr
  apply (momega_record_select_at_key_l Z tT sS tag label).mpr
  refine ⟨xX, w.val, w.property, value, fun v _ vw => ?_⟩
  obtain ⟨vL, before⟩ := (init.2 v w.val wL).mp vw
  rintro ⟨y, _, valid⟩
  exact first v vL before ⟨y, valid⟩

/-- 真记录图边在主动层内具有同键证书。规范良序的真实初段包含全部较早记录码。 -/
theoremₛ momega_record_call_check_of_entry_l {E α β X F zero one A W T S Gr p t s a i x}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (zeroX : M.mem zero X)
    (read : ∀ p y, Rd_entry_d p y Gr ↔ Momega_record_select_d (ZF.modelsKP Z) X A zero W T S p y)
    (tT : M.mem t T) (sS : M.mem s S) (tag : KPair_d M p t s) (label : KPair_d M t a i)
    (hit : Rd_entry_d p x Gr) :
    ∃ w L S₀ b q U D L₀ Q : {y // M.mem y X},
      Momega_record_call_check_d (ZF.modelsKP Z) A zero a i s x w.val L.val S₀.val b.val q.val U.val D.val L₀.val Q.val := by
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K source
  obtain_dep ⟨_, w, wX, value, first⟩ :=
    (momega_record_select_at_key_l Z tT sS tag label).mp ((read p x).mp hit)
  obtain_dep ⟨d, L, lX, S₀, od, seg, wL⟩ := ja_order_cover_l Z oa source wX
  have s₀X : M.mem S₀ X := by
    obtain_dep ⟨q, hq, orderTag⟩ := seg
    obtain_dep ⟨V, vX, tv, qV, _⟩ :=
      ra_order_history_in_l K (ja_value_closed_l K oa source) tr lX od hq orderTag
    exact tr V vX S₀ (orderTag.mem_l M tv qV).2
  obtain_dep ⟨b, q, U, D, L₀, Q, hist⟩ :=
    (ra_momega_order_mat_read_l Z (S := S₀) oa source active ne zeroX lX).mpr ⟨d, od, seg⟩
  have init := ra_order_inside_l K od ob seg whole lX
  refine ⟨⟨w, wX⟩, ⟨L, lX⟩, ⟨S₀, s₀X⟩, b, q, U, D, L₀, Q,
    momega_record_call_check_iff_l.mpr ⟨hist, wL, value, ?_⟩⟩
  intro v vL before
  rintro ⟨y, valid⟩
  have vX := init.1 v vL
  obtain ⟨fields, record, head⟩ := momega_record_value_iff_l.mp valid
  obtain_dep ⟨B, _, pair, members, _, _, _⟩ := record
  have bX := (pair.mem_l M tr vX).1
  have yX : M.mem y X := head ▸ tr B bX (fields 0) (members 0)
  exact first v vX ((init.2 v w wL).mpr ⟨vL, before⟩) ⟨y, yX, valid⟩

end YesMetaZFC.SetTheory.InnerModel
