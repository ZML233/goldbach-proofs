import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullOrderTraceExistence
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullOrderMatrix

/-! # 实际有序微层的读回

把主动谓词中的有界证书与原规范良序的有序微层对应。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ ra_momega_order_mat_read_l {α X E F zero one A U S}
    (oa : M.IsOrdinal α) (hX : Ja_value_d E α X)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (zeroX : M.mem zero X) (uX : M.mem U X) :
    (∃ b p T D L Q : {x // M.mem x X}, Ra_momega_order_d A zero b.val p.val T.val D.val L.val Q.val U S) ↔
      ∃ b, M.IsOrdinal b ∧ Ra_order_value_d E b U S := by
  have tr : M.TransitiveSet X := ja_value_trans_l (ZF.models_kpi_l Z) hX
  have cert : (∃ b p T D : {x // M.mem x X}, Ra_cut_d E T.val D.val ∧
      Ra_osc_d D.val b.val p.val T.val U S) ↔ ∃ b, M.IsOrdinal b ∧ Ra_order_value_d E b U S :=
    ja_order_seg_cert_l Z (B := E) (S := S) oa hX uX (fun _ _ => Iff.rfl)
  constructor
  · rintro ⟨b, p, T, D, L, Q, cut, trace, hist⟩
    have passive := ra_momega_trace_sound_l active ne tr T.property L.property cut trace
    exact cert.mp ⟨b, p, T, D, passive, hist⟩
  · intro h
    obtain_dep ⟨b, p, T, D, cut, hist⟩ := cert.mpr h
    obtain_dep ⟨L, Q, cut', trace⟩ := ra_momega_trace_exists_l Z oa hX active ne zeroX T.property D.property cut
    exact ⟨b, p, T, D, L, Q, cut', trace, hist⟩

end YesMetaZFC.SetTheory.InnerModel
