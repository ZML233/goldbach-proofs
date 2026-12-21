import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullOrderTrace

/-! # 有界被动迹的存在性

从实际被动截面和 Jensen 层的 rudimentary 闭包构造带标签的迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ ra_momega_trace_exists_l {E F α X zero one A T D}
    (oa : M.IsOrdinal α) (hX : Ja_value_d E α X)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (zeroX : M.mem zero X) (tX : M.mem T X) (dX : M.mem D X) (h : Ra_cut_d E T D) :
    ∃ L Q : {x // M.mem x X}, Ra_cut_d A L.val Q.val ∧ Ra_momega_trace_d zero T L.val Q.val D := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr : M.TransitiveSet X := ja_value_trans_l K hX
  have cl : Rd_closed_d X := (ja_value_closed_l K oa hX).1
  obtain ⟨J, jX, singValue⟩ := cl.exists_l k .pair zeroX zeroX zeroX
  obtain ⟨L, lX, tagValue⟩ := cl.exists_l k .prod jX tX tX
  obtain ⟨Q, qX, markValue⟩ := cl.exists_l k .prod jX dX dX
  have sing (a : M.Domain) : M.mem a J ↔ a = zero ∨ a = zero := singValue a
  have tags (p : M.Domain) : M.mem p L ↔
      ∃ a y, M.mem a J ∧ M.mem y T ∧ KPair_d M p a y := tagValue p
  have marks (p : M.Domain) : M.mem p Q ↔
      ∃ a y, M.mem a J ∧ M.mem y D ∧ KPair_d M p a y := markValue p
  have passive (y : M.Domain) : M.mem y D ↔ M.mem y T ∧ M.mem y E := ra_cut_iff_l.mp h y
  have zeroJ : M.mem zero J := (sing zero).mpr (.inl rfl)
  have inL {p y} (tag : KPair_d M p zero y) (yt : M.mem y T) : M.mem p L :=
    (tags p).mpr ⟨zero, y, zeroJ, yt, tag⟩
  have read {p y} (tag : KPair_d M p zero y) (pL : M.mem p L) (yt : M.mem y T) :
      M.mem p A ↔ M.mem y E := active.sequence_l ne (tr L lX p pL) (tr T tX y yt) tag
  have tagQ {p y} (tag : KPair_d M p zero y) : M.mem p Q ↔ M.mem y D := by
    constructor
    · intro hp
      obtain ⟨a, b, _, bd, tag'⟩ := (marks p).mp hp
      exact (kpair_injective_l M tag' tag).2 ▸ bd
    · intro yd
      exact (marks p).mpr ⟨zero, y, zeroJ, yd, tag⟩
  have cut : Ra_cut_d A L Q := by
    apply ra_cut_iff_l.mpr
    intro p
    constructor
    · intro pq
      obtain ⟨a, y, aj, yd, tag⟩ := (marks p).mp pq
      have eq : a = zero := ((sing a).mp aj).elim id id
      have pair : KPair_d M p zero y := eq ▸ tag
      obtain ⟨yt, ye⟩ := (passive y).mp yd
      have pL := inL pair yt
      exact ⟨pL, (read pair pL yt).mpr ye⟩
    · rintro ⟨pL, pA⟩
      obtain ⟨a, y, aj, yt, tag⟩ := (tags p).mp pL
      have eq : a = zero := ((sing a).mp aj).elim id id
      have pair : KPair_d M p zero y := eq ▸ tag
      have ye := (read pair pL yt).mp pA
      exact (tagQ pair).mpr ((passive y).mpr ⟨yt, ye⟩)
  refine ⟨⟨L, lX⟩, ⟨Q, qX⟩, cut, fun y yd => ((passive y).mp yd).1, ?_⟩
  intro y yt
  obtain ⟨p, tag⟩ := (kp_pair_l k).total zero y
  exact ⟨p, inL tag yt, tag, (tagQ tag).symm⟩

end YesMetaZFC.SetTheory.InnerModel
