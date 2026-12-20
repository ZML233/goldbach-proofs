import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction

/-! # 活跃扩张子谓词与实际测度行

谓词成员是由有限支撑和测试集合组成的有序对。保持这两个参数的实际
映射将测度行上的测试成员性从源壳送到目标壳。
-/

namespace YesMetaZFC.SetTheory.Ideal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 给定的测度图在扩张子谓词中以支撑和测试集合的有序对表示。 -/
def Thread_top_measure_trace_d (F P : M.Domain) : Prop :=
  ∀ a U w q, Rd_entry_d a U F → KPair_d M q a w → (M.mem q P ↔ M.mem w U)

/-- 对应的有限支撑和测试集合，在两侧的实际测度行中得到同一成员判断。 -/
theorem stacking_top_measure_rows_l (Z : M.Models ZF)
    {X P c R Y P' d S j F F' a a' U U' w w' : M.Domain}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X P R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y P' S)
    (map : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (closed : Rd_closed_d X)
    (read : Thread_top_measure_trace_d F P) (read' : Thread_top_measure_trace_d F' P')
    (aa' : Rd_entry_d a a' j) (ww' : Rd_entry_d w w' j)
    (row : Rd_entry_d a U F) (row' : Rd_entry_d a' U' F') :
    M.mem w U ↔ M.mem w' U' := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain ⟨q, pair⟩ := I.total a w
  have aX := map.inject.1.input_mem_of_pairMember aa'
  have wX := map.inject.1.input_mem_of_pairMember ww'
  have qX := closed .opair a w a aX wX aX q (rd_opair_value_l Z.1 pair)
  obtain ⟨q', _, qq'⟩ := map.inject.1.2.2 q qX
  have pair' := (map.kpair_l k sx sy tx ty aa' ww' qq').mp pair
  exact (read a U w q row pair).symm.trans
    ((map.pred_l k sx sy qq').trans (read' a' U' w' q' row' pair'))

end YesMetaZFC.SetTheory.Ideal
