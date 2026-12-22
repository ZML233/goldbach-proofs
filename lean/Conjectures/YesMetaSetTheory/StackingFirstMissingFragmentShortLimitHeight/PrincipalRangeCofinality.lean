import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPrincipal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal

/-! # 扩张子主图的实际共尾界

原栈中的代表函数有一个仍属于原层的值域。把这个值域的常值代表放到
同一支撑坐标，坍塌值的成员关系读回原函数的点值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一张短主图的常值像覆盖坍塌载体。对每个实际代表，源界是其值域。 -/
theoremₛ stacking_principal_range_cofinal_l
    {κ γ α A B j E a G V F p : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (real : Dj_real_d (ZF.modelsKP Z) κ A γ α B j A G V F)
    (main : Dj_principal_d κ α A G V F p) : Ra_cofinal_d V p := by
  let closed := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1
  intro y yV
  obtain_dep ⟨t, ty⟩ := real.onto_l Z yV
  have fA := ((pool.read t.fn).mp t.member).2
  obtain_dep ⟨D, dA, ran⟩ := closed.exists_l (ZF.modelsKP Z) .range fA fA fA
  obtain_dep ⟨W, _, dW⟩ := main.1.2.1 D dA
  obtain_dep ⟨_, g, gG, const, _, _, _⟩ := (main.2 D W).mp dW
  let s : Dj_term_m G α := ⟨g, t.pt, gG, t.index⟩
  have sW : s.value F W := real.const_at_l Z main t.index gG const dW
  have test := real.simultaneous_l Z (x := t) (y := s) t.index rfl rfl
    (real.member _ _ t.member gG)
  obtain_dep ⟨i, iκ, reads⟩ := real.realize_l Z (real.principal_l Z (real.sub _ t.index)) test
  obtain_dep ⟨x, _, ix⟩ := (real.functions _ t.member).2.1 i iκ
  have hit := (reads x D ix (const i iκ)).mp ((ran x).mpr ⟨i, ix⟩)
  exact ⟨D, W, dW, (real.member_l Z (x := t) (y := s) ty sW).mpr hit⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
