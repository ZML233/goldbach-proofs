import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullRange
import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalChart

/-! # Devlin 的参数壳及其最小序数的一阶判据 -/

namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project Internal

universe u

variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
/-- 背景模型内的公式码从两个参数块求得壳中的一个值。 -/
set_predicate Sharp_hull_seed_value_d / sharp_hull_seed_value_m (ω c C u γ U x) in M using I :=
  ⟪∃ B, (∀ b, b ∈ B ↔ b ∈ γ ∨ b ∈ U) ∧ et_seed_eval_sat_l(ω,c,C,u,B,x)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 坐标是壳中严格高于临界点的最小序数。 -/
set_predicate Sharp_hull_coordinate_d / sharp_hull_coordinate_m (ω c C u γ U y) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(y) ∧ γ ∈ y ∧ Sharp_hull_seed_value_d(ω,c,C,u,γ,U,y) ∧
    ∀ x ∈ y, Sharp_hull_seed_value_d(ω,c,C,u,γ,U,x) → x ∈ γ⟫

theoremₛ Sharp_hull_coordinate_d.unique_l (Z : M.Models ZF) {ω c C u γ U x y : M.Domain}
    (left : Sharp_hull_coordinate_d (kp_pair_l (ZF.modelsKP Z)) ω c C u γ U x)
    (right : Sharp_hull_coordinate_d (kp_pair_l (ZF.modelsKP Z)) ω c C u γ U y) :
    x = y := by
  let k := ZF.modelsKP Z
  rcases KP.ordinal_trichotomy_l k left.1 right.1 with eq | xy | yx
  · exact eq
  · exact (KP.mem_irrefl_d k x
      (left.1.transitive γ left.2.1 x (right.2.2.2 x xy left.2.2.1))).elim
  · exact (KP.mem_irrefl_d k y
      (right.1.transitive γ right.2.1 y (left.2.2.2 y yx right.2.2.1))).elim

variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 内部公式取值与同一个原壳逐点相等。标准 ω 用于从内部码读回有限公式。 -/
theoremₛ SharpOrdinalHull_d.seed_value_iff_l (Z : M.Models ZF) {ω c R U X : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R)
    (tr : M.TransitiveSet C) {γ : (rt_model_l C hn).Domain}
    (base : (rt_model_l C hn).Domain) (empty : ∀ y, ¬ M.mem y base.val)
    (shell : SharpOrdinalHull_d hn γ U X) (x : (rt_model_l C hn).Domain) :
    Sharp_hull_seed_value_d (kp_pair_l (ZF.modelsKP Z)) ω c C base.val γ.val U x.val ↔
      M.mem x.val X := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let N := rt_model_l C hn
  have block {B : M.Domain} (read : ∀ y, M.mem y B ↔ M.mem y γ.val ∨ M.mem y U) :
      Et_seed_eval_d I ω c C base.val B x.val ↔ M.mem x.val X := by
    have sub : M.MemberSubset B C := fun y hy => ((read y).mp hy).elim
      (tr γ.val γ.property y) (fun h => shell.subset y (shell.tail y h))
    obtain_dep ⟨A, T, S, D, f, flat⟩ := et_flat_exists_l I Z hw c base.property sub
    have seeds : (fun y : N.Domain => M.mem y.val B) =
        (fun y : N.Domain => M.mem y.val γ.val ∨ M.mem y.val U) :=
      funext fun y => propext (read y.val)
    have definable : (SharpDefinableFrom_d (fun y : N.Domain => M.mem y.val B) x) ↔
        M.mem x.val X := by
      rw [seeds]
      exact (sharp_definable_blocks_l _ _ x).trans (shell.generated x).symm
    refine (Et_flat_d.seed_eval_l Z flat (x := x.val)).trans ⟨?_, ?_⟩
    · rintro ⟨t, entry⟩
      exact definable.mp (sharp_definable_of_flat_l Z hw standard model tr base empty flat x entry)
    · intro hx
      exact sharp_flat_of_definable_l Z hw model flat x (definable.mpr hx)
  constructor
  · rintro ⟨B, read, h⟩
    exact (block read).mp h
  · intro hx
    let cut := γ.val
    obtainₛ B, read := ⟪cut ∪ U⟫
    exact ⟨B, read, (block read).mpr hx⟩

/-- 原壳的逆坍缩读出的值满足背景模型的一阶坐标判据。 -/
theoremₛ SharpOrdinalHull_d.coordinate_l (Z : M.Models ZF) {ω c R U X : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R)
    (tr : M.TransitiveSet C) {γ : (rt_model_l C hn).Domain}
    (base : (rt_model_l C hn).Domain) (empty : ∀ y, ¬ M.mem y base.val)
    (shell : SharpOrdinalHull_d hn γ U X) (y : (rt_model_l C hn).Domain)
    (ord : M.IsOrdinal y.val) (above : M.mem γ.val y.val) (inShell : M.mem y.val X)
    (least : ∀ x, M.mem x X → M.mem x y.val → M.mem x γ.val) :
    Sharp_hull_coordinate_d (kp_pair_l (ZF.modelsKP Z)) ω c C base.val γ.val U y.val := by
  refine ⟨ord, above, (shell.seed_value_iff_l Z hw standard model tr base empty y).mpr inShell, ?_⟩
  intro x xy hx
  let p : (rt_model_l C hn).Domain := ⟨x, tr y.val y.property x xy⟩
  exact least x ((shell.seed_value_iff_l Z hw standard model tr base empty p).mp hx) xy

end YesMetaZFC.SetTheory.InnerModel
