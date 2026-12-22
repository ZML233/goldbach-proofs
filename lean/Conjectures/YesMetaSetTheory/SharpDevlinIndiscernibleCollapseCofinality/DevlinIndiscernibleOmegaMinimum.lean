import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleMinimum

/-! # Devlin V.2.16(c)：同一层的第 ω 个坐标的最小性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) (ext : Extensional M) in
/-- 固定实际模型和纯语言赋值后，指定第 `ω` 个坐标的候选仍是一阶关系。 -/
set_predicate Devlin_omega_coordinate_d / devlin_omega_coordinate_m (ω θ C c b x) in M using I, ext :=
  ⟪∃ H E, H ⊆ C ∧ Formula.satisfies_isBijectionFromTo_iff(E,θ,H) ∧
    Formula.satisfies_isIncreasingOrdinalSequence_iff(E,θ) ∧ mc_indiscernible_sat_l(ω,c,C,b,b,H) ∧
    Formula.satisfies_orderedPairMem_iff(ω,x,E)⟫

variable (Z : M.Models ZF)

/-- 对初始坐标的后继作分离，取第 `ω` 个坐标最小的实际枚举。
    原层、实际关系码、长度及纯公式真值均固定在分离图式中。 -/
theoremₛ sharp_devlin_omega_coordinate_minimum_l {ω θ C c b H E : M.Domain}
    (wθ : M.mem ω θ) (sub : M.MemberSubset H C)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C b b H) :
    ∃ y U G, M.MemberSubset U C ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ U ∧
      M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G θ ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C b b U ∧
      Rd_entry_d ω y G ∧ (∀ x, M.mem x y → ¬ Devlin_omega_coordinate_d (kp_pair_l (ZF.modelsKP Z)) ω θ C c b x) := by
  obtain_dep ⟨x, _, wx⟩ := en.1.1.2.2 ω wθ
  have ox := inc.1.2 ω wθ x wx
  have initial : Devlin_omega_coordinate_d (kp_pair_l (ZF.modelsKP Z)) ω θ C c b x := ⟨H, E, sub, en, inc, ind, wx⟩
  obtainₛ σ, step := ⟪succₛ(x)⟫ via (ZF.modelsKP Z)
  let ψ : UnarySchema 5 := {
    code := closedₛ devlin_omega_coordinate_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 5 := ⟨fun i => [b, c, C, θ, ω].get i, fun _ => x⟩
  have sat z : ψ.denote ρ z ↔ Devlin_omega_coordinate_d (kp_pair_l (ZF.modelsKP Z)) ω θ C c b z :=
    readₛ devlin_omega_coordinate_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ..
  obtain_dep ⟨T, spec⟩ := ZF.separation_exists_d Z ψ ρ σ
  have inhabited : ∃ z, M.mem z T := ⟨x, (spec x).mpr ⟨step.predecessor_mem, (sat x).mpr initial⟩⟩
  obtain_dep ⟨y, yT, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) inhabited
  obtain ⟨yσ, hit⟩ := (spec y).mp yT
  obtain_dep ⟨U, G, UC, bij, growing, compare, row⟩ := (sat y).mp hit
  have oσ := KP.successor_isOrdinal (ZF.modelsKP Z) ox step
  exact ⟨y, U, G, UC, bij, growing, compare, row, fun z zy valid =>
    least z ((spec z).mpr ⟨oσ.transitive y yσ z zy, (sat z).mpr valid⟩) zy⟩

end YesMetaZFC.SetTheory.InnerModel
