import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullExistence

/-! # Devlin V.2.16：一般不可分辨元的最小 Jensen 层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) (ext : Extensional M) in
/-- 候选由真实层、纯语言不可分辨集及指定序型的实际枚举给出。 -/
set_predicate Devlin_indiscernible_candidate_d / devlin_indiscernible_candidate_m (ω θ α) in M using I, ext :=
  ⟪Formula.satisfies_isOrdinal_iff(α) ∧ ∃ A H E c R b,
    Jh_value_d(α,A) ∧ Smem_d(c,A,R) ∧ b ∈ A ∧ Formula.satisfies_isEmpty_iff(b) ∧ H ⊆ A ∧
    Formula.satisfies_isBijectionFromTo_iff(E,θ,H) ∧
    Formula.satisfies_isIncreasingOrdinalSequence_iff(E,θ) ∧
    mc_indiscernible_sat_l(ω,c,A,b,b,H)⟫

variable (Z : M.Models ZF)

/-- 在原索引的后继中分离一般候选，并取该内部集合的成员极小元。 -/
theoremₛ sharp_devlin_indiscernible_minimum_l {ω θ α : M.Domain} (oα : M.IsOrdinal α)
    (initial : Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ α) :
    ∃ a, Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ a ∧
      ∀ β, M.mem β a → ¬ Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ β := by
  obtainₛ σ, step := ⟪succₛ(α)⟫ via (ZF.modelsKP Z)
  let ψ : UnarySchema 2 := {
    code := closedₛ devlin_indiscernible_candidate_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases θ (fun _ => ω), fun _ => α⟩
  have sat x : ψ.denote ρ x ↔ Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ x :=
    readₛ devlin_indiscernible_candidate_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ..
  obtain_dep ⟨T, spec⟩ := ZF.separation_exists_d Z ψ ρ σ
  have inhabited : ∃ x, M.mem x T :=
    ⟨α, (spec α).mpr ⟨step.predecessor_mem, (sat α).mpr initial⟩⟩
  obtain_dep ⟨a, aT, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) inhabited
  obtain ⟨aσ, hit⟩ := (spec a).mp aT
  have oσ := KP.successor_isOrdinal (ZF.modelsKP Z) oα step
  exact ⟨a, (sat a).mp hit, fun β ba valid =>
    least β ((spec β).mpr ⟨oσ.transitive a aσ β ba, (sat β).mpr valid⟩) ba⟩

end YesMetaZFC.SetTheory.InnerModel
