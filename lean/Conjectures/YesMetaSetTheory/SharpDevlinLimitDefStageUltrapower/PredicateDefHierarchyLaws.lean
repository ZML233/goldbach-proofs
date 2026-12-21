import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefInternalInduction

/-! # 带谓词 Def 层的零层、后继与极限公式 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

private theoremₛ jpdef_next_trans_l {ω U D : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet U) (next : Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U D) :
    M.MemberSubset U D ∧ M.TransitiveSet D ∧ M.mem U D := by
  obtain_dep ⟨T, trace, step⟩ := next
  have sub : M.MemberSubset T U := fun x hx => ((trace x).mp hx).1
  obtain ⟨inc, closed, inside, _⟩ := jpdef_transitive_l Z hw tr sub step
  exact ⟨inc, closed, inside⟩

theoremₛ jpdef_value_zero_l {ω a Y : M.Domain} (empty : ∀ x, ¬ M.mem x a)
    (hY : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a Y) (x : M.Domain) : ¬ M.mem x Y := by
  intro hx
  obtain ⟨b, hb, _⟩ := (jpdef_value_equation_l Z P ρ hY x).mp hx
  exact empty b hb

theoremₛ jpdef_value_mono_l {ω a b U Y : M.Domain}
    (index : M.MemberSubset a b) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U)
    (hY : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b Y) : M.MemberSubset U Y := by
  intro x hx
  obtain ⟨c, hc, rest⟩ := (jpdef_value_equation_l Z P ρ hU x).mp hx
  exact (jpdef_value_equation_l Z P ρ hY x).mpr ⟨c, index c hc, rest⟩

theoremₛ jpdef_value_trans_l (_wf : WellFounded M.mem) {ω a Y : M.Domain}
    (hw : M.IsOmega ω) (hY : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a Y) : M.TransitiveSet Y :=
  jpdef_value_trans_induction_l Z P ρ hw hY

/-- 严格较早的载体本身是后来层的元素。 -/
theoremₛ jpdef_value_mem_l (wf : WellFounded M.mem) {ω a b U Y : M.Domain}
    (hw : M.IsOmega ω) (ab : M.mem a b) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U)
    (hY : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b Y) : M.mem U Y := by
  obtain ⟨D, hD⟩ := jpdef_next_exists_l Z P ρ ω U
  have inside := (jpdef_next_trans_l Z P ρ hw (jpdef_value_trans_l Z P ρ wf hw hU) hD).2.2
  exact (jpdef_value_equation_l Z P ρ hY U).mpr ⟨a, ab, U, D, hU, hD, inside⟩

/-- 紧邻后继是以原谓词在当前载体上的迹所取的 Def。 -/
theoremₛ jpdef_value_successor_zf_l {ω a b U Y : M.Domain}
    (hw : M.IsOmega ω) (hs : M.SuccessorOf b a)
    (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) (hY : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b Y) :
    Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U Y := by
  obtain ⟨D, hD⟩ := jpdef_next_exists_l Z P ρ ω U
  have inc := (jpdef_next_trans_l Z P ρ hw (jpdef_value_trans_induction_l Z P ρ hw hU) hD).1
  have same : Y = D := Z.1.eq_of_same_members Y D fun x => by
    constructor
    · intro hx
      obtain ⟨c, hc, V, E, hV, hE, hxE⟩ := (jpdef_value_equation_l Z P ρ hY x).mp hx
      rcases (hs c).mp hc with hc | eq
      · exact inc x ((jpdef_value_equation_l Z P ρ hU x).mpr ⟨c, hc, V, E, hV, hE, hxE⟩)
      · have eqIndex := Z.1.eq_of_same_members c a eq
        subst c
        have eqCarrier := jpdef_value_unique_l Z P ρ hV hU
        subst V
        exact jpdef_next_unique_l Z P ρ hE hD ▸ hxE
    · intro hx
      exact (jpdef_value_equation_l Z P ρ hY x).mpr ⟨a, hs.predecessor_mem, U, D, hU, hD, hx⟩
  exact same.symm ▸ hD

theoremₛ jpdef_value_successor_l (_wf : WellFounded M.mem) {ω a b U Y : M.Domain}
    (hw : M.IsOmega ω) (hs : M.SuccessorOf b a)
    (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) (hY : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b Y) :
    Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U Y :=
  jpdef_value_successor_zf_l Z P ρ hw hs hU hY

/-- 极限层恰是各严格较早层的并。 -/
theoremₛ jpdef_value_limit_l {ω a Y : M.Domain} (lim : M.IsLimitOrdinal a)
    (hY : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a Y) (x : M.Domain) :
    M.mem x Y ↔ ∃ b, M.mem b a ∧ ∃ U, Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b U ∧ M.mem x U := by
  constructor
  · intro hx
    obtain ⟨b, hb, U, D, hU, hD, hxD⟩ := (jpdef_value_equation_l Z P ρ hY x).mp hx
    obtain ⟨c, hc, bc⟩ := lim.2.2 b hb
    obtain ⟨V, hV⟩ := jpdef_value_exists_l Z P ρ ω (lim.1.mem hc)
    exact ⟨c, hc, V, hV, (jpdef_value_equation_l Z P ρ hV x).mpr ⟨b, bc, U, D, hU, hD, hxD⟩⟩
  · rintro ⟨b, hb, U, hU, hx⟩
    exact jpdef_value_mono_l Z P ρ (lim.1.transitive b hb) hU hY x hx

end YesMetaZFC.SetTheory.InnerModel
