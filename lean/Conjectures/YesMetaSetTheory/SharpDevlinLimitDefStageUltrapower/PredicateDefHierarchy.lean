import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.PredicateDefSuccessor
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion

/-! # 带谓词 Def 层的实际超限历史 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

section Syntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {n : Nat} (P : UnarySchema n)

/-- 截出原谓词在载体上的迹，再对带迹结构取 Def。 -/
set_predicate Jpdef_next_d / jpdef_next_m (p:assign[n] ω U D) in M using I, P :=
  ⟪∃ T, (∀ x, x ∈ T ↔ x ∈ U ∧ pred_sat_l(p, x)) ∧ Jpdef_step_d(ω, U, T, D)⟫

/-- 对实际层函数图，取各已构造层的 Def 后继之并。 -/
set_predicate Jpdef_history_d / jpdef_history_m (p:assign[n] ω H Y) in M using I, P :=
  ⟪∀ x, x ∈ Y ↔ ∃ b U D, Formula.satisfies_orderedPairMem_iff(b, U, H) ∧
    Jpdef_next_d(p, ω, U, D) ∧ x ∈ D⟫

private def jpdef_params_l (n : Nat) : Fin n → Term (n + 3) :=
  fun i => .bound i.succ.succ.succ

private noncomputable def jpdef_next_s : BinarySchema (n + 1) :=
  ⟨closedₛ[jpdef_next_m_freeClosed P _ _ _ _ (fun _ => rfl) rfl rfl rfl]
    jpdef_next_m (𝒞 := 𝒞) P (jpdef_params_l n) (.bound 2) (.bound 1) .newest⟩

private theoremₛ jpdef_next_schema_l (hE : Extensional M) (ρ : Env M n) (ω U D : M.Domain) :
    (jpdef_next_s (𝒞 := 𝒞) P).denote (ρ.push ω) U D ↔ Jpdef_next_d I P ρ ω U D := by
  rw [jpdef_next_s, BinarySchema.read_open]
  first
  | exact jpdef_next_sat_l I P hE (((ρ.push ω).push U).push D) (jpdef_params_l n) (.bound 2) (.bound 1) .newest
  | exact jpdef_next_sat_l I P (((ρ.push ω).push U).push D) (jpdef_params_l n) (.bound 2) (.bound 1) .newest

noncomputable def jpdef_history_s : BinarySchema (n + 1) :=
  ⟨closedₛ[jpdef_history_m_freeClosed P _ _ _ _ (fun _ => rfl) rfl rfl rfl]
    jpdef_history_m (𝒞 := 𝒞) P (jpdef_params_l n) (.bound 2) (.bound 1) .newest⟩

theoremₛ jpdef_history_schema_l (hE : Extensional M) (ρ : Env M n) (ω H Y : M.Domain) :
    (jpdef_history_s (𝒞 := 𝒞) P).denote (ρ.push ω) H Y ↔ Jpdef_history_d I P ρ ω H Y := by
  rw [jpdef_history_s, BinarySchema.read_open]
  first
  | exact jpdef_history_sat_l I P hE (((ρ.push ω).push H).push Y) (jpdef_params_l n) (.bound 2) (.bound 1) .newest
  | exact jpdef_history_sat_l I P (((ρ.push ω).push H).push Y) (jpdef_params_l n) (.bound 2) (.bound 1) .newest

/-- 层值由一份真实的内部序数函数图给出。 -/
noncomputable def Jpdef_value_d (ρ : Env M n) (ω a Y : M.Domain) : Prop :=
  M.IsRecursionValue I ((jpdef_history_s (𝒞 := 𝒞) P).denote (ρ.push ω)) a Y

end Syntax

section Recursion
variable (Z : M.Models ZF) {n : Nat} (P : UnarySchema n) (ρ : Env M n)

theoremₛ jpdef_next_exists_l (ω U : M.Domain) :
    ∃ D, Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U D := by
  obtain ⟨T, trace⟩ := ZF.separation_exists_d Z P ρ U
  obtain ⟨D, step⟩ := jpdef_exists_l Z ω U T
  exact ⟨D, T, trace, step⟩

theoremₛ jpdef_next_unique_l {ω U D E : M.Domain}
    (hD : Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U D) (hE : Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U E) : D = E := by
  obtain_dep ⟨T, ht, hd⟩ := hD
  obtain_dep ⟨S, hs, he⟩ := hE
  have same : S = T := Z.1.eq_of_same_members S T (fun x => (hs x).trans (ht x).symm)
  subst S
  exact jpdef_unique_l Z hd he

private theoremₛ jpdef_history_func_l (ω : M.Domain) :
    M.IsClassFunctionOnTransfiniteSequences ((kp_pair_l (ZF.modelsKP Z)))
      ((jpdef_history_s (𝒞 := kpair_convention_l) P).denote (ρ.push ω)) := by
  intro H hH
  obtain ⟨a, ha⟩ := hH
  obtain ⟨R, hr⟩ := ZF.exists_range_of_setFunction Z ((kp_pair_l (ZF.modelsKP Z))) ha.2.1 ha.2.2
  let F := (jpdef_next_s (𝒞 := kpair_convention_l) P)
  have success (U D : M.Domain) : F.denote (ρ.push ω) U D ↔ Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U D :=
    jpdef_next_schema_l ((kp_pair_l (ZF.modelsKP Z))) P Z.1 ρ ω U D
  obtain ⟨B, hb⟩ := ZF.exists_functionalImage Z F (ρ.push ω) R
    (fun U _ => (jpdef_next_exists_l Z P ρ ω U).imp (fun D => (success U D).mpr))
    (fun U D E d e => jpdef_next_unique_l Z P ρ ((success U D).mp d) ((success U E).mp e))
  obtainₛ Y, hy := ⟪⋃B⟫
  have description : Jpdef_history_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω H Y := by
    intro x
    constructor
    · intro hx
      obtain ⟨D, dB, xD⟩ := (hy x).mp hx
      obtain ⟨U, uR, defD⟩ := (hb D).mp dB
      obtain ⟨b, row⟩ := (hr U).mp uR
      exact ⟨b, U, D, row, (success U D).mp defD, xD⟩
    · rintro ⟨b, U, D, row, defD, xD⟩
      exact (hy x).mpr ⟨D, (hb D).mpr ⟨U, (hr U).mpr ⟨b, row⟩, (success U D).mpr defD⟩, xD⟩
  let t D := jpdef_history_schema_l ((kp_pair_l (ZF.modelsKP Z))) P Z.1 ρ ω H D
  exact ⟨Y, (t Y).mpr description, fun D hD =>
    Z.1.eq_of_same_members D Y fun x => ((t D).mp hD x).trans (description x).symm⟩

/-- 在每个内部序数处实际构造一份历史和一个带谓词 Def 层。 -/
theoremₛ jpdef_value_exists_l (ω : M.Domain) {a : M.Domain} (oa : M.IsOrdinal a) :
    ∃ Y, Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a Y :=
  ZF.recursionValue_exists Z ((kp_pair_l (ZF.modelsKP Z))) (ρ.push ω) (jpdef_history_s (𝒞 := kpair_convention_l) P)
    (jpdef_history_func_l Z P ρ ω) oa

theoremₛ jpdef_value_unique_l {ω a U V : M.Domain}
    (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) (hV : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a V) :
    U = V :=
  ZF.recursionValue_unique Z ((kp_pair_l (ZF.modelsKP Z))) (ρ.push ω) (jpdef_history_s (𝒞 := kpair_convention_l) P)
    (jpdef_history_func_l Z P ρ ω) hU hV

/-- 递归历史的实际值域收集 a 之前的全部层载体。 -/
theoremₛ jpdef_value_range_l {ω a U : M.Domain} (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) :
    ∃ R, ∀ V, M.mem V R ↔ ∃ b, M.mem b a ∧ Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b V := by
  obtain ⟨F, hF, _⟩ := hU
  obtain ⟨R, hr⟩ := ZF.exists_range_of_setFunction Z ((kp_pair_l (ZF.modelsKP Z))) hF.1.2.1 hF.1.2.2
  refine ⟨R, fun V => (hr V).trans ⟨?_, ?_⟩⟩
  · rintro ⟨b, row⟩
    have hb := (hF.1.2.2 b).mpr ⟨V, row⟩
    exact ⟨b, hb, hF.recursionValue_of_pairMember hb row⟩
  · rintro ⟨b, hb, hV⟩
    obtain ⟨W, row⟩ := (hF.1.2.2 b).mp hb
    have hW : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b W := hF.recursionValue_of_pairMember hb row
    have same := jpdef_value_unique_l Z P ρ hW hV
    exact ⟨b, same ▸ row⟩

/-- 通过内部历史读出所有前驱 Def 后继的并。 -/
theoremₛ jpdef_value_equation_l {ω a Y : M.Domain}
    (hY : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a Y) (x : M.Domain) :
    M.mem x Y ↔ ∃ b, M.mem b a ∧ ∃ U D,
      Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b U ∧ Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U D ∧ M.mem x D := by
  obtain ⟨F, hF, hop⟩ := hY
  have read := (jpdef_history_schema_l ((kp_pair_l (ZF.modelsKP Z))) P Z.1 ρ ω F Y).mp hop x
  refine read.trans ⟨?_, ?_⟩
  · rintro ⟨b, U, D, row, hD, hxD⟩
    have hb := (hF.1.2.2 b).mpr ⟨U, row⟩
    exact ⟨b, hb, U, D, hF.recursionValue_of_pairMember hb row, hD, hxD⟩
  · rintro ⟨b, hb, U, D, hU, hD, hxD⟩
    obtain ⟨V, row⟩ := (hF.1.2.2 b).mp hb
    have hV : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b V := hF.recursionValue_of_pairMember hb row
    have same := jpdef_value_unique_l Z P ρ hV hU
    subst V
    exact ⟨b, U, D, row, hD, hxD⟩

end Recursion
end YesMetaZFC.SetTheory.InnerModel
