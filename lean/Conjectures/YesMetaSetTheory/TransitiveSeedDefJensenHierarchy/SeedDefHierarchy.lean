import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.DefSuccessor
import YesMetaZFC.SetTheory.Ord.Recursion

/-! # 从给定集合起步的内部 Def 历史 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

section Syntax
variable {C : OrderedPairConvention} (I : C.Interpretation M)

set_predicate Jrdef_history_d / jrdef_history_m (ω S H Y) in M using I :=
  ⟪∀ x, x ∈ Y ↔ x ∈ S ∨ ∃ b U D, Formula.satisfies_orderedPairMem_iff(b, U, H) ∧
    Jdef_step_d(ω, U, D) ∧ x ∈ D⟫

private noncomputable def jrdef_history_s : BinarySchema 2 :=
  ⟨closedₛ[jrdef_history_m_freeClosed (C := C) (.bound (2 : Fin 4))
      (.bound 3) (.bound 1) .newest rfl rfl rfl rfl]
    jrdef_history_m (C := C) (.bound 2) (.bound 3) (.bound 1) .newest⟩

private theorem jrdef_history_schema_l (hE : Extensional M) (η : Env M 2) :
    (jrdef_history_s (C := C)).denote η =
      Jrdef_history_d I (η.bound 0) (η.bound 1) := by
  funext H Y
  apply propext
  rw [jrdef_history_s, BinarySchema.read_open]
  first
  | exact jrdef_history_sat_l I hE ((η.push H).push Y) (.bound 2) (.bound 3) (.bound 1) .newest
  | exact jrdef_history_sat_l I ((η.push H).push Y) (.bound 2) (.bound 3) (.bound 1) .newest

/-- 实际集合函数图见证该层由给定种子起步递归得到。 -/
noncomputable def Jrdef_value_d (ω S a U : M.Domain) : Prop :=
  M.IsRecursionValue I (Jrdef_history_d I ω S) a U

noncomputable def jrdef_value_m {d} (ω S a U : Term d) : Formula 1 d :=
  Formula.isRecursionValue C (jrdef_history_s (C := C))
    (Definitional.TermVector.ofFn (Fin.cases ω (fun _ : Fin 1 => S))) a U

theoremₛ jrdef_value_m_freeClosed {d} (ω S a U : Term d)
    (hω : ω.freeSupport = []) (hS : S.freeSupport = [])
    (ha : a.freeSupport = []) (hU : U.freeSupport = []) :
    (jrdef_value_m (C := C) ω S a U).FreeClosed := by
  have terms : (Definitional.TermVector.ofFn (Fin.cases ω (fun _ : Fin 1 => S))).FreeClosed := by
    intro i
    simp only [Definitional.TermVector.get_ofFn]
    exact Fin.cases hω (fun _ => hS) i
  unfold jrdef_value_m
  balance [Formula.isRecursionValue_freeClosed]

theorem jrdef_value_sat_l (hE : Extensional M) {d} (η : Env M d) (ω S a U : Term d) :
    Formula.satisfies η (jrdef_value_m (C := C) ω S a U) ↔
      Jrdef_value_d I (ω.eval η) (S.eval η) (a.eval η) (U.eval η) := by
  let entries : Fin 2 → Term d := Fin.cases ω (fun _ : Fin 1 => S)
  let terms := Definitional.TermVector.ofFn entries
  have evaluated : (terms.evalEnv η).bound = fun i => (entries i).eval η :=
    funext fun i => congrArg (Definitional.Term.eval η)
      (Definitional.TermVector.get_ofFn entries i)
  change Formula.satisfies η (Formula.isRecursionValue C (jrdef_history_s (C := C)) terms a U) ↔ _
  rw [Formula.satisfies_isRecursionValue_iff I hE,
    jrdef_history_schema_l I hE (terms.evalEnv η), evaluated] <;> rfl

end Syntax

section Recursion
variable (Z : M.Models ZF)

private def jrdef_env_l (ω S : M.Domain) : Env M 2 :=
  ⟨Fin.cases ω (fun _ => S), fun _ => S⟩

private noncomputable def jrdef_step_s : BinarySchema 1 :=
  ⟨closedₛ[jdef_step_m_freeClosed _ _ _ rfl rfl rfl]
    jdef_step_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest⟩

private theorem jrdef_step_schema_l (ω U D : M.Domain) :
    jrdef_step_s.denote (⟨fun _ => ω, fun _ => ω⟩ : Env M 1) U D ↔
      Jdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω U D := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let η : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  rw [jrdef_step_s, BinarySchema.read_open]
  first
  | exact jdef_step_sat_l I Z.1 ((η.push U).push D) (.bound 2) (.bound 1) .newest
  | exact jdef_step_sat_l I ((η.push U).push D) (.bound 2) (.bound 1) .newest

private theoremₛ jrdef_history_func_l (ω S : M.Domain) :
    M.IsClassFunctionOnTransfiniteSequences (kp_pair_l (ZF.modelsKP Z))
      ((jrdef_history_s (C := kpair_convention_l)).denote (jrdef_env_l ω S)) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  rw [jrdef_history_schema_l I Z.1 (jrdef_env_l ω S)]
  change M.IsClassFunctionOnTransfiniteSequences I (Jrdef_history_d I ω S)
  intro H hH
  obtain ⟨a, ha⟩ := hH
  obtain ⟨R, hr⟩ := ZF.exists_range_of_setFunction Z I ha.2.1 ha.2.2
  obtain ⟨B, hb⟩ := ZF.exists_functionalImage Z jrdef_step_s
    (⟨fun _ => ω, fun _ => ω⟩ : Env M 1) R
    (fun U _ => (jdef_exists_l Z ω U).imp (fun D => (jrdef_step_schema_l Z ω U D).mpr))
    (fun U D E hd he => jdef_unique_l Z
      ((jrdef_step_schema_l Z ω U D).mp hd) ((jrdef_step_schema_l Z ω U E).mp he))
  obtainₛ F, hF := ⟪⋃B⟫
  obtainₛ Y, hY := ⟪S ∪ F⟫
  have read (x : M.Domain) : M.mem x F ↔
      ∃ b U D, M.PairMember I b U H ∧ Jdef_step_d I ω U D ∧ M.mem x D := by
    refine (hF x).trans ⟨?_, ?_⟩
    · rintro ⟨D, dB, xD⟩
      obtain ⟨U, uR, hD⟩ := (hb D).mp dB
      obtain ⟨b, row⟩ := (hr U).mp uR
      exact ⟨b, U, D, row, (jrdef_step_schema_l Z ω U D).mp hD, xD⟩
    · rintro ⟨b, U, D, row, hD, xD⟩
      exact ⟨D, (hb D).mpr ⟨U, (hr U).mpr ⟨b, row⟩, (jrdef_step_schema_l Z ω U D).mpr hD⟩, xD⟩
  have desc : Jrdef_history_d I ω S H Y := fun x =>
    (hY x).trans (or_congr_right (read x))
  exact ⟨Y, desc, fun E hE => Z.1.eq_of_same_members E Y (fun x => (hE x).trans (desc x).symm)⟩

private theorem jrdef_value_schema_l (ω S a U : M.Domain) :
    M.IsRecursionValue (kp_pair_l (ZF.modelsKP Z))
      ((jrdef_history_s (C := kpair_convention_l)).denote (jrdef_env_l ω S)) a U ↔
      Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S a U := by
  rw [jrdef_history_schema_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (jrdef_env_l ω S)] <;> rfl

theorem jrdef_value_exists_l (ω S : M.Domain) {a : M.Domain} (oa : M.IsOrdinal a) :
    ∃ U, Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S a U := by
  obtain ⟨U, hU⟩ := ZF.recursionValue_exists Z (kp_pair_l (ZF.modelsKP Z)) (jrdef_env_l ω S)
    jrdef_history_s (jrdef_history_func_l Z ω S) oa
  exact ⟨U, (jrdef_value_schema_l Z ω S a U).mp hU⟩

theorem jrdef_value_unique_l {ω S a U V : M.Domain}
    (hU : Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S a U)
    (hV : Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S a V) : U = V :=
  ZF.recursionValue_unique Z (kp_pair_l (ZF.modelsKP Z)) (jrdef_env_l ω S)
    jrdef_history_s (jrdef_history_func_l Z ω S)
    ((jrdef_value_schema_l Z ω S a U).mpr hU) ((jrdef_value_schema_l Z ω S a V).mpr hV)

theorem jrdef_value_equation_l {ω S a U : M.Domain}
    (hU : Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S a U) (x : M.Domain) :
    M.mem x U ↔ M.mem x S ∨ ∃ b V D, M.mem b a ∧
      Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S b V ∧
      Jdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω V D ∧ M.mem x D := by
  obtain ⟨F, hF, read⟩ := hU
  refine (read x).trans (or_congr_right ?_)
  constructor
  · rintro ⟨b, V, D, row, hD, xD⟩
    have hb := (hF.1.2.2 b).mpr ⟨V, row⟩
    exact ⟨b, V, D, hb, hF.recursionValue_of_pairMember hb row, hD, xD⟩
  · rintro ⟨b, V, D, hb, hV, hD, xD⟩
    obtain ⟨W, row⟩ := (hF.1.2.2 b).mp hb
    have hW := hF.recursionValue_of_pairMember hb row
    have eq := jrdef_value_unique_l Z hW hV
    exact ⟨b, V, D, eq ▸ row, hD, xD⟩

end Recursion
end YesMetaZFC.SetTheory.InnerModel.Relative
