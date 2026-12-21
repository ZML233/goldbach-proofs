import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.ClassModel
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # 带集合谓词的 Def 后继 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

section Syntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 以带谓词关系码上的内部公式及内部有限参数图定义子集。 -/
set_predicate Jpdef_subset_d / jpdef_subset_m (ω U T Y) in M using I :=
  ⟪Y ⊆ U ∧ ((∀ x, x ∉ Y) ∨ ∃ c R a i u s,
    Spred_d(c, U, T, R) ∧ (∃ n F r, Sformula_d(ω, a, n, F, r)) ∧
    i ∈ ω ∧ u ∈ U ∧ ∀ x ∈ U, (x ∈ Y ↔ Ssk_wit_d(ω, c, U, u, a, i, s, x)))⟫

set_predicate Jpdef_step_d / jpdef_step_m (ω U T D) in M using I :=
  ⟪∀ Y, Y ∈ D ↔ Jpdef_subset_d(ω, U, T, Y)⟫

end Syntax

section Successor
variable (Z : M.Models ZF)

/-- 对幂集分离，收集由任意合法内部公式码定义的子集。 -/
theoremₛ jpdef_exists_l (ω U T : M.Domain) : ∃ D, Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T D := by
  obtainₛ P, hP := ⟪𝒫(U)⟫
  obtainₛ D, hD := ⟪Y ∈ P | Jpdef_subset_d(ω, U, T, Y)⟫ using ((kp_pair_l (ZF.modelsKP Z)))
  refine ⟨D, fun Y => (hD Y).trans ?_⟩
  exact ⟨And.right, fun h => ⟨(hP Y).mpr h.1, h⟩⟩

theoremₛ jpdef_unique_l {ω U T D E : M.Domain}
    (hd : Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T D) (he : Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T E) :
    D = E :=
  Z.1.eq_of_same_members D E fun Y => (hd Y).trans (he Y).symm

/-- 任意外部有限公式的内部编译码和参数图给出同一个 Def 后继的成员。 -/
theoremₛ jpdef_formula_mem_l {ω U T D Y c R : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U) (hd : Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T D)
    (spec : Spred_d ((kp_pair_l (ZF.modelsKP Z))) c U T R) {n} (φ : UnarySchema n)
    (η : Env (smdl_structure_l ((kp_pair_l (ZF.modelsKP Z))) (R := R) spec.1.2.1) n)
    (cut : ∀ x, M.mem x Y ↔ ∃ hx : M.mem x U, φ.denote η ⟨x, hx⟩) :
    M.mem Y D := by
  obtain_dep ⟨e, heU, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) spec.1.2.1
  have he : Num_d 0 e := fun x hx => minimal x (tr e heU x hx) hx
  obtain_dep ⟨a, _, s, ha, _, _, read⟩ := source_finite_compile_l ((kp_pair_l (ZF.modelsKP Z))) Z hw he heU
    φ.code.erase φ.code.closed (fun i => (η.bound i).val) (fun i => (η.bound i).property)
  refine (hd Y).mpr ⟨fun x hx => ((cut x).mp hx).elim (fun h _ => h),
    Or.inr ⟨c, R, a, e, e, s, spec, ha, num_mem_l Z.1 hw he, heU, ?_⟩⟩
  intro x hx
  have truth : Ssk_wit_d ((kp_pair_l (ZF.modelsKP Z))) ω c U e a e s x ↔ φ.denote η ⟨x, hx⟩ :=
    (read U c R spec.1 (fun _ h => h) η (fun _ => rfl) ⟨x, hx⟩).trans
      (UnarySchema.denote_iff φ η ⟨x, hx⟩).symm
  exact (cut x).trans
    ((show (∃ hx' : M.mem x U, φ.denote η ⟨x, hx'⟩) ↔ φ.denote η ⟨x, hx⟩ from
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩).trans truth.symm)

/-- 给定公式和有限参数，实际分离出其真值集合，并验证该集合属于 Def 后继。 -/
theoremₛ jpdef_formula_exists_l {ω U T D c R : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U) (hd : Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T D)
    (spec : Spred_d ((kp_pair_l (ZF.modelsKP Z))) c U T R) {n} (φ : UnarySchema n)
    (η : Env (smdl_structure_l ((kp_pair_l (ZF.modelsKP Z))) (R := R) spec.1.2.1) n) :
    ∃ Y, M.mem Y D ∧ ∀ x, M.mem x Y ↔ ∃ hx : M.mem x U, φ.denote η ⟨x, hx⟩ := by
  let ρ : Env M (n + 2) := ((image_env_l Subtype.val η).push R).push U
  let slots : Fin (n + 1) → Term (n + 3) :=
    Fin.cases .newest (fun i => .bound i.succ.succ.succ)
  let q := rr_rel_m kpair_convention_l φ.code.erase (.bound 1) (.bound 2) slots
  have closed : q.FreeClosed := rr_rel_closed_l kpair_convention_l φ.code.erase φ.code.closed
    (.bound 1) (.bound 2) slots rfl rfl (Fin.cases rfl (fun _ => rfl))
  let ψ : UnarySchema (n + 2) := ⟨closedₛ[closed] q⟩
  obtain ⟨Y, hY⟩ := ZF.separation_exists_d Z ψ ρ U
  have read (x : M.Domain) (hx : M.mem x U) : ψ.denote ρ x ↔ φ.denote η ⟨x, hx⟩ := by
    refine (UnarySchema.read_open q closed ρ x).trans ?_
    exact (rr_rel_sat_l ((kp_pair_l (ZF.modelsKP Z))) spec.1.2.1 φ.code.erase φ.code.closed (η.push ⟨x, hx⟩) (ρ.push x)
      (.bound 1) (.bound 2) slots rfl rfl (Fin.cases rfl (fun _ => rfl))).trans
      (UnarySchema.denote_iff φ η ⟨x, hx⟩).symm
  have cut (x : M.Domain) : M.mem x Y ↔ ∃ hx : M.mem x U, φ.denote η ⟨x, hx⟩ :=
    (hY x).trans ⟨fun ⟨hx, test⟩ => ⟨hx, (read x hx).mp test⟩,
      fun ⟨hx, test⟩ => ⟨hx, (read x hx).mpr test⟩⟩
  exact ⟨Y, jpdef_formula_mem_l Z hw tr hd spec φ η cut, cut⟩

end Successor

section ClassModel
variable (Z : M.Models ZF) {n : Nat} (P : UnarySchema n) (ρ : Env M n)

/-- 在类谓词并类中先构造载体的实际谓词迹，再收集相应的 Def 后继。
    两个集合和内部的 ω 都属于并类，Def 集合另给出一个包含它的 Jensen 层。 -/
theoremₛ lp_predicate_def_successor_l (U : ((lp_model_l Z P ρ)).Domain) :
    ∃ (T ω D : ((lp_model_l Z P ρ)).Domain) (a X : M.Domain),
      (∀ x : ((lp_model_l Z P ρ)).Domain, ((lp_model_l Z P ρ)).mem x T ↔ ((lp_model_l Z P ρ)).mem x U ∧ P.denote ρ x.val) ∧
      ((lp_model_l Z P ρ)).IsOmega ω ∧ Jpdef_step_d (kp_pair_l (ZF.modelsKP ((lp_model_zf_l Z (φ := P) (ρ := ρ))))) ω U T D ∧
      M.IsOrdinal a ∧ Jp_value_d P ρ a X ∧ M.mem D.val X := by
  obtain_dep ⟨t, ht, cut⟩ := lp_predicate_trace_l (ZF.models_kpi_l Z) U.property
  let T : ((lp_model_l Z P ρ)).Domain := ⟨t, ht⟩
  obtain ⟨ω, hw⟩ := ZF.exists_omega ((lp_model_zf_l Z (φ := P) (ρ := ρ)))
  obtain ⟨D, hd⟩ := jpdef_exists_l ((lp_model_zf_l Z (φ := P) (ρ := ρ))) ω U T
  obtain_dep ⟨a, X, oa, level, inside⟩ := D.property
  exact ⟨T, ω, D, a, X, fun x => cut x.val, hw, hd, oa, level, inside⟩

end ClassModel
end YesMetaZFC.SetTheory.InnerModel
