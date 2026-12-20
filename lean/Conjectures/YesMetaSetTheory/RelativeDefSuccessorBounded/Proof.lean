import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource

/-! # Def 后继的模型内构造 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

section Syntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- `Y` 由 `U` 的隶属结构上的一个内部公式定义。参数图有内部有限长度。
空集分支也给出 `Def(∅) = {∅}` 的成员条件。 -/
set_predicate Jdef_subset_d / jdef_subset_m (ω U Y) in M using I :=
  ⟪Y ⊆ U ∧ ((∀ x, x ∉ Y) ∨ ∃ c R a i u s,
    Smem_d(c, U, R) ∧ (∃ n F r, Sformula_d(ω, a, n, F, r)) ∧ i ∈ ω ∧ u ∈ U ∧
    ∀ x ∈ U, (x ∈ Y ↔ Ssk_wit_d(ω, c, U, u, a, i, s, x)))⟫

set_predicate Jdef_step_d / jdef_step_m (ω U D) in M using I :=
  ⟪∀ Y, Y ∈ D ↔ Jdef_subset_d(ω, U, Y)⟫

end Syntax

section Successor
variable (hZF : M.Models ZF)

/-- 用同一个分离实例收集所有内部可定义子集，包含内部非标准长的公式和参数。 -/
theoremₛ jdef_exists_l (ω U : M.Domain) : ∃ D, Jdef_step_d (kp_pair_l (ZF.modelsKP hZF)) ω U D := by
  obtainₛ P, hP := ⟪𝒫(U)⟫
  obtainₛ D, hD := ⟪Y ∈ P | Jdef_subset_d(ω, U, Y)⟫ using (kp_pair_l (ZF.modelsKP hZF))
  refine ⟨D, fun Y => (hD Y).trans ?_⟩
  exact ⟨And.right, fun h => ⟨(hP Y).mpr h.1, h⟩⟩

theoremₛ jdef_unique_l {ω U D E : M.Domain} (hd : Jdef_step_d (kp_pair_l (ZF.modelsKP hZF)) ω U D)
    (he : Jdef_step_d (kp_pair_l (ZF.modelsKP hZF)) ω U E) : D = E :=
  hZF.1.eq_of_same_members D E (fun Y => (hd Y).trans (he Y).symm)

theoremₛ jdef_empty_l {ω U D : M.Domain} (hd : Jdef_step_d (kp_pair_l (ZF.modelsKP hZF)) ω U D)
    (empty : ∀ x, ¬ M.mem x U) (Y : M.Domain) : M.mem Y D ↔ Y = U := by
  refine (hd Y).trans ⟨fun h => hZF.1.eq_of_same_members Y U (fun x => ?_), ?_⟩
  · exact ⟨h.1 x, fun hx => (empty x hx).elim⟩
  · rintro rfl
    exact ⟨fun _ h => h, Or.inl empty⟩

/-- 原语言中用有限参数定义出的子集确实属于统一构造的 `Def(U)`。 -/
theoremₛ jdef_formula_mem_l {ω U D Y : M.Domain} (hw : M.IsOmega ω)
    (ht : M.TransitiveSet U) (hd : Jdef_step_d (kp_pair_l (ZF.modelsKP hZF)) ω U D)
    (hn : Nonempty {x : M.Domain // M.mem x U}) {d : Nat}
    (φ : UnarySchema d) (ρ : Env (rt_model_l U hn) d)
    (hY : ∀ x, M.mem x Y ↔ ∃ hx : M.mem x U, φ.denote ρ ⟨x, hx⟩) : M.mem Y D := by
  let hp := ZF.modelsKP hZF
  have ne : ∃ x, M.mem x U := hn.elim (fun x => ⟨x.val, x.property⟩)
  obtain_dep ⟨e, heU, heMin⟩ := KP.mem_minimal_exists_d hp ne
  have he : Num_d 0 e := fun x hx => heMin x (ht e heU x hx) hx
  obtain_dep ⟨c, R, hm, hrel⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP hZF)) hZF ne
  have hmem : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c U R := ⟨hm, hrel⟩
  obtain_dep ⟨a, _, s, ha, _, _, read⟩ := source_finite_compile_l (kp_pair_l (ZF.modelsKP hZF)) hZF hw he heU
    φ.code.erase φ.code.closed (fun i => (ρ.bound i).val) (fun i => (ρ.bound i).property)
  refine (hd Y).mpr ⟨(fun x hx => ((hY x).mp hx).elim (fun h _ => h)),
    Or.inr ⟨c, R, a, e, e, s, hmem, ha, num_mem_l hZF.1 hw he, heU, ?_⟩⟩
  intro x hx
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) hm.2.1) d := ⟨ρ.bound, ρ.free⟩
  have truth : Ssk_wit_d (kp_pair_l (ZF.modelsKP hZF)) ω c U e a e s x ↔ φ.denote ρ ⟨x, hx⟩ :=
    (read U c R hm (fun _ h => h) η (fun _ => rfl) ⟨x, hx⟩).trans
      ((smem_formula_l (kp_pair_l (ZF.modelsKP hZF)) hmem hn φ.code.erase (ρ.push ⟨x, hx⟩)).symm.trans
        (UnarySchema.denote_iff φ ρ ⟨x, hx⟩).symm)
  exact (hY x).trans ((show (∃ hx' : M.mem x U, φ.denote ρ ⟨x, hx'⟩) ↔
      φ.denote ρ ⟨x, hx⟩ from ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩).trans truth.symm)

theoremₛ jdef_transitive_l {ω U D : M.Domain} (hw : M.IsOmega ω)
    (ht : M.TransitiveSet U) (hd : Jdef_step_d (kp_pair_l (ZF.modelsKP hZF)) ω U D) :
    M.MemberSubset U D ∧ M.TransitiveSet D := by
  have sub : M.MemberSubset U D := by
    intro x hx
    let hn : Nonempty {y : M.Domain // M.mem y U} := ⟨⟨x, hx⟩⟩
    let φ : UnarySchema 1 := { code := .mem 0 1 }
    let ρ : Env (rt_model_l U hn) 1 := ⟨fun _ => ⟨x, hx⟩, fun _ => ⟨x, hx⟩⟩
    have read (y : M.Domain) (hy : M.mem y U) : φ.denote ρ ⟨y, hy⟩ ↔ M.mem y x := by
      simp only [φ, schema_eval, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
        Term.eval_bound_one_push, Term.eval_bound_zero_push] <;> rfl
    exact jdef_formula_mem_l hZF hw ht hd hn φ ρ (fun y =>
      ⟨fun hy => ⟨ht x hx y hy, (read y _).mpr hy⟩, fun ⟨hy, h⟩ => (read y hy).mp h⟩)
  exact ⟨sub, fun Y hY x hx => sub x (((hd Y).mp hY).1 x hx)⟩

end Successor

section RelativeModel
variable (hZF : M.Models ZF) (S : M.Domain) (hS : M.TransitiveSet S)

/-- 相对并类中的 Def 后继是一个实际集合，且该集合属于一个相对 Jensen 层。
`Def` 的公式码和满足关系由相对模型解释。 -/
theoremₛ la_jdef_bounded_l (U : (la_model_l S (ZF.models_kpi_l hZF)).Domain) :
    ∃ (ω D : (la_model_l S (ZF.models_kpi_l hZF)).Domain) (b C : M.Domain), (la_model_l S (ZF.models_kpi_l hZF)).IsOmega ω ∧
      Jdef_step_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S hZF hS))) ω U D ∧ Ja_d S b C ∧ M.mem D.val C := by
  obtain ⟨ω, hω⟩ := ZF.exists_omega (la_model_zf_l S hZF hS)
  obtain ⟨D, hd⟩ := jdef_exists_l (la_model_zf_l S hZF hS) ω U
  obtain_dep ⟨b, C, hC, hD⟩ := D.property
  exact ⟨ω, D, b, C, hω, hd, hC, hD⟩

end RelativeModel
end YesMetaZFC.SetTheory.InnerModel.Relative
