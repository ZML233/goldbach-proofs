import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefHierarchy

/-! # 实际带谓词 Def 层的对象语言公式 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 把指定谓词的参数行和 ω 传入超限递归的内部公式。 -/
noncomputable def jpdef_value_m {n d} (P : UnarySchema n)
    (p : Fin n → Term d) (ω a U : Term d) : Formula 1 d :=
  Formula.isRecursionValue 𝒞 (jpdef_history_s (𝒞 := 𝒞) P)
    (Definitional.TermVector.ofFn (Fin.cases ω p)) a U

@[simp] theoremₛ jpdef_value_m_freeClosed {n d} (P : UnarySchema n)
    (p : Fin n → Term d) (ω a U : Term d) (hp : ∀ i, (p i).freeSupport = [])
    (hω : ω.freeSupport = []) (ha : a.freeSupport = []) (hU : U.freeSupport = []) :
    (jpdef_value_m (𝒞 := 𝒞) P p ω a U).FreeClosed := by
  have terms : (Definitional.TermVector.ofFn (Fin.cases ω p)).FreeClosed := by
    intro i
    simp only [Definitional.TermVector.get_ofFn]
    exact Fin.cases hω hp i
  unfold jpdef_value_m
  balance [Formula.isRecursionValue_freeClosed]

/-- 该公式读出的载体由原递归关系给出。 -/
theoremₛ jpdef_value_sat_l (hE : Extensional M) {n d} (P : UnarySchema n)
    (η : Env M d) (p : Fin n → Term d) (ω a U : Term d) :
    Formula.satisfies η (jpdef_value_m (𝒞 := 𝒞) P p ω a U) ↔
      Jpdef_value_d I P ⟨fun i => (p i).eval η, η.free⟩ (ω.eval η) (a.eval η) (U.eval η) := by
  rw [jpdef_value_m, Formula.satisfies_isRecursionValue_iff I hE, Jpdef_value_d]
  have same : (Definitional.TermVector.ofFn (Fin.cases ω p)).evalEnv η =
      (⟨fun i => (p i).eval η, η.free⟩ : Env M n).push (ω.eval η) := by
    rw [Env.mk.injEq]
    refine ⟨funext fun i => ?_, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [Definitional.TermVector.evalEnv, Definitional.TermVector.eval, Env.push]
  rw [same]

end YesMetaZFC.SetTheory.InnerModel
