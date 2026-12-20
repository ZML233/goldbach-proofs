import YesMetaZFC.SetTheory.KP.Transitive
import YesMetaZFC.SetTheory.Foundation

/-! # 从对象模型读出原子隶属的两种情形 -/

namespace YesMetaZFC.SetTheory.KP
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 基础公理的自由变量环境由实参给出。 -/
theorem mem_minimal_anchored_l (K : M.Models KP) {A : M.Domain}
    (inhabited : ∃ x, M.mem x A) :
    ∃ a, M.mem a A ∧ ∀ x, M.mem x A → ¬ M.mem x a := by
  let free : FreeVarId → M.Domain := fun _ => A
  exact (Axioms.foundation_sat_iff_d free).mp
    (K.2 Axioms.foundation KP.Axiom.foundation free) A inhabited

/-- 在包含 `1` 的二元分离集上取基础极小元，以取得原子隶属的证明或反证。 -/
theorem mem_or_not_l (K : M.Models KP) (x y : M.Domain) : M.mem x y ∨ ¬ M.mem x y := by
  obtain ⟨zero, empty⟩ := exists_empty K
  obtain ⟨one, singleton⟩ := exists_singleton K zero
  obtain ⟨pair, both⟩ := exists_pair K zero one
  have zero_mem_one : M.mem zero one := (singleton zero).mpr rfl
  have distinct : zero ≠ one := fun eq => empty zero (eq.symm ▸ zero_mem_one)
  let ρ : Env M 3 := (((⟨Fin.elim0, fun _ => x⟩ : Env M 0).push y).push x).push one
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ .disj (Formula.extensionalEq .newest (.bound 1)) (.mem (.bound 2) (.bound 3))
    delta0 := deltaₛ .disj (.atom ..) (.mem ..) }
  have read t : φ.toUnarySchema.denote ρ t ↔ t = one ∨ M.mem x y := by
    simp only [schema_eval, φ, Formula.satisfies_disj_iff,
      Formula.satisfies_extensionalEq_iff_eq K.1, Formula.satisfies_mem_iff]
    rfl
  obtain ⟨A, separated⟩ := separation_exists_d K φ ρ pair
  have members t : M.mem t A ↔ (t = zero ∨ t = one) ∧ (t = one ∨ M.mem x y) :=
    (separated t).trans (and_congr (both t) (read t))
  have one_mem : M.mem one A := (members one).mpr ⟨Or.inr rfl, Or.inl rfl⟩
  obtain ⟨least, hleast, disjoint⟩ := mem_minimal_anchored_l K ⟨one, one_mem⟩
  rcases ((members least).mp hleast).1 with is_zero | is_one
  · subst least
    exact Or.inl (((members zero).mp hleast).2.resolve_left distinct)
  · subst least
    exact Or.inr (fun h => disjoint zero ((members zero).mpr ⟨Or.inl rfl, Or.inr h⟩) zero_mem_one)

end YesMetaZFC.SetTheory.KP
