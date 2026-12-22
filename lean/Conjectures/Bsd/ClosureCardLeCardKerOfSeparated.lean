import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Ker

theorem Conjectures.Bsd.ClosureCardLeCardKerOfSeparated : (by classical exact ∀ {A : Type*} {B : Type*} {K : Type*} {I : Type*} [AddCommGroup A] [AddCommGroup B] [Field K] (f : A →+ B), Finite ↥f.ker → ∀ (s : I → A → K), (∀ (i : I) (x : A), s i x ≠ 0) → (∀ (i : I) (x y : A), f y = 0 → s i (x + y) / s i x = s i y / s i 0) → (∀ (i j : I) (t : B → K), t ∘ ⇑f = s i / s j → i = j) → Finite I ∧ Nat.card I ≤ Nat.card ↥f.ker) := by
  classical
  intro A B K I _ _ _ f hf s hn hm hs
  let G := Multiplicative ↥f.ker
  let χ : I → (G →* K) := fun i =>
    { toFun := fun y => s i y.toAdd.val / s i 0
      map_one' := div_self (hn i 0)
      map_mul' := by
        intro x y
        change s i (x.toAdd.val + y.toAdd.val) / s i 0 = _
        rw [(div_eq_iff (hn i _)).mp (hm i x.toAdd.val y.toAdd.val y.toAdd.property)]
        ring }
  have hi : Function.Injective χ := by
    intro i j hij
    have hd : Function.FactorsThrough (s i / s j) f := by
      intro x y hxy
      have h : f (x-y) = 0 := by rw [map_sub, hxy, sub_self]
      have he := DFunLike.congr_fun hij (Multiplicative.ofAdd (⟨x-y,h⟩ : ↥f.ker))
      change s i (x-y) / s i 0 = s j (x-y) / s j 0 at he
      rw [← hm i y _ h, ← hm j y _ h, add_sub_cancel] at he
      change s i x / s j x = s i y / s j y
      rw [div_eq_div_iff (hn _ _) (hn _ _)]
      rw [div_eq_div_iff (hn _ _) (hn _ _)] at he
      exact he.trans (mul_comm _ _)
    exact hs i j (Function.extend f (s i / s j) 0) (funext (hd.extend_apply 0))
  have : Finite G := hf
  let : Fintype G := Fintype.ofFinite _
  have hl := (linearIndependent_monoidHom G K).comp χ hi
  have : Finite I := hl.finite
  let : Fintype I := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  have hh := hl.fintype_card_le_finrank
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hh
  exact hh
