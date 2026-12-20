import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Growth
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Root

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Fields.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

variable {M : Type*} [L.Structure M]

structure Agrees (M : Type*) [L.Structure M] [Field M] [LinearOrder M] : Prop where
  zero : zeroR M = 0
  one : oneR M = 1
  add : ∀ a b : M, plus a b = a + b
  neg : ∀ a : M, Structure.funMap (L := L) fNeg ![a] = -a
  mul : ∀ a b : M, times a b = a * b
  le : ∀ a b : M, leR a b ↔ a ≤ b

theorem exp_laws [Field M] [LinearOrder M] (ha : Agrees M) (h : Laws M) : ExpLaws (E : M → M) := by
  simp only [Laws, ltR, ha.le, ha.zero, ha.one, ha.add, ha.mul, not_le] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_,_,_,_,_,_,_,h0,_⟩ := h 0 0 0
    exact h0
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,ha,_⟩ := h x y 0
    exact ha
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := h x 0 0
    exact hp
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hi,_⟩ := h x y 0
    exact hi
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ho,_⟩ := h x 0 0
    exact ho
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := h x 0 0
    exact ht

abbrev orderOfLaws (h : Laws M) : LinearOrder M where
  le := leR
  le_refl x := (h x x x).1
  le_trans x y z := (h x y z).2.2.1
  le_antisymm x y := (h x y x).2.1
  le_total x y := or_iff_not_imp_left.mpr (h x y x).2.2.2.1
  toDecidableLE := fun _ _ => Classical.propDecidable _

theorem field_exists (hm : M ⊨ base) :
    ∃ (_ : Field M) (_ : LinearOrder M) (_ : IsOrderedRing M), Agrees M ∧ ExpLaws (E : M → M) := by
  obtain ⟨h,hf⟩ := (base_iff M).mp hm
  let : Language.ring.Structure M := incl.reduct M
  have : M ⊨ Theory.field := (incl.onTheory_model (M := M) Theory.field).mp hf
  let : Field M := FirstOrder.Field.fieldOfModelField M
  let : LinearOrder M := orderOfLaws h
  have ha : Agrees M := ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl⟩
  have hz : ZeroLEOneClass M := ⟨(h 0 0 0).2.2.2.2.2.1⟩
  have had : IsOrderedAddMonoid M := by
    constructor
    · intro x y hxy z
      rw [add_comm x z, add_comm y z]
      exact (h x y z).2.2.2.2.1 hxy
    · intro x y hxy z
      exact (h x y z).2.2.2.2.1 hxy
  have hor := IsOrderedRing.of_mul_nonneg (R := M) fun x y => (h x y 0).2.2.2.2.2.2.1
  exact ⟨inferInstance,inferInstance,hor,ha,exp_laws ha h⟩

end TarskiDC
end
end

-- Cuts.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

theorem definable_fiber {K : Type*} [L.Structure K] {s : Set K}
    (hs : (Set.univ : Set K).Definable₁ L s) :
    ∃ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (v : Fin n → K),
      ∀ x, φ.Realize Empty.elim (Fin.snoc v x) ↔ x ∈ s := by
  classical
  unfold Set.Definable₁ at hs
  obtain ⟨A, _, hA⟩ := Set.definable_iff_finitely_definable.mp hs
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  let n := Fintype.card A
  let e := Fintype.equivFin A
  let v : Fin n → K := fun i => (e.symm i).val
  let f : ↥(A : Set K) ⊕ Fin 1 → Fin (n+1) :=
    Sum.elim (fun a => (e a).castSucc) (fun _ => Fin.last n)
  refine ⟨n, BoundedFormula.relabel (n := n+1) (k := 0) Sum.inr (ψ.relabel f), v, ?_⟩
  intro x
  rw [Formula.realize_relabel_sumInr, Formula.realize_relabel]
  have hval : (Fin.snoc v x : Fin (n+1) → K) ∘ f =
      Sum.elim (fun a : ↥(A : Set K) => a.val) (fun _ : Fin 1 => x) := by
    funext i
    cases i <;> simp [f, v]
  rw [hval]
  exact (Set.ext_iff.mp hψ (fun _ => x)).symm

theorem definable_lub {K : Type} [L.Structure K] [Field K] [LinearOrder K]
    [IsOrderedRing K] (ha : Agrees K) (dc : DC K) {s : Set K}
    (hs : (Set.univ : Set K).Definable₁ L s) (hn : s.Nonempty) (hb : BddAbove s) :
    ∃ x, IsLUB s x := by
  obtain ⟨n, φ, v, hφ⟩ := definable_fiber hs
  have hp := dc n φ v
  simp only [SupProperty, hφ, ha.le] at hp
  obtain ⟨z, hz⟩ := hb
  obtain ⟨y, hy⟩ := hp hn ⟨z, fun _ hx => hz hx⟩
  exact ⟨y, fun _ hx => (hy y).1 _ hx, fun z hz => (hy z).2 fun _ hx => hz hx⟩

end TarskiDC
end

-- Restricted.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3
noncomputable section

namespace TarskiDC

abbrev restricted (K : Type) [Field K] [LinearOrder K] (e : K → K) : L.Structure K :=
  letI : Ring.CompatibleRing K := Ring.compatibleRingOfRing K
  letI : Language.order.Structure K := orderStructure K
  letI : Language.exp.Structure K := {
    funMap {n} f := match n, f with
      | _, .exp => fun x => if -1 < x 0 ∧ x 0 < 1 then e (x 0) else 0 }
  inferInstance

def ReductEq (K : Type) [Field K] [LinearOrder K] (e : K → K) : Prop :=
  letI : L.Structure K := restricted K e
  letI : L.Structure ℝ := restricted ℝ Real.exp
  K ≅[L] ℝ

theorem restricted_agrees (K : Type) [Field K] [LinearOrder K] (e : K → K) :
    letI : L.Structure K := restricted K e
    Agrees K := by
  let : L.Structure K := restricted K e
  exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

theorem restricted_exp {K : Type} [Field K] [LinearOrder K] (e : K → K) (x : K) :
    letI : L.Structure K := restricted K e
    E x = if -1 < x ∧ x < 1 then e x else 0 := by
  rfl

def restrictedSub (S : L.Substructure ℝ) :
    letI : L.Structure ℝ := restricted ℝ Real.exp
    L.Substructure ℝ := by
  refine @Substructure.mk L ℝ (restricted ℝ Real.exp) S.carrier ?_
  intro n a x hx
  rcases a with a | (a | a)
  · exact S.fun_mem (Sum.inl a) x hx
  · cases a
    change (if -1 < x 0 ∧ x 0 < 1 then Real.exp (x 0) else 0) ∈ S.carrier
    split
    · exact S.fun_mem fExp x hx
    · exact S.fun_mem fZero Fin.elim0 (fun j => Fin.elim0 j)
  · exact Empty.elim a

theorem restrict_embed {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K] {e : K → K}
    (S : L.Substructure ℝ) (f : S → K) (hinj : Function.Injective f)
    (h0 : ∀ z : S, z.val = 0 → f z = 0)
    (h1 : ∀ z : S, z.val = 1 → f z = 1)
    (hadd : ∀ x y z : S, z.val = x.val + y.val → f z = f x + f y)
    (hneg : ∀ x z : S, z.val = -x.val → f z = -f x)
    (hmul : ∀ x y z : S, z.val = x.val * y.val → f z = f x * f y)
    (hle : ∀ x y : S, x.val ≤ y.val ↔ f x ≤ f y)
    (hexp : ∀ x z : S, z.val = Real.exp x.val → f z = e (f x)) :
    letI : L.Structure K := restricted K e
    letI : L.Structure ℝ := restricted ℝ Real.exp
    ∃ g : (restrictedSub S) ↪[L] K, ∀ x : restrictedSub S, g x = f x := by
  let u : S := ⟨1, S.fun_mem fOne Fin.elim0 (fun i => Fin.elim0 i)⟩
  let v : S := ⟨-1, S.fun_mem fNeg (fun _ => 1) (fun _ => u.property)⟩
  have hu : f u = 1 := h1 u rfl
  have hv : f v = -1 := (hneg u v rfl).trans (congrArg Neg.neg hu)
  have window (x : S) : (-1 < x.val ∧ x.val < 1) ↔ (-1 < f x ∧ f x < 1) := by
    change (v.val < x.val ∧ x.val < u.val) ↔ _
    rw [← hv, ← hu]
    simp only [← not_le, hle]
  have hclip (x z : S)
      (hz : z.val = if -1 < x.val ∧ x.val < 1 then Real.exp x.val else 0) :
      f z = if -1 < f x ∧ f x < 1 then e (f x) else 0 := by
    by_cases hx : -1 < x.val ∧ x.val < 1
    · rw [ite_eq_left hx] at hz
      rw [ite_eq_left ((window x).mp hx)]
      exact hexp x z hz
    · rw [ite_eq_right hx] at hz
      rw [ite_eq_right (mt (window x).mpr hx)]
      exact h0 z hz
  let : L.Structure K := restricted K e
  let : L.Structure ℝ := restricted ℝ Real.exp
  refine ⟨{ toFun := f, inj' := hinj, map_fun' := ?_, map_rel' := ?_ }, fun _ => rfl⟩
  · intro n a x
    rcases a with a | (a | a)
    · cases a
      · exact hadd (x 0) (x 1) _ rfl
      · exact hmul (x 0) (x 1) _ rfl
      · exact hneg (x 0) _ rfl
      · exact h0 _ rfl
      · exact h1 _ rfl
    · cases a
      exact hclip (x 0) _ rfl
    · exact Empty.elim a
  · intro n a x
    rcases a with a | (a | a)
    · exact Empty.elim a
    · exact Empty.elim a
    · cases a
      exact (hle (x 0) (x 1)).symm

end TarskiDC
end
end
