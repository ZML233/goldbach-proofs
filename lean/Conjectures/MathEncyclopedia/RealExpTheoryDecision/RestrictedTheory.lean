import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.DefFixed
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Restricted

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- RestrictedDC.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC
namespace Restrict

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K]
variable {α : Type} {n : ℕ}

private abbrev Fn (f : (α → K) → K) := (Set.univ : Set K).DefinableFun L f
private abbrev MapD (f : (α → K) → Fin n → K) := (Set.univ : Set K).DefinableMap L f

private def symbol (g : L.Functions n) (x : Fin n → K) : K :=
  let e : K → K := E
  letI : L.Structure K := restricted K e
  Structure.funMap g x

private def term (t : L.Term α) (v : α → K) : K :=
  let e : K → K := E
  letI : L.Structure K := restricted K e
  t.realize v

def realize (φ : L.BoundedFormula Empty n) (v : Fin n → K) : Prop :=
  let e : K → K := E
  letI : L.Structure K := restricted K e
  φ.Realize Empty.elim v

omit [Field K] [LinearOrder K] in
private theorem td_fn {f : (α → K) → K} (h : Defs.Td f) : Fn f :=
  h.definable_tupleGraph

omit [Field K] [LinearOrder K] in
private theorem map_snoc {g : (α → K) → Fin n → K} {y : (α → K) → K}
    (hg : MapD g) (hy : Fn y) :
    MapD (fun v => (Fin.snoc (g v) (y v) : Fin (n + 1) → K)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact hy
  · simp only [Fin.snoc_castSucc]
    exact hg j

variable [IsOrderedRing K] (ha : Agrees K)
include ha

omit [IsOrderedRing K] in
private theorem symbol_def (g : L.Functions n) : Fn (symbol g : (Fin n → K) → K) := by
  rcases g with g | (g | g)
  · cases g
    · exact td_fn (Defs.add ha (Defs.var 0) (Defs.var 1))
    · exact td_fn (Defs.mul ha (Defs.var 0) (Defs.var 1))
    · exact td_fn (Defs.neg ha (Defs.var 0))
    · exact td_fn (Defs.const 0)
    · exact td_fn (Defs.const 1)
  · cases g
    have hp : Defs.D (fun v : Fin 1 → K => -1 < v 0 ∧ v 0 < 1) := by
      simp only [← not_le]
      exact Defs.conj (Defs.le ha (Defs.var 0) (Defs.const (-1 : K))).compl
        (Defs.le ha (Defs.const (1 : K)) (Defs.var 0)).compl
    exact Set.DefinableFun.ite (p := fun v : Fin 1 → K => -1 < v 0 ∧ v 0 < 1)
      (f := fun v => E (v 0)) (g := fun _ => (0 : K))
      hp (td_fn (Defs.exp (Defs.var 0))) (td_fn (Defs.const 0))
  · exact Empty.elim g

omit [IsOrderedRing K] in
private theorem term_def (t : L.Term α) : Fn (term t : (α → K) → K) := by
  induction t with
  | var i => exact td_fn (Defs.var i)
  | func g ts ih =>
    exact Set.DefinableFun.comp (g := fun v : α → K => fun i => term (ts i) v)
      ih (symbol_def ha g)

omit [IsOrderedRing K] in
private theorem atom_term (t : L.Term (Empty ⊕ Fin n)) :
    Fn (fun v : Fin n → K => term t (Sum.elim Empty.elim v)) := by
  refine Set.DefinableFun.comp (g := fun v : Fin n → K => Sum.elim Empty.elim v)
    ?_ (term_def ha t)
  rintro (i|i)
  · exact Empty.elim i
  · exact td_fn (Defs.var i)

omit [IsOrderedRing K] in
theorem formula_def (φ : L.BoundedFormula Empty n) :
    Defs.D (realize φ : (Fin n → K) → Prop) := by
  induction φ with
  | falsum => exact Set.definable_empty
  | equal t u => exact Set.DefinableFun.ofPred_eq (atom_term ha t) (atom_term ha u)
  | rel r ts =>
    rcases r with r | (r | r)
    · exact Empty.elim r
    · exact Empty.elim r
    · cases r
      exact Set.Definable.preimage_map
        (F := fun v => fun i => term (ts i) (Sum.elim Empty.elim v))
        (fun i => atom_term ha (ts i))
        (Defs.le ha (Defs.var (0 : Fin 2)) (Defs.var 1))
  | imp p q hp hq => exact Defs.impl hp hq
  | @all m φ ih =>
    have h : Defs.D (fun v : Fin m → K =>
        ∀ w : Fin 1 → K, realize φ (Fin.snoc v (w 0))) := by
      refine Defs.allVec (fun (v : Fin m → K) (w : Fin 1 → K) =>
        realize φ (Fin.snoc v (w 0))) ?_
      exact Set.Definable.preimage_map
        (map_snoc (g := fun a : Fin m ⊕ Fin 1 → K => a ∘ Sum.inl)
          (y := fun a => a (Sum.inr 0))
          (fun i => td_fn (Defs.var (Sum.inl i))) (td_fn (Defs.var (Sum.inr 0)))) ih
    convert h using 1
    ext v
    change (∀ x : K, realize φ (Fin.snoc v x)) ↔
      (∀ w : Fin 1 → K, realize φ (Fin.snoc v (w 0)))
    exact ⟨fun hv w => hv (w 0), fun hw x => hw (fun _ => x)⟩

omit [IsOrderedRing K] in
theorem fiber_def (φ : L.BoundedFormula Empty (n+1)) (v : Fin n → K) :
    (Set.univ : Set K).Definable₁ L {x | realize φ (Fin.snoc v x)} :=
  Set.Definable.preimage_map
    (map_snoc (g := fun _ : Fin 1 → K => v) (y := fun a => a 0)
      (fun i => td_fn (Defs.const (v i))) (td_fn (Defs.var 0))) (formula_def ha φ)

end Restrict

theorem restricted_dc {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (ha : Agrees K) (hd : DC K) :
    let e : K → K := E
    letI : L.Structure K := restricted K e
    DC K := by
  change @DC K (restricted K E)
  intro n φ v hn hb
  obtain ⟨b, hb⟩ := hb
  obtain ⟨y, hy⟩ := definable_lub ha hd (Restrict.fiber_def ha φ v) hn
    ⟨b, fun x hx => hb x hx⟩
  exact ⟨y, fun _ => ⟨fun _ hx => hy.1 hx, fun hz => hy.2 fun x hx => hz x hx⟩⟩

end TarskiDC
end
end

-- RestrictedTheory.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3
noncomputable section

namespace TarskiDC

def inWindow (x : OTerm) : OForm := both (ltF (.neg .one) x) (ltF x .one)

def rCore : OForm :=
  let x := OTerm.bvar 0
  let y := OTerm.bvar 1
  let z := OTerm.bvar 2
  .all 0 (.all 1 (.all 2 (
    both (OForm.le x x) <|
    both (OForm.imp (.le x y) (.imp (.le y x) (.eq x y))) <|
    both (OForm.imp (.le x y) (.imp (.le y z) (.le x z))) <|
    both (OForm.imp (ltF y x) (.le y x)) <|
    both (OForm.imp (.le x y) (.le (.add z x) (.add z y))) <|
    both (OForm.le .zero .one) <|
    both (OForm.imp (.le .zero x) (.imp (.le .zero y) (.le .zero (.mul x y)))) <|
    both (OForm.eq (.exp .zero) .one) <|
    both (OForm.imp (.imp (inWindow x) .bot) (.eq (.exp x) .zero)) <|
    both (OForm.imp (inWindow x) (ltF .zero (.exp x))) <|
    both (OForm.imp (inWindow x) (.le (.add .one x) (.exp x))) <|
    both (OForm.imp (inWindow x) (.imp (inWindow y) (.imp (inWindow (.add x y))
      (.eq (.exp (.add x y)) (.mul (.exp x) (.exp y)))))) <|
    OForm.imp (inWindow x) (.imp (inWindow y) (.imp (ltF x y) (ltF (.exp x) (.exp y)))))))

def rCoreSentence : L.Sentence := toBF rCore (k := 0) (by decide)

def rBase : L.Theory := insert rCoreSentence (incl.onTheory Theory.field)

def rTheory : L.Theory := rBase ∪ scheme

variable {M : Type*} [L.Structure M]

def windowR (x : M) : Prop :=
  ltR (Structure.funMap (L := L) fNeg ![oneR M]) x ∧ ltR x (oneR M)

def RLaws (M : Type*) [L.Structure M] : Prop :=
  ∀ x y z : M,
    leR x x ∧
    (leR x y → leR y x → x = y) ∧
    (leR x y → leR y z → leR x z) ∧
    (ltR y x → leR y x) ∧
    (leR x y → leR (plus z x) (plus z y)) ∧
    leR (zeroR M) (oneR M) ∧
    (leR (zeroR M) x → leR (zeroR M) y → leR (zeroR M) (times x y)) ∧
    E (zeroR M) = oneR M ∧
    (¬ windowR x → E x = zeroR M) ∧
    (windowR x → ltR (zeroR M) (E x)) ∧
    (windowR x → leR (plus (oneR M) x) (E x)) ∧
    (windowR x → windowR y → windowR (plus x y) → E (plus x y) = times (E x) (E y)) ∧
    (windowR x → windowR y → ltR x y → ltR (E x) (E y))

theorem rCore_iff (M : Type*) [L.Structure M] : M ⊨ rCoreSentence ↔ RLaws M := by
  rw [rCoreSentence, toSent_realize (fun _ => zeroR M) (fun _ => zeroR M)]
  simp only [rCore, inWindow, realize_both, ltF, OForm.Realize, OTerm.eval,
    Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
  rfl

theorem rBase_iff (M : Type*) [L.Structure M] :
    M ⊨ rBase ↔ RLaws M ∧ M ⊨ incl.onTheory Theory.field := by
  simp only [rBase, Theory.model_iff, Set.mem_insert_iff, or_imp, forall_and, forall_eq,
    rCore_iff]

theorem rTheory_iff (M : Type*) [L.Structure M] :
    M ⊨ rTheory ↔ (RLaws M ∧ M ⊨ incl.onTheory Theory.field) ∧ DC M := by
  rw [rTheory, Theory.model_union_iff, rBase_iff, scheme_iff]

section Algebra
variable {K : Type*} [Field K] [LinearOrder K]

structure RExpLaws (F : K → K) : Prop where
  zero : F 0 = 1
  outside : ∀ x, ¬ (-1 < x ∧ x < 1) → F x = 0
  pos : ∀ x, (-1 < x ∧ x < 1) → 0 < F x
  tangent : ∀ x, (-1 < x ∧ x < 1) → 1 + x ≤ F x
  add : ∀ x y, (-1 < x ∧ x < 1) → (-1 < y ∧ y < 1) →
    (-1 < x+y ∧ x+y < 1) → F (x+y) = F x * F y
  inc : ∀ x y, (-1 < x ∧ x < 1) → (-1 < y ∧ y < 1) → x < y → F x < F y

theorem ExpLaws.restrict [IsOrderedRing K] {F : K → K} (h : ExpLaws F) :
    RExpLaws (fun x => if -1 < x ∧ x < 1 then F x else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h.zero]
  · intro x hx
    exact ite_eq_right hx
  · intro x hx
    rw [ite_eq_left hx]
    exact h.pos x
  · intro x hx
    rw [ite_eq_left hx]
    exact h.tangent x
  · intro x y hx hy hxy
    rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy]
    exact h.add x y
  · intro x y hx hy hxy
    rw [ite_eq_left hx, ite_eq_left hy]
    exact h.inc hxy

end Algebra

theorem r_exp_laws [Field M] [LinearOrder M] (ha : Agrees M) (h : RLaws M) :
    RExpLaws (E : M → M) := by
  simp only [RLaws, windowR, ltR, ha.le, ha.zero, ha.one, ha.add, ha.neg, ha.mul, not_le] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_,_,_,_,_,_,_,h0,_⟩ := h 0 0 0
    exact h0
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,ho,_⟩ := h x 0 0
    exact ho
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := h x 0 0
    exact hp
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ht,_⟩ := h x 0 0
    exact ht
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,had,_⟩ := h x y 0
    exact had
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hi⟩ := h x y 0
    exact hi

theorem r_laws [Field M] [LinearOrder M] [IsOrderedRing M] (ha : Agrees M)
    (he : RExpLaws (E : M → M)) : RLaws M := by
  simp only [RLaws, windowR, ltR, ha.le, ha.zero, ha.one, ha.add, ha.neg, ha.mul, not_le]
  intro x y z
  exact ⟨le_rfl, le_antisymm, le_trans, fun h => h.le, fun h => add_le_add_right h z,
    zero_le_one, fun hx hy => mul_nonneg hx hy, he.zero, he.outside x, he.pos x,
    he.tangent x, he.add x y, he.inc x y⟩

private abbrev orderOfRLaws (h : RLaws M) : LinearOrder M where
  le := leR
  le_refl x := (h x x x).1
  le_trans x y z := (h x y z).2.2.1
  le_antisymm x y := (h x y x).2.1
  le_total x y := or_iff_not_imp_left.mpr (h x y x).2.2.2.1
  toDecidableLE := fun _ _ => Classical.propDecidable _

theorem r_field_exists (hm : M ⊨ rTheory) :
    ∃ (_ : Field M) (_ : LinearOrder M) (_ : IsOrderedRing M),
      Agrees M ∧ RExpLaws (E : M → M) ∧ DC M := by
  obtain ⟨⟨h,hf⟩,hd⟩ := (rTheory_iff M).mp hm
  let : Language.ring.Structure M := incl.reduct M
  have : M ⊨ Theory.field := (incl.onTheory_model (M := M) Theory.field).mp hf
  let : Field M := FirstOrder.Field.fieldOfModelField M
  let : LinearOrder M := orderOfRLaws h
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
  exact ⟨inferInstance, inferInstance, hor, ha, r_exp_laws ha h, hd⟩

theorem reduct_model {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (ha : Agrees K) (he : ExpLaws (E : K → K)) (hd : DC K) :
    let e : K → K := E
    letI : L.Structure K := restricted K e
    K ⊨ rTheory := by
  let e : K → K := E
  have hd' := restricted_dc ha hd
  have he' := he.restrict
  let : L.Structure K := restricted K e
  refine (rTheory_iff K).mpr ⟨⟨r_laws (restricted_agrees K e) he', ?_⟩, hd'⟩
  let : Ring.CompatibleRing K := Ring.compatibleRingOfRing K
  unfold incl
  rw [LHom.onTheory_model]
  infer_instance

theorem reduct_model_real :
    letI : L.Structure ℝ := restricted ℝ Real.exp
    ℝ ⊨ rTheory := by
  have ha : Agrees ℝ :=
    ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  exact reduct_model ha (exp_laws ha ((base_iff ℝ).mp base_real).1) dc_real

end TarskiDC
end
end
