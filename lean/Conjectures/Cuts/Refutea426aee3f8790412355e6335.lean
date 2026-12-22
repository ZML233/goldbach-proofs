import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Combinatorics.SimpleGraph.Clique
import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5

-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 quietsmile
/- The strong consistency conjunct includes the simultaneous partition
   assertion refuted in the verified solution of Erdős 1170. A model
   satisfying their conjunction would satisfy that assertion as well. -/

theorem Conjectures.Cuts.Refutea426aee3f8790412355e6335 : ¬ ((
letI := Classical.propDecidable;
let L : FirstOrder.Language.{0,0} := ⟨(fun n => match n with | 0 => Bool | 1 => Bool | 2 => Unit | _ => Empty),
  (fun n => match n with | 2 => Unit | _ => Empty)⟩;
let Fm : Type := ∀ n : ℕ, L.BoundedFormula Empty n;
let Tm : Type := ∀ n : ℕ, L.Term (Empty ⊕ Fin n);
let varT (ℓ : ℕ) : Tm := fun n =>
  if h : ℓ < n then .var (Sum.inr ⟨ℓ, h⟩) else .func (false : L.Functions 0) Fin.elim0;
let empT : Tm := fun _ => .func (false : L.Functions 0) Fin.elim0;
let omT : Tm := fun _ => .func (true : L.Functions 0) Fin.elim0;
let powT (t : Tm) : Tm := fun n => .func (false : L.Functions 1) ![t n];
let unionT (t : Tm) : Tm := fun n => .func (true : L.Functions 1) ![t n];
let pairT (s t : Tm) : Tm := fun n => .func (Unit.unit : L.Functions 2) ![s n, t n];
let rel {k : ℕ} (s t : L.Term (Empty ⊕ Fin k)) : L.BoundedFormula Empty k :=
  FirstOrder.Language.Relations.boundedFormula₂ (Unit.unit : L.Relations 2) s t;
let memF (s t : Tm) : Fm := fun n => rel (s n) (t n);
let eqF (s t : Tm) : Fm := fun n => (s n).bdEqual (t n);
let andF (φ ψ : Fm) : Fm := fun n => φ n ⊓ ψ n;
let orF (φ ψ : Fm) : Fm := fun n => φ n ⊔ ψ n;
let impF (φ ψ : Fm) : Fm := fun n => (φ n).imp (ψ n);
let iffF (φ ψ : Fm) : Fm := fun n => (φ n).iff (ψ n);
let notF (φ : Fm) : Fm := fun n => (φ n).not;
let allF (φ : ℕ → Fm) : Fm := fun n => (φ n (n + 1)).all;
let exF (φ : ℕ → Fm) : Fm := fun n => (φ n (n + 1)).ex;
let allIn (t : Tm) (φ : ℕ → Fm) : Fm := allF fun x => impF (memF (varT x) t) (φ x);
let exIn (t : Tm) (φ : ℕ → Fm) : Fm := exF fun x => andF (memF (varT x) t) (φ x);
let andsF : List Fm → Fm := fun formulas =>
  List.rec (notF (fun _ => ⊥))
    (fun φ tail rest => List.casesOn tail φ (fun _ _ => andF φ rest)) formulas;
let sentence (φ : Fm) : L.Sentence := φ 0;
let subsetF (s t : Tm) : Fm := allF fun z => impF (memF (varT z) s) (memF (varT z) t);
let emptyAx : L.Sentence := sentence <|
  allF fun x => notF (memF (varT x) empT);
let pairsAx : L.Sentence := sentence <|
  allF fun x => allF fun y => allF fun z => allF fun w =>
    iffF (eqF (pairT (varT x) (varT y)) (pairT (varT z) (varT w)))
      (andF (eqF (varT x) (varT z)) (eqF (varT y) (varT w)));
let extAx : L.Sentence := sentence <|
  allF fun x => allF fun y =>
    impF (allF fun z => iffF (memF (varT z) (varT x)) (memF (varT z) (varT y)))
      (eqF (varT x) (varT y));
let unionAx : L.Sentence := sentence <|
  allF fun u => allF fun x =>
    iffF (memF (varT x) (unionT (varT u)))
      (exF fun y => andF (memF (varT y) (varT u)) (memF (varT x) (varT y)));
let powerAx : L.Sentence := sentence <|
  allF fun z => allF fun y =>
    iffF (memF (varT y) (powT (varT z)))
      (allF fun x => impF (memF (varT x) (varT y)) (memF (varT x) (varT z)));
let ordF (a : ℕ) : Fm :=
  andF
    (andF
      (allF fun y => impF (memF (varT y) (varT a)) (allF fun z => impF (memF (varT z) (varT a))
        (orF (orF (eqF (varT y) (varT z)) (memF (varT y) (varT z))) (memF (varT z) (varT y)))))
      (allF fun y => impF (subsetF (varT y) (varT a)) (impF (notF (eqF (varT y) empT))
        (exF fun z => andF (memF (varT z) (varT y))
          (allF fun w => impF (memF (varT w) (varT y)) (notF (memF (varT w) (varT z))))))))
    (allF fun y => impF (memF (varT y) (varT a)) (subsetF (varT y) (varT a)));
let infinityAx : L.Sentence := sentence <|
  andF
    (andF
      (andF
        (memF empT omT)
        (allF fun x => impF (memF (varT x) omT)
          (exF fun y => andF (memF (varT y) omT) (memF (varT x) (varT y)))))
      (exF fun a => andF (ordF a) (eqF omT (varT a))))
    (allF fun a => impF (ordF a) (impF
      (andF (memF empT (varT a))
        (allF fun x => impF (memF (varT x) (varT a))
          (exF fun y => andF (memF (varT y) (varT a)) (memF (varT x) (varT y)))))
      (subsetF omT (varT a))));
let regularityAx : L.Sentence := sentence <|
  allF fun x => impF (notF (eqF (varT x) empT))
    (exF fun y => andF (memF (varT y) (varT x))
      (allF fun z => impF (memF (varT z) (varT x)) (notF (memF (varT z) (varT y)))));
let zornsLemma : L.Sentence := sentence <|
  allF fun x => impF (notF (eqF (varT x) empT)) (impF
    (allF fun y => impF
      (andF (subsetF (varT y) (varT x))
        (allF fun w₁ => allF fun w₂ =>
          impF (andF (memF (varT w₁) (varT y)) (memF (varT w₂) (varT y)))
            (orF (subsetF (varT w₁) (varT w₂)) (subsetF (varT w₂) (varT w₁)))))
      (memF (unionT (varT y)) (varT x)))
    (exF fun m => andF (memF (varT m) (varT x))
      (allF fun z => impF (memF (varT z) (varT x))
        (impF (subsetF (varT m) (varT z)) (eqF (varT m) (varT z))))));
let collectAx (n : ℕ) (ψ : L.BoundedFormula Empty (n + 2)) : L.Sentence :=
  let v {k : ℕ} [NeZero k] (i : ℕ) : L.Term (Empty ⊕ Fin k) :=
    .var (Sum.inr (Fin.ofNat k i))
  let mem {k : ℕ} [NeZero k] (i j : ℕ) : L.BoundedFormula Empty k :=
    rel (v i) (v j)
  let existsValue : L.BoundedFormula Empty (n + 1) :=
    ((mem (n+1) n).imp (ψ.liftAt 1 n).ex).all
  let collects : L.BoundedFormula Empty (n + 2) :=
    ((mem (n+2) n).imp ((mem (n+3) (n+1)) ⊓ ψ.liftAt 2 n).ex).all
  let covers : L.BoundedFormula Empty (n + 2) :=
    ((mem (n+2) (n+1)).imp
      ((mem (n+3) n) ⊓ (((v (n+4)).bdEqual (v (n+2))) ⊓ ψ.liftAt 3 n).ex).ex).all
  FirstOrder.Language.BoundedFormula.alls (existsValue.imp (collects ⊓ covers).ex);
let ZFC : L.Theory :=
  {emptyAx, pairsAx, extAx, unionAx,
    powerAx, infinityAx, regularityAx, zornsLemma} ∪
  ⋃ n : ℕ, Set.range (collectAx n);
let app (f x y : Tm) := memF (pairT x y) f;
let isMap (f dom cod : Tm) := allIn dom fun i => exIn cod fun x =>
  andF (app f (varT i) (varT x))
    (allF fun y => impF (app f (varT i) (varT y)) (eqF (varT y) (varT x)));
let injects (dom cod : Tm) := exF fun f =>
  andF (isMap (varT f) dom cod) (allIn dom fun i => allIn dom fun j => allIn cod fun x =>
    impF (andF (app (varT f) (varT i) (varT x)) (app (varT f) (varT j) (varT x)))
      (eqF (varT i) (varT j)));
let hartogs (a : Tm) (b : ℕ) := andF (ordF b)
  (andF (notF (injects (varT b) a)) (allIn (varT b) fun t => injects (varT t) a));
let homog (red : Bool) (R α κ : Tm) := exF fun f =>
  andF (isMap (varT f) α κ)
    (allIn α fun i => allIn (varT i) fun j => allIn κ fun x => allIn κ fun y =>
      impF (andF (app (varT f) (varT j) (varT x)) (app (varT f) (varT i) (varT y)))
        (andF (memF (varT x) (varT y))
          (let edge := memF (pairT (varT x) (varT y)) R; if red then edge else notF edge)));
let partition (κ α R : Tm) := orF (homog true R α κ) (homog false R α κ);
let limitAbove (w : Tm) (b : ℕ) := andF (ordF b) (andF (memF w (varT b))
  (allIn (varT b) fun i => exIn (varT b) fun j => memF (varT i) (varT j)));
let gchF := allF fun a => impF (injects omT (varT a)) (exF fun s =>
  andF (hartogs (varT a) s) (injects (powT (varT a)) (varT s)));
let target (strong : Bool) := sentence (andF gchF (exF fun w₁ => exF fun w₂ =>
  andF (hartogs omT w₁) (andF (hartogs (varT w₁) w₂)
    (if strong then
       allIn (varT w₂) fun α => allF fun R => partition (varT w₂) (varT α) (varT R)
     else
       exF fun α => andF (limitAbove (varT w₁) α)
         (andF (allIn (varT α) fun z => notF (limitAbove (varT w₁) z))
           (allF fun R => partition (varT w₂) (varT α) (varT R)))))));
let GCH := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ Cardinal.aleph o = Cardinal.aleph (Order.succ o);
let omega := Ordinal.omega.{0};
let ramsey (α β γ : Ordinal.{0}) := ∀ red : SimpleGraph α.ToType,
  (∃ s : Set α.ToType, red.IsClique s ∧ Ordinal.type (α := s) (· < ·) = β) ∨
  (∃ s : Set α.ToType, redᶜ.IsClique s ∧ Ordinal.type (α := s) (· < ·) = γ);
(GCH → ramsey (omega 3) (omega 2) (omega 1 + 2) ∧
  ramsey (omega 3) (omega 2 + omega 1) (omega 2 + Ordinal.omega0) ∧
  ramsey (omega 2) (omega 1 ^ (Ordinal.omega0 + 2) + 2) (omega 1 + 2)) ∧
  (¬ (FirstOrder.Language.Theory.ModelsBoundedFormula ZFC (target false).not)) ∧ (¬ (FirstOrder.Language.Theory.ModelsBoundedFormula ZFC (target true).not))
)) := by
  intro h
  apply h.2.2
  intro M v xs
  apply FirstOrder.Language.BoundedFormula.realize_not.mpr
  intro hpair
  have hpart := (FirstOrder.Language.BoundedFormula.realize_inf.mp hpair).2
  have hneg := Classical.not_not.mp Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5
  apply FirstOrder.Language.BoundedFormula.realize_not.mp (hneg M v xs)
  simpa only [ite_true] using hpart
