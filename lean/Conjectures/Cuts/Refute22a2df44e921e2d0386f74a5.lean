import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Order1170
import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Colour1170C

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Refutation of L-erdos-p1170-v2 (Erdos problem 1170: in every model of ZFC,
omega_2 does not satisfy the positive partition relation omega_2 -> (alpha)_2^2
for all alpha < omega_2; proved in ZFC by splitting on CH vs not-CH).
Upstream source: dotcsv/ErdosProblems (MIT, Copyright (c) 2026 DotCSV,
commit ba0cbda4909749d616c90f91430bfda26f9fc6f3, problems/1170/)
and Challenge.lean (Apache-2.0, Copyright (c) 2026 Elliot Glazer).
-/

theorem Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5 : ¬ ((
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
let toSentence (φ : Fm) : L.Sentence := φ 0;
let subsetF (s t : Tm) : Fm := allF fun z => impF (memF (varT z) s) (memF (varT z) t);
let axiomOfEmptyset : L.Sentence := toSentence <|
  allF fun x => notF (memF (varT x) empT);
let axiomOfOrderedPairs : L.Sentence := toSentence <|
  allF fun x => allF fun y => allF fun z => allF fun w =>
    iffF (eqF (pairT (varT x) (varT y)) (pairT (varT z) (varT w)))
      (andF (eqF (varT x) (varT z)) (eqF (varT y) (varT w)));
let axiomOfExtensionality : L.Sentence := toSentence <|
  allF fun x => allF fun y =>
    impF (allF fun z => iffF (memF (varT z) (varT x)) (memF (varT z) (varT y)))
      (eqF (varT x) (varT y));
let axiomOfUnion : L.Sentence := toSentence <|
  allF fun u => allF fun x =>
    iffF (memF (varT x) (unionT (varT u)))
      (exF fun y => andF (memF (varT y) (varT u)) (memF (varT x) (varT y)));
let axiomOfPowerset : L.Sentence := toSentence <|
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
let axiomOfInfinity : L.Sentence := toSentence <|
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
let axiomOfRegularity : L.Sentence := toSentence <|
  allF fun x => impF (notF (eqF (varT x) empT))
    (exF fun y => andF (memF (varT y) (varT x))
      (allF fun z => impF (memF (varT z) (varT x)) (notF (memF (varT z) (varT y)))));
let zornsLemma : L.Sentence := toSentence <|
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
let collectionAxiom (n : ℕ) (ψ : L.BoundedFormula Empty (n + 2)) : L.Sentence :=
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
  {axiomOfEmptyset, axiomOfOrderedPairs, axiomOfExtensionality, axiomOfUnion,
    axiomOfPowerset, axiomOfInfinity, axiomOfRegularity, zornsLemma} ∪
  ⋃ n : ℕ, Set.range (collectionAxiom n);
let app (f x y : Tm) := memF (pairT x y) f;
let functionOn (f dom cod : Tm) := allIn dom fun i => exIn cod fun x =>
  andF (app f (varT i) (varT x))
    (allF fun y => impF (app f (varT i) (varT y)) (eqF (varT y) (varT x)));
let injects (dom cod : Tm) := exF fun f =>
  andF (functionOn (varT f) dom cod) (allIn dom fun i => allIn dom fun j => allIn cod fun x =>
    impF (andF (app (varT f) (varT i) (varT x)) (app (varT f) (varT j) (varT x)))
      (eqF (varT i) (varT j)));
let hartogs (a : Tm) (b : ℕ) := andF (ordF b)
  (andF (notF (injects (varT b) a)) (allIn (varT b) fun t => injects (varT t) a));
let homogeneous (red : Bool) (R α κ : Tm) := exF fun f =>
  andF (functionOn (varT f) α κ)
    (allIn α fun i => allIn (varT i) fun j => allIn κ fun x => allIn κ fun y =>
      impF (andF (app (varT f) (varT j) (varT x)) (app (varT f) (varT i) (varT y)))
        (andF (memF (varT x) (varT y))
          (let edge := memF (pairT (varT x) (varT y)) R; if red then edge else notF edge)));
let P := toSentence (exF fun ω₁ => exF fun ω₂ =>
  andF (hartogs omT ω₁) (andF (hartogs (varT ω₁) ω₂)
    (allIn (varT ω₂) fun α => allF fun R =>
      orF (homogeneous true (varT R) (varT α) (varT ω₂))
          (homogeneous false (varT R) (varT α) (varT ω₂)))));
¬ (FirstOrder.Language.Theory.ModelsBoundedFormula ZFC P.not)
)) := by
  intro hnot
  apply hnot
  have hmod : ∀ (M : Type) [Erdos1170V2.L.Structure M] [Nonempty M],
      M ⊨ Erdos1170V2.ZFC → M ⊨ Erdos1170V2.P.not := by
    intro M _ _ hM
    exact Erdos1170V2.realize_P_not_iff.mpr fun ω₁ ω₂ hω₁ hω₂ =>
      (Erdos1170V2.ch_or_not_ch hM hω₁ hω₂).elim
        (fun ⟨_, he⟩ => Erdos1170V2.CH_negative1170 hM hω₁ hω₂ he)
        (fun ⟨_, he⟩ => Erdos1170V2.nonCH_negative1170 hM hω₁ hω₂ he)
  intro M v xs
  have h0 : M ⊨ Erdos1170V2.P.not := hmod M M.is_model
  rw [Subsingleton.elim v default, Subsingleton.elim xs default]
  dsimp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize] at h0
  convert h0 using 2
  simp only [Erdos1170V2.P, Erdos1170V2.toSentence, Erdos1170V2.hartogs, Erdos1170V2.ordF,
    Erdos1170V2.subsetF, Erdos1170V2.injects, Erdos1170V2.homogeneous, Erdos1170V2.functionOn,
    Erdos1170V2.app, Erdos1170V2.allIn, Erdos1170V2.exIn, Erdos1170V2.allF, Erdos1170V2.exF,
    Erdos1170V2.andF, Erdos1170V2.orF, Erdos1170V2.impF, Erdos1170V2.iffF, Erdos1170V2.notF,
    Erdos1170V2.memF, Erdos1170V2.eqF, Erdos1170V2.rel, Erdos1170V2.empT, Erdos1170V2.omT,
    Erdos1170V2.powT, Erdos1170V2.pairT]
  congr! 2
