import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/
/-
Tarski's exponential function problem
Evan Sinclair Smith directed the formalization, verification and adaptation
with OpenAI Codex. Licensed under the Apache License, Version 2.0.
You may obtain a copy at https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS, WITHOUT
WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Formal Conjectures
Copyright 2026 The Formal Conjectures Authors.
The language, real model, encoding, decidability predicate, theorem
statement and specialization of Schanuel are adapted from
google-deepmind/formal-conjectures under Apache 2.0.

Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The reduction and sentence-code parser are adapted from justusklocke-cloud.
The proof-search construction is adapted from ovolee37. These parts of
the original site and its formal proofs are licensed under Apache 2.0.
Problem metadata, descriptive texts, logos and trademarks are not included.

OpenAI and the prover community
The Schanuel proof and shared field and Laurent series lemmas use the
Goldbach port of OpenAI/math, family 382 and associated libraries.
See https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
and the original upstream notices for source revisions and changes at
https://github.com/evnsnclr/tarski-exponential/blob/1c54b50c1ae46677805bd24dca0f8018a317d6cc/NOTICE
-/

-- Statement.lean
section
namespace FirstOrder.Language

open Encodable

variable {L : Language} {α : Type*}

section Symbols

instance sum.encodableFunctions {L' : Language} [Encodable (Σ n, L.Functions n)]
    [Encodable (Σ n, L'.Functions n)] : Encodable (Σ n, (L.sum L').Functions n) :=
  ofEquiv _ (Equiv.sigmaSumDistrib L.Functions L'.Functions)

instance sum.encodableRelations {L' : Language} [Encodable (Σ n, L.Relations n)]
    [Encodable (Σ n, L'.Relations n)] : Encodable (Σ n, (L.sum L').Relations n) :=
  ofEquiv _ (Equiv.sigmaSumDistrib L.Relations L'.Relations)

instance IsRelational.encodableFunctions [L.IsRelational] : Encodable (Σ n, L.Functions n) :=
  ⟨fun f => isEmptyElim f.2, fun _ => none, fun f => isEmptyElim f.2⟩

instance IsAlgebraic.encodableRelations [L.IsAlgebraic] : Encodable (Σ n, L.Relations n) :=
  ⟨fun r => isEmptyElim r.2, fun _ => none, fun r => isEmptyElim r.2⟩

instance ring.encodableFunctions : Encodable (Σ n, Language.ring.Functions n) :=
  ofLeftInjection
    (fun f => match f with
      | ⟨_, .add⟩ => 0
      | ⟨_, .mul⟩ => 1
      | ⟨_, .neg⟩ => 2
      | ⟨_, .zero⟩ => 3
      | ⟨_, .one⟩ => 4)
    (fun n => match n with
      | 0 => some ⟨2, Ring.addFunc⟩
      | 1 => some ⟨2, Ring.mulFunc⟩
      | 2 => some ⟨1, Ring.negFunc⟩
      | 3 => some ⟨0, Ring.zeroFunc⟩
      | 4 => some ⟨0, Ring.oneFunc⟩
      | _ => none)
    (fun f => by rcases f with ⟨_, f⟩; cases f <;> rfl)

instance order.encodableRelations : Encodable (Σ n, Language.order.Relations n) :=
  ofLeftInjection (fun _ => (0 : ℕ)) (fun _ => some default) fun _ =>
    congrArg some (Subsingleton.elim _ _)

end Symbols

namespace BoundedFormula

variable [Encodable α] [Encodable (Σ n, L.Functions n)] [Encodable (Σ n, L.Relations n)]

instance encodableSigma : Encodable (Σ n, L.BoundedFormula α n) :=
  ofLeftInjection BoundedFormula.encoding.encode BoundedFormula.encoding.decode
    BoundedFormula.encoding.decode_encode

instance encodable (n : ℕ) : Encodable (L.BoundedFormula α n) :=
  ofLeftInjection (fun φ => (⟨n, φ⟩ : Σ n, L.BoundedFormula α n))
    (fun ψ => if h : ψ.1 = n then some (h ▸ ψ.2) else none) fun _ => dite_eq_left rfl

end BoundedFormula

end FirstOrder.Language

namespace FirstOrder

inductive expFunc : ℕ → Type
  | exp : expFunc 1
  deriving DecidableEq

namespace Language

protected def exp : Language := ⟨expFunc, fun _ => Empty⟩
  deriving IsAlgebraic

protected abbrev orderedExpField : Language :=
  Language.ring.sum (Language.exp.sum Language.order)

instance orderedExpField.instIsOrdered : Language.orderedExpField.IsOrdered :=
  ⟨Sum.inr leSymb⟩

instance exp.encodableFunctions : Encodable (Σ n, Language.exp.Functions n) :=
  Encodable.ofLeftInjection (fun _ => (0 : ℕ)) (fun _ => some ⟨1, expFunc.exp⟩) fun f => by
    rcases f with ⟨_, f⟩
    cases f
    rfl

noncomputable section Real

instance compatibleRingReal : Ring.CompatibleRing ℝ := Ring.compatibleRingOfRing ℝ

instance orderStructureReal : Language.order.Structure ℝ := orderStructure ℝ

instance orderOrderedStructureReal : Language.order.OrderedStructure ℝ := ⟨fun _ => Iff.rfl⟩

instance expStructureReal : Language.exp.Structure ℝ where
  funMap {n} f := match n, f with
    | _, .exp => fun x => Real.exp (x 0)

@[simp]
theorem funMap_exp (x : Fin 1 → ℝ) :
    Structure.funMap (L := Language.exp) expFunc.exp x = Real.exp (x 0) :=
  rfl

instance orderedExpFieldOrderedStructureReal : Language.orderedExpField.OrderedStructure ℝ :=
  ⟨fun _ => Iff.rfl⟩

end Real

end Language

end FirstOrder

namespace FirstOrder.Language.Theory

variable {L : Language} [Encodable (Σ n, L.Functions n)] [Encodable (Σ n, L.Relations n)]

def IsRecursive (T : L.Theory) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : L.Sentence, f (Encodable.encode φ) = true ↔ φ ∈ T

def IsDecidable (T : L.Theory) : Prop :=
  IsRecursive {φ | T ⊨ᵇ φ}

variable {T T' : L.Theory}

theorem isRecursive_empty : (∅ : L.Theory).IsRecursive :=
  ⟨fun _ => false, Computable.const false, fun _ => by simp⟩

theorem isRecursive_univ : IsRecursive (Set.univ : L.Theory) :=
  ⟨fun _ => true, Computable.const true, fun _ => by simp⟩

theorem IsRecursive.compl (hT : T.IsRecursive) : Tᶜ.IsRecursive := by
  obtain ⟨f, hf, hfT⟩ := hT
  refine ⟨fun n => !f n, ?_, fun φ => ?_⟩
  · exact (hf.cond (Computable.const false) (Computable.const true)).of_eq fun n => by
      cases f n <;> rfl
  · have key : ∀ (b : Bool) (P : Prop), (b = true ↔ P) → ((!b) = true ↔ ¬P) := by
      rintro b P h
      cases b <;> simp_all
    exact key _ _ (hfT φ)

theorem isDecidable_congr (h : ∀ φ : L.Sentence, T ⊨ᵇ φ ↔ T' ⊨ᵇ φ) :
    T.IsDecidable ↔ T'.IsDecidable := by
  unfold IsDecidable
  rw [show {φ : L.Sentence | T ⊨ᵇ φ} = {φ | T' ⊨ᵇ φ} from Set.ext h]

theorem isDecidable_iff_isRecursive (hT : ∀ φ : L.Sentence, T ⊨ᵇ φ → φ ∈ T) :
    T.IsDecidable ↔ T.IsRecursive := by
  unfold IsDecidable
  rw [show {φ : L.Sentence | T ⊨ᵇ φ} = T from Set.ext fun φ => ⟨hT φ, models_sentence_of_mem⟩]

theorem isDecidable_completeTheory_iff (M : Type*) [L.Structure M] [Nonempty M] :
    (L.completeTheory M).IsDecidable ↔ (L.completeTheory M).IsRecursive :=
  isDecidable_iff_isRecursive fun _ h => mem_completeTheory.2 (h.realize_sentence M)

theorem isDecidable_univ : IsDecidable (Set.univ : L.Theory) :=
  (isDecidable_iff_isRecursive fun φ _ => Set.mem_univ φ).2 isRecursive_univ

end FirstOrder.Language.Theory
end

-- Frozen.lean
section
namespace TarskiExponentialFunctionProblem
open FirstOrder

def RealSchanuelConjecture : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), LinearIndependent ℚ x →
    n ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (Real.exp ∘ x)))

theorem realSchanuelConjecture_of_schanuelConjecture
    (h : ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
      n ≤ Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))) :
    RealSchanuelConjecture := by
  intro n x hx
  let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ
  have hz := h n (f ∘ x) (hx.map' f.toLinearMap (LinearMap.ker_eq_bot.2 Complex.ofReal_injective))
  have hexp : Complex.exp ∘ f ∘ x = f ∘ Real.exp ∘ x :=
    funext fun i => (Complex.ofReal_exp (x i)).symm
  rw [hexp, Set.range_comp, Set.range_comp, ← Set.image_union,
    ← IntermediateField.adjoin_map] at hz
  exact hz.trans_eq (IntermediateField.equivMap _ f).trdeg_eq.symm

end TarskiExponentialFunctionProblem
end

-- Reduction.lean
section
namespace OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1

open FirstOrder TarskiExponentialFunctionProblem

private theorem recursively_enumerable_union {p q : ℕ → Prop} (hp : REPred p) (hq : REPred q) :
    REPred (fun n => p n ∨ q n) := by
  unfold REPred at hp hq
  obtain ⟨f,hf,hdom⟩ := Partrec.merge' hp hq
  apply hf.dom_re.of_eq
  intro n
  simpa [Part.assert, Part.some] using (hdom n).2

private theorem negative_consequence_iff {T : Language.orderedExpField.Theory}
    (hT : ∀ φ : Language.orderedExpField.Sentence, T ⊨ᵇ φ ↔ φ ∈ Language.orderedExpField.completeTheory ℝ)
    (φ : Language.orderedExpField.Sentence) : T ⊨ᵇ φ.not ↔ ¬ T ⊨ᵇ φ := by
  rw [hT φ.not,hT φ,Language.mem_completeTheory, Language.mem_completeTheory,
    Language.Sentence.realize_not]

private theorem signed_complement {T : Language.orderedExpField.Theory}
    (hT : ∀ φ : Language.orderedExpField.Sentence, T ⊨ᵇ φ ↔ φ ∈ Language.orderedExpField.completeTheory ℝ)
    (n : ℕ) :
    ((∃ φ : Language.orderedExpField.Sentence, Encodable.encode φ = n ∧ T ⊨ᵇ φ.not) ∨
      ¬ (∃ φ : Language.orderedExpField.Sentence, Encodable.encode φ = n)) ↔
      ¬ (∃ φ : Language.orderedExpField.Sentence, Encodable.encode φ = n ∧ T ⊨ᵇ φ) := by
  classical
  constructor
  · rintro (hn | hn) ⟨φ,hφ,hpos⟩
    · obtain ⟨ψ,hψ,hneg⟩ := hn
      have heq : ψ = φ := Encodable.encode_injective (hψ.trans hφ.symm)
      subst ψ
      exact (negative_consequence_iff hT φ).mp (by simpa using hneg) (by simpa using hpos)
    · exact hn ⟨φ,hφ⟩
  · intro hn
    by_cases hv : ∃ φ : Language.orderedExpField.Sentence, Encodable.encode φ = n
    · left
      obtain ⟨φ,hφ⟩ := hv
      refine ⟨φ,hφ,?_⟩
      have hneg : T ⊨ᵇ φ.not := (negative_consequence_iff hT φ).mpr
        (fun h => hn ⟨φ,hφ,by simpa using h⟩)
      simpa using hneg
    · exact Or.inr hv

def H1 : Prop :=
  ComputablePred (fun n : ℕ => ∃ φ : Language.orderedExpField.Sentence, Encodable.encode φ = n)

def H2 : Prop :=
  RealSchanuelConjecture → ∃ T : Language.orderedExpField.Theory, T.IsRecursive ∧
    ∀ φ : Language.orderedExpField.Sentence, T ⊨ᵇ φ ↔ φ ∈ Language.orderedExpField.completeTheory ℝ

def H3 : Prop :=
  ∀ T : Language.orderedExpField.Theory, T.IsRecursive → ∀ b : Bool,
    REPred (fun n : ℕ => ∃ φ : Language.orderedExpField.Sentence, Encodable.encode φ = n ∧
      T ⊨ᵇ (if b then φ else φ.not))

theorem main : H1 → H2 → H3 →
    RealSchanuelConjecture → (Language.orderedExpField.completeTheory ℝ).IsDecidable := by
  intro hParse hAxioms hSearch hSchanuel
  obtain ⟨T,hRecursive,hTheory⟩ := hAxioms hSchanuel
  have hPos : REPred (fun n : ℕ => ∃ φ : Language.orderedExpField.Sentence,
      Encodable.encode φ = n ∧ T ⊨ᵇ φ) := by simpa using hSearch T hRecursive true
  have hNeg0 : REPred (fun n : ℕ => ∃ φ : Language.orderedExpField.Sentence,
      Encodable.encode φ = n ∧ T ⊨ᵇ φ.not) := by simpa using hSearch T hRecursive false
  have hNeg := (recursively_enumerable_union hNeg0 hParse.not.to_re).of_eq (signed_complement hTheory)
  obtain ⟨f,hf,hCode⟩ := ComputablePred.computable_iff.mp
    (ComputablePred.computable_iff_re_compl_re'.mpr ⟨hPos,hNeg⟩)
  apply (Language.Theory.isDecidable_completeTheory_iff ℝ).mpr
  refine ⟨f,hf,?_⟩
  intro φ
  have hEq := congrFun hCode (Encodable.encode φ)
  change (∃ ψ : Language.orderedExpField.Sentence, Encodable.encode ψ = Encodable.encode φ ∧
    T ⊨ᵇ ψ) = (f (Encodable.encode φ) = true) at hEq
  rw [← hEq,← hTheory φ]
  constructor
  · rintro ⟨ψ,hψ,h⟩
    have heq : ψ = φ := Encodable.encode_injective hψ
    subst ψ
    simpa using h
  · intro h
    exact ⟨φ,rfl,by simpa using h⟩

end OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1
end
