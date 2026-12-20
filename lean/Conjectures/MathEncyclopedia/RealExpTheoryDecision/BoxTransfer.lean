import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Finite
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Growth
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RegularWitness
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Restricted
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RestrictedTheory
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Robinson

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Embedding.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
namespace TarskiDC

theorem density : RegularDensity :=
  @exists_regular_near

theorem full_embedding {K : Type} [L.Structure K] [Field K] [LinearOrder K]
    (a : Agrees K) {f : ℝ → K} (h : Partial K E Set.univ f) :
    Nonempty (ℝ ↪[L] K) := by
  obtain ⟨h0,h1,ha,hn,hm,ho,he⟩ := h
  have hinj : Function.Injective f := fun x y hxy =>
    le_antisymm ((ho x trivial y trivial).mpr hxy.le) ((ho y trivial x trivial).mpr hxy.ge)
  have p0 (v : Fin 0 → ℝ) : (f ∘ v) = (Fin.elim0 : Fin 0 → K) := Subsingleton.elim _ _
  have p1 (v : Fin 1 → ℝ) : (f ∘ v) = ![f (v 0)] := by funext i; fin_cases i; rfl
  have p2 (v : Fin 2 → ℝ) : (f ∘ v) = ![f (v 0),f (v 1)] := by funext i; fin_cases i <;> rfl
  refine ⟨{ toFun := f, inj' := hinj, map_fun' := ?_, map_rel' := ?_ }⟩
  · intro n b x
    rcases b with b | (b | b)
    · cases b
      · rw [p2]
        exact (ha (x 0) trivial (x 1) trivial _ trivial rfl).trans (a.add _ _).symm
      · rw [p2]
        exact (hm (x 0) trivial (x 1) trivial _ trivial rfl).trans (a.mul _ _).symm
      · rw [p1]
        exact (hn (x 0) trivial _ trivial rfl).trans (a.neg _).symm
      · rw [p0]
        exact (h0 _ trivial rfl).trans a.zero.symm
      · rw [p0]
        exact (h1 _ trivial rfl).trans a.one.symm
    · cases b
      rw [p1]
      exact he (x 0) trivial _ trivial rfl
    · exact Empty.elim b
  · intro n b x
    rcases b with b | (b | b)
    · exact Empty.elim b
    · exact Empty.elim b
    · cases b
      rw [p2]
      exact (a.le _ _).trans (ho (x 0) trivial (x 1) trivial).symm

def ContainsReal (N : Type) [L.Structure N] : Prop :=
  Nonempty (ℝ ↪[L] N)

theorem embedded (sc : RealSchanuelConjecture) (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) :
    ∃ (N : Type) (_ : L.Structure N) (_ : Field N) (_ : LinearOrder N) (_ : IsOrderedRing N),
      (M ≅[L] N) ∧ Agrees N ∧ ExpLaws (E : N → N) ∧ DC N ∧ ContainsReal N ∧
      ReductEmb N E ∧ @DC N (restricted N E) := by
  have hu : Up M ⊨ dcTheory := Theory.model_iff _ |>.mpr fun φ hφ =>
    (up_sent M φ).mpr ((Theory.model_iff _).mp hm φ hφ)
  obtain ⟨_,_,_,a,_⟩ := field_exists (Theory.model_union_iff.mp hm).1
  obtain ⟨_,_,_,b,hE⟩ := field_exists (Theory.model_union_iff.mp hu).1
  have hp := finite_part b hE ((dc_model_iff _).mp hu).2 (up_full a b) sc density
  obtain ⟨N,s,g,o,r,c,hF,hD,hMN,f,hf⟩ := diagram b hu hp
  have heq : M ≅[L] Up M := elementarilyEquivalent_iff.mpr fun φ => (up_sent M φ).symm
  exact ⟨N,s,g,o,r,heq.trans hMN,c,hF,hD,full_embedding c hf,restrict_total hf,restricted_dc c hD⟩

theorem existential_iff (sc : RealSchanuelConjecture) (φ : L.Sentence)
    (hex : BoundedFormula.IsExistential φ) :
    dcTheory ⊨ᵇ φ ↔ ℝ ⊨ φ := by
  have : ℝ ⊨ dcTheory := dc_model_real
  refine ⟨fun h => h.realize_sentence ℝ, fun h => Theory.models_sentence_iff.mpr ?_⟩
  intro M
  obtain ⟨N,s,g,o,r,he,_,_,_,⟨f⟩,_⟩ := embedded sc M M.is_model
  apply (he.realize_sentence φ).mpr
  unfold Sentence.Realize Formula.Realize at h ⊢
  have ht := hex.realize_embedding f h
  convert ht using 1

theorem existential_search (sc : RealSchanuelConjecture) :
    ∃ P : ℕ → Prop, REPred P ∧ ∀ φ : L.Sentence, BoundedFormula.IsExistential φ →
      (P (Encodable.encode φ) ↔ ℝ ⊨ φ) := by
  refine ⟨_,signed_search true,?_⟩
  intro φ h
  simp only [ite_true, Encodable.encode_injective.eq_iff, exists_eq_left, existential_iff sc φ h]

end TarskiDC
end
end

-- Transfer.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem

namespace TarskiDC

def ModelsOf (T : L.Theory) (M : Type) [L.Structure M] : Prop := M ⊨ T

theorem closed_models (T : L.Theory) : RClosed (ModelsOf T) := by
  intro M N s hm
  exact (Theory.model_iff _).mpr fun φ hφ =>
    (rup_sent M N φ).mpr ((Theory.model_iff _).mp hm φ hφ)

def RestrictedReflection : Prop := Reflects (ModelsOf rTheory)

def FullExtension : Prop :=
  ∀ (K : Type) [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K],
    Agrees K → ExpLaws (E : K → K) → Growth (E : K → K) → ReductEq K E → K ≅[L] ℝ

theorem restricted_equiv (hr : RestrictedReflection) {K : Type} [L.Structure K]
    [Field K] [LinearOrder K] [IsOrderedRing K] (a : Agrees K)
    (he : ExpLaws (E : K → K)) (hd : DC K) (emb : ReductEmb K E) :
    ReductEq K E := by
  let e : K → K := E
  have hk := reduct_model a he hd
  let : L.Structure K := restricted K e
  let : L.Structure ℝ := restricted ℝ Real.exp
  obtain ⟨f⟩ := emb
  exact (Reflects.equiv hr (closed_models rTheory) reduct_model_real hk f).symm

theorem equiv_of_transfer (hr : RestrictedReflection) (hf : FullExtension)
    (sc : RealSchanuelConjecture) (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) :
    M ≅[L] ℝ := by
  obtain ⟨N,_,_,_,_,hMN,a,he,hd,_,emb,_⟩ := embedded sc M hm
  exact hMN.trans (hf N a he he.growth (restricted_equiv hr a he hd emb))

theorem semantic_of_transfer (hr : RestrictedReflection) (hf : FullExtension) :
    SemanticStep := by
  intro sc
  have : ℝ ⊨ dcTheory := dc_model_real
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ, fun M N =>
      (equiv_of_transfer hr hf sc M M.is_model).trans (equiv_of_transfer hr hf sc N N.is_model).symm⟩

theorem of_transfer (sc : RealSchanuelConjecture) (hr : RestrictedReflection)
    (hf : FullExtension) : (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_semantic sc (semantic_of_transfer hr hf)

theorem of_full_reflection (sc : RealSchanuelConjecture) (hr : Reflects (ModelsOf dcTheory)) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable := by
  apply of_semantic sc
  intro h
  have hreal : ℝ ⊨ dcTheory := dc_model_real
  have heq (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) : M ≅[L] ℝ := by
    obtain ⟨N,_,_,_,_,hMN,_,_,_,⟨f⟩,_⟩ := embedded h M hm
    have hn : N ⊨ dcTheory := (Theory.model_iff _).mpr fun φ hφ =>
      (hMN.realize_sentence φ).mp ((Theory.model_iff _).mp hm φ hφ)
    exact hMN.trans (hr.equiv (closed_models dcTheory) hreal hn f).symm
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ, fun M N => (heq M M.is_model).trans (heq N N.is_model).symm⟩

end TarskiDC
end
end

-- FieldMaps.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3
namespace TarskiDC
variable {M N : Type}

private theorem comp0 (f : M → N) (v : Fin 0 → M) :
    f ∘ v = (Fin.elim0 : Fin 0 → N) := Subsingleton.elim _ _
private theorem comp1 (f : M → N) (v : Fin 1 → M) : f ∘ v = ![f (v 0)] := by
  funext i; fin_cases i; rfl
private theorem comp2 (f : M → N) (v : Fin 2 → M) : f ∘ v = ![f (v 0), f (v 1)] := by
  funext i; fin_cases i <;> rfl

variable [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [Field N] [LinearOrder N]

theorem to_ring (a : Agrees M) (b : Agrees N) (f : M ↪[L] N) :
    ∃ g : M →+* N, (∀ x, g x = f x) ∧ StrictMono g ∧ ∀ x, g (E x) = E (g x) := by
  let g : M →+* N := {
    toFun := f
    map_zero' := by
      rw [← a.zero,zeroR,f.map_fun,comp0]
      exact b.zero
    map_one' := by
      rw [← a.one,oneR,f.map_fun,comp0]
      exact b.one
    map_add' := fun x y => by
      rw [← a.add,plus,f.map_fun,comp2]
      exact b.add _ _
    map_mul' := fun x y => by
      rw [← a.mul,times,f.map_fun,comp2]
      exact b.mul _ _ }
  refine ⟨g,fun x => rfl,?_,?_⟩
  · intro x y h
    have hf := f.map_rel rLe ![y,x]
    rw [comp2] at hf
    have he : f y ≤ f x ↔ y ≤ x := (b.le _ _).symm.trans (hf.trans (a.le _ _))
    exact lt_of_not_ge fun hn => h.not_ge (he.mp hn)
  · intro x
    change f (E x) = E (f x)
    rw [E,f.map_fun,comp1]
    rfl

theorem from_partial (a : Agrees M) (b : Agrees N) (s : Finset N) (g : N → M)
    (h0 : ∀ z ∈ s, z = 0 → g z = 0)
    (h1 : ∀ z ∈ s, z = 1 → g z = 1)
    (ha : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x+y → g z = g x + g y)
    (hn : ∀ x ∈ s, ∀ z ∈ s, z = -x → g z = -g x)
    (hm : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x*y → g z = g x * g y)
    (ho : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ↔ g x ≤ g y)
    (he : ∀ x ∈ s, ∀ z ∈ s, z = E x → g z = E (g x)) :
    (∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) ∧
    (∀ (n : ℕ) (u : L.Functions n) (v : Fin n → N), (∀ i, v i ∈ s) →
      Structure.funMap u v ∈ s → g (Structure.funMap u v) = Structure.funMap u (g ∘ v)) ∧
    (∀ (n : ℕ) (u : L.Relations n) (v : Fin n → N), (∀ i, v i ∈ s) →
      (Structure.RelMap u (g ∘ v) ↔ Structure.RelMap u v)) := by
  have h0v (v : Fin 0 → N) : v = Fin.elim0 := Subsingleton.elim _ _
  have h1v (v : Fin 1 → N) : v = ![v 0] := comp1 id v
  have h2v (v : Fin 2 → N) : v = ![v 0,v 1] := comp2 id v
  refine ⟨fun x hx y hy h => le_antisymm ((ho x hx y hy).mpr h.le) ((ho y hy x hx).mpr h.ge),?_,?_⟩
  · intro n u v hv hs
    rcases u with u | (u | u)
    · cases u
      · rw [comp2]
        exact (ha _ (hv 0) _ (hv 1) _ hs ((congrArg (Structure.funMap fAdd) (h2v v)).trans
          (b.add _ _))).trans (a.add _ _).symm
      · rw [comp2]
        exact (hm _ (hv 0) _ (hv 1) _ hs ((congrArg (Structure.funMap fMul) (h2v v)).trans
          (b.mul _ _))).trans (a.mul _ _).symm
      · rw [comp1]
        exact (hn _ (hv 0) _ hs ((congrArg (Structure.funMap fNeg) (h1v v)).trans
          (b.neg _))).trans (a.neg _).symm
      · rw [comp0]
        exact (h0 _ hs ((congrArg (Structure.funMap fZero) (h0v v)).trans b.zero)).trans a.zero.symm
      · rw [comp0]
        exact (h1 _ hs ((congrArg (Structure.funMap fOne) (h0v v)).trans b.one)).trans a.one.symm
    · cases u
      rw [comp1]
      exact he _ (hv 0) _ hs (congrArg (Structure.funMap fExp) (h1v v))
    · exact Empty.elim u
  · intro n u v hv
    rcases u with u | (u | u)
    · exact Empty.elim u
    · exact Empty.elim u
    · cases u
      rw [comp2]
      exact (a.le _ _).trans ((ho _ (hv 0) _ (hv 1)).symm.trans ((b.le _ _).symm.trans
        (iff_of_eq (congrArg (Structure.RelMap rLe) (h2v v).symm))))
end TarskiDC
end
end

-- BoxTransfer.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
open ArchimedeanClass
namespace TarskiDC

def BoxZero (K : Type) [L.Structure K] [Field K] [LinearOrder K]
    (d : ℕ) (t : OTerm) : Prop :=
  ∃ v : ℕ → K, (∀ i < d, -1 ≤ v i ∧ v i ≤ 1) ∧ t.eval K (fun _ => 0) v = 0

theorem real_agrees : Agrees ℝ :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl⟩

section
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (a : Agrees K) (he : ExpLaws (E : K → K)) {d : ℕ}

include a he in
theorem finite_term (t : OTerm) (ht : t.isBounded d = true) (v : ℕ → K)
    (hv : ∀ i < d, 0 ≤ mk (v i)) :
    0 ≤ mk (t.eval K (fun _ => 0) v) ∧
    stdPart (t.eval K (fun _ => 0) v) = t.eval ℝ (fun _ => 0) (stdPart ∘ v) := by
  induction t with
  | fvar i => simp [OTerm.isBounded] at ht
  | bvar i => exact ⟨hv i (of_decide_eq_true ht),rfl⟩
  | zero =>
    change 0 ≤ mk (zeroR K) ∧ stdPart (zeroR K) = 0
    simp [a.zero]
  | one =>
    change 0 ≤ mk (oneR K) ∧ stdPart (oneR K) = 1
    simp [a.one]
  | neg t ih =>
    obtain ⟨h,e⟩ := ih ht
    simp only [OTerm.eval,a.neg,mk_neg,stdPart_neg,e]
    exact ⟨h,rfl⟩
  | exp t ih =>
    obtain ⟨h,e⟩ := ih ht
    exact ⟨he.finite h,(he.standard h).trans (congrArg Real.exp e)⟩
  | add t u ih jh =>
    obtain ⟨ht,hu⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨h,e⟩ := ih ht
    obtain ⟨k,f⟩ := jh hu
    change 0 ≤ mk (plus _ _) ∧ stdPart (plus _ _) = _
    rw [a.add, stdPart_add h k, e, f]
    exact ⟨(le_min h k).trans (min_le_mk_add _ _),rfl⟩
  | mul t u ih jh =>
    obtain ⟨ht,hu⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨h,e⟩ := ih ht
    obtain ⟨k,f⟩ := jh hu
    change 0 ≤ mk (times _ _) ∧ stdPart (times _ _) = _
    rw [a.mul, mk_mul, stdPart_mul h k, e, f]
    exact ⟨add_nonneg h k,rfl⟩

include a he in
theorem box_down (t : OTerm) (ht : t.isBounded d = true) :
    BoxZero K d t → BoxZero ℝ d t := by
  rintro ⟨v,hv,hz⟩
  have hlo : 0 ≤ mk (-1 : K) := by simp
  have hhi : 0 ≤ mk (1 : K) := by simp
  have hf (i) (hi : i < d) : 0 ≤ mk (v i) :=
    (le_min hlo hhi).trans (min_le_mk_of_le_of_le (hv i hi).1 (hv i hi).2)
  refine ⟨stdPart ∘ v,fun i hi => ?_,?_⟩
  · have hl := stdPart_monotoneOn hlo (hf i hi) (hv i hi).1
    have hr := stdPart_monotoneOn (hf i hi) hhi (hv i hi).2
    simpa using And.intro hl hr
  · rw [← (finite_term a he t ht v hf).2, hz, stdPart_zero]

include a in
theorem term_map (g : ℝ →+* K) (hg : ∀ r, g (Real.exp r) = E (g r))
    (v : ℕ → ℝ) (t : OTerm) :
    g (t.eval ℝ (fun _ => 0) v) = t.eval K (fun _ => 0) (g ∘ v) := by
  induction t with
  | fvar i => exact map_zero g
  | bvar i => rfl
  | zero => exact (map_zero g).trans a.zero.symm
  | one => exact (map_one g).trans a.one.symm
  | neg t ih =>
    exact (map_neg g _).trans ((congrArg Neg.neg ih).trans (a.neg _).symm)
  | exp t ih => exact (hg _).trans (congrArg E ih)
  | add t u ih jh =>
    exact (map_add g _ _).trans ((congrArg₂ (· + ·) ih jh).trans (a.add _ _).symm)
  | mul t u ih jh =>
    exact (map_mul g _ _).trans ((congrArg₂ (· * ·) ih jh).trans (a.mul _ _).symm)

include a in
theorem box_up (f : ℝ ↪[L] K) (t : OTerm) : BoxZero ℝ d t → BoxZero K d t := by
  obtain ⟨g,_,hs,hg⟩ := to_ring real_agrees a f
  rintro ⟨v,hv,hz⟩
  refine ⟨g ∘ v,fun i hi => ?_,?_⟩
  · simpa using And.intro (hs.monotone (hv i hi).1) (hs.monotone (hv i hi).2)
  · rw [← term_map a g hg v t, hz, map_zero]
end

theorem box_truth (sc : RealSchanuelConjecture) (d : ℕ) (t : OTerm) (ht : t.isBounded d = true)
    (φ : L.Sentence)
    (hφ : ∀ (K : Type) [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K],
      Agrees K → (K ⊨ φ ↔ BoxZero K d t))
    (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) :
    M ⊨ φ ↔ ℝ ⊨ φ := by
  obtain ⟨N,s,g,o,r,he,a,hE,_,⟨f⟩,_⟩ := embedded sc M hm
  rw [he.realize_sentence φ, hφ N a, hφ ℝ real_agrees]
  exact ⟨box_down a hE t ht,box_up a f t⟩

end TarskiDC
end
end
