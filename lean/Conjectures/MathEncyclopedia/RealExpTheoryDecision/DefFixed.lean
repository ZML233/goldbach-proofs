import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Contraction
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RegularReal
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Restricted

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- DefTerms.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift

namespace TarskiDC
namespace Defs

variable {K : Type} [L.Structure K] {α β : Type} {n l : ℕ}

abbrev Td (f : (α → K) → K) := (Set.univ : Set K).TermDefinable L f
abbrev D (p : (α → K) → Prop) := (Set.univ : Set K).Definable L {x | p x}

theorem const (c : K) : Td fun _ : α → K => c :=
  ⟨(L.con (⟨c,Set.mem_univ c⟩ : (Set.univ : Set K))).term,
    rfl⟩

theorem var (i : α) : Td fun v : α → K => v i := ⟨.var i,rfl⟩

theorem conj {p q : (α → K) → Prop} (hp : D p) (hq : D q) : D fun v => p v ∧ q v :=
  hp.inter hq

theorem impl {p q : (α → K) → Prop} (hp : D p) (hq : D q) : D fun v => p v → q v := by
  have h := hp.compl.union hq
  convert h using 1
  ext x
  simp [or_iff_not_imp_left]

theorem allIdx [Finite β] {p : (α → K) → β → Prop} (h : ∀ i, D fun v => p v i) :
    D fun v => ∀ i, p v i := by
  simp only [D, Set.ofPred_forall]
  exact Set.definable_iInter_of_finite h

theorem allVec [Finite β] (p : (α → K) → (β → K) → Prop)
    (h : D fun v : α ⊕ β → K => p (v ∘ Sum.inl) (v ∘ Sum.inr)) :
    D fun v => ∀ x, p v x := by
  simpa only [D, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] using h.forall_of_finite

theorem someVec [Finite β] (p : (α → K) → (β → K) → Prop)
    (h : D fun v : α ⊕ β → K => p (v ∘ Sum.inl) (v ∘ Sum.inr)) :
    D fun v => ∃ x, p v x := by
  simpa only [D, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] using h.exists_of_finite

variable [Field K] [LinearOrder K] [IsOrderedRing K] (a : Agrees K)
variable {f g : (α → K) → K}

include a in
omit [IsOrderedRing K] in
theorem add (hf : Td f) (hg : Td g) : Td fun v => f v + g v := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := hg
  refine ⟨Functions.apply₂ (L := L[[(Set.univ : Set K)]]) (Sum.inl fAdd) s t, funext fun v => ?_⟩
  erw [Term.realize_functions_apply₂]
  exact (a.add _ _).symm

include a in
omit [IsOrderedRing K] in
theorem mul (hf : Td f) (hg : Td g) : Td fun v => f v * g v := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := hg
  refine ⟨Functions.apply₂ (L := L[[(Set.univ : Set K)]]) (Sum.inl fMul) s t, funext fun v => ?_⟩
  erw [Term.realize_functions_apply₂]
  exact (a.mul _ _).symm

include a in
omit [IsOrderedRing K] in
theorem neg (hf : Td f) : Td fun v => -f v := by
  obtain ⟨s,rfl⟩ := hf
  refine ⟨Functions.apply₁ (L := L[[(Set.univ : Set K)]]) (Sum.inl fNeg) s, funext fun v => ?_⟩
  erw [Term.realize_functions_apply₁]
  exact (a.neg _).symm

include a in
omit [IsOrderedRing K] in
theorem sub (hf : Td f) (hg : Td g) : Td fun v => f v - g v := by
  simpa only [sub_eq_add_neg] using add a hf (neg a hg)

omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem exp (hf : Td f) : Td fun v => E (f v) := by
  obtain ⟨s,rfl⟩ := hf
  refine ⟨Functions.apply₁ (L := L[[(Set.univ : Set K)]]) (Sum.inl fExp) s, funext fun v => ?_⟩
  erw [Term.realize_functions_apply₁]
  rfl

include a in
omit [IsOrderedRing K] in
theorem le (hf : Td f) (hg : Td g) : D fun v => f v ≤ g v := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := hg
  refine ⟨Relations.formula₂ (L := L[[(Set.univ : Set K)]]) (Sum.inl rLe) s t, ?_⟩
  ext v
  erw [Set.mem_ofPred_eq, Set.mem_ofPred, Formula.realize_rel₂]
  exact (a.le _ _).symm

include a in
theorem absle (hf : Td f) (hg : Td g) : D fun v => |f v| ≤ g v := by
  simp only [abs_le]
  exact conj (le a (neg a hg) hf) (le a hf hg)

include a in
omit [IsOrderedRing K] in
theorem sum {u : (α → K) → β → K} (s : Finset β) (hu : ∀ i, Td fun v => u v i) :
    Td fun v => ∑ i ∈ s, u v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α := α) (0 : K))
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact add a (hu i) ih

include a in
theorem poly {z : (α → K) → β → K} (hz : ∀ i, Td fun v => z v i)
    (p : MvPolynomial β ℚ) : Td fun v => aeval (z v) p := by
  induction p using MvPolynomial.induction_on with
  | C q => simp only [aeval_C]; exact const _
  | add p q hp hq => simp only [map_add]; exact add a hp hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact mul a hp (hz i)

include a in
theorem newtonTerm (g : Fin l → Fin n) (P : Equations n l)
    (B : Matrix (Fin n) (Fin n) K) (u : Fin n → α) (i : Fin n) :
    Td fun v : α → K => (v ∘ u) i - B.mulVec (system E g P (v ∘ u)) i := by
  apply sub a (var (u i))
  refine sum a (u := fun v j => B i j * system E g P (v ∘ u) j) Finset.univ ?_
  intro j
  apply mul a (const (B i j))
  refine poly a (z := fun v => graph E g (v ∘ u)) ?_ (P j)
  rintro (k|k)
  · exact var (u k)
  · exact exp (var (u (g k)))

end Defs
end TarskiDC
end
end

-- DefFixed.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiContract TarskiLift
namespace TarskiDC
namespace Defs

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n l : ℕ} {α : Type} (a : Agrees K) {T : (Fin n → K) → Fin n → K}

def CoordinatesDef (T : (Fin n → K) → Fin n → K) : Prop :=
  ∀ (α : Type) (u : Fin n → α) (i : Fin n), Td fun v : α → K => T (v ∘ u) i

include a in
theorem approxDef (ht : CoordinatesDef T) (c : Fin n → K) (r : K)
    (t : α) (u : Fin n → α) : D fun v : α → K => v ∘ u ∈ approx T c r (v t) := by
  apply conj
  · apply allIdx
    intro i
    exact absle a (sub a (var (u i)) (const (c i))) (const r)
  · apply allIdx
    intro i
    exact absle a (sub a (ht α u i) (var (u i))) (var t)

include a in
theorem lowerDef (ht : CoordinatesDef T) (c : Fin n → K) (r : K) :
    (Set.univ : Set K).Definable₁ L (lowerBounds (errors T c r)) := by
  let p (v t : Fin 1 → K) := t 0 ∈ errors T c r → v 0 ≤ t 0
  have h : D fun v : Fin 1 → K => ∀ t, p v t := by
    apply allVec p
    apply impl
    · apply conj
      · exact le a (const 0) (var (Sum.inr 0 : Fin 1 ⊕ Fin 1))
      exact someVec (fun (v : Fin 1 ⊕ Fin 1 → K) x => x ∈ approx T c r (v (.inr 0)))
        (approxDef (α := (Fin 1 ⊕ Fin 1) ⊕ Fin n) a ht c r (.inl (.inr 0)) Sum.inr)
    · exact le a (var (Sum.inl 0 : Fin 1 ⊕ Fin 1)) (var (Sum.inr 0 : Fin 1 ⊕ Fin 1))
  unfold Set.Definable₁
  unfold D at h
  convert h using 1
  ext v
  exact ⟨fun hb t ht' => hb ht', fun hh b hb => hh (fun _ => b) hb⟩

include a in
theorem cutDef (ht : CoordinatesDef T) (c : Fin n → K) (r : K) (i : Fin n) :
    (Set.univ : Set K).Definable₁ L (cut T c r i) := by
  let p (v t : Fin 1 → K) := 0 < t 0 ∧ ∀ x ∈ approx T c r (t 0), v 0 ≤ x i
  have h : D fun v : Fin 1 → K => ∃ t, p v t := by
    apply someVec p
    apply conj
    · simpa only [D, Set.compl_ofPred, not_le, Function.comp_apply] using
        (le a (var (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)) (const 0)).compl
    · apply allVec (fun (v : (Fin 1 ⊕ Fin 1) → K) x => x ∈ approx T c r (v (.inr 0)) →
        v (.inl 0) ≤ x i)
      exact impl (approxDef (α := (Fin 1 ⊕ Fin 1) ⊕ Fin n) a ht c r (.inl (.inr 0)) Sum.inr)
        (le a (var (Sum.inl (Sum.inl 0) : (Fin 1 ⊕ Fin 1) ⊕ Fin n)) (var (Sum.inr i : (Fin 1 ⊕ Fin 1) ⊕ Fin n)))
  unfold Set.Definable₁
  unfold D at h
  convert h using 1
  ext v
  exact ⟨fun ⟨t,ht'⟩ => ⟨fun _ => t, ht'⟩, fun ⟨t,ht'⟩ => ⟨t 0,ht'⟩⟩

theorem definable_fixed (a : Agrees K) (dc : DC K) (ht : CoordinatesDef T)
    {c : Fin n → K} {r : K} (hr : 0 ≤ r)
    (hmap : ∀ x ∈ cube c r, T x ∈ cube c r)
    (hcon : ∀ x ∈ cube c r, ∀ y ∈ cube c r, ∀ d : K, 0 ≤ d →
      (∀ i, |x i - y i| ≤ d) → ∀ i, |T x i - T y i| ≤ d / 2) :
    ∃ x ∈ cube c r, T x = x := by
  apply fixed_point hr hmap hcon
  · intro hne hb
    obtain ⟨b,hb'⟩ := definable_lub a dc (lowerDef a ht c r) hb hne.bddAbove_lowerBounds
    exact ⟨b,isLUB_lowerBounds.mp hb'⟩
  · intro i
    exact definable_lub a dc (cutDef a ht c r i)

end Defs
end TarskiDC
end
end
