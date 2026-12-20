import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Restricted
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Root

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Ultra.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter ArchimedeanClass
open scoped Topology
noncomputable section
namespace TarskiDC

def FullResidue (M : Type*) [Field M] [LinearOrder M] [IsOrderedRing M] : Prop :=
  ∀ r : ℝ, ∃ x : M, 0 ≤ mk x ∧ stdPart x = r

abbrev U := Filter.hyperfilter ℕ
abbrev Up (M : Type*) := U.toFilter.Product fun _ : ℕ => M
def rep {M : Type*} (f : ℕ → M) : Up M := (f : Up M)

variable {M : Type*} [L.Structure M]

theorem up_sent (M : Type*) [L.Structure M] (φ : L.Sentence) :
    Up M ⊨ φ ↔ M ⊨ φ := by
  have : Nonempty M := ⟨zeroR M⟩
  rw [Ultraproduct.sentence_realize]
  exact Filter.eventually_const

theorem up_le (f g : ℕ → M) :
    leR (rep f) (rep g) ↔ ∀ᶠ i in U.toFilter, leR (f i) (g i) := by
  have h := relMap_quotient_mk' (L := L) (U.toFilter.productSetoid (fun _ : ℕ => M))
    rLe (![f,g] : Fin 2 → ℕ → M)
  have hl : (fun j => rep ((![f,g] : Fin 2 → ℕ → M) j)) = ![rep f,rep g] := by
    funext j; fin_cases j <;> rfl
  have hr (i : ℕ) : (fun j => (![f,g] : Fin 2 → ℕ → M) j i) = ![f i,g i] := by
    funext j; fin_cases j <;> rfl
  unfold leR
  rw [← hl]
  refine h.trans ?_
  exact eventually_congr (Eventually.of_forall fun i => by rw [hr])

def constMap (x : M) : Up M := rep (fun _ => x)

theorem map_f {n : ℕ} (s : L.Functions n) (v : Fin n → M) :
    Structure.funMap (L := L) s (fun i => constMap (v i)) =
    constMap (Structure.funMap (L := L) s v) :=
  Ultraproduct.funMap_cast (M := fun _ : ℕ => M) (u := U) s (fun i _ => v i)

section
variable [Field M] [LinearOrder M] [Field (Up M)] [LinearOrder (Up M)]

def diagonal (a : Agrees M) (b : Agrees (Up M)) : M →+* Up M where
  toFun := constMap
  map_zero' := by
    rw [← a.zero, ← b.zero]
    unfold zeroR
    rw [← map_f]
    exact congrArg _ (Subsingleton.elim _ _)
  map_one' := by
    rw [← a.one, ← b.one]
    unfold oneR
    rw [← map_f]
    exact congrArg _ (Subsingleton.elim _ _)
  map_add' x y := by
    rw [← a.add, ← b.add]
    unfold plus
    rw [← map_f]
    congr 1
    funext i; fin_cases i <;> rfl
  map_mul' x y := by
    rw [← a.mul, ← b.mul]
    unfold times
    rw [← map_f]
    congr 1
    funext i; fin_cases i <;> rfl

variable [IsOrderedRing M] [IsOrderedRing (Up M)]

theorem up_full (a : Agrees M) (b : Agrees (Up M)) : FullResidue (Up M) := by
  intro r
  obtain ⟨q,_,_,hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_seq_strictMono_tendsto
    Rat.cast_mono r
  let f := fun i => (q i : M)
  let x := rep f
  have diag (t : ℚ) : rep (fun _ => (t : M)) = (t : Up M) := map_ratCast (diagonal a b) t
  have hl (s : ℚ) (hs : (s : ℝ) < r) : (s : Up M) ≤ x := by
    rw [← diag, ← b.le]
    apply (up_le _ _).mpr
    apply Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hq.eventually (lt_mem_nhds hs)] with i hi
    exact (a.le _ _).mpr (Rat.cast_le.mpr (Rat.cast_lt (K := ℝ) |>.mp hi).le)
  have hu (t : ℚ) (ht : r < (t : ℝ)) : x ≤ (t : Up M) := by
    rw [← diag, ← b.le]
    apply (up_le _ _).mpr
    apply Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hq.eventually (show ∀ᶠ z : ℝ in 𝓝 r, z < (t : ℝ) from Iio_mem_nhds ht)] with i hi
    exact (a.le _ _).mpr (Rat.cast_le.mpr (Rat.cast_lt (K := ℝ) |>.mp hi).le)
  obtain ⟨l,hlo⟩ := exists_rat_lt r
  obtain ⟨u,hup⟩ := exists_rat_gt r
  have hx : 0 ≤ mk x := (le_min (mk_ratCast_nonneg l) (mk_ratCast_nonneg u)).trans
    (min_le_mk_of_le_of_le (hl l hlo) (hu u hup))
  refine ⟨x,hx,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn h
    exact hs'.not_ge (by simpa only [stdPart_ratCast] using stdPart_monotoneOn hx (mk_ratCast_nonneg s) (hu s hs))
  · by_contra! h
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn h
    exact hs.not_ge (by simpa only [stdPart_ratCast] using stdPart_monotoneOn (mk_ratCast_nonneg s) hx (hl s hs'))

end
end TarskiDC

namespace TarskiDC

def ResidueCase : Prop :=
  ∀ (M : Type) [L.Structure M] [Field M] [LinearOrder M] [IsOrderedRing M],
    Agrees M → ExpLaws (E : M → M) → DC M → FullResidue M →
    (∀ x : M, 0 ≤ mk x → 0 ≤ mk (E x) ∧ stdPart (E x) = Real.exp (stdPart x)) →
    M ≅[L] ℝ

theorem to_real (h : ResidueCase) (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) :
    M ≅[L] ℝ := by
  have hu : Up M ⊨ dcTheory := Theory.model_iff _ |>.mpr fun φ hφ =>
    (up_sent M φ).mpr ((Theory.model_iff _).mp hm φ hφ)
  obtain ⟨f,o,i,a,_⟩ := field_exists (Theory.model_union_iff.mp hm).1
  obtain ⟨g,p,j,b,hE⟩ := field_exists (Theory.model_union_iff.mp hu).1
  have t := h (Up M) b hE ((dc_model_iff _).mp hu).2 (up_full a b)
    (fun _ hx => ⟨hE.finite hx,hE.standard hx⟩)
  exact elementarilyEquivalent_iff.mpr fun φ =>
    (up_sent M φ).symm.trans (t.realize_sentence φ)

theorem complete_of_residue (h : ResidueCase) : dcTheory.IsComplete := by
  have : ℝ ⊨ dcTheory := dc_model_real
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ, fun M N =>
      (to_real h M M.is_model).trans (to_real h N N.is_model).symm⟩

theorem of_full_residue (sc : TarskiExponentialFunctionProblem.RealSchanuelConjecture)
    (h : TarskiExponentialFunctionProblem.RealSchanuelConjecture → ResidueCase) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_semantic sc (fun s => complete_of_residue (h s))

end TarskiDC
end
end

-- Diagram.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
noncomputable section
namespace TarskiDC

def Partial (K : Type) [Field K] [LinearOrder K] (e : K → K) (s : Set ℝ) (f : ℝ → K) : Prop :=
  (∀ z ∈ s, z = 0 → f z = 0) ∧
  (∀ z ∈ s, z = 1 → f z = 1) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x+y → f z = f x + f y) ∧
  (∀ x ∈ s, ∀ z ∈ s, z = -x → f z = -f x) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x*y → f z = f x * f y) ∧
  (∀ x ∈ s, ∀ y ∈ s, x ≤ y ↔ f x ≤ f y) ∧
  (∀ x ∈ s, ∀ z ∈ s, z = Real.exp x → f z = e (f x))

namespace FiniteDiagram

abbrev Idx := Finset ℝ
abbrev V := Ultrafilter.of (atTop : Filter Idx)
abbrev DProd (K : Type) := V.toFilter.Product fun _ : Idx => K
def cl {K : Type} (f : Idx → K) : DProd K := (f : DProd K)

theorem large (x : ℝ) : ∀ᶠ s : Idx in V.toFilter, x ∈ s :=
  (Filter.eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)

theorem eq_cl {K : Type} {f g : Idx → K} (h : ∀ᶠ i in V.toFilter, f i = g i) :
    cl f = cl g := Quotient.sound h

theorem sent (K : Type) [L.Structure K] (φ : L.Sentence) : DProd K ⊨ φ ↔ K ⊨ φ := by
  have : Nonempty K := ⟨zeroR K⟩
  rw [Ultraproduct.sentence_realize]
  exact Filter.eventually_const

variable {K : Type} [L.Structure K]

theorem d_le (f g : Idx → K) :
    leR (cl f) (cl g) ↔ ∀ᶠ i in V.toFilter, leR (f i) (g i) := by
  have h := relMap_quotient_mk' (L := L) (V.toFilter.productSetoid (fun _ : Idx => K))
    rLe (![f,g] : Fin 2 → Idx → K)
  have hl : (fun j => cl ((![f,g] : Fin 2 → Idx → K) j)) = ![cl f,cl g] := by
    funext j; fin_cases j <;> rfl
  have hr (i : Idx) : (fun j => (![f,g] : Fin 2 → Idx → K) j i) = ![f i,g i] := by
    funext j; fin_cases j <;> rfl
  unfold leR
  rw [← hl]
  refine h.trans ?_
  exact eventually_congr (Eventually.of_forall fun i => by rw [hr])

theorem d_fun {n : ℕ} (p : L.Functions n) (x : Fin n → Idx → K) :
    Structure.funMap (L := L) p (fun i => cl (x i)) =
    cl (fun s => Structure.funMap (L := L) p (fun i => x i s)) :=
  Ultraproduct.funMap_cast (M := fun _ : Idx => K) (u := V) p x

theorem d_fun0 (p : L.Functions 0) :
    Structure.funMap (L := L) p (Fin.elim0 : Fin 0 → DProd K) =
    cl (fun _ => Structure.funMap (L := L) p (Fin.elim0 : Fin 0 → K)) := by
  let x : Fin 0 → Idx → K := Fin.elim0
  have hl : (fun i => cl (x i)) = Fin.elim0 := Subsingleton.elim _ _
  have hr (s : Idx) : (fun i => x i s) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [hl,hr] using d_fun p x

theorem d_fun1 (p : L.Functions 1) (f : Idx → K) :
    Structure.funMap (L := L) p ![cl f] = cl (fun s => Structure.funMap (L := L) p ![f s]) := by
  let x : Fin 1 → Idx → K := ![f]
  have hl : (fun i => cl (x i)) = ![cl f] := by funext j; fin_cases j; rfl
  have hr (s : Idx) : (fun i => x i s) = ![f s] := by funext j; fin_cases j; rfl
  simpa only [hl,hr] using d_fun p x

theorem d_fun2 (p : L.Functions 2) (f g : Idx → K) :
    Structure.funMap (L := L) p ![cl f,cl g] =
    cl (fun s => Structure.funMap (L := L) p ![f s,g s]) := by
  let x : Fin 2 → Idx → K := ![f,g]
  have hl : (fun i => cl (x i)) = ![cl f,cl g] := by funext j; fin_cases j <;> rfl
  have hr (s : Idx) : (fun i => x i s) = ![f s,g s] := by funext j; fin_cases j <;> rfl
  simpa only [hl,hr] using d_fun p x

end FiniteDiagram

open FiniteDiagram in
theorem diagram {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (a : Agrees K) (h : K ⊨ dcTheory)
    (part : ∀ s : Finset ℝ, ∃ f : ℝ → K, Partial K E ↑s f) :
    ∃ (N : Type) (_ : L.Structure N) (_ : Field N) (_ : LinearOrder N) (_ : IsOrderedRing N),
      Agrees N ∧ ExpLaws (E : N → N) ∧ DC N ∧ (K ≅[L] N) ∧ ∃ f : ℝ → N, Partial N E Set.univ f := by
  choose F hF using part
  have hu : DProd K ⊨ dcTheory := Theory.model_iff _ |>.mpr fun φ hφ =>
    (sent K φ).mpr ((Theory.model_iff _).mp h φ hφ)
  obtain ⟨g,p,j,b,hE⟩ := field_exists (Theory.model_union_iff.mp hu).1
  have heq : K ≅[L] DProd K := elementarilyEquivalent_iff.mpr fun φ => (sent K φ).symm
  let f : ℝ → Idx → K := fun x s => F s x
  refine ⟨DProd K, inferInstance, g, p, j, b, hE, ((dc_model_iff _).mp hu).2, heq,
    (fun x => cl (f x)), ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro z _ hz
    rw [← b.zero]
    unfold zeroR
    rw [d_fun0]
    apply eq_cl
    filter_upwards [large z] with s hs
    exact ((hF s).1 z hs hz).trans a.zero.symm
  · intro z _ hz
    rw [← b.one]
    unfold oneR
    rw [d_fun0]
    apply eq_cl
    filter_upwards [large z] with s hs
    exact ((hF s).2.1 z hs hz).trans a.one.symm
  · intro x _ y _ z _ hz
    rw [← b.add]
    unfold plus
    rw [d_fun2]
    apply eq_cl
    filter_upwards [large x,large y,large z] with s hx hy hz'
    exact ((hF s).2.2.1 x hx y hy z hz' hz).trans (a.add _ _).symm
  · intro x _ z _ hz
    rw [← b.neg,d_fun1]
    apply eq_cl
    filter_upwards [large x,large z] with s hx hz'
    exact ((hF s).2.2.2.1 x hx z hz' hz).trans (a.neg _).symm
  · intro x _ y _ z _ hz
    rw [← b.mul]
    unfold times
    rw [d_fun2]
    apply eq_cl
    filter_upwards [large x,large y,large z] with s hx hy hz'
    exact ((hF s).2.2.2.2.1 x hx y hy z hz' hz).trans (a.mul _ _).symm
  · intro x _ y _
    rw [← b.le,d_le]
    have hc : (∀ᶠ _s in V.toFilter, x ≤ y) ↔ x ≤ y := Filter.eventually_const
    refine hc.symm.trans (eventually_congr ?_)
    filter_upwards [large x,large y] with s hx hy
    exact ((hF s).2.2.2.2.2.1 x hx y hy).trans (a.le _ _).symm
  · intro x _ z _ hz
    unfold E
    rw [d_fun1]
    apply eq_cl
    filter_upwards [large x,large z] with s hx hz'
    exact (hF s).2.2.2.2.2.2 x hx z hz' hz

end TarskiDC
end
end

-- Robinson.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Classical
noncomputable section
namespace TarskiDC

abbrev RU (N : Type) := Ultrafilter.of (atTop : Filter (Finset N))
abbrev RUp (M N : Type) := (RU N).toFilter.Product fun _ : Finset N => M

def RClosed (C : ∀ (M : Type) [L.Structure M], Prop) : Prop :=
  ∀ (M N : Type) [L.Structure M], C M → C (RUp M N)

def Copies {M N : Type} [L.Structure M] [L.Structure N] (f : M ↪[L] N) : Prop :=
  ∀ s : Finset N, ∃ g : N → M,
      (∀ x, f x ∈ s → g (f x) = x) ∧
      (∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) ∧
      (∀ (n : ℕ) (a : L.Functions n) (v : Fin n → N), (∀ i, v i ∈ s) →
        Structure.funMap a v ∈ s → g (Structure.funMap a v) = Structure.funMap a (g ∘ v)) ∧
      (∀ (n : ℕ) (a : L.Relations n) (v : Fin n → N), (∀ i, v i ∈ s) →
        (Structure.RelMap a (g ∘ v) ↔ Structure.RelMap a v))

def Reflects (C : ∀ (M : Type) [L.Structure M], Prop) : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N], C M → C N → ∀ f : M ↪[L] N, Copies f

theorem rup_sent (M N : Type) [L.Structure M] (φ : L.Sentence) : RUp M N ⊨ φ ↔ M ⊨ φ := by
  have : Nonempty M := ⟨zeroR M⟩
  rw [Ultraproduct.sentence_realize]
  exact Filter.eventually_const

def rdiag (M N : Type) [L.Structure M] : M ↪ₑ[L] RUp M N where
  toFun x := ((fun _ : Finset N => x) : RUp M N)
  map_formula' := by
    have : Nonempty M := ⟨zeroR M⟩
    intro n φ x
    exact (Ultraproduct.realize_formula_cast (M := fun _ : Finset N => M)
      (u := RU N) φ (fun i _ => x i)).trans Filter.eventually_const

variable {C : ∀ (M : Type) [L.Structure M], Prop}
variable {M N : Type} [L.Structure M] [L.Structure N]

private theorem ru_mem {A : Type} (x : A) : ∀ᶠ s in (RU A).toFilter, x ∈ s :=
  (Filter.eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)

private theorem ru_tuple {A : Type} {n : ℕ} (v : Fin n → A) :
    ∀ᶠ s in (RU A).toFilter, ∀ i, v i ∈ s :=
  Filter.eventually_all.mpr fun i => ru_mem (v i)

theorem Copies.back {f : M ↪[L] N} (hf : Copies f) :
    ∃ k : N ↪[L] RUp M N, k ∘ f = (rdiag M N : M → RUp M N) := by
  unfold Copies at hf
  choose g hg using hf
  let e : N → RUp M N := fun x => ((fun s : Finset N => g s x) : RUp M N)
  have hinj : Function.Injective e := by
    intro x y he
    have heq : ∀ᶠ s in (RU N).toFilter, g s x = g s y := Quotient.exact he
    apply (Filter.eventually_const (f := (RU N).toFilter)).mp
    filter_upwards [ru_mem x,ru_mem y,heq] with s hx hy he'
    exact (hg s).2.1 x hx y hy he'
  have hfun {n} (a : L.Functions n) (v : Fin n → N) :
      e (Structure.funMap a v) = Structure.funMap a (e ∘ v) := by
    refine Eq.trans ?_ (Ultraproduct.funMap_cast (M := fun _ : Finset N => M)
      (u := RU N) a (fun i s => g s (v i))).symm
    apply Quotient.sound
    filter_upwards [ru_tuple v, ru_mem (Structure.funMap a v)] with s hv hval
    exact (hg s).2.2.1 n a v hv hval
  have hrel {n} (a : L.Relations n) (v : Fin n → N) :
      Structure.RelMap a (e ∘ v) ↔ Structure.RelMap a v := by
    have hu := relMap_quotient_mk' (L := L)
      ((RU N).toFilter.productSetoid (fun _ : Finset N => M)) a (fun i s => g s (v i))
    refine hu.trans ((eventually_congr ?_).trans Filter.eventually_const)
    filter_upwards [ru_tuple v] with s hv
    exact (hg s).2.2.2 n a v hv
  refine ⟨⟨⟨e,hinj⟩,hfun,hrel⟩,?_⟩
  funext x
  apply Quotient.sound
  filter_upwards [ru_mem (f x)] with s hs
  exact (hg s).1 x hs

theorem Reflects.back (hr : Reflects C) (hm : C M) (hn : C N) (f : M ↪[L] N) :
    ∃ k : N ↪[L] RUp M N, k ∘ f = (rdiag M N : M → RUp M N) :=
  (hr M N hm hn f).back

theorem Reflects.realize (hr : Reflects C) (hc : RClosed C) {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    ∀ {A B : Type} [L.Structure A] [L.Structure B], C A → C B →
      ∀ (f : A ↪[L] B) (v : α → A) (xs : Fin n → A),
        φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => intros; rfl
  | equal =>
    intro A B _ _ _ _ f v xs
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq f]
  | rel =>
    intro A B _ _ _ _ f v xs
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact f.map_rel _ _
  | imp _ _ ih ih' =>
    intro A B _ _ ha hb f v xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ih ha hb f, ih' ha hb f]
  | all φ ih =>
    intro A B _ _ ha hb f v xs
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro h x
      rw [← ih ha hb f, Fin.comp_snoc]
      exact h (f x)
    · intro h y
      obtain ⟨k,hk⟩ := hr.back ha hb f
      have hh := ((rdiag A B).map_boundedFormula φ.all v xs).mpr h
      rw [BoundedFormula.realize_all] at hh
      refine (ih hb (hc A B ha) k (f ∘ v) (Fin.snoc (f ∘ xs) y)).mp ?_
      rw [Fin.comp_snoc, ← Function.comp_assoc, hk, ← Function.comp_assoc, hk]
      exact hh (k y)

def Reflects.elementary (hr : Reflects C) (hc : RClosed C)
    (hm : C M) (hn : C N) (f : M ↪[L] N) : M ↪ₑ[L] N where
  toFun := f
  map_formula' := by
    intro n φ x
    have h := hr.realize hc φ hm hn f x default
    rw [Unique.eq_default (f ∘ default)] at h
    exact h

theorem Reflects.equiv (hr : Reflects C) (hc : RClosed C)
    (hm : C M) (hn : C N) (f : M ↪[L] N) : M ≅[L] N :=
  (hr.elementary hc hm hn f).elementarilyEquivalent

end TarskiDC
end
end
