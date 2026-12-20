import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.DefFixed
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.DependentLift
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.NewtonLift
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RegularReal
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Restricted
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Robinson

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- LocalLift.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
open ArchimedeanClass MvPolynomial
namespace TarskiDC
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n l : ℕ} (hA : Agrees K) (hE : ExpLaws (E : K → K)) (hD : DC K) (hR : FullResidue K)

include hA hD in
theorem newton_fixed (g : Fin l → Fin n) (P : Equations n l) :
    NewtonFixedPoint (E : K → K) g P := by
  intro B c r T hr hm hc
  exact Defs.definable_fixed hA hD (T := T)
    (fun _ u i => Defs.newtonTerm hA g P B u i) hr hm hc

include hA hE hD hR in
theorem fixed_lift (g : Fin l → Fin n) (P : Equations n l) (a : Coordinates n l → ℝ)
    (ha : ∀ k, aeval a (P k) = 0) (hr : (expJac g P a).det ≠ 0)
    (he : ∀ i, a (.inr i) = Real.exp (a (.inl (g i)))) :
    ∃! z : Coordinates n l → K, (∀ i, z (.inr i) = E (z (.inl (g i)))) ∧
      stdPart ∘ z = a ∧ (∀ i, 0 ≤ mk (z i)) ∧ ∀ k, aeval z (P k) = 0 := by
  obtain ⟨z,hz,hst,hf,hp⟩ := newton E g P a hE hR (newton_fixed hA hD g P) ha hr he
  refine ⟨z, ⟨hz,hst,hf,hp⟩, ?_⟩
  rintro w ⟨hw,hst',hf',hp'⟩
  exact unique_regular hE g P w z hf' hf (hst.trans hst'.symm) hw hz hp' hp (hst'.symm ▸ hr)

include hA hE hD hR in
theorem lift_regular (sc : RealSchanuelConjecture) (g : Fin l → Fin n)
    (hg : Function.Injective g) (P : Equations n l) (a : Coordinates n l → ℝ)
    (ha : ∀ k, aeval a (P k) = 0) (hr : (expJac g P a).det ≠ 0)
    (he : ∀ i, a (.inr i) = Real.exp (a (.inl (g i)))) :
    ∃! z : Coordinates n l → K, (∀ i, z (.inr i) = E (z (.inl (g i)))) ∧
      stdPart ∘ z = a ∧ BoundedField z := by
  let e : AddChar K K := ⟨E,hE.zero,hE.add⟩
  exact existsUnique_lift sc g hg P a (fun z => ∀ i, z (.inr i) = E (z (.inl (g i))))
    ha hr he (fun z hz => expRelations_of_addChar e g z hz)
    (fun Q hQ hrQ => fixed_lift hA hE hD hR g Q a hQ hrQ he)

end TarskiDC
end
end

-- Concat.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial

def RegularTuple {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ P : Equations n n, (∀ k, aeval (graph Real.exp id x) (P k) = 0) ∧
    (expJac id P (graph Real.exp id x)).det ≠ 0

namespace RegularTuple

variable {n r : ℕ}

private theorem graph_comp (f : Fin n → Fin r) (z : Fin r → ℝ) :
    graph Real.exp id z ∘ Sum.map f f = graph Real.exp id (z ∘ f) := by
  funext a
  cases a <;> rfl

private def entry (x : Fin n → ℝ) (p : MvPolynomial (Coordinates n n) ℚ) (j : Fin n) : ℝ :=
  aeval (graph Real.exp id x) (pderiv (.inl j) p) +
    aeval (graph Real.exp id x) (pderiv (.inr j) p) * Real.exp (x j)

private theorem jac_entry (x : Fin n → ℝ) (P : Equations n n) (k j : Fin n) :
    expJac id P (graph Real.exp id x) k j = entry x (P k) j := by
  simp [expJac, entry, graph]

private theorem entry_rename {f : Fin n → Fin r} (hf : Function.Injective f)
    (z : Fin r → ℝ) (p : MvPolynomial (Coordinates n n) ℚ) (j : Fin n) :
    entry z (rename (Sum.map f f) p) (f j) = entry (z ∘ f) p j := by
  have h := hf.sumMap hf
  have h₁ : pderiv (.inl (f j)) (rename (Sum.map f f) p) =
      rename (Sum.map f f) (pderiv (.inl j) p) := pderiv_rename h (.inl j) p
  have h₂ : pderiv (.inr (f j)) (rename (Sum.map f f) p) =
      rename (Sum.map f f) (pderiv (.inr j) p) := pderiv_rename h (.inr j) p
  simp only [entry, h₁, h₂, aeval_rename, graph_comp, Function.comp_apply]

private theorem entry_other {f : Fin n → Fin r} {j : Fin r} (hj : ∀ i, f i ≠ j)
    (z : Fin r → ℝ) (p : MvPolynomial (Coordinates n n) ℚ) :
    entry z (rename (Sum.map f f) p) j = 0 := by
  have h₁ : pderiv (.inl j) (rename (Sum.map f f) p) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨i, _, hi⟩ := mem_vars_rename _ _ h
    cases i <;> simp [hj] at hi
  have h₂ : pderiv (.inr j) (rename (Sum.map f f) p) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨i, _, hi⟩ := mem_vars_rename _ _ h
    cases i <;> simp [hj] at hi
  simp [entry, h₁, h₂]

theorem join {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : RegularTuple x) (hy : RegularTuple y) :
    ∃ (z : Fin (n+m) → ℝ) (i : Fin n → Fin (n+m)) (j : Fin m → Fin (n+m)),
      RegularTuple z ∧ z ∘ i = x ∧ z ∘ j = y := by
  obtain ⟨P, hp, hP⟩ := hx
  obtain ⟨Q, hq, hQ⟩ := hy
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let i : Fin n → Fin (n+m) := e ∘ Sum.inl
  let j : Fin m → Fin (n+m) := e ∘ Sum.inr
  let z := Sum.elim x y ∘ e.symm
  let R : Equations (n+m) (n+m) :=
    Sum.elim (fun a => rename (Sum.map i i) (P a))
      (fun b => rename (Sum.map j j) (Q b)) ∘ e.symm
  have hi : Function.Injective i := e.injective.comp Sum.inl_injective
  have hj : Function.Injective j := e.injective.comp Sum.inr_injective
  have hij (a : Fin n) (b : Fin m) : i a ≠ j b := e.injective.ne Sum.inl_ne_inr
  have hzi : z ∘ i = x := by funext a; simp [z, i]
  have hzj : z ∘ j = y := by funext b; simp [z, j]
  have hRi (a : Fin n) : R (i a) = rename (Sum.map i i) (P a) := by simp [R, i]
  have hRj (b : Fin m) : R (j b) = rename (Sum.map j j) (Q b) := by simp [R, j]
  refine ⟨z, i, j, ⟨R, ?_, ?_⟩, hzi, hzj⟩
  · intro k
    obtain ⟨a | b, rfl⟩ := e.surjective k
    · change aeval _ (R (i a)) = _
      rw [hRi, aeval_rename, graph_comp, hzi, hp]
    · change aeval _ (R (j b)) = _
      rw [hRj, aeval_rename, graph_comp, hzj, hq]
  · have hblock : (expJac id R (graph Real.exp id z)).submatrix e e =
        Matrix.fromBlocks (expJac id P (graph Real.exp id x)) 0 0
          (expJac id Q (graph Real.exp id y)) := by
      ext a b
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          change expJac id R _ (i a) (i b) = expJac id P _ a b
          rw [jac_entry, hRi, entry_rename hi, hzi, jac_entry]
        | inr b =>
          change expJac id R _ (i a) (j b) = 0
          rw [jac_entry, hRi]
          exact entry_other (fun k => hij k b) _ _
      | inr a =>
        cases b with
        | inl b =>
          change expJac id R _ (j a) (i b) = 0
          rw [jac_entry, hRj]
          exact entry_other (fun k => (hij b k).symm) _ _
        | inr b =>
          change expJac id R _ (j a) (j b) = expJac id Q _ a b
          rw [jac_entry, hRj, entry_rename hj, hzj, jac_entry]
    rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hP hQ

end RegularTuple
end TarskiLift
end
end

-- Approx.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
open ArchimedeanClass MvPolynomial Filter
open scoped Topology
namespace TarskiDC

def RegularDensity : Prop :=
  ∀ {n : ℕ} (a : Fin n → ℝ) {s : Set (Fin n → ℝ)}, s ∈ 𝓝 a →
    ∃ x ∈ s, RegularTuple x ∧ ∀ p : MvPolynomial (Coordinates n n) ℚ,
      aeval (graph Real.exp id a) p = 0 → aeval (graph Real.exp id x) p = 0

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n : ℕ} (hA : Agrees K) (hE : ExpLaws (E : K → K)) (hD : DC K) (hR : FullResidue K)

include hA hE hD hR in
theorem tuple_in_field (sc : RealSchanuelConjecture) (den : RegularDensity) (a : Fin n → ℝ) :
    ∃ v : Fin n → K, (∀ i j, a i ≤ a j ↔ v i ≤ v j) ∧
      ∀ p : MvPolynomial (Coordinates n n) ℚ,
        aeval (graph Real.exp id a) p = 0 → aeval (graph E id v) p = 0 := by
  let s := {x : Fin n → ℝ | ∀ i j, a i < a j → x i < x j}
  have hs : s ∈ 𝓝 a := by
    change ∀ᶠ x in 𝓝 a, ∀ i j, a i < a j → x i < x j
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : a i < a j
    · have hop : IsOpen {x : Fin n → ℝ | x i < x j} :=
        isOpen_lt (continuous_apply i) (continuous_apply j)
      filter_upwards [hop.mem_nhds (show a ∈ {x : Fin n → ℝ | x i < x j} from h)]
      exact fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨x,hx,⟨P,hp,hr⟩,hpres⟩ := den a hs
  obtain ⟨z,⟨hz,hsz,hb⟩,_⟩ := lift_regular hA hE hD hR sc id Function.injective_id P
    (graph Real.exp id x) hp hr (fun _ => rfl)
  let v (i : Fin n) := z (.inl i)
  have hgraph : graph E id v = z := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact (hz j).symm
  have hzero (p : MvPolynomial (Coordinates n n) ℚ) (h : aeval (graph Real.exp id a) p = 0) :
      aeval (graph E id v) p = 0 := by
    rw [hgraph]
    apply (boundedField_iff z hb.coord).mp hb
    rw [hsz]
    exact hpres p h
  have hl {i j} (h : a i < a j) : v i < v j := by
    by_contra! hn
    have hst := stdPart_monotoneOn (hb.coord (.inl j)) (hb.coord (.inl i)) hn
    have h1 : stdPart (z (.inl j)) = x j := congrFun hsz (.inl j)
    have h2 : stdPart (z (.inl i)) = x i := congrFun hsz (.inl i)
    rw [h1,h2] at hst
    exact (hx i j h).not_ge hst
  refine ⟨v,fun i j => ⟨fun h => ?_,fun h => le_of_not_gt (fun hh => (hl hh).not_ge h)⟩, hzero⟩
  rcases h.eq_or_lt with h | h
  · have hsub := hzero (X (.inl i) - X (.inl j)) (by simp [graph,h])
    exact le_of_eq (sub_eq_zero.mp (by simpa [graph] using hsub))
  · exact (hl h).le
end TarskiDC
end
end

-- Finite.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
open MvPolynomial
namespace TarskiDC

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  (hA : Agrees K) (hE : ExpLaws (E : K → K)) (hD : DC K) (hR : FullResidue K)

include hA hE hD hR in
theorem finite_part (sc : RealSchanuelConjecture) (den : RegularDensity) (s : Finset ℝ) :
    ∃ f : ℝ → K, Partial K E ↑s f := by
  classical
  let n := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin s
  let a (i : Fin n) : ℝ := (e.symm i).val
  obtain ⟨v, ho, hp⟩ := tuple_in_field hA hE hD hR sc den a
  let t (i : Fin n) : MvPolynomial (Coordinates n n) ℚ := X (.inl i)
  let w (i : Fin n) : MvPolynomial (Coordinates n n) ℚ := X (.inr i)
  let f (x : ℝ) : K := if h : x ∈ s then v (e ⟨x,h⟩) else 0
  have index (x) (hx : x ∈ (↑s : Set ℝ)) : ∃ i, a i = x ∧ v i = f x :=
    ⟨e ⟨x,hx⟩, by simp [a], by simp [f,show x ∈ s from hx]⟩
  refine ⟨f,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz he
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk']
    simpa [graph,t] using hp (t k) (by simp [graph,t,hk,he])
  · intro z hz he
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk']
    simpa [graph,t,sub_eq_zero] using hp (t k - 1) (by simp [graph,t,hk,he])
  · intro x hx y hy z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨j,hj,hj'⟩ := index y hy
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk',← hj',← hi']
    simpa [graph,t,sub_eq_zero] using hp (t k - (t i + t j)) (by simp [graph,t,hi,hj,hk,he])
  · intro x hx z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk',← hi']
    apply eq_neg_of_add_eq_zero_left
    simpa [graph,t] using hp (t k + t i) (by simp [graph,t,hi,hk,he])
  · intro x hx y hy z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨j,hj,hj'⟩ := index y hy
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk',← hj',← hi']
    simpa [graph,t,sub_eq_zero] using hp (t k - t i * t j) (by simp [graph,t,hi,hj,hk,he])
  · intro x hx y hy
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨j,hj,hj'⟩ := index y hy
    simpa only [hi,hj,hi',hj'] using ho i j
  · intro x hx z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk',← hi']
    simpa [graph,t,w,sub_eq_zero] using hp (t k - w i) (by simp [graph,t,w,hi,hk,he])

def ReductEmb (K : Type) [Field K] [LinearOrder K] (e : K → K) : Prop :=
  letI : L.Structure K := restricted K e
  letI : L.Structure ℝ := restricted ℝ Real.exp
  Nonempty (ℝ ↪[L] K)

omit [L.Structure K] in
theorem restrict_total {e : K → K} {f : ℝ → K} (h : Partial K e Set.univ f) :
    ReductEmb K e := by
  obtain ⟨h0,h1,ha,hn,hm,ho,he⟩ := h
  have hinj : Function.Injective f := fun x y hxy =>
    le_antisymm ((ho x trivial y trivial).mpr hxy.le) ((ho y trivial x trivial).mpr hxy.ge)
  let S : L.Substructure ℝ := ⊤
  have hh := restrict_embed (e := e) S (fun x => f x.val) (hinj.comp Subtype.val_injective)
    (fun z => h0 _ trivial) (fun z => h1 _ trivial)
    (fun x y z => ha _ trivial _ trivial _ trivial)
    (fun x z => hn _ trivial _ trivial) (fun x y z => hm _ trivial _ trivial _ trivial)
    (fun x y => ho _ trivial _ trivial) (fun x z => he _ trivial _ trivial)
  let : L.Structure K := restricted K e
  let : L.Structure ℝ := restricted ℝ Real.exp
  obtain ⟨g,_⟩ := hh
  have htop : restrictedSub S = (⊤ : L.Substructure ℝ) := by ext; rfl
  rw [htop] at g
  exact ⟨g.comp (Substructure.topEquiv.symm.toEmbedding)⟩

end TarskiDC
end
end
