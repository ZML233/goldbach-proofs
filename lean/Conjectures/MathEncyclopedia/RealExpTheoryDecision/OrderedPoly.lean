import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.GeneralWitnessDC
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Implicit
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Passage

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- RegularTransfer.lean
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift ArchimedeanClass
open TarskiExponentialFunctionProblem

def AllImplicit : Prop :=
  ∀ (M N : Type) [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N] (f : M →+* N),
    Agrees N → DC N → ExpLaws (E : N → N) → ImplicitLaw f E

def RegularFinite : Prop :=
  ∀ (N : Type) [L.Structure N] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees N → (N ⊨ dcTheory) → ∀ f : ℝ →+* N, StrictMono f →
    (∀ x, f (Real.exp x) = E (f x)) →
    ∀ (n : ℕ) (x : Fin n → N), Regular f E x → ∀ i, 0 ≤ mk (x i)

def RegularRange : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees M → Agrees N → Above dcTheory ℝ M → (N ≅[L] ℝ) →
    ∀ f : M →+* N, StrictMono f → (∀ x, f (E x) = E (f x)) →
      ∀ (n : ℕ) (x : Fin n → N), Regular f E x → ∃ y, f ∘ y = x

theorem from_dc (G : AllImplicit) {M N : Type} [Field M] [Field N] [LinearOrder N]
    [IsOrderedRing N] [L.Structure N] (a : Agrees N) (hn : N ⊨ dcTheory) (f : M →+* N)
    {n : ℕ} (x : Fin n → N) :
    ∃ y, Regular f E y ∧ ∀ p, ev f E p x = 0 → ev f E p y = 0 := by
  let : TopologicalSpace N := Preorder.topology N
  let : OrderTopology N := ⟨rfl⟩
  have he := exp_laws a ((base_iff N).mp (Theory.model_union_iff.mp hn).1).1
  have hd := ((dc_model_iff N).mp hn).2
  exact regular_dc f a hd he (G M N f a hd he) x

theorem noEscape_of_regular (G : AllImplicit) (h : RegularFinite) : NoEscape := by
  intro N _ _ _ _ a hn f hf he n p hx
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,hkeep⟩ := from_dc G a hn f x
  exact ⟨y,hkeep p hx,h N a hn f hf he n y hy⟩

theorem trueBack_of_regular (G : AllImplicit) (h : RegularRange) : TrueBack dcTheory ℝ := by
  intro M N _ _ _ _ _ _ _ _ a b hm hn f hf he n p hx
  obtain ⟨x,hx⟩ := hx
  have hn' : N ⊨ dcTheory := (Theory.model_iff _).mpr fun φ hφ =>
    (hn.realize_sentence φ).mpr ((Theory.model_iff _).mp dc_model_real φ hφ)
  obtain ⟨z,hz,hkeep⟩ := from_dc G b hn' f x
  obtain ⟨y,rfl⟩ := h M N a b hm hn f hf he n z hz
  have hg : graph E id (f ∘ y) = f ∘ graph E id y := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (he (y i)).symm
  have hzero := hkeep p hx
  rw [ev,hg,← eval₂_comp] at hzero
  exact ⟨y,f.injective (hzero.trans (map_zero f).symm)⟩

theorem of_regular (sc : RealSchanuelConjecture) (G : AllImplicit)
    (hfin : RegularFinite) (hrange : RegularRange) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_two_pass sc (noEscape_of_regular G hfin) (trueBack_of_regular G hrange)

end TarskiDC.Reg
end
end

-- RegularPassage.lean
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem

theorem implicitDC : AllImplicit := by
  intro M N _ _ _ _ _ _ _ f a dc he
  exact implicit_curve f a dc he

variable {M N : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [L.Structure N] {n : ℕ}

theorem regular_witness (f : M →+* N) (a : Agrees N) (hn : N ⊨ dcTheory)
    (x : Fin n → N) :
    ∃ y, Regular f E y ∧ ∀ p, ev f E p x = 0 → ev f E p y = 0 :=
  from_dc implicitDC a hn f x

theorem masked_regular_witness (f : M →+* N) (a : Agrees N) (hn : N ⊨ dcTheory)
    (s : Fin n → Bool) (x : Fin n → N) :
    ∃ (y : Fin n → N) (P : Fin n → Poly M n),
      (∀ i, Clean s (P i)) ∧ (∀ i, ev f E (P i) y = 0) ∧ (jac f E P y).det ≠ 0 ∧
      ∀ p, Clean s p → ev f E p x = 0 → ev f E p y = 0 := by
  let : TopologicalSpace N := Preorder.topology N
  let : OrderTopology N := ⟨rfl⟩
  have he := exp_laws a ((base_iff N).mp (Theory.model_union_iff.mp hn).1).1
  have hd := ((dc_model_iff N).mp hn).2
  exact masked_dc f a hd he (implicit_curve f a hd he) s x

theorem regular_no_escape (h : RegularFinite) : NoEscape :=
  noEscape_of_regular implicitDC h

theorem regular_true_back (h : RegularRange) : TrueBack dcTheory ℝ :=
  trueBack_of_regular implicitDC h

theorem decidable_of_regular (sc : RealSchanuelConjecture)
    (hfin : RegularFinite) (hrange : RegularRange) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_regular sc implicitDC hfin hrange

end TarskiDC.Reg
end
end

-- OrderedPoly.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology Polynomial
namespace TarskiDC.Reg
variable {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K]

theorem polynomial_deriv (p : K[X]) (x : K) :
    Deriv (fun y => p.eval y) x (p.derivative.eval x) := by
  have hd : X - C x ∣ p - C (p.eval x) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨q,hq⟩ := hd
  have he := congrArg (fun r : K[X] => (derivative r).eval x) hq
  simp [derivative_mul] at he
  rw [he]
  apply deriv_of_secant q.continuousAt
  filter_upwards with y
  simpa [mul_comm] using congrArg (fun r : K[X] => r.eval y) hq

variable [L.Structure K]

omit [TopologicalSpace K] [OrderTopology K] [IsOrderedRing K] in
theorem polynomial_term {α : Type} (a : Agrees K) (p : K[X]) (i : α) :
    Defs.Td fun v : α → K => p.eval (v i) := by
  induction p using Polynomial.induction_on with
  | C c => simp only [eval_C]; exact Defs.const _
  | add p q hp hq => simp only [eval_add]; exact Defs.add a hp hq
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc]
    simp only [eval_mul,eval_X] at ih ⊢
    exact Defs.mul a ih (Defs.var i)

theorem polynomial_cross (a : Agrees K) (dc : DC K) (p : K[X]) {l r : K}
    (h : l < r) (hl : p.eval l ≤ 0) (hr : 0 < p.eval r) :
    ∃ z : K, p.eval z = 0 := by
  let S : Set (Fin 1 → K) := {v | v 0 ∈ Set.Icc l r ∧ p.eval (v 0) ≤ 0}
  have hs : (Set.univ : Set K).Definable L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const l) (Defs.var 0))
      (Defs.le a (Defs.var 0) (Defs.const r))) (Defs.le a (polynomial_term a p 0) (Defs.const 0))
  have hcl : IsClosed S := (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_le (p.continuous.comp (continuous_apply 0)) continuous_const)
  have hb : ∀ v ∈ S, ∀ i : Fin 1, l ≤ v i ∧ v i ≤ r := by
    intro v hv i
    rw [Subsingleton.elim i 0]
    exact hv.1
  have hn : S.Nonempty := ⟨fun _ => l,⟨le_rfl,h.le⟩,hl⟩
  obtain ⟨z,hz,hm⟩ := Extreme.maximum a dc hb hn hs hcl
    (Set.DefinableFun.proj L (i := 0)) (continuous_apply 0).continuousOn
  refine ⟨z 0,hz.2.eq_or_lt.resolve_right fun hneg => ?_⟩
  have hz' : z 0 < r := hz.1.2.lt_of_ne (fun e => hr.not_ge (e ▸ hz.2))
  have hp : ∀ᶠ y in 𝓝[>] (z 0), p.eval y < 0 :=
    mem_nhdsWithin_of_mem_nhds (p.continuousAt.preimage_mem_nhds (gt_mem_nhds hneg))
  obtain ⟨y,hy,hzy,hyr⟩ := (hp.and (show ∀ᶠ y in 𝓝[>] (z 0), z 0 < y ∧ y < r from
    Ioo_mem_nhdsGT hz')).exists
  exact hzy.not_ge (hm (fun _ => y) ⟨⟨hz.1.1.trans hzy.le,hyr.le⟩,hy.le⟩)

theorem polynomial_positive (a : Agrees K) (dc : DC K) (p : K[X]) (hp : 0 < p.eval 0)
    (hn : ∀ z, p.eval z ≠ 0) (y : K) : 0 < p.eval y := by
  by_contra! hy
  have hy' : p.eval y < 0 := hy.lt_of_ne (hn y)
  rcases lt_trichotomy y 0 with h|h|h
  · obtain ⟨z,hz⟩ := polynomial_cross a dc p h hy hp
    exact hn z hz
  · subst y; exact hp.not_ge hy
  · obtain ⟨z,hz⟩ := polynomial_cross a dc (-p) h (by simpa using hp.le)
      (by simpa using hy')
    exact hn z (by simpa using hz)

theorem polynomial_critical (a : Agrees K) (dc : DC K) (p : K[X]) {l r x : K}
    (hl : 0 < p.eval l) (hr : 0 < p.eval r) (hx : x ∈ Set.Icc l r) (hz : p.eval x = 0) :
    ∃ z, p.eval z ≤ 0 ∧ p.derivative.eval z = 0 := by
  let S : Set (Fin 1 → K) := {v | v 0 ∈ Set.Icc l r}
  have hs : (Set.univ : Set K).Definable L S :=
    Defs.conj (Defs.le a (Defs.const l) (Defs.var 0))
      (Defs.le a (Defs.var 0) (Defs.const r))
  have hcl : IsClosed S := isClosed_Icc.preimage (continuous_apply 0)
  have hb : ∀ v ∈ S, ∀ i : Fin 1, l ≤ v i ∧ v i ≤ r := by
    intro v hv i
    rw [Subsingleton.elim i 0]
    exact hv
  have hn : S.Nonempty := ⟨fun _ => x,hx⟩
  have hd : (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => p.eval (v 0)) :=
    Set.TermDefinable.definable_tupleGraph _ _ (polynomial_term a p 0)
  obtain ⟨z,hz',hm⟩ := Extreme.minimum a dc hb hn hs hcl hd
    (p.continuous.comp (continuous_apply 0)).continuousOn
  have he : p.eval (z 0) ≤ 0 := (hm (fun _ => x) hx).trans_eq hz
  have h1 : l < z 0 := hz'.1.lt_of_ne fun e => hl.not_ge (e.symm ▸ he)
  have h2 : z 0 < r := hz'.2.lt_of_ne fun e => hr.not_ge (e ▸ he)
  exact ⟨z 0,he,(polynomial_deriv p _).zero_of_min
    (mem_of_superset (Icc_mem_nhds h1 h2) (fun y hy => hm (fun _ => y) hy))⟩

end TarskiDC.Reg
end
end
