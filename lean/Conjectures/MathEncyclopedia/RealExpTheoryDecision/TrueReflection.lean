import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RadialForms
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedBoundary
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedPair
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedProjection
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedWide
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SlotInduction

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- SignedBehavior.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
open scoped Topology

variable {M K : Type} [Field M] [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] {n : ℕ}
    (f : M →+* K) (P : Fin n → Poly M n) (k : Fin n) (g : Poly M n)

def marked (b : K) := count (trunc f E P k b) k (marker (ev f E g) (ev f E (detPoly P)))

theorem behavior (ha : Agrees K) (dc : DC K) (he : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0)
    (hpos : ∀ x ∈ curve f E P k, ev f E g x = 0 → 0 < ev f E (D P k g) x)
    {b q : K} (hfin : (fiber (trunc f E P k b) k q).Finite)
    (hint : ∀ x ∈ fiber (trunc f E P k b) k q, size x < b) :
    LocalDecrease (marked f P k g b) q ∧
    (∀ x ∈ fiber (trunc f E P k b) k q, ev f E g x = 0 → Jump (marked f P k g b) q) := by
  let V := fiber (trunc f E P k b) k q
  choose F dF using fun z : ↥V => chart_at f P k ha dc he hk z.property.1.1 z.property.2
    (hint _ z.property) (hr _ z.property.1.1)
  let W := marker (ev f E g) (ev f E (detPoly P))
  have h (z : ↥V) : Stable W q z.val (F z).path ∧ (ev f E g z.val = 0 → Falls W q z.val (F z).path) := by
    apply marker_behavior (ev_cont f E (exp_cont he) _) (ev_cont f E (exp_cont he) _) _
      (F z).through (F z).cont
    · intro hg
      rw [ev_detPoly]
      exact ⟨_,hpos _ z.property.1.1 hg,dF z g⟩
    · rw [ev_detPoly]
      exact hr _ z.property.1.1
  have hs := fun z => (h z).1
  have ht := trunc_data f P k ha he b
  refine ⟨local_decrease ha dc ht hfin (F := F) hs,?_⟩
  intro x hx hg
  exact local_jump ha dc ht hfin (F := F) hs ⟨x,hx⟩ ((h ⟨x,hx⟩).2 hg)

end TarskiDC.Reg.Signed
end
end

-- SignedPass.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift

variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K} {n : ℕ} {P : Fin n → Poly M n} {k : Fin n} {x : Fin n → K}

omit [IsOrderedRing M] [IsOrderedRing K] in
theorem Pair.ev_comp (h : Pair f) (p : Poly M n) (y : Fin n → M) :
    ev f E p (f ∘ y) = f (ev (RingHom.id M) E p y) := by
  have hg : graph E id (f ∘ y) = f ∘ graph E id y := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (h.exp (y i)).symm
  rw [ev,hg,ev,eval₂_comp_right,MvPolynomial.map_id]

theorem Pair.trunc_iff (h : Pair f) (P : Fin n → Poly M n) (k : Fin n) (c : M) (y : Fin n → M) :
    y ∈ trunc (RingHom.id M) E P k c ↔ f ∘ y ∈ trunc f E P k (f c) := by
  have he : size (f ∘ y) = f (size y) := by simp [size]
  simp only [trunc,curve,Set.mem_ofPred_eq,he,h.ev_comp,h.mono.le_iff_le,
    map_eq_zero_iff f f.injective]

omit [IsOrderedRing M] [IsOrderedRing K] in
theorem Pair.marker_iff (h : Pair f) (g J : Poly M n) (b : Bool) (y : Fin n → M) :
    y ∈ marker (ev (RingHom.id M) E g) (ev (RingHom.id M) E J) b ↔
    f ∘ y ∈ marker (ev f E g) (ev f E J) b := by
  have hp (x : M) : 0 < f x ↔ 0 < x := by simpa using h.mono.lt_iff_lt (a := 0) (b := x)
  have hn (x : M) : f x < 0 ↔ x < 0 := by simpa using h.mono.lt_iff_lt (a := x) (b := 0)
  have hq (x : M) : 0 ≤ f x ↔ 0 ≤ x := by simpa using h.mono.le_iff_le (a := 0) (b := x)
  cases b <;> simp only [marker,Set.mem_ofPred_eq,h.ev_comp,hp,hn,hq]

omit [L.Structure M] [LinearOrder M] [IsOrderedRing M] [IsOrderedRing K] in
theorem marked_def (b : Agrees K) (g : Poly M n) (c : K)
    (hf : ∀ t, (fiber (trunc f E P k c) k t).Finite) :
    CountDef K (marked f P k g c) :=
  count_def b (trunc_def f P k b c)
    (marker_def b (ev_term f b g id) (ev_term f b (detPoly P) id)) hf

theorem Pair.lower_finite (h : Pair f) {c : M}
    (hf : ∀ t, (fiber (trunc f E P k (f c)) k t).Finite) (u : M) :
    (fiber (trunc (RingHom.id M) E P k c) k u).Finite := by
  have hi : Function.Injective (fun y : Fin n → M => f ∘ y) :=
    fun _ _ hy => funext fun i => f.injective (congrFun hy i)
  apply ((hf (f u)).preimage hi.injOn).subset
  intro y hy
  exact ⟨(h.trunc_iff _ _ _ _).mp hy.1,congrArg f hy.2⟩

theorem descend_transversal (h : Pair f) {l : ℕ} (ih : Below l)
    {s : Fin n → Bool} (hs : slots s < l)
    (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)
    {g : Poly M n} (hpos : ∀ y ∈ curve f E P k, ev f E g y = 0 → 0 < ev f E (D P k g) y)
    (hx : x ∈ curve f E P k) (hg : ev f E g x = 0)
    (hw : Wide f (x k)) (hb : ∀ i, ∃ b : M, |x i| ≤ f b) :
    ∃ y, f ∘ y = x := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  let : TopologicalSpace M := Preorder.topology M
  let : OrderTopology M := ⟨rfl⟩
  obtain ⟨c,u,v,hc,hu,hv,ht⟩ := truncate h ih hs hP hk hr hw hb
  have hd (y : Fin n → K) (hy : y ∈ curve f E P k) (t : M) (he : y k = f t) :
      ∃ z, f ∘ z = y :=
    ih h s hs y (slice_regular f E P k hP hk hy he (hr _ hy))
  have hfin (t : K) : (fiber (trunc f E P k (f c)) k t).Finite :=
    (finite_fiber h ih hs hP hk hr t).subset fun _ h => ⟨h.1.1,h.2⟩
  have hm := marked_def h.a g c (h.lower_finite hfin)
  have hn := marked_def h.b g (f c) hfin
  have he (t : M) : marked (RingHom.id M) P k g c t = marked f P k g (f c) (f t) :=
    count_eq f f.injective (h.trunc_iff P k c) (h.marker_iff g (detPoly P)) t
      (fun y hy => hd y hy.1.1 t hy.2)
  have hu' (t : K) (hi : t ∈ Set.Icc (f u) (f v)) :=
    behavior f P k g h.b h.dk h.laws hk hr hpos (hfin t) (ht t hi)
  have hj := (hu' (x k) ⟨hu.le,hv.le⟩).2 x ⟨⟨hx,hc.le⟩,rfl⟩ hg
  obtain ⟨t,heq⟩ := descend_jump h.a h.b h.dm h.dk f h.mono hm hn he hu hv hw
    (fun t hi => (hu' t hi).1) hj
  exact hd _ hx _ heq.symm

end TarskiDC.Reg.Signed
end
end

-- SignedStep.lean
section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3

theorem bounded_step {l : ℕ} (hl : 0 < l) (ih : Below l) (hb : BoundedAt l) :
    Below (l + 1) := by
  intro M K _ _ _ _ _ _ _ _ f h n s hs x hx
  by_cases hlo : slots s < l
  · exact ih h s hlo x hx
  have hsl : slots s = l := by omega
  obtain ⟨p⟩ := projection_exists (hsl.symm ▸ hl : 0 < slots s) hx
  obtain ⟨u,hu,hreg⟩ := p.active
  have hu' : slots u ≤ l := (hu.trans hsl).le
  have hwide := bounded_wide h hb hu' hreg p.k
  have hbnd := hb h u p.y hu' hreg
  obtain ⟨z,hz⟩ := descend_transversal h ih (p.fewer.trans_eq hsl)
    p.clean p.coord p.regular p.positive p.mem p.zero hwide hbnd
  exact ⟨z ∘ p.ι, (congrArg (fun y => y ∘ p.ι) hz).trans p.lift⟩

end TarskiDC.Reg.Signed
end

-- TrueReflection.lean
section
namespace TarskiDC
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
open Reg.Signed

theorem bounds_step : BoundsStep := by
  intro l hl ih
  apply @bounded_at Level.finite_bound l hl
  exact ih

theorem descent_step : DescentStep := by
  intro l hl ih hb
  apply @bounded_step l hl
  · exact ih
  · exact hb

theorem regular_range : Reg.RegularRange :=
  range_of_steps bounds_step descent_step

theorem true_back : TrueBack dcTheory ℝ :=
  Reg.regular_true_back regular_range

theorem macintyre_wilkie (sc : RealSchanuelConjecture) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  decidable_of_true_back sc true_back

end TarskiDC
end
