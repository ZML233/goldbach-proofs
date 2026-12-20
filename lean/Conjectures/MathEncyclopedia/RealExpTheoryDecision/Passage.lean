import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.BoxTransfer
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.DefFixed
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Difference
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Growth
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RegularReal
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Restricted

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- PolynomialDiagram.lean
section
open TarskiLift MvPolynomial
noncomputable section
namespace TarskiDC

def PolynomialBack {M N : Type} [Field M] [Field N] (e : M → M) (d : N → N)
    (f : M →+* N) : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Coordinates n n) M),
    (∃ x : Fin n → N, eval₂ f (graph d id x) p = 0) →
      ∃ y : Fin n → M, eval (graph e id y) p = 0

variable {M N : Type} [Field M] [LinearOrder M] [IsOrderedRing M] [Field N]
  {e : M → M} {d : N → N} {f : M →+* N}

theorem PolynomialBack.simultaneous (hp : PolynomialBack e d f) {n : ℕ}
    (v : Fin n → N) (T : Finset (MvPolynomial (Coordinates n n) M)) :
    ∃ w : Fin n → M, ∀ p ∈ T, eval₂ f (graph d id v) p = 0 → eval (graph e id w) p = 0 := by
  classical
  let t := T.filter fun p => eval₂ f (graph d id v) p = 0
  have h : eval₂ f (graph d id v) (∑ p ∈ t, p*p) = 0 := by
    rw [eval₂_sum]
    refine Finset.sum_eq_zero fun p hpt => ?_
    rw [eval₂_mul, (Finset.mem_filter.mp hpt).2, zero_mul]
  obtain ⟨w, hw⟩ := hp n _ ⟨v,h⟩
  simp only [map_sum, map_mul] at hw
  exact ⟨w, fun p hpt hpv => (Finset.sum_mul_self_eq_zero_iff t
    (eval (graph e id w))).mp hw p (Finset.mem_filter.mpr ⟨hpt,hpv⟩)⟩

variable [LinearOrder N] [IsOrderedRing N]

theorem PolynomialBack.finiteRetract (hp : PolynomialBack e d f) (hf : StrictMono f)
    (hsq : ∀ x : N, 0 < x → ∃ y : N, y^2 = x) (s : Finset N) :
    ∃ g : N → M,
      (∀ x, f x ∈ s → g (f x) = x) ∧
      (∀ z ∈ s, z = 0 → g z = 0) ∧
      (∀ z ∈ s, z = 1 → g z = 1) ∧
      (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x+y → g z = g x + g y) ∧
      (∀ x ∈ s, ∀ z ∈ s, z = -x → g z = -g x) ∧
      (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x*y → g z = g x * g y) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≤ y ↔ g x ≤ g y) ∧
      (∀ x ∈ s, ∀ z ∈ s, z = d x → g z = e (g x)) := by
  classical
  let I := ↥s ⊕ (↥s × ↥s)
  let n := Fintype.card I
  let ι : I ≃ Fin n := Fintype.equivFin I
  let u (x y : ↥s) : N := if h : x.val < y.val then
    (hsq _ (inv_pos.mpr (sub_pos.mpr h))).choose else 0
  have hu (x y : ↥s) (h : x.val < y.val) : u x y ^ 2 * (y.val - x.val) = 1 := by
    rw [show u x y = _ from dite_eq_left h, (hsq _ (inv_pos.mpr (sub_pos.mpr h))).choose_spec,
      inv_mul_cancel₀ (sub_pos.mpr h).ne']
  let v : Fin n → N := Sum.elim (fun x : ↥s => x.val) (fun p : ↥s × ↥s => u p.1 p.2) ∘ ι.symm
  let A (x : ↥s) : MvPolynomial (Coordinates n n) M := X (.inl (ι (.inl x)))
  let D (x : ↥s) : MvPolynomial (Coordinates n n) M := X (.inr (ι (.inl x)))
  let W (x y : ↥s) : MvPolynomial (Coordinates n n) M := X (.inl (ι (.inr (x,y))))
  let B (x y z : ↥s) : Finset (MvPolynomial (Coordinates n n) M) :=
    { A x - C (Function.invFun f x.val), A z - (A x + A y), A z - (-A x),
      A z - A x * A y, W x y ^ 2 * (A y - A x) - 1, A z - D x }
  let T := Finset.univ.biUnion (fun t : ↥s × ↥s × ↥s => B t.1 t.2.1 t.2.2)
  obtain ⟨w, hw⟩ := hp.simultaneous v T
  have test (x y z : ↥s) (p) (h : p ∈ B x y z) :
      eval₂ f (graph d id v) p = 0 → eval (graph e id w) p = 0 :=
    hw p (Finset.mem_biUnion.mpr ⟨(x,y,z), Finset.mem_univ _, h⟩)
  let g (x : N) : M := if hx : x ∈ s then w (ι (.inl ⟨x,hx⟩)) else 0
  have va (x : ↥s) : eval₂ f (graph d id v) (A x) = x.val := by
    simp [A, graph, v]
  have vd (x : ↥s) : eval₂ f (graph d id v) (D x) = d x.val := by
    simp [D, graph, v]
  have vw (x y : ↥s) : eval₂ f (graph d id v) (W x y) = u x y := by
    simp [W, graph, v]
  have wa (x : ↥s) : eval (graph e id w) (A x) = g x.val := by
    simp [A, graph, g, x.property]
  have wd (x : ↥s) : eval (graph e id w) (D x) = e (g x.val) := by
    simp [D, graph, g, x.property]
  have fix (x : M) (hx : f x ∈ s) : g (f x) = x := by
    let i : ↥s := ⟨f x,hx⟩
    have hi : Function.invFun f i.val = x := Function.leftInverse_invFun hf.injective x
    have h := test i i i (A i - C (Function.invFun f i.val)) (by simp [B])
    rw [eval₂_sub, va, eval₂_C, hi, sub_eq_zero, map_sub, wa, eval_C, sub_eq_zero] at h
    exact h rfl
  have lt (x y : ↥s) (hxy : x.val < y.val) : g x.val < g y.val := by
    have h := test x y x (W x y ^ 2 * (A y - A x) - 1) (by simp [B])
    simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_one, vw, va, sub_eq_zero,
      map_sub, map_mul, map_pow, map_one, wa] at h
    have hpos : 0 < eval (graph e id w) (W x y) ^ 2 * (g y.val - g x.val) := by
      rw [h (hu x y hxy)]
      exact zero_lt_one
    exact sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))
  refine ⟨g, fix, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ hz rfl
    simpa using fix 0 (by simpa using hz)
  · rintro _ hz rfl
    simpa using fix 1 (by simpa using hz)
  · intro x hx y hy z hz
    let i : ↥s := ⟨x,hx⟩
    let j : ↥s := ⟨y,hy⟩
    let k : ↥s := ⟨z,hz⟩
    have h := test i j k (A k - (A i + A j)) (by simp [B])
    simpa only [eval₂_sub, eval₂_add, va, map_sub, map_add, wa, sub_eq_zero] using h
  · intro x hx z hz
    let i : ↥s := ⟨x,hx⟩
    let k : ↥s := ⟨z,hz⟩
    have h := test i i k (A k - (-A i)) (by simp [B])
    simpa only [eval₂_sub, eval₂_neg, va, map_sub, map_neg, wa, sub_eq_zero] using h
  · intro x hx y hy z hz
    let i : ↥s := ⟨x,hx⟩
    let j : ↥s := ⟨y,hy⟩
    let k : ↥s := ⟨z,hz⟩
    have h := test i j k (A k - A i * A j) (by simp [B])
    simpa only [eval₂_sub, eval₂_mul, va, map_sub, map_mul, wa, sub_eq_zero] using h
  · intro x hx y hy
    constructor
    · intro h
      rcases h.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (lt ⟨x,hx⟩ ⟨y,hy⟩ hlt).le
    · exact fun h => le_of_not_gt fun hlt => (lt ⟨y,hy⟩ ⟨x,hx⟩ hlt).not_ge h
  · intro x hx z hz
    let i : ↥s := ⟨x,hx⟩
    let k : ↥s := ⟨z,hz⟩
    have h := test i i k (A k - D i) (by simp [B])
    simpa only [eval₂_sub, va, vd, map_sub, wa, wd, sub_eq_zero] using h

end TarskiDC
end
end

-- Square.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology

namespace TarskiDC
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]

theorem positive_square (a : Agrees K) (dc : DC K) (x : K) (h : 0 < x) :
    ∃ y : K, y^2 = x := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  let s := {y : K | y*y ≤ x}
  have ds : (Set.univ : Set K).Definable₁ L s :=
    Defs.le a (Defs.mul a (Defs.var (0 : Fin 1)) (Defs.var (0 : Fin 1))) (Defs.const x)
  have h0 : (0 : K) ∈ s := by simpa [s] using h.le
  have hb : BddAbove s := by
    refine ⟨x+1,?_⟩
    intro y hy
    change y*y ≤ x at hy
    nlinarith [sq_nonneg (y - 1/2)]
  obtain ⟨b,hs⟩ := definable_lub a dc ds ⟨0,h0⟩ hb
  have hbn : 0 ≤ b := hs.1 h0
  have hc : Continuous (fun t : K => t*t) := continuous_id.mul continuous_id
  refine ⟨b, ?_⟩
  rw [sq]
  apply le_antisymm
  · by_contra! hx
    have hbp : 0 < b := hbn.lt_of_ne (by intro he; rw [← he,zero_mul] at hx; exact h.not_gt hx)
    have ho : IsOpen {t : K | 0 < t ∧ x < t*t} :=
      isOpen_Ioi.inter (isOpen_lt continuous_const hc)
    have ha : ∀ᶠ y in 𝓝[<] b, 0 < y ∧ x < y*y :=
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨hbp,hx⟩)
    obtain ⟨y,⟨hy,hy'⟩,hyb⟩ := (ha.and self_mem_nhdsWithin).exists
    apply (not_le_of_gt (show y < b from hyb))
    apply hs.2
    intro z hz
    exact le_of_not_gt fun e => hy'.not_ge ((mul_self_le_mul_self hy.le e.le).trans hz)
  · by_contra! hx
    have ho : IsOpen {t : K | t*t < x} := isOpen_lt hc continuous_const
    have ha : ∀ᶠ y in 𝓝[>] b, y*y < x :=
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)
    obtain ⟨y,hy,hyb⟩ := (ha.and self_mem_nhdsWithin).exists
    exact (not_le_of_gt (show b < y from hyb)) (hs.1 hy.le)

end TarskiDC
end

-- Equations.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
namespace TarskiDC

def ReflectEquations (T : L.Theory) : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees M → Agrees N → (M ⊨ T) → (N ⊨ T) →
    ∀ f : M →+* N, StrictMono f → (∀ x, f (E x) = E (f x)) →
      PolynomialBack E E f

def OrderedDC (T : L.Theory) : Prop :=
  ∀ (M : Type) [L.Structure M], (M ⊨ T) →
    ∃ (_ : Field M) (_ : LinearOrder M) (_ : IsOrderedRing M), Agrees M ∧ DC M

theorem copies_of_polynomial {M N : Type} [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N]
    (a : Agrees M) (b : Agrees N) (hD : DC N)
    (h : ∀ u : M →+* N, StrictMono u → (∀ x, u (E x) = E (u x)) → PolynomialBack E E u)
    (f : M ↪[L] N) : Copies f := by
  intro s
  obtain ⟨u,hu,hs,he⟩ := to_ring a b f
  obtain ⟨g,hg,h0,h1,ha,hneg,hmul,ho,hexp⟩ :=
    (h u hs he).finiteRetract hs (positive_square b hD) s
  refine ⟨g,?_,from_partial a b s g h0 h1 ha hneg hmul ho hexp⟩
  intro x hx
  rw [← hu] at hx ⊢
  exact hg x hx

theorem reflect_of_equations {T : L.Theory} (dc : OrderedDC T) (h : ReflectEquations T) :
    Reflects (ModelsOf T) := by
  intro M N m n hm hn f
  obtain ⟨_,_,_,a,_⟩ := dc M hm
  obtain ⟨_,_,_,b,hD⟩ := dc N hn
  exact copies_of_polynomial a b hD (h M N a b hm hn) f

theorem full_ordered : OrderedDC dcTheory := by
  intro M m h
  obtain ⟨f,o,i,a,_⟩ := field_exists (Theory.model_union_iff.mp h).1
  exact ⟨f,o,i,a,((dc_model_iff M).mp h).2⟩

theorem restricted_ordered : OrderedDC rTheory := by
  intro M m h
  obtain ⟨f,o,i,a,_,d⟩ := r_field_exists h
  exact ⟨f,o,i,a,d⟩

theorem of_restricted_equations (sc : RealSchanuelConjecture)
    (back : ReflectEquations rTheory) (hf : FullExtension) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_transfer sc (reflect_of_equations restricted_ordered back) hf

theorem of_equations (sc : RealSchanuelConjecture) (back : ReflectEquations dcTheory) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_full_reflection sc (reflect_of_equations full_ordered back)

end TarskiDC
end

-- BoundedBack.lean
section
noncomputable section
open TarskiLift MvPolynomial ArchimedeanClass
namespace TarskiDC

def BoundedRoots {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]
    (d : N → N) (f : ℝ →+* N) : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Coordinates n n) ℝ),
    (∃ x : Fin n → N, eval₂ f (graph d id x) p = 0) →
    ∃ x : Fin n → N, eval₂ f (graph d id x) p = 0 ∧ ∀ i, 0 ≤ mk (x i)

variable {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]
  {d : N → N} {f : ℝ →+* N}

theorem stdPart_real_eval₂ {ι : Type} (hf : StrictMono f) (v : ι → N)
    (hv : ∀ i, 0 ≤ mk (v i)) (p : MvPolynomial ι ℝ) :
    0 ≤ mk (eval₂ f v p) ∧ stdPart (eval₂ f v p) = eval (stdPart ∘ v) p := by
  let F : ℝ →+*o N := { f with monotone' := hf.monotone }
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [eval₂_C, eval_C]
    exact ⟨mk_map_nonneg_of_archimedean F r, stdPart_map_real F r⟩
  | add p q hp hq =>
    rw [eval₂_add, map_add, stdPart_add hp.1 hq.1, hp.2, hq.2]
    exact ⟨(le_min hp.1 hq.1).trans (min_le_mk_add _ _), rfl⟩
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X, map_mul, eval_X, stdPart_mul hp.1 (hv i), hp.2]
    exact ⟨add_nonneg hp.1 (hv i), rfl⟩

theorem boundedBack_iff (hd : ExpLaws d) (hf : StrictMono f)
    (he : ∀ x, f (Real.exp x) = d (f x)) :
    PolynomialBack Real.exp d f ↔ BoundedRoots d f := by
  constructor
  · intro h n p hx
    obtain ⟨y,hy⟩ := h n p hx
    let F : ℝ →+*o N := { f with monotone' := hf.monotone }
    refine ⟨f ∘ y, ?_, fun i => mk_map_nonneg_of_archimedean F (y i)⟩
    have hg : graph d id (f ∘ y) = f ∘ graph Real.exp id y := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact (he (y j)).symm
    rw [hg, ← eval₂_comp, hy, map_zero]
  · intro h n p hx
    obtain ⟨x, hzero, hb⟩ := h n p hx
    have hv : ∀ i, 0 ≤ mk (graph d id x i) := by
      rintro (i|i)
      · exact hb i
      · exact hd.finite (hb i)
    have hg : stdPart ∘ graph d id x = graph Real.exp id (stdPart ∘ x) := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact hd.standard (hb j)
    refine ⟨stdPart ∘ x, ?_⟩
    rw [← hg, ← (stdPart_real_eval₂ hf _ hv p).2, hzero, stdPart_zero]

end TarskiDC
end
end

-- Passage.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
namespace TarskiDC

theorem Copies.cancel {A B C : Type} [L.Structure A] [L.Structure B] [L.Structure C]
    {f : A ↪[L] B} {k : B ↪[L] C} (h : Copies (k.comp f)) : Copies f := by
  classical
  intro s
  have hi (x) (hx : x ∈ s) := Finset.mem_image_of_mem k hx
  obtain ⟨g,hg,hinj,hfun,hrel⟩ := h (s.image k)
  refine ⟨g ∘ k,fun x hx => hg x (hi _ hx),
    fun x hx y hy hxy => k.injective (hinj _ (hi _ hx) _ (hi _ hy) hxy),?_,?_⟩
  · intro n a v hv hval
    have hv' : Structure.funMap a (k ∘ v) ∈ s.image k := by
      rw [← k.map_fun]
      exact hi _ hval
    have hf := hfun n a (k ∘ v) (fun i => hi _ (hv i)) hv'
    rw [← k.map_fun] at hf
    exact hf
  · intro n a v hv
    exact (hrel n a (k ∘ v) (fun i => hi _ (hv i))).trans (k.map_rel a v)

def Above (T : L.Theory) (R : Type) [L.Structure R] (M : Type) [L.Structure M] : Prop :=
  (M ⊨ T) ∧ Nonempty (R ↪[L] M)

theorem above_closed (T : L.Theory) (R : Type) [L.Structure R] :
    RClosed (Above T R) := by
  rintro M N m ⟨hm,⟨f⟩⟩
  exact ⟨closed_models T M N hm, ⟨(rdiag M N).toEmbedding.comp f⟩⟩

def FromReal (T : L.Theory) (R : Type) [L.Structure R] : Prop :=
  ∀ (N : Type) [L.Structure N], (N ⊨ T) → ∀ f : R ↪[L] N, Copies f

def IntoReal (T : L.Theory) (R : Type) [L.Structure R] : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N], Above T R M → (N ≅[L] R) →
    ∀ f : M ↪[L] N, Copies f

theorem two_pass {T : L.Theory} {R : Type} [L.Structure R]
    (out : FromReal T R) (ret : IntoReal T R) : Reflects (Above T R) := by
  rintro M N _ _ hm ⟨hn,⟨i⟩⟩ f
  obtain ⟨k,_⟩ := (out N hn i).back
  have hr : RUp R N ≅[L] R := elementarilyEquivalent_iff.mpr (rup_sent R N)
  exact (ret M (RUp R N) hm hr (k.comp f)).cancel

theorem above_equiv {T : L.Theory} {R : Type} [L.Structure R] (hR : R ⊨ T)
    (out : FromReal T R) (ret : IntoReal T R)
    {M : Type} [L.Structure M] (hM : M ⊨ T) (f : R ↪[L] M) : M ≅[L] R := by
  have h : Above T R R := ⟨hR,⟨Embedding.refl L R⟩⟩
  exact ((two_pass out ret).equiv (above_closed T R) h ⟨hM,⟨f⟩⟩ f).symm

def NoEscape : Prop :=
  ∀ (N : Type) [L.Structure N] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees N → (N ⊨ dcTheory) → ∀ f : ℝ →+* N, StrictMono f →
    (∀ x, f (Real.exp x) = E (f x)) → BoundedRoots E f

theorem from_real (h : NoEscape) : FromReal dcTheory ℝ := by
  intro N n hn f
  obtain ⟨_,_,_,b,he⟩ := field_exists (Theory.model_union_iff.mp hn).1
  have a : Agrees ℝ := ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl⟩
  exact copies_of_polynomial a b ((dc_model_iff _).mp hn).2
    (fun u hu he' => (boundedBack_iff he hu he').mpr (h N b hn u hu he')) f

def TrueBack (T : L.Theory) (R : Type) [L.Structure R] : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees M → Agrees N → Above T R M → (N ≅[L] R) →
    ∀ f : M →+* N, StrictMono f → (∀ x, f (E x) = E (f x)) → PolynomialBack E E f

theorem into_real {T : L.Theory} {R : Type} [L.Structure R] (hR : R ⊨ T)
    (d : OrderedDC T) (h : TrueBack T R) : IntoReal T R := by
  intro M N m n hm hn f
  have ht : N ⊨ T := (Theory.model_iff _).mpr fun φ hφ =>
    (hn.realize_sentence φ).mpr ((Theory.model_iff _).mp hR φ hφ)
  obtain ⟨_,_,_,a,_⟩ := d M hm.1
  obtain ⟨_,_,_,b,hd⟩ := d N ht
  exact copies_of_polynomial a b hd (h M N a b hm hn) f

theorem of_two_pass (sc : RealSchanuelConjecture) (out : NoEscape)
    (ret : TrueBack dcTheory ℝ) : (Language.orderedExpField.completeTheory ℝ).IsDecidable := by
  apply of_semantic sc
  intro h
  have : ℝ ⊨ dcTheory := dc_model_real
  have heq (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) : M ≅[L] ℝ := by
    obtain ⟨N,_,_,_,_,hMN,_,_,_,⟨f⟩,_⟩ := embedded h M hm
    have hn : N ⊨ dcTheory := (Theory.model_iff _).mpr fun φ hφ =>
      (hMN.realize_sentence φ).mp ((Theory.model_iff _).mp hm φ hφ)
    exact hMN.trans (above_equiv dc_model_real (from_real out)
      (into_real dc_model_real full_ordered ret) hn f)
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ, fun M N => (heq M M.is_model).trans (heq N N.is_model).symm⟩

end TarskiDC
end
