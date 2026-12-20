import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Hilbert

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

/- Refine the filter of finite lists of Hilbert conditions and lower bounds.
The generic rational function has no new algebraic elements in this ultrapower. -/

private def genGood (p : PP ℤ) : Prop :=
  p.Monic ∧ Irreducible p ∧ 2 ≤ p.natDegree

private def genAt (n : ℕ) : Polynomial ℤ →+* ℚ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℚ) (n : ℚ)

private def genAvoids (u : Ultrafilter ℕ) : Prop :=
  ∀ p : PP ℤ, genGood p → ∀ᶠ n in u, ∀ z : ℚ, (p.map (genAt n)).eval z ≠ 0

private theorem gen_filter :
    ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧ genAvoids u := by
  classical
  have sel (i : ℕ × Finset (PP ℤ)) :
      ∃ n : ℕ, i.1 < n ∧ ∀ p ∈ i.2, genGood p →
        ∀ z : ℚ, (p.map (genAt n)).eval z ≠ 0 := by
    obtain ⟨n, hn, hp⟩ := avoid_roots (i.2.filter genGood)
      (fun _ h => (Finset.mem_filter.mp h).2) i.1
    exact ⟨n, hn, fun p h hg => hp p (Finset.mem_filter.mpr ⟨h, hg⟩)⟩
  choose f hf hpol using sel
  let l := Filter.map f atTop
  have ht : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ((b, ∅) : ℕ × Finset (PP ℤ))] with i hi
    exact hi.1.trans (hf i).le
  refine ⟨Ultrafilter.of l, (Ultrafilter.of_le l).trans ht, ?_⟩
  intro p hp
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le l)
  refine Filter.eventually_map.mpr ?_
  filter_upwards [eventually_ge_atTop ((0, {p}) : ℕ × Finset (PP ℤ))] with i hi
  exact hpol i p (hi.2 (Finset.mem_singleton_self p)) hp

private abbrev genMk (u : Ultrafilter ℕ) : (ℕ → ℚ) →+* E u :=
  Ultrafield.mk

private theorem gen_eval (u : Ultrafilter ℕ) {R : Type} [CommRing R] (p : Polynomial R)
    (v : ℕ → R →+* ℚ) (z : ℕ → ℚ) :
    genMk u (fun n => (p.map (v n)).eval (z n)) =
      p.eval₂ ((genMk u).comp (RingHom.pi v)) (genMk u z) := by
  have h : (fun n => (p.map (v n)).eval (z n)) = p.eval₂ (RingHom.pi v) z := by
    funext n
    rw [Polynomial.eval_map]
    exact (p.hom_eval₂ (RingHom.pi v) (Pi.evalRingHom (fun _ : ℕ => ℚ) n) z).symm
  rw [h, Polynomial.hom_eval₂]

private theorem gen_trans (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Transcendental ℚ (t u) := by
  refine transcendental_iff.mpr fun p hp => ?_
  by_contra hn
  have hev : ∀ᶠ (n : ℕ) in u, ¬ p.IsRoot (n : ℚ) :=
    (tendsto_natCast_atTop_atTop.eventually (Polynomial.eventually_atTop_not_isRoot hn)).filter_mono hu
  have h := gen_eval u p (fun _ => RingHom.id ℚ) (fun n => (n : ℚ))
  have he : (genMk u).comp (RingHom.pi fun _ => RingHom.id ℚ) = algebraMap ℚ (E u) :=
    Subsingleton.elim _ _
  rw [he, ← Polynomial.aeval_def] at h
  simp only [Polynomial.map_id] at h
  exact (Ultrafield.mk_ne_zero.mpr hev) (h.trans hp)

private theorem gen_comp (u : Ultrafilter ℕ) :
    (genMk u).comp (RingHom.pi genAt) =
      (Polynomial.aeval (t u) : Polynomial ℤ →ₐ[ℤ] E u).toRingHom := by
  apply Polynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  · change genMk u (fun n => genAt n Polynomial.X) =
      Polynomial.aeval (t u) (Polynomial.X : Polynomial ℤ)
    simp only [genAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.aeval_X]
    rfl

private theorem gen_mv (u : Ultrafilter ℕ) (f : B ℚ) (p : Fin 2 → ℕ → ℚ) :
    MvPolynomial.aeval (fun j => genMk u (p j)) f =
      genMk u (fun i => MvPolynomial.eval (fun j => p j i) f) := by
  let v : ℚ →+* (ℕ → ℚ) := RingHom.pi fun _ => RingHom.id ℚ
  have h : (fun i => MvPolynomial.eval (fun j => p j i) f) =
      MvPolynomial.eval₂ v p f := by
    funext i
    rw [← MvPolynomial.eval₂_id]
    exact (MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : ℕ => ℚ) i) v p f).symm
  have he : (genMk u).comp v = algebraMap ℚ (E u) := Subsingleton.elim _ _
  rw [h, MvPolynomial.eval₂_comp_left, he, MvPolynomial.aeval_def]
  rfl

theorem lift_bij (u : Ultrafilter ℕ) (f : B ℚ) (h : RationalBij f) :
    OverBij (E u) f := by
  constructor
  · intro p q he
    have ep (a : Fin 2 → E u) : MvPolynomial.aeval a f =
        genMk u (fun i => MvPolynomial.eval (fun j => Ultrafield.rep (a j) i) f) := by
      simpa only [genMk, Ultrafield.mk_rep] using gen_mv u f (fun j => Ultrafield.rep (a j))
    change MvPolynomial.aeval p f = MvPolynomial.aeval q f at he
    rw [ep p, ep q] at he
    have hs := Ultrafield.mk_eq_mk.mp he
    funext j
    rw [← Ultrafield.mk_rep (p j), ← Ultrafield.mk_rep (q j)]
    refine Ultrafield.mk_eq_mk.mpr (hs.mono fun i hi => ?_)
    exact congrFun (h.1 hi) j
  · intro y
    choose p hp using fun i => h.2 (Ultrafield.rep y i)
    refine ⟨fun j => genMk u (fun i => p i j), ?_⟩
    change MvPolynomial.aeval (fun j => genMk u (fun i => p i j)) f = y
    rw [gen_mv u f (fun j i => p i j)]
    exact (congrArg (genMk u) (funext hp)).trans (Ultrafield.mk_rep y)

private theorem gen_no_root (u : Ultrafilter ℕ) (hu : genAvoids u) (p : PP ℤ)
    (hp : genGood p) (z : E u) :
    p.eval₂ (Polynomial.aeval (t u) : Polynomial ℤ →ₐ[ℤ] E u).toRingHom z ≠ 0 := by
  have hn : genMk u (fun n => (p.map (genAt n)).eval (Ultrafield.rep z n)) ≠ 0 :=
    Ultrafield.mk_ne_zero.mpr ((hu p hp).mono fun n h => h (Ultrafield.rep z n))
  rw [gen_eval, gen_comp] at hn
  simpa only [genMk, Ultrafield.mk_rep] using hn

private theorem gen_adjoin (u : Ultrafilter ℕ) [Algebra (Polynomial ℤ) (E u)]
    (ht : algebraMap (Polynomial ℤ) (E u) Polynomial.X = t u)
    (z : E u) (hz : z ∈ IntermediateField.adjoin ℚ {t u}) :
    IsAlgebraic (Polynomial ℤ) z := by
  refine IntermediateField.adjoin_induction ℚ
    (motive := fun x _ => IsAlgebraic (Polynomial ℤ) x) ?_ ?_
    (fun _ _ _ _ hx hy => hx.add hy) (fun _ _ hx => hx.inv)
    (fun _ _ _ _ hx hy => hx.mul hy) hz
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, ← ht]
    exact isAlgebraic_algebraMap _
  · intro q
    change IsAlgebraic (Polynomial ℤ) (q : E u)
    rw [Rat.cast_def, div_eq_mul_inv]
    exact (isAlgebraic_intCast q.num).mul (isAlgebraic_natCast q.den).inv

private theorem gen_closed (u : Ultrafilter ℕ) (ha : genAvoids u)
    (ht : Transcendental ℚ (t u)) : RelClosed (t u) := by
  let H := IntermediateField.adjoin ℚ {t u}
  let T : H := ⟨t u, IntermediateField.mem_adjoin_simple_self ℚ (t u)⟩
  let _ : Algebra (Polynomial ℤ) H :=
    (Polynomial.aeval T : Polynomial ℤ →ₐ[ℤ] H).toRingHom.toAlgebra
  let _ : Algebra (Polynomial ℤ) (E u) :=
    (Polynomial.aeval (t u) : Polynomial ℤ →ₐ[ℤ] E u).toRingHom.toAlgebra
  have hX : algebraMap (Polynomial ℤ) (E u) Polynomial.X = t u :=
    Polynomial.aeval_X _
  have hT : algebraMap (Polynomial ℤ) H Polynomial.X = T :=
    Polynomial.aeval_X _
  let _ : IsScalarTower (Polynomial ℤ) H (E u) := by
    apply IsScalarTower.of_algebraMap_eq'
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    rw [RingHom.comp_apply, hT, hX]
    rfl
  let _ : Algebra.IsAlgebraic (Polynomial ℤ) H := by
    constructor
    intro x
    apply (isAlgebraic_algebraMap_iff (algebraMap H (E u)).injective).mp
    exact gen_adjoin u hX x x.property
  let _ : IsScalarTower ℤ ℚ (E u) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have htZ : Transcendental ℤ (t u) :=
    ht.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hinj : Function.Injective (algebraMap (Polynomial ℤ) (E u)) :=
    transcendental_iff_injective.mp htZ
  intro z hz
  change IsAlgebraic H z at hz
  obtain ⟨r, hr, hi⟩ := (hz.restrictScalars (Polynomial ℤ)).exists_integral_multiple
  have mem : r • z ∈ (algebraMap (Polynomial ℤ) (E u)).range := by
    by_contra hm
    have hgood : genGood (minpoly (Polynomial ℤ) (r • z)) :=
      ⟨minpoly.monic hi, minpoly.irreducible hi, (minpoly.two_le_natDegree_iff hi).mpr hm⟩
    exact gen_no_root u ha _ hgood (r • z) (minpoly.aeval (Polynomial ℤ) (r • z))
  obtain ⟨s,hs⟩ := mem
  rw [Algebra.smul_def] at hs
  have hne : algebraMap (Polynomial ℤ) (E u) r ≠ 0 := by
    intro he
    exact hr (hinj (he.trans (map_zero _).symm))
  have hm (p : Polynomial ℤ) : algebraMap (Polynomial ℤ) (E u) p ∈ H := by
    rw [IsScalarTower.algebraMap_apply (Polynomial ℤ) H]
    exact (algebraMap (Polynomial ℤ) H p).property
  have hin := H.div_mem (hm s) (hm r)
  rwa [hs, mul_div_cancel_left₀ _ hne] at hin

theorem exists_generic : ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧
    Transcendental ℚ (t u) ∧ RelClosed (t u) := by
  obtain ⟨u, hu, ha⟩ := gen_filter
  have ht := gen_trans u hu
  exact ⟨u, hu, ht, gen_closed u ha ht⟩

end Paired
