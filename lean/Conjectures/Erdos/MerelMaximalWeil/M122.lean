import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M049

section Src_DotTwoRosenlichtSliceDraft

namespace DotTwoMerel.RosenlichtSliceDraft

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open Order

universe u

theorem isFinite_of_proper_and_finite_composite {A Q B : Scheme.{u}}
    (uA : A ⟶ Q) (v : Q ⟶ B) [IsProper uA] [IsFinite (uA ≫ v)] :
    IsFinite uA := by
  let _ : LocallyQuasiFinite uA := LocallyQuasiFinite.of_comp uA v
  exact IsFinite.of_isProper_of_locallyQuasiFinite uA

section Dimension

theorem dim_eq_of_closed_surjective_discreteFibres
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [T0Space Y]
    [QuasiSober X] [QuasiSober Y] (v : X → Y) (hc : Continuous v)
    (hclosed : IsClosedMap v) (hs : Function.Surjective v)
    (hd : ∀ y : Y, IsDiscrete (X := X) (v ⁻¹' {y})) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  letI : PartialOrder X := specializationOrder X
  letI : PartialOrder Y := specializationOrder Y
  have eX : topologicalKrullDim X = krullDim X :=
    krullDim_eq_of_orderIso irreducibleSetEquivPoints
  have eY : topologicalKrullDim Y = krullDim Y :=
    krullDim_eq_of_orderIso irreducibleSetEquivPoints
  rw [eX, eY]
  refine le_antisymm (krullDim_le_of_strictMono v ?_) ?_
  · intro x y hxy
    apply lt_of_le_of_ne (hc.specialization_monotone hxy.le)
    intro heq
    apply hxy.ne
    have hspec : y ⤳ x := hxy.le
    have hy : y ∈ v ⁻¹' {v x} := heq.symm
    have hx : x ∈ v ⁻¹' {v x} := rfl
    exact ((hd (v x)).eq_of_specializes hspec hy hx).symm
  have hlift (p : LTSeries Y) :
      ∃ q : LTSeries X, q.length = p.length ∧ v q.head = p.head := by
    induction p using RelSeries.inductionOn with
    | singleton y =>
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨RelSeries.singleton {(a, b) : X × X | a < b} x, rfl, rfl⟩
    | cons p y hy ih =>
      obtain ⟨q, hl, hq⟩ := ih
      have hp : v q.head ⤳ y := by
        rw [hq]
        exact hy.le
      obtain ⟨x, hspec, heq⟩ := hclosed.specializingMap hp
      have hxlt : x < q.head := by
        refine lt_of_le_of_ne hspec ?_
        intro he
        exact hy.ne (heq.symm.trans ((congrArg v he).trans hq))
      exact ⟨q.cons x hxlt, by simp [hl], by simpa only [RelSeries.head_cons] using heq⟩
  exact iSup_le fun p => by
    obtain ⟨q, hlen, -⟩ := hlift p
    rw [← hlen]
    exact LTSeries.length_le_krullDim q

theorem dim_eq_of_finite_surjective {X Y : Scheme.{u}}
    (v : X ⟶ Y) [IsFinite v] [Surjective v] :
    topologicalKrullDim X = topologicalKrullDim Y :=
  dim_eq_of_closed_surjective_discreteFibres v v.continuous v.isClosedMap v.surjective
    v.isDiscrete_preimage_singleton

end Dimension


theorem exists_desc_of_kills_quotient_kernel
    {k : Type u} [CommRing k] {G Q A N : Scheme.{u}}
    {f : G ⟶ Spec (CommRingCat.of k)}
    {fQ : Q ⟶ Spec (CommRingCat.of k)}
    {fA : A ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (LQ : RelativeGroupLaw k fQ) (LA : RelativeGroupLaw k fA)
    (i : N ⟶ G) (q : SchemeHomOver f fQ) (p : SchemeHomOver f fA)
    [Flat q.1] [QuasiCompact q.1] [Surjective q.1]
    (hqm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t f), (NeronModelInfra.schemeHomOverComp (L.mul t x y) q) = LQ.mul t ((NeronModelInfra.schemeHomOverComp x q)) ((NeronModelInfra.schemeHomOverComp y q)))
    (hqi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x : SchemeHomOver t f), (NeronModelInfra.schemeHomOverComp (L.inv t x) q) = LQ.inv t ((NeronModelInfra.schemeHomOverComp x q)))
    (hpm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t f), (NeronModelInfra.schemeHomOverComp (L.mul t x y) p) = LA.mul t ((NeronModelInfra.schemeHomOverComp x p)) ((NeronModelInfra.schemeHomOverComp y p)))
    (hpi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x : SchemeHomOver t f), (NeronModelInfra.schemeHomOverComp (L.inv t x) p) = LA.inv t ((NeronModelInfra.schemeHomOverComp x p)))
    (hqker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x : SchemeHomOver t f), (NeronModelInfra.schemeHomOverComp x q) = LQ.one t →
        ∃ y : SchemeHomOver t (i ≫ f), (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) = x)
    (hpker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (y : SchemeHomOver t (i ≫ f)),
      (NeronModelInfra.schemeHomOverComp ((NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) p) = LA.one t) :
    ∃ v : Q ⟶ A, q.1 ≫ v = p.1 := by
  have hcond : ∀ {T : Scheme.{u}} (x y : T ⟶ G),
      x ≫ q.1 = y ≫ q.1 → x ≫ p.1 = y ≫ p.1 := by
    intro T x y hxy
    let t : T ⟶ Spec (CommRingCat.of k) := x ≫ f
    have e : y ≫ f = t := by
      change y ≫ f = x ≫ f
      simpa only [Category.assoc, q.2] using congrArg (fun z : T ⟶ Q => z ≫ fQ) hxy.symm
    let X : SchemeHomOver t f := ⟨x, rfl⟩
    let Y : SchemeHomOver t f := ⟨y, e⟩
    have hqXY : (NeronModelInfra.schemeHomOverComp X q) = (NeronModelInfra.schemeHomOverComp Y q) := Subtype.ext hxy
    have hqD : (NeronModelInfra.schemeHomOverComp (L.mul t X (L.inv t Y)) q) = LQ.one t := by
      rw [hqm, hqi, hqXY, LQ.mul_inv_cancel]
    obtain ⟨z, hz⟩ := hqker t _ hqD
    have hpD := hpker t z
    rw [hz, hpm, hpi] at hpD
    have hpXY : (NeronModelInfra.schemeHomOverComp X p) = (NeronModelInfra.schemeHomOverComp Y p) := calc
      _ = LA.mul t (LA.mul t ((NeronModelInfra.schemeHomOverComp X p)) (LA.inv t ((NeronModelInfra.schemeHomOverComp Y p)))) ((NeronModelInfra.schemeHomOverComp Y p)) := by
        rw [LA.mul_assoc, LA.inv_mul_cancel, LA.mul_one]
      _ = _ := by rw [hpD, LA.one_mul]
    exact congrArg Subtype.val hpXY
  exact ⟨EffectiveEpi.desc q.1 p.1 hcond, EffectiveEpi.fac q.1 p.1 hcond⟩

theorem strict_dim_of_proper_closed_range
    {k : Type u} [Field k] {G N : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) (g h : ℕ)
    [SmoothOfRelativeDimension g f] [Nonempty G] [PreconnectedSpace G]
    (i : N ⟶ G) [IsClosedImmersion i]
    (hne : Set.range i ≠ Set.univ)
    (hN : topologicalKrullDim N = h) : h < g := by
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  have : IsIntegral G := isIntegral_of_smooth_of_preconnectedSpace f
  have hemb : topologicalKrullDim ↥(Set.range i) = topologicalKrullDim N :=
    (IsHomeomorph.topologicalKrullDim_eq _
      i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph).symm
  have h1 := IsIrreducible.topologicalKrullDim_add_one_le_of_isClosed_of_ne
    (IrreducibleSpace.isIrreducible_univ G) i.isClosedEmbedding.isClosed_range
    (Set.subset_univ _) hne
  have h2 : topologicalKrullDim ↥(Set.univ : Set G) ≤ g :=
    (topologicalKrullDim_subspace_le G _).trans
      (SmoothOfRelativeDimension.topologicalKrullDim_le f g)
  rw [hemb, hN] at h1
  have h3 : ((h : ℕ∞) : WithBot ℕ∞) + 1 ≤ ((g : ℕ∞) : WithBot ℕ∞) := h1.trans h2
  have h4 : (h : ℕ∞) + 1 ≤ (g : ℕ∞) := by
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at h3
    exact h3
  have h5 : h + 1 ≤ g := by exact_mod_cast h4
  omega

end DotTwoMerel.RosenlichtSliceDraft

end Src_DotTwoRosenlichtSliceDraft
