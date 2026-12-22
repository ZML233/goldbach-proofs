import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.GroupTheory.Index

open TopologicalSpace

private lemma imageSubIrr {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (h₁ : ∀ x : A, Continuous (fun y : A => x - y))
    (h₂ : ∀ y : A, Continuous (fun x : A => x - y))
    (s t : Set A) (hs : IsPreirreducible s) (ht : IsPreirreducible t) :
    IsPreirreducible (Set.image2 (· - ·) s t) := by
  rintro U V hu hv ⟨_,⟨x,hx,y,hy,rfl⟩,hU⟩ ⟨_,⟨z,hz,w,hw,rfl⟩,hV⟩
  obtain ⟨a,ha,hu',hv'⟩ := hs _ _ (hu.preimage (h₂ y)) (hv.preimage (h₂ w))
    ⟨x,hx,hU⟩ ⟨z,hz,hV⟩
  obtain ⟨b,hb,hu'',hv''⟩ := ht _ _ (hu.preimage (h₁ a)) (hv.preimage (h₁ a))
    ⟨y,hy,hu'⟩ ⟨w,hw,hv'⟩
  exact ⟨a-b,⟨a,ha,b,hb,rfl⟩,hu'',hv''⟩

theorem Conjectures.Bsd.ClosureExistsIrreducibleFiniteRelindex : (by classical exact ∀ {G : Type*} [AddCommGroup G] [TopologicalSpace G] [TopologicalSpace.NoetherianSpace G], (∀ x : G, Continuous (fun y : G => x - y)) → (∀ y : G, Continuous (fun x : G => x - y)) → ∀ (H : AddSubgroup G), IsClosed (H : Set G) → ∃ K : AddSubgroup G, K ≤ H ∧ IsClosed (K : Set G) ∧ IsIrreducible (K : Set G) ∧ K.relIndex H ≠ 0) := by
  classical
  intro G _ _ _ hl hr H hH
  have h₁ (x : H) : Continuous (fun y : H => x-y) :=
    ((hl x.val).comp continuous_subtype_val).subtype_mk (fun y => H.sub_mem x.property y.property)
  have h₂ (y : H) : Continuous (fun x : H => x-y) :=
    ((hr y.val).comp continuous_subtype_val).subtype_mk (fun x => H.sub_mem x.property y.property)
  let C := irreducibleComponent (0 : H)
  have hc : IsIrreducible C := isIrreducible_irreducibleComponent
  have h0 : (0 : H) ∈ C := mem_irreducibleComponent
  have sub (s : Set H) (hs : IsPreirreducible s) (hz : (0:H) ∈ s) :
      Set.image2 (· - ·) C s = C := by
    apply eq_irreducibleComponent (imageSubIrr h₁ h₂ C s hc.2 hs)
    exact fun x hx => ⟨x,hx,0,hz,sub_zero x⟩
  have closed (x : H) (hx : x ∈ C) (y : H) (hy : y ∈ C) : x-y ∈ C :=
    (sub C hc.2 h0).subset ⟨x,hx,y,hy,rfl⟩
  let J := AddSubgroup.ofSub C hc.1 (by simpa only [sub_eq_add_neg] using closed)
  let K := J.map H.subtype
  have hco : (K : Set G) = Subtype.val '' C := rfl
  refine ⟨K,?_,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rw [hco]
    exact hH.isClosedMap_subtype_val _ isClosed_irreducibleComponent
  · rw [hco]
    exact hc.image _ continuous_subtype_val.continuousOn
  let _ : NoetherianSpace ↥H := NoetherianSpace.set (H : Set G)
  have hfin : (irreducibleComponents H).Finite :=
    NoetherianSpace.finite_irreducibleComponents
  let _ := hfin.fintype
  let pt : ↥(irreducibleComponents H) → H := fun s => s.property.1.1.choose
  let π := QuotientAddGroup.mk' (K.addSubgroupOf H)
  have hsur : Function.Surjective (fun s => π (pt s)) := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (K.addSubgroupOf H) q
    let s : ↥(irreducibleComponents H) :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    refine ⟨s,?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hp : pt s ∈ s.val := s.property.1.1.choose_spec
    have hx : x ∈ s.val := mem_irreducibleComponent
    have he := sub _ (s.property.1.2.image _ (h₂ (pt s)).continuousOn)
      ⟨pt s,hp,sub_self _⟩
    have hd : 0-(x-pt s) ∈ C := he.subset ⟨0,h0,_,⟨x,hx,rfl⟩,rfl⟩
    rw [zero_sub,neg_sub] at hd
    exact ⟨pt s - x,hd,rfl⟩
  exact AddSubgroup.index_ne_zero_iff_finite.mpr (Finite.of_surjective _ hsur)
