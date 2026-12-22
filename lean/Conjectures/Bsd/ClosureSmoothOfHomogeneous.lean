import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.Bsd.ClosureSmoothOfHomogeneous : (by classical exact ∀ {R : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsReduced R] [IsReduced S] [Algebra ℚ S] [IsJacobsonRing S] [Algebra.FinitePresentation R S], Function.Injective ⇑(algebraMap R S) → (∀ (p q : Ideal S), p.IsMaximal → q.IsMaximal → ∃ (e : R ≃+* R) (f : S ≃+* S), (∀ (x : R), f ((algebraMap R S) x) = (algebraMap R S) (e x)) ∧ p = Ideal.comap f q) → Algebra.Smooth R S) := by
  classical
  intro R S _ _ _ _ _ _ _ _ inj hom
  refine ⟨?_,inferInstance⟩
  rw [← Algebra.smoothLocus_eq_univ_iff]
  by_contra hn
  have ho : IsOpen (Algebra.smoothLocus R S) := Algebra.isOpen_smoothLocus
  obtain ⟨x,hx,hxm⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
    ho.isClosed_compl.isLocallyClosed
  have hxmax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hxm
  haveI : Nontrivial S := ⟨⟨0,1,fun h => x.isPrime.one_notMem
    (h ▸ x.asIdeal.zero_mem)⟩⟩
  haveI : Nontrivial R := ⟨⟨0,1, fun h => zero_ne_one (α := S) (by
    simpa only [map_zero,map_one] using congrArg (algebraMap R S) h)⟩⟩
  have hne : (Algebra.smoothLocus R S).Nonempty := by
    obtain ⟨p,hp⟩ := Ideal.nonempty_minimalPrimes (show (⊥ : Ideal R) ≠ ⊤ from bot_ne_top)
    obtain ⟨q,hq,heq⟩ := Ideal.exists_minimalPrimes_comap_eq (I := (⊥ : Ideal S))
      (algebraMap R S) p (by rwa [Ideal.comap_bot_of_injective _ inj])
    haveI := hp.1.1
    haveI := hq.1.1
    haveI : q.LiesOver p := ⟨heq.symm⟩
    let A := Localization.AtPrime p
    let B := Localization.AtPrime q
    haveI : Ring.KrullDimLE 0 A := .of_isLocalization _ hp _
    haveI : Ring.KrullDimLE 0 B := .of_isLocalization _ hq _
    letI : Field A := Ring.KrullDimLE.isField_of_isReduced.toField
    letI : Field B := Ring.KrullDimLE.isField_of_isReduced.toField
    letI : Algebra A B := Localization.AtPrime.algebraOfLiesOver p q
    haveI : IsScalarTower R A B := by unfold A B; infer_instance
    haveI : CharZero A := by
      let j := (algebraMap S B).comp (algebraMap ℚ S)
      constructor
      intro m n h
      apply Nat.cast_injective (R := ℚ)
      apply j.injective
      simpa only [map_natCast] using congrArg (algebraMap A B) h
    haveI : Algebra.EssFiniteType R B := .comp R S B
    haveI : Algebra.EssFiniteType A B := .of_comp R A B
    haveI : Algebra.FormallySmooth R A := Algebra.FormallySmooth.of_isLocalization p.primeCompl
    exact ⟨⟨q,hq.1.1⟩,Algebra.FormallySmooth.comp R A B⟩
  obtain ⟨y,hy,hym⟩ := nonempty_inter_closedPoints hne ho.isLocallyClosed
  have hymax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hym
  obtain ⟨e,f,hf,hh⟩ := hom y.asIdeal x.asIdeal hymax hxmax
  have he : y.asIdeal.primeCompl.map f.toMonoidHom = x.asIdeal.primeCompl := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      change w ∉ y.asIdeal at hw
      rw [hh] at hw
      exact hw
    · intro hv
      refine ⟨f.symm v,?_,f.apply_symm_apply _⟩
      change f.symm v ∉ y.asIdeal
      rw [hh,Ideal.mem_comap,f.apply_symm_apply]
      exact hv
  let A := Localization.AtPrime y.asIdeal
  let B := Localization.AtPrime x.asIdeal
  let E := IsLocalization.ringEquivOfRingEquiv A B f he
  have h1 : (algebraMap R A).FormallySmooth := RingHom.formallySmooth_algebraMap.mpr hy
  have h2 := (RingHom.FormallySmooth.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp
    (h1.comp (RingHom.FormallySmooth.of_bijective (f := E.toRingHom) E.bijective))
  have h3 : (E.toRingHom.comp (algebraMap R A)).comp e.symm.toRingHom = algebraMap R B := by
    ext r
    change E (algebraMap R A (e.symm r)) = algebraMap R B r
    rw [IsScalarTower.algebraMap_apply R S A,IsScalarTower.algebraMap_apply R S B]
    unfold E
    rw [IsLocalization.ringEquivOfRingEquiv_eq,hf,e.apply_symm_apply]
  rw [h3,RingHom.formallySmooth_algebraMap] at h2
  exact hx h2
