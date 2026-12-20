import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.RingTheory_UniqueFactorizationDomain_FactorSet

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/DedekindDomain/Ideal/Basic.lean
-/

section

open scoped nonZeroDivisors

namespace Ideal

section CommSemiring

variable {R R' : Type*} [CommSemiring R] [CommSemiring R']

 
theorem map_dvd_map_iff_of_ringEquiv (e : R ≃+* R') (I J : Ideal R) :
    Ideal.map e I ∣ Ideal.map e J ↔ I ∣ J := by
  
  
  change Ideal.map (e : R →+* R') I ∣ Ideal.map (e : R →+* R') J ↔ I ∣ J
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa only [mapHom_apply] using map_dvd (mapHom (e : R →+* R')) h⟩
  simpa only [mapHom_apply, Ideal.map_of_equiv] using
    map_dvd (mapHom (e.symm : R' →+* R)) h

 
theorem map_pow_dvd_map_iff_of_ringEquiv (e : R ≃+* R') (p I : Ideal R) (n : ℕ) :
    (Ideal.map e p) ^ n ∣ Ideal.map e I ↔ p ^ n ∣ I := by
  rw [← Ideal.map_pow]
  exact map_dvd_map_iff_of_ringEquiv e (p ^ n) I

end CommSemiring

section RingEquivDedekind

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']

 
theorem count_factors_map_of_ringEquiv (e : R ≃+* R') {p I : Ideal R} :
    (Associates.mk (Ideal.map e p)).count (Associates.mk (Ideal.map e I)).factors =
      (Associates.mk p).count (Associates.mk I).factors := by
  classical
  by_cases hI : I = ⊥
  · subst hI
    rw [Ideal.map_bot]
    simp only [← zero_eq_bot, Associates.mk_zero, Associates.factors_zero, Associates.count_top]
  by_cases hp : Prime p
  · have hpmap := Ideal.map_prime_of_equiv e hp hp.ne_zero
    have hI0 : I ≠ 0 := by simpa only [zero_eq_bot] using hI
    have hmkImap : Associates.mk (Ideal.map e I) ≠ 0 := Associates.mk_ne_zero.mpr
      (by simpa only [ne_eq, zero_eq_bot, map_eq_bot_iff_of_injective e.injective] using hI)
    have hmkI : Associates.mk I ≠ 0 := Associates.mk_ne_zero.mpr hI0
    
    
    have key : ∀ n : ℕ, n ≤ (Associates.mk (Ideal.map e p)).count
          (Associates.mk (Ideal.map e I)).factors ↔
        n ≤ (Associates.mk p).count (Associates.mk I).factors := fun n ↦ by
      rw [← Associates.prime_pow_dvd_iff_le hmkImap
          (Associates.irreducible_mk.mpr hpmap.irreducible),
        ← Associates.prime_pow_dvd_iff_le hmkI (Associates.irreducible_mk.mpr hp.irreducible),
        ← Associates.mk_pow, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd,
        Associates.mk_le_mk_iff_dvd]
      exact map_pow_dvd_map_iff_of_ringEquiv e p I n
    exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)
  · 
    have hp' : ¬ Prime (Ideal.map e p) := fun h ↦ hp <| by
      have := Ideal.map_prime_of_equiv e.symm h h.ne_zero
      
      
      change Prime (Ideal.map (e.symm : R' →+* R) (Ideal.map (e : R →+* R') p)) at this
      rwa [Ideal.map_of_equiv] at this
    rw [Associates.count_reducible (mt Associates.irreducible_mk.mp
        (mt (irreducible_iff_prime.mp) hp')),
      Associates.count_reducible (mt Associates.irreducible_mk.mp (mt irreducible_iff_prime.mp hp))]
    rfl

end RingEquivDedekind

section Multiplicity

variable {B : Type*} [CommRing B] [IsDedekindDomain B]

 
theorem multiplicity_eq_zero_of_isPrime_ne {P Q : Ideal B} (hP0 : P ≠ ⊥) [P.IsPrime]
    [Q.IsPrime] (hne : Q ≠ P) : multiplicity Q P = 0 := by
  refine multiplicity_eq_zero_of_not_dvd fun hdvd => hne ?_
  
  exact (Ideal.IsMaximal.eq_of_le (‹P.IsPrime›.isMaximal hP0) (Ideal.IsPrime.ne_top ‹Q.IsPrime›)
    (Ideal.dvd_iff_le.mp hdvd)).symm

end Multiplicity

section NormalizedFactors

variable {B : Type*} [CommRing B] [IsDedekindDomain B]

open UniqueFactorizationMonoid in
 
theorem isMaximal_of_mem_normalizedFactors {P I : Ideal B} (hP : P ∈ normalizedFactors I) :
    P.IsMaximal :=
  have hPp := prime_of_normalized_factor P hP
  (isPrime_of_prime hPp).isMaximal (by simpa using hPp.ne_zero)

end NormalizedFactors

section Injective

 
theorem ne_bot_of_comap_ne_bot {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (hf : Function.Injective f) {J : Ideal S}
    (h : J.comap f ≠ ⊥) : J ≠ ⊥ :=
  fun h0 ↦ h (h0 ▸ comap_bot_of_injective f hf)

end Injective

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

section PrimeIdealPow

variable {R : Type*} [CommRing R] [IsDomain R]

 
def primeIdealPow (P : HeightOneSpectrum R) (e : ℕ) : (Ideal R)⁰ :=
  ⟨P.asIdeal ^ e, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero e P.ne_bot)⟩

 
@[simp]
theorem coe_primeIdealPow (P : HeightOneSpectrum R) (e : ℕ) :
    (primeIdealPow P e : Ideal R) = P.asIdeal ^ e :=
  (rfl)

 
@[simp]
theorem primeIdealPow_zero (P : HeightOneSpectrum R) : P.primeIdealPow 0 = 1 :=
  Subtype.ext (by simp)

 
theorem primeIdealPow_one_injective :
    Function.Injective fun P : HeightOneSpectrum R ↦ primeIdealPow P 1 := fun P Q h ↦
  HeightOneSpectrum.asIdeal_injective
    (by simpa only [coe_primeIdealPow, pow_one] using
      congrArg (Subtype.val : (Ideal R)⁰ → Ideal R) h)

end PrimeIdealPow

 
theorem primeIdealPow_injective {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) : Function.Injective (primeIdealPow P) := fun m n h ↦
  pow_injective_of_not_isUnit P.prime.not_isUnit P.prime.ne_zero
    (by simpa only [coe_primeIdealPow] using congrArg Subtype.val h)

section Comap

variable {B C : Type*} [CommRing B] [CommRing C]

 
def comapOfNeBot (ψ : B →+* C) (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap ψ
  isPrime := w.isPrime.comap ψ
  ne_bot := hne

 
@[simp]
lemma comapOfNeBot_asIdeal (ψ : B →+* C) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) :
    (comapOfNeBot ψ w hne).asIdeal = w.asIdeal.comap ψ :=
  (rfl)

end Comap

section RingEquivTransport

variable {R R' : Type*} [CommRing R] [CommRing R']

 
theorem asIdeal_equivOfRingEquiv (e : R ≃+* R') (v : HeightOneSpectrum R) :
    (equivOfRingEquiv e v).asIdeal = Ideal.map e v.asIdeal := by
  ext x
  
  
  
  change e.symm x ∈ v.asIdeal ↔ x ∈ Ideal.map e v.asIdeal
  exact Ideal.symm_apply_mem_of_equiv_iff

 
theorem asIdeal_equivOfRingEquiv_symm (e : R ≃+* R') (w : HeightOneSpectrum R') :
    ((equivOfRingEquiv e).symm w).asIdeal = Ideal.comap e w.asIdeal := rfl

end RingEquivTransport

section OfIrreducible

variable {R : Type*} [CommRing R] [DecompositionMonoid R]

 
def ofIrreducible {q : R} (hq : Irreducible q) : HeightOneSpectrum R where
  asIdeal := Ideal.span {q}
  isPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
  ne_bot := Ideal.span_singleton_eq_bot.not.mpr hq.ne_zero

@[simp]
theorem ofIrreducible_asIdeal {q : R} (hq : Irreducible q) :
    (ofIrreducible hq).asIdeal = Ideal.span {q} :=
  (rfl)

 
@[simp]
theorem ofIrreducible_eq_ofIrreducible_iff {q r : R} (hq : Irreducible q)
    (hr : Irreducible r) : ofIrreducible hq = ofIrreducible hr ↔ Associated q r := by
  rw [HeightOneSpectrum.ext_iff, ofIrreducible_asIdeal, ofIrreducible_asIdeal, le_antisymm_iff,
    Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  exact ⟨fun h => hq.associated_of_dvd hr h.2, fun h => ⟨h.symm.dvd, h.dvd⟩⟩

end OfIrreducible

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

 
lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)

end IsDedekindDomain.HeightOneSpectrum

namespace Ideal

variable {R : Type*} [CommRing R]

 
def IsPrimeTo (I : Ideal R) (S : Set (IsDedekindDomain.HeightOneSpectrum R)) : Prop :=
  I ≠ ⊥ ∧ ∀ 𝔭 ∈ S, ¬ 𝔭.asIdeal ∣ I

variable {I J : Ideal R} {S T : Set (IsDedekindDomain.HeightOneSpectrum R)}

theorem isPrimeTo_iff : IsPrimeTo I S ↔ I ≠ ⊥ ∧ ∀ 𝔭 ∈ S, ¬ 𝔭.asIdeal ∣ I := Iff.rfl

theorem IsPrimeTo.ne_bot (h : IsPrimeTo I S) : I ≠ ⊥ := h.1

theorem IsPrimeTo.not_dvd (h : IsPrimeTo I S) {𝔭 : IsDedekindDomain.HeightOneSpectrum R} (h𝔭 : 𝔭 ∈ S) :
    ¬ 𝔭.asIdeal ∣ I := h.2 𝔭 h𝔭

 
@[simp]
theorem not_isPrimeTo_bot : ¬ IsPrimeTo (⊥ : Ideal R) S := fun h ↦ h.ne_bot rfl

@[simp]
theorem isPrimeTo_empty : IsPrimeTo I ∅ ↔ I ≠ ⊥ := by
  rw [isPrimeTo_iff]
  simp

theorem IsPrimeTo.mono (hST : S ⊆ T) (h : IsPrimeTo I T) : IsPrimeTo I S :=
  ⟨h.ne_bot, fun _𝔭 h𝔭 ↦ h.not_dvd (hST h𝔭)⟩

 
@[simp]
theorem isPrimeTo_insert_iff {𝔭 : IsDedekindDomain.HeightOneSpectrum R} :
    IsPrimeTo I (insert 𝔭 S) ↔ IsPrimeTo I S ∧ ¬ 𝔭.asIdeal ∣ I := by
  simp only [isPrimeTo_iff, Set.forall_mem_insert]
  tauto

 
theorem isPrimeTo_comap_iff {A : Type*} [CommRing A] (e : R ≃+* A)
    {I : Ideal A} {T : Set (IsDedekindDomain.HeightOneSpectrum R)} :
    IsPrimeTo (I.comap e) T ↔ IsPrimeTo I (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e '' T) := by
  have hbot : I.comap e = ⊥ ↔ I = ⊥ := by
    rw [← Ideal.map_symm, Ideal.map_eq_bot_iff_of_injective e.symm.injective]
  have hdvd (𝔭 : IsDedekindDomain.HeightOneSpectrum R) :
      𝔭.asIdeal ∣ I.comap e ↔ (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e 𝔭).asIdeal ∣ I := by
    rw [← Ideal.map_dvd_map_iff_of_ringEquiv e, ← IsDedekindDomain.HeightOneSpectrum.asIdeal_equivOfRingEquiv,
      Ideal.map_comap_of_surjective e e.surjective I]
  constructor
  · intro h
    refine ⟨fun h0 => h.ne_bot (hbot.mpr h0), ?_⟩
    rintro _ ⟨p, hp, rfl⟩ hd
    exact h.not_dvd hp ((hdvd p).mpr hd)
  · intro h
    refine ⟨fun h0 => h.ne_bot (hbot.mp h0), ?_⟩
    intro p hp hd
    exact h.not_dvd (Set.mem_image_of_mem _ hp) ((hdvd p).mp hd)

variable [IsDedekindDomain R]

 
theorem eventually_isPrimeTo_compl (hI : I ≠ ⊥) :
    ∀ᶠ S : Finset (IsDedekindDomain.HeightOneSpectrum R) in Filter.atTop,
      IsPrimeTo I (S : Set (IsDedekindDomain.HeightOneSpectrum R))ᶜ := by
  classical
  have hfinite := Ideal.finite_factors hI
  filter_upwards [Filter.eventually_ge_atTop hfinite.toFinset] with S hS
  rw [isPrimeTo_iff]
  exact ⟨hI, fun P hP hPdvd ↦ hP (hS (hfinite.mem_toFinset.mpr hPdvd))⟩

@[simp]
theorem isPrimeTo_top : IsPrimeTo (⊤ : Ideal R) S := by
  constructor
  · exact top_ne_bot
  · intro p _ hd
    exact p.prime.not_dvd_one (by simpa only [Ideal.one_eq_top] using hd)

 
@[simp]
theorem isPrimeTo_mul_iff : IsPrimeTo (I * J) S ↔ IsPrimeTo I S ∧ IsPrimeTo J S := by
  constructor
  · intro h
    have hI : I ≠ ⊥ := fun hI => h.ne_bot (by simp [hI])
    have hJ : J ≠ ⊥ := fun hJ => h.ne_bot (by simp [hJ])
    exact ⟨⟨hI, fun p hp hd => h.not_dvd hp (hd.mul_right J)⟩,
      ⟨hJ, fun p hp hd => h.not_dvd hp (hd.mul_left I)⟩⟩
  · rintro ⟨hI, hJ⟩
    refine ⟨?_, ?_⟩
    · simpa only [Ideal.zero_eq_bot] using
        (mul_ne_zero (show I ≠ 0 from hI.ne_bot) (show J ≠ 0 from hJ.ne_bot))
    · intro p hp hd
      exact (p.prime.dvd_mul.mp hd).elim (hI.not_dvd hp) (hJ.not_dvd hp)

 
@[simp]
theorem isPrimeTo_asIdeal_iff {𝔭 : IsDedekindDomain.HeightOneSpectrum R} :
    IsPrimeTo 𝔭.asIdeal S ↔ 𝔭 ∉ S := by
  constructor
  · intro h hp
    exact h.not_dvd hp dvd_rfl
  · intro hp
    refine ⟨𝔭.ne_bot, ?_⟩
    intro q hq hd
    have he : q = 𝔭 := IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
      ((prime_dvd_prime_iff_eq q.prime 𝔭.prime).mp hd)
    exact hp (he ▸ hq)

 
theorem IsPrimeTo.induction_on {motive : Ideal R → Prop} (h : IsPrimeTo I S)
    (top : motive ⊤)
    (mul_prime : ∀ (𝔭 : IsDedekindDomain.HeightOneSpectrum R) (J : Ideal R), 𝔭 ∉ S →
      IsPrimeTo J S → motive J → motive (𝔭.asIdeal * J)) :
    motive I := by
  revert h
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h ↦ absurd rfl h.ne_bot
  | h₂ x hx => exact fun _ ↦ (Ideal.isUnit_iff.mp hx) ▸ top
  | h₃ J p _ hp ih =>
      intro hprime
      have hJ : IsPrimeTo J S := (isPrimeTo_mul_iff.mp hprime).2
      have hbad : IsDedekindDomain.HeightOneSpectrum.ofPrime hp ∉ S :=
        fun h ↦ hprime.2 _ h (dvd_mul_right p J)
      exact mul_prime (IsDedekindDomain.HeightOneSpectrum.ofPrime hp) J hbad hJ (ih hJ)

 
theorem IsPrimeTo.pow (h : IsPrimeTo I S) (n : ℕ) : IsPrimeTo (I ^ n) S := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact isPrimeTo_mul_iff.mpr ⟨ih, h⟩

 
@[simp]
theorem isPrimeTo_pow_iff {n : ℕ} (hn : n ≠ 0) : IsPrimeTo (I ^ n) S ↔ IsPrimeTo I S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow n⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ] at h
  exact (isPrimeTo_mul_iff.mp h).2

 
@[simp]
theorem isPrimeTo_prod_iff {ι : Type*} {t : Finset ι} {I : ι → Ideal R} :
    IsPrimeTo (∏ i ∈ t, I i) S ↔ ∀ i ∈ t, IsPrimeTo (I i) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
      rw [Finset.prod_insert hi, isPrimeTo_mul_iff, ih, Finset.forall_mem_insert]

 
@[simp]
theorem isPrimeTo_univ_iff : IsPrimeTo I Set.univ ↔ I = ⊤ := by
  refine ⟨fun h ↦ h.induction_on (motive := fun K => K = ⊤) rfl
    fun 𝔭 _ h𝔭 _ _ ↦ absurd (Set.mem_univ 𝔭) h𝔭, ?_⟩
  rintro rfl
  exact isPrimeTo_top

 
theorem isPrimeTo_compl_singleton_iff {𝔭 : IsDedekindDomain.HeightOneSpectrum R} :
    IsPrimeTo I {𝔭}ᶜ ↔ ∃ n : ℕ, I = 𝔭.asIdeal ^ n := by
  constructor
  · intro h
    refine h.induction_on (motive := fun K => ∃ n : ℕ, K = 𝔭.asIdeal ^ n)
      ⟨0, by simp⟩ ?_
    rintro 𝔮 J h𝔮 - ⟨n, rfl⟩
    rw [Set.notMem_compl_iff, Set.mem_singleton_iff] at h𝔮
    exact ⟨n + 1, by rw [h𝔮, pow_succ']⟩
  · rintro ⟨n, rfl⟩
    exact (isPrimeTo_asIdeal_iff.mpr (by simp)).pow n

 
theorem IsPrimeTo.isRelPrime (hI : IsPrimeTo I S) (hJ : IsPrimeTo J Sᶜ) : IsRelPrime I J := by
  refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors
    (by simpa using hI.ne_bot)).mpr fun d hdI hdJ hd ↦ ?_
  have h𝔭 : IsDedekindDomain.HeightOneSpectrum.ofPrime hd ∉ Sᶜ := fun h ↦ hJ.not_dvd h hdJ
  exact hI.not_dvd (Set.notMem_compl_iff.mp h𝔭) hdI

 
theorem exists_eq_prod_pow (hI : I ≠ ⊥) :
    ∃ (S : Finset (IsDedekindDomain.HeightOneSpectrum R)) (e : IsDedekindDomain.HeightOneSpectrum R → ℕ),
      I = ∏ 𝔭 ∈ S, 𝔭.asIdeal ^ e 𝔭 := by
  classical
  
  
  have hI0 : I ≠ 0 := by simpa using hI
  have hfin : (Function.mulSupport fun 𝔭 : IsDedekindDomain.HeightOneSpectrum R ↦
      𝔭.asIdeal ^ (Associates.mk 𝔭.asIdeal).count (Associates.mk I).factors).Finite :=
    Ideal.hasFiniteMulSupport hI0
  have hprod := finprod_eq_finsetProd_of_mulSupport_subset
    (fun 𝔭 : IsDedekindDomain.HeightOneSpectrum R ↦
      𝔭.asIdeal ^ (Associates.mk 𝔭.asIdeal).count (Associates.mk I).factors)
    (s := hfin.toFinset) (fun p hp => hfin.mem_toFinset.mpr hp)
  exact ⟨hfin.toFinset, fun 𝔭 ↦ (Associates.mk 𝔭.asIdeal).count (Associates.mk I).factors,
    by rw [← hprod]; exact (Ideal.finprod_heightOneSpectrum_factorization hI0).symm⟩

 
theorem IsPrimeTo.exists_eq_pow_mul {𝔭 : IsDedekindDomain.HeightOneSpectrum R} (h : IsPrimeTo I (insert 𝔭 S)ᶜ) :
    ∃ (n : ℕ) (J : Ideal R), IsPrimeTo J Sᶜ ∧ I = 𝔭.asIdeal ^ n * J := by
  have hmax := 𝔭.isMaximal
  obtain ⟨Q, hQsup, heq⟩ := Ideal.eq_prime_pow_mul_coprime h.ne_bot 𝔭.asIdeal
  refine ⟨_, Q, ⟨fun hQ ↦ h.ne_bot (by rw [heq, hQ, Ideal.mul_bot]), fun 𝔮 h𝔮 hdvd ↦ ?_⟩, heq⟩
  
  
  refine h.not_dvd ?_ (by rw [heq]; exact hdvd.mul_left _)
  rw [Set.mem_compl_iff, Set.mem_insert_iff]
  rintro (rfl | h𝔮')
  · exact hmax.ne_top (by rwa [sup_eq_left.mpr (Ideal.le_of_dvd hdvd)] at hQsup)
  · exact h𝔮 h𝔮'

private theorem multiplicity_pow_mul {p J : Ideal R} (hp : p ≠ ⊥) (hJ : ¬ p ∣ J) (n : ℕ) :
    multiplicity p (p ^ n * J) = n := by
  refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) fun hdvd ↦ hJ ?_
  rw [pow_succ] at hdvd
  exact (mul_dvd_mul_iff_left (pow_ne_zero n (by simpa using hp))).mp hdvd

 
theorem eq_and_eq_of_pow_mul_eq_pow_mul {p : Ideal R} (hp : p ≠ ⊥) {m n : ℕ} {I J : Ideal R}
    (hI : ¬ p ∣ I) (hJ : ¬ p ∣ J) (h : p ^ m * I = p ^ n * J) : m = n ∧ I = J := by
  have hmn : m = n := by
    have hm := multiplicity_pow_mul hp hI m
    rw [h, multiplicity_pow_mul hp hJ n] at hm
    exact hm.symm
  refine ⟨hmn, ?_⟩
  subst hmn
  exact mul_left_cancel₀ (pow_ne_zero _ (by simpa using hp)) h

end Ideal

section DiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

 

lemma eq_maximalIdeal {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (P : HeightOneSpectrum A) : P = IsDiscreteValuationRing.maximalIdeal A :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal P.isMaximal)

end IsDedekindDomain.HeightOneSpectrum

end DiscreteValuationRing

end
