import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

set_option maxHeartbeats 3000000 in
theorem Conjectures.TwinPrimes.Fqgl2X0CuspCountGenus : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (Q₀ : Polynomial F),
      Q₀.Monic → 1 ≤ Q₀.natDegree →
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let monicDivs : Finset (Polynomial F) :=
        ((Finset.univ : Finset (Fin (Q₀.natDegree + 1) → F)).image (mkV (Q₀.natDegree + 1))).filter
          (fun d => d.Monic ∧ d ∣ Q₀)
      let phiPoly : Polynomial F → ℕ := fun g =>
        ((Finset.univ : Finset (Fin g.natDegree → F)).filter
          (fun r => IsCoprime (mkV g.natDegree r) g)).card
      let cuspCount : ℕ := ∑ d ∈ monicDivs, phiPoly (EuclideanDomain.gcd d (Q₀ /ₘ d))
      (Squarefree Q₀ →
        cuspCount = 2 ^ (UniqueFactorizationMonoid.normalizedFactors Q₀).toFinset.card) ∧
      (∀ (π : Polynomial F) (e : ℕ), π.Monic → Irreducible π → 1 ≤ e →
        Q₀ = π ^ e →
        cuspCount = ∑ j ∈ Finset.range (e + 1), phiPoly (π ^ min j (e - j)))) := by
  classical
  intro F _ _ Q₀ hQ _ mkV monicDivs phiPoly cuspCount
  have memD (d : Polynomial F) : d ∈ monicDivs ↔ d.Monic ∧ d ∣ Q₀ := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    refine Finset.mem_image.mpr ⟨fun i => d.coeff i.val, Finset.mem_univ _, ?_⟩
    have hlt := Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd h.2 hQ.ne_zero)
    unfold mkV
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (d.coeff i) * Polynomial.X ^ i)]
    exact (d.as_sum_range_C_mul_X_pow' hlt).symm
  have phiEq {g h : Polynomial F} (hh : h ≠ 0) (hgh : g ∣ h) (hhg : h ∣ g) :
      phiPoly g = phiPoly h := by
    have hg := ne_zero_of_dvd_ne_zero hh hgh
    have hdeg := le_antisymm (Polynomial.natDegree_le_of_dvd hgh hh)
      (Polynomial.natDegree_le_of_dvd hhg hg)
    unfold phiPoly
    rw [hdeg]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro x _
    exact ⟨fun hx => hx.of_isCoprime_of_dvd_right hhg,
      fun hx => hx.of_isCoprime_of_dvd_right hgh⟩
  have phiOne : phiPoly 1 = 1 := by
    unfold phiPoly
    simp only [Polynomial.natDegree_one, isCoprime_one_right, Finset.filter_true, Finset.card_univ]
    exact Fintype.card_unique
  unfold cuspCount
  constructor
  · intro hsq
    let nf (p : Polynomial F) := UniqueFactorizationMonoid.normalizedFactors p
    let S := (nf Q₀).toFinset
    have fact (s : Finset (Polynomial F)) (hs : s ∈ S.powerset) :
        s.val.prod ∈ monicDivs ∧ nf s.val.prod = s.val := by
      have sub : s.val ⊆ nf Q₀ := fun _ hx =>
        Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hs hx)
      have hi (x : Polynomial F) (hx : x ∈ s.val) : Irreducible x ∧ x.Monic ∧ x ∣ Q₀ :=
        (Polynomial.mem_normalizedFactors_iff hQ.ne_zero).mp (sub hx)
      have hm : s.val.prod.Monic := by
        simpa only [Multiset.map_id] using
          Polynomial.monic_multiset_prod_of_monic s.val id (fun x hx => (hi x hx).2.1)
      have he : nf s.val.prod = s.val := by
        unfold nf
        rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s.val (fun x hx => (hi x hx).1)]
        exact (Multiset.map_congr (f := normalize) (g := id) (s := s.val) rfl
          (fun x hx => (hi x hx).2.1.normalize_eq_self)).trans (Multiset.map_id _)
      refine ⟨(memD _).mpr ⟨hm, ?_⟩, he⟩
      apply (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hm.ne_zero hQ.ne_zero).mpr
      change nf s.val.prod ≤ nf Q₀
      rw [he]
      exact (Multiset.le_iff_subset s.nodup).mpr sub
    have each (d : Polynomial F) (hd : d ∈ monicDivs) :
        phiPoly (EuclideanDomain.gcd d (Q₀ /ₘ d)) = 1 := by
      obtain ⟨hm, hdiv⟩ := (memD d).mp hd
      have mul : d * (Q₀ /ₘ d) = Q₀ := by
        obtain ⟨z, hz⟩ := hdiv
        rw [hz, Polynomial.mul_divByMonic_cancel_left z hm]
      have hu : IsUnit (EuclideanDomain.gcd d (Q₀ /ₘ d)) := by
        apply hsq
        exact dvd_trans (mul_dvd_mul (EuclideanDomain.gcd_dvd_left d (Q₀ /ₘ d))
          (EuclideanDomain.gcd_dvd_right d (Q₀ /ₘ d))) (dvd_of_eq mul)
      exact (phiEq one_ne_zero (isUnit_iff_dvd_one.mp hu) (one_dvd _)).trans phiOne
    have cnt : (∑ _s ∈ S.powerset, (1 : ℕ)) = 2 ^ S.card := by simp
    change _ = 2 ^ S.card
    rw [← cnt]
    symm
    refine Finset.sum_bij (fun s _ => s.val.prod) (fun s hs => (fact s hs).1)
      (fun s hs t ht he => ?_) (fun d hd => ?_) (fun s hs => (each _ (fact s hs).1).symm)
    · exact Finset.val_injective ((fact s hs).2.symm.trans
        ((congrArg nf he).trans (fact t ht).2))
    · obtain ⟨hm, hdiv⟩ := (memD d).mp hd
      have hsqd : Squarefree d := fun x hx => hsq x (dvd_trans hx hdiv)
      have hn : (nf d).Nodup :=
        (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsqd
      have hle : nf d ≤ nf Q₀ :=
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          hm.ne_zero hQ.ne_zero).mp hdiv
      refine ⟨⟨nf d, hn⟩, Finset.mem_powerset.mpr (fun _ hx =>
        Multiset.mem_toFinset.mpr (Multiset.subset_of_le hle hx)), ?_⟩
      exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans
        hm.normalize_eq_self
  · intro π e hπ hi _ he
    symm
    refine Finset.sum_bij (fun j _ => π ^ j) (fun j hj => ?_)
      (fun i _ j _ hij => pow_injective_of_not_isUnit hi.not_isUnit hi.ne_zero hij)
      (fun d hd => ?_) (fun j hj => ?_)
    · refine (memD _).mpr ⟨hπ.pow j, ?_⟩
      rw [he]
      exact pow_dvd_pow π (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · obtain ⟨hm, hdvd⟩ := (memD d).mp hd
      rw [he] at hdvd
      obtain ⟨j, hj, ha⟩ := (dvd_prime_pow hi.prime e).mp hdvd
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        (Polynomial.eq_of_monic_of_associated hm (hπ.pow j) ha).symm⟩
    · have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have div : Q₀ /ₘ (π ^ j) = π ^ (e - j) := by
        rw [he, ← pow_mul_pow_sub π hj', Polynomial.mul_divByMonic_cancel_left _ (hπ.pow j)]
      rw [div]
      symm
      refine phiEq (pow_ne_zero _ hi.ne_zero) ?_ ?_
      · rcases le_total j (e - j) with h | h
        · rw [min_eq_left h]
          exact EuclideanDomain.gcd_dvd_left _ _
        · rw [min_eq_right h]
          exact EuclideanDomain.gcd_dvd_right _ _
      · exact EuclideanDomain.dvd_gcd (pow_dvd_pow π (min_le_left _ _))
          (pow_dvd_pow π (min_le_right _ _))
