import Mathlib

namespace HilbertConjugateSingularityAux

abbrev K := AlgebraicClosure ℚ

private noncomputable def mvFinOneEquiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 1) R ≃+* Polynomial R where
  toFun := MvPolynomial.eval₂Hom (Polynomial.C : R →+* Polynomial R) (fun _ : Fin 1 => Polynomial.X)
  invFun := Polynomial.eval₂RingHom (MvPolynomial.C : R →+* MvPolynomial (Fin 1) R) (MvPolynomial.X (0 : Fin 1))
  left_inv f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [map_mul, map_mul, hp]
      simp
  right_inv f := by
    induction f using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n a _ => simp
  map_mul' := map_mul _
  map_add' := map_add _

private lemma isUnit_mv_iff_eq_C {R : Type*} [Field R] {u : MvPolynomial (Fin 2) R}
    (hu : IsUnit u) : ∃ c : R, c ≠ 0 ∧ u = MvPolynomial.C c := by
  let e := MvPolynomial.finSuccEquiv R 1
  have hu1 : IsUnit (e u) := hu.map e.toRingHom
  rcases Polynomial.isUnit_iff.mp hu1 with ⟨v, hv, heq1⟩
  have hv2 : IsUnit (mvFinOneEquiv R v) := hv.map (mvFinOneEquiv R).toRingHom
  rcases Polynomial.isUnit_iff.mp hv2 with ⟨c, hc, heq2⟩
  have hv_eq : v = MvPolynomial.C c := by
    apply (mvFinOneEquiv R).injective
    rw [← heq2]
    change Polynomial.C c = MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => Polynomial.X) (MvPolynomial.C c)
    rw [MvPolynomial.eval₂Hom_C]
  have hu_eq : u = MvPolynomial.C c := by
    apply e.injective
    rw [← heq1, hv_eq]
    exact (e.commutes c).symm
  exact ⟨c, hc.ne_zero, hu_eq⟩

private lemma eval_map_comp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin 2 → R) (q : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval (fun j => φ (v j)) (MvPolynomial.map φ q) = φ (MvPolynomial.eval v q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf => simp [hf]

private lemma fixed_by_galois_mem_range (a : K)
    (hfix : ∀ σ : K ≃ₐ[ℚ] K, σ a = a) :
    ∃ x : ℚ, algebraMap ℚ K x = a := by
  classical
  have ha : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  let f : Polynomial ℚ := minpoly ℚ a
  have hf_irr : Irreducible f := minpoly.irreducible ha
  have hf_sep : f.Separable := hf_irr.separable
  let g : Polynomial K := f.map (algebraMap ℚ K)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hf0 : f = 0 := Polynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective (by simpa [g] using h0)
    exact minpoly.ne_zero ha hf0
  have hroots_eq : ∀ b ∈ g.roots, b = a := by
    intro b hb
    have hroot : g.IsRoot b := (Polynomial.mem_roots hg_ne).mp hb
    have haeval : Polynomial.aeval b f = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hroot
    let pb := IntermediateField.adjoin.powerBasis ha
    have hgen : (pb.gen : K) = a := congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen ha)
    have hmin : minpoly ℚ pb.gen = f := by
      symm
      apply minpoly.unique ℚ pb.gen (minpoly.monic ha)
      · apply (IntermediateField.adjoin ℚ ({a} : Set K)).val.injective
        rw [map_zero]
        change (IntermediateField.adjoin ℚ ({a} : Set K)).val (Polynomial.aeval pb.gen f) = 0
        rw [← Polynomial.aeval_algHom_apply]
        change Polynomial.aeval (pb.gen : K) f = 0
        rw [hgen]
        exact minpoly.aeval ℚ a
      · intro q hq_monic hq_eval
        have hqa : Polynomial.aeval a q = 0 := by
          have hq' := congrArg (IntermediateField.adjoin ℚ ({a} : Set K)).val hq_eval
          rw [map_zero] at hq'
          change (IntermediateField.adjoin ℚ ({a} : Set K)).val (Polynomial.aeval pb.gen q) = 0 at hq'
          rw [← Polynomial.aeval_algHom_apply] at hq'
          change Polynomial.aeval (pb.gen : K) q = 0 at hq'
          rw [hgen] at hq'
          exact hq'
        exact Polynomial.degree_le_of_dvd (minpoly.dvd ℚ a hqa) hq_monic.ne_zero
    let φ : IntermediateField.adjoin ℚ ({a} : Set K) →ₐ[ℚ] K :=
      pb.lift b (by rw [hmin]; exact haeval)
    let ψ : K →ₐ[ℚ] K := φ.liftNormal K
    let σ : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective ψ (AlgHom.normal_bijective ℚ K K ψ)
    have hσa : σ a = b := by
      have hcomm := AlgHom.liftNormal_commutes φ K pb.gen
      have hlift : φ pb.gen = b := pb.lift_gen b (by rw [hmin]; exact haeval)
      change ψ a = b
      rw [← hgen]
      simpa [ψ, hlift] using hcomm
    rw [← hσa, hfix σ]
  have hnodup : g.roots.Nodup := Polynomial.nodup_roots (hf_sep.map)
  have hcard_le : g.roots.card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup hnodup]
    have hsub : g.roots.toFinset ⊆ ({a} : Finset K) := by
      intro b hb
      rw [Finset.mem_singleton]
      exact hroots_eq b (Multiset.mem_toFinset.mp hb)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hsplits : g.Splits := IsAlgClosed.splits g
  have hdeg_eq : g.natDegree = g.roots.card := hsplits.natDegree_eq_card_roots
  have hf_deg_eq : f.natDegree = g.natDegree := (Polynomial.natDegree_map (algebraMap ℚ K)).symm
  have hf_deg_pos : 0 < f.natDegree := minpoly.natDegree_pos ha
  have hf_deg_one : f.natDegree = 1 := by omega
  have hmonic : f.Monic := minpoly.monic ha
  have hcoeff1 : f.coeff 1 = 1 := by
    rw [← hf_deg_one]
    exact hmonic.leadingCoeff
  have hf_form : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  rw [hcoeff1, map_one, one_mul] at hf_form
  have h0 : Polynomial.aeval a f = 0 := minpoly.aeval ℚ a
  rw [hf_form, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  refine ⟨-(f.coeff 0), ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left h0).symm

private lemma exists_preimage_map_of_galois_fixed (f : MvPolynomial (Fin 2) K)
    (hfix : ∀ σ : K ≃ₐ[ℚ] K, MvPolynomial.map σ.toRingHom f = f) :
    ∃ f₀ : MvPolynomial (Fin 2) ℚ, MvPolynomial.map (algebraMap ℚ K) f₀ = f := by
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, ∃ x : ℚ, algebraMap ℚ K x = f.coeff m := by
    intro m
    apply fixed_by_galois_mem_range
    intro σ
    have h := congrArg (fun q : MvPolynomial (Fin 2) K => q.coeff m) (hfix σ)
    simpa [MvPolynomial.coeff_map] using h
  let f₀ : MvPolynomial (Fin 2) ℚ :=
    ∑ m ∈ f.support, MvPolynomial.monomial m (Classical.choose (hcoeff m))
  refine ⟨f₀, ?_⟩
  dsimp [f₀]
  rw [map_sum]
  have hterm : ∀ m ∈ f.support,
      MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.monomial m (Classical.choose (hcoeff m))) =
        MvPolynomial.monomial m (f.coeff m) := by
    intro m _
    rw [MvPolynomial.map_monomial, Classical.choose_spec (hcoeff m)]
  rw [Finset.sum_congr rfl hterm]
  exact (MvPolynomial.as_sum f).symm

private lemma map_galois_rat_poly (σ : K ≃ₐ[ℚ] K) (p : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.map σ.toRingHom (MvPolynomial.map (algebraMap ℚ K) p) =
      MvPolynomial.map (algebraMap ℚ K) p := by
  rw [MvPolynomial.map_map]
  have hring : σ.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ K := by
    ext x
    exact σ.commutes x
  rw [hring]

private lemma eval_map_galois_rat (σ : K ≃ₐ[ℚ] K) (u : Fin 2 → ℚ) (q : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval (fun j => algebraMap ℚ K (u j)) (MvPolynomial.map σ.toRingHom q) =
      σ (MvPolynomial.eval (fun j => algebraMap ℚ K (u j)) q) := by
  have h1 : (fun j => algebraMap ℚ K (u j)) = (fun j => σ.toRingHom (algebraMap ℚ K (u j))) := by
    funext j
    exact (σ.commutes (u j)).symm
  conv_lhs => rw [h1]
  exact eval_map_comp σ.toRingHom (fun j => algebraMap ℚ K (u j)) q

private lemma prime_map_galois (σ : K ≃ₐ[ℚ] K) {q : MvPolynomial (Fin 2) K} (hq : Prime q) :
    Prime (MvPolynomial.map σ.toRingHom q) := by
  let e : MvPolynomial (Fin 2) K ≃+* MvPolynomial (Fin 2) K :=
    MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr hq

end HilbertConjugateSingularityAux

theorem Conjectures.CenterManuscripts.HilbertConjugateSingularity : (by
  classical
  exact ∀ p : MvPolynomial (Fin 2) ℚ, Irreducible p → ¬ Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) p) → ∀ u : Fin 2 → ℚ, MvPolynomial.eval u p = 0 → ∀ i : Fin 2, MvPolynomial.eval u (MvPolynomial.pderiv i p) = 0) := by
  classical
  intro p hp hred u hu i
  let ι : ℚ →+* AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ)
  let P : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) := MvPolynomial.map ι p
  have hP0 : P ≠ 0 := by
    intro h0
    have hp0 : p = 0 := MvPolynomial.map_injective ι ι.injective (by simpa [P] using h0)
    exact hp.ne_zero hp0
  have hPu : MvPolynomial.eval (fun j => ι (u j)) P = 0 := by
    rw [HilbertConjugateSingularityAux.eval_map_comp ι u p, hu, map_zero]
  obtain ⟨s, hs_prime, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP0
  rcases hs_assoc with ⟨w, hw⟩
  have hw_eval : MvPolynomial.eval (fun j => ι (u j)) (w : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) ≠ 0 := by
    obtain ⟨c, hc0, hwc⟩ := HilbertConjugateSingularityAux.isUnit_mv_iff_eq_C w.isUnit
    rw [hwc, MvPolynomial.eval_C]
    exact hc0
  have hs_eval : MvPolynomial.eval (fun j => ι (u j)) s.prod = 0 := by
    have hprod : MvPolynomial.eval (fun j => ι (u j)) s.prod *
        MvPolynomial.eval (fun j => ι (u j)) (w : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) = 0 := by
      rw [← map_mul, hw]
      exact hPu
    exact (mul_eq_zero.mp hprod).resolve_right hw_eval
  have hex_q : ∃ q ∈ s, MvPolynomial.eval (fun j => ι (u j)) q = 0 := by
    have hmap : (s.map (MvPolynomial.eval (fun j => ι (u j)))).prod = 0 := by
      rw [← map_multiset_prod]
      exact hs_eval
    rcases Multiset.prod_eq_zero_iff.mp hmap with hmem
    rcases Multiset.mem_map.mp hmem with ⟨q, hqs, hq0⟩
    exact ⟨q, hqs, hq0⟩
  rcases hex_q with ⟨q, hqs, hqu⟩
  have hq_prime : Prime q := hs_prime q hqs
  have hq_dvd_P : q ∣ P := by
    rw [← hw]
    exact dvd_mul_of_dvd_left (Multiset.dvd_prod hqs) _
  rcases hq_dvd_P with ⟨r, hr⟩
  have hq0 : q ≠ 0 := hq_prime.ne_zero
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hq0
  let c : AlgebraicClosure ℚ := q.coeff m₀
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  let q' : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) := MvPolynomial.C c⁻¹ * q
  let r' : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) := MvPolynomial.C c * r
  have hPr' : P = q' * r' := by
    dsimp [q', r']
    calc P = q * r := hr
      _ = (MvPolynomial.C c⁻¹ * MvPolynomial.C c) * (q * r) := by
            rw [← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      _ = (MvPolynomial.C c⁻¹ * q) * (MvPolynomial.C c * r) := by ring
  have hCu : IsUnit (MvPolynomial.C c⁻¹ : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hc0)).map MvPolynomial.C
  have hq'_prime : Prime q' := by
    have hassoc : Associated q q' := ⟨hCu.unit, by dsimp [q']; rw [mul_comm]⟩
    exact hassoc.prime hq_prime
  have hq'_irr : Irreducible q' := hq'_prime.irreducible
  have hr'_nu : ¬ IsUnit r' := by
    intro hru
    apply hred
    change Irreducible P
    rw [hPr']
    exact (associated_mul_unit_right q' r' hru).irreducible hq'_irr
  have hq'_coeff : q'.coeff m₀ = 1 := by
    dsimp [q']
    rw [MvPolynomial.coeff_C_mul]
    exact inv_mul_cancel₀ hc0
  have hq'_u : MvPolynomial.eval (fun j => ι (u j)) q' = 0 := by
    dsimp [q']
    rw [map_mul, hqu, mul_zero]
  have hr'_u : MvPolynomial.eval (fun j => ι (u j)) r' = 0 := by
    by_cases hgal : ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        MvPolynomial.map σ.toRingHom q' ≠ q'
    · rcases hgal with ⟨σ, hσne⟩
      let σq' := MvPolynomial.map σ.toRingHom q'
      have hσq'_prime : Prime σq' := HilbertConjugateSingularityAux.prime_map_galois σ hq'_prime
      have hσq'_dvd : σq' ∣ q' * r' := by
        refine ⟨MvPolynomial.map σ.toRingHom r', ?_⟩
        rw [← hPr', ← map_mul, ← hPr']
        exact (HilbertConjugateSingularityAux.map_galois_rat_poly σ p).symm
      rcases hσq'_prime.dvd_or_dvd hσq'_dvd with hdvd_q | hdvd_r
      · rcases hdvd_q with ⟨v, hv⟩
        rcases hq'_irr.isUnit_or_isUnit hv with huσ | huv
        · exact (hσq'_prime.not_isUnit huσ).elim
        · obtain ⟨d, hd0, hvd⟩ := HilbertConjugateSingularityAux.isUnit_mv_iff_eq_C huv
          have hcoeff_σ : σq'.coeff m₀ = 1 := by
            dsimp [σq']
            rw [MvPolynomial.coeff_map, hq'_coeff, map_one]
          have hcd : (1 : AlgebraicClosure ℚ) = d := by
            have h := congrArg (fun f : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) => f.coeff m₀) hv
            rw [hq'_coeff, hvd, mul_comm, MvPolynomial.coeff_C_mul, hcoeff_σ, mul_one] at h
            exact h
          have hv1 : v = 1 := by
            rw [hvd, ← hcd, map_one]
          rw [hv1, mul_one] at hv
          exact (hσne hv.symm).elim
      · rcases hdvd_r with ⟨t, ht⟩
        rw [ht, map_mul]
        have hσq'_u : MvPolynomial.eval (fun j => ι (u j)) σq' = 0 := by
          change MvPolynomial.eval (fun j => algebraMap ℚ HilbertConjugateSingularityAux.K (u j))
            (MvPolynomial.map σ.toRingHom q') = 0
          rw [HilbertConjugateSingularityAux.eval_map_galois_rat σ u q', hq'_u, map_zero]
        rw [hσq'_u, zero_mul]
    · push Not at hgal
      have hfix_r : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          MvPolynomial.map σ.toRingHom r' = r' := by
        intro σ
        have hmul : q' * MvPolynomial.map σ.toRingHom r' = q' * r' := by
          calc q' * MvPolynomial.map σ.toRingHom r'
              = MvPolynomial.map σ.toRingHom q' * MvPolynomial.map σ.toRingHom r' := by rw [hgal σ]
            _ = MvPolynomial.map σ.toRingHom (q' * r') := (map_mul _ _ _).symm
            _ = MvPolynomial.map σ.toRingHom P := by rw [← hPr']
            _ = P := HilbertConjugateSingularityAux.map_galois_rat_poly σ p
            _ = q' * r' := hPr'
        exact mul_left_cancel₀ hq'_prime.ne_zero hmul
      obtain ⟨q₀, hq₀⟩ := HilbertConjugateSingularityAux.exists_preimage_map_of_galois_fixed q' hgal
      obtain ⟨r₀, hr₀⟩ := HilbertConjugateSingularityAux.exists_preimage_map_of_galois_fixed r' hfix_r
      have hp_fac : p = q₀ * r₀ := by
        apply MvPolynomial.map_injective ι ι.injective
        change P = MvPolynomial.map ι (q₀ * r₀)
        rw [map_mul, hq₀, hr₀, hPr']
      rcases hp.isUnit_or_isUnit hp_fac with huq₀ | hur₀
      · have huq' : IsUnit q' := by
          rw [← hq₀]
          exact huq₀.map (MvPolynomial.map ι)
        exact (hq'_irr.not_isUnit huq').elim
      · have hur' : IsUnit r' := by
          rw [← hr₀]
          exact hur₀.map (MvPolynomial.map ι)
        exact (hr'_nu hur').elim
  have hderivP : MvPolynomial.pderiv i P =
      q' * MvPolynomial.pderiv i r' + r' * MvPolynomial.pderiv i q' := by
    rw [hPr', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hderiv_eval : MvPolynomial.eval (fun j => ι (u j)) (MvPolynomial.pderiv i P) = 0 := by
    let ev := MvPolynomial.eval (fun j => ι (u j))
    change ev (MvPolynomial.pderiv i P) = 0
    rw [hderivP, map_add, map_mul ev q' _, map_mul ev r' _]
    have hq0' : ev q' = 0 := hq'_u
    have hr0' : ev r' = 0 := hr'_u
    rw [hq0', hr0']
    ring
  have hderiv_rat : ι (MvPolynomial.eval u (MvPolynomial.pderiv i p)) = 0 := by
    rw [← HilbertConjugateSingularityAux.eval_map_comp ι u (MvPolynomial.pderiv i p),
      ← MvPolynomial.pderiv_map]
    exact hderiv_eval
  exact ι.injective (by rw [hderiv_rat, map_zero])
