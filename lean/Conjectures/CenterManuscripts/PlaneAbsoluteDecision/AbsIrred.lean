import Mathlib
import Conjectures.CenterManuscripts.GeometricFactorCertificates
import Conjectures.CenterManuscripts.PlaneAbsoluteDecision.PolyCodecs

namespace Conjectures.CenterManuscripts.PlaneAbsoluteAux

open Primrec MvPolynomial CertificateOps.SparseArithmetic

-- ============================================================
-- 1. Unit-ideal certificate (certifies Irreducible over Qbar)
-- ============================================================

abbrev UnitCert1 := ℕ × List ((ℕ × ℕ) × MPolyZ)
abbrev AllUnitCert := List UnitCert1

def checkUnitOneB (l : BivList) (e f : ℕ) (cert : UnitCert1) : Bool :=
  decide (0 < cert.1) &&
  isConstMZ
    (flatMapList cert.2 (fun pair => mulMZ pair.2 (deltaCoeffMZ l e f pair.1.1 pair.1.2)))
    cert.1

lemma prim_checkUnitOneB :
    Primrec (fun p : BivList × ℕ × ℕ × UnitCert1 => checkUnitOneB p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold checkUnitOneB
  let P_l : Primrec (fun p : BivList × ℕ × ℕ × UnitCert1 => p.1) := fst
  let P_e : Primrec (fun p : BivList × ℕ × ℕ × UnitCert1 => p.2.1) := fst.comp snd
  let P_f : Primrec (fun p : BivList × ℕ × ℕ × UnitCert1 => p.2.2.1) := fst.comp (snd.comp snd)
  let P_c : Primrec (fun p : BivList × ℕ × ℕ × UnitCert1 => p.2.2.2) := snd.comp (snd.comp snd)
  have hN : Primrec (fun p : BivList × ℕ × ℕ × UnitCert1 => decide (0 < p.2.2.2.1)) :=
    ltBoolP.comp (const 0) (fst.comp P_c)
  have hstep : Primrec₂ (fun (p : BivList × ℕ × ℕ × UnitCert1) (pair : (ℕ × ℕ) × MPolyZ) =>
      mulMZ pair.2 (deltaCoeffMZ p.1 p.2.1 p.2.2.1 pair.1.1 pair.1.2)) :=
    (prim_mulMZ.comp
      (snd.comp snd)
      (prim_deltaCoeffMZ.comp
        ((P_l.comp fst).pair
         ((P_e.comp fst).pair
          ((P_f.comp fst).pair
           ((fst.comp (fst.comp snd)).pair (snd.comp (fst.comp snd)))))))).to₂
  have hP := prim_flatMapList (snd.comp P_c) hstep
  exact andBoolP.comp hN (prim_isConstMZ.comp hP (fst.comp P_c))

def getUnitCert (certs : AllUnitCert) (idx : ℕ) : UnitCert1 :=
  (certs[idx]?).getD (0, [])

lemma prim_getUnitCert : Primrec₂ getUnitCert := by
  unfold getUnitCert
  have hget : Primrec₂ (fun (certs : AllUnitCert) (idx : ℕ) => certs[idx]?) := Primrec.list_getElem?
  exact (Primrec.option_casesOn hget (const (0, [])) snd.to₂).to₂.of_eq (fun certs idx => by
    cases h : certs[idx]? <;> simp [h])

def checkAllUnitsB (l : BivList) (certs : AllUnitCert) : Bool :=
  allList (List.range (exactDeg l - 1)) (fun idx =>
    checkUnitOneB l (idx + 1) (exactDeg l - (idx + 1)) (getUnitCert certs idx))

lemma prim_checkAllUnitsB : Primrec₂ checkAllUnitsB := by
  unfold checkAllUnitsB
  have hL : Primrec (fun p : BivList × AllUnitCert => List.range (exactDeg p.1 - 1)) :=
    list_range.comp (nat_sub.comp (prim_exactDeg.comp fst) (const 1))
  have hf : Primrec₂ (fun (p : BivList × AllUnitCert) (idx : ℕ) =>
      checkUnitOneB p.1 (idx + 1) (exactDeg p.1 - (idx + 1)) (getUnitCert p.2 idx)) :=
    (prim_checkUnitOneB.comp
      ((fst.comp fst).pair
       ((succ.comp snd).pair
        ((nat_sub.comp (prim_exactDeg.comp (fst.comp fst)) (succ.comp snd)).pair
         (prim_getUnitCert.comp (snd.comp fst) snd))))).to₂
  exact (prim_allList hL hf).to₂

-- ============================================================
-- 2. Univariate divisibility certificate (certifies ¬ Irreducible)
-- ============================================================

abbrev RedCert := ℕ × ℕ × ℕ × UPolyZ × List (Var × UPolyZ) × List ((ℕ × ℕ) × UPolyZ)

def checkRedCertB (l : BivList) (cert : RedCert) : Bool :=
  let D := exactDeg l
  let e := cert.1
  let Du := cert.2.1
  let N := cert.2.2.1
  let mZ := cert.2.2.2.1
  let uTbl := cert.2.2.2.2.1
  let qTbl := cert.2.2.2.2.2
  decide (0 < e) && decide (e < D) && decide (0 < Du) && decide (0 < N) && hasPosDegUZB mZ &&
  allList (List.range (D + 1)) (fun i =>
    allList (List.range (D + 1)) (fun j =>
      eqUZB
        (scaleUZ (N : ℤ) (evalDeltaU l e (D - e) i j Du uTbl))
        (mulUZ mZ (lookupQ qTbl (i, j)))))

lemma prim_checkRedCertB : Primrec₂ checkRedCertB := by
  unfold checkRedCertB
  let P_l : Primrec (fun p : BivList × RedCert => p.1) := fst
  let P_D : Primrec (fun p : BivList × RedCert => exactDeg p.1) := prim_exactDeg.comp fst
  let P_e : Primrec (fun p : BivList × RedCert => p.2.1) := fst.comp snd
  let P_Du : Primrec (fun p : BivList × RedCert => p.2.2.1) := fst.comp (snd.comp snd)
  let P_N : Primrec (fun p : BivList × RedCert => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  let P_m : Primrec (fun p : BivList × RedCert => p.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  let P_u : Primrec (fun p : BivList × RedCert => p.2.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  let P_q : Primrec (fun p : BivList × RedCert => p.2.2.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have h1 : Primrec (fun p : BivList × RedCert => decide (0 < p.2.1)) := ltBoolP.comp (const 0) P_e
  have h2 : Primrec (fun p : BivList × RedCert => decide (p.2.1 < exactDeg p.1)) := ltBoolP.comp P_e P_D
  have h3 : Primrec (fun p : BivList × RedCert => decide (0 < p.2.2.1)) := ltBoolP.comp (const 0) P_Du
  have h4 : Primrec (fun p : BivList × RedCert => decide (0 < p.2.2.2.1)) := ltBoolP.comp (const 0) P_N
  have h5 : Primrec (fun p : BivList × RedCert => hasPosDegUZB p.2.2.2.2.1) := prim_hasPosDegUZB.comp P_m
  have hhead : Primrec (fun p : BivList × RedCert =>
      decide (0 < p.2.1) && decide (p.2.1 < exactDeg p.1) && decide (0 < p.2.2.1) &&
      decide (0 < p.2.2.2.1) && hasPosDegUZB p.2.2.2.2.1) :=
    andBoolP.comp (andBoolP.comp (andBoolP.comp (andBoolP.comp h1 h2) h3) h4) h5
  have hinner : Primrec₂ (fun (q : (BivList × RedCert) × ℕ) (j : ℕ) =>
      eqUZB
        (scaleUZ (q.1.2.2.2.1 : ℤ)
          (evalDeltaU q.1.1 q.1.2.1 (exactDeg q.1.1 - q.1.2.1) q.2 j q.1.2.2.1 q.1.2.2.2.2.2.1))
        (mulUZ q.1.2.2.2.2.1 (lookupQ q.1.2.2.2.2.2.2 (q.2, j)))) := by
    have hlhs := prim_scaleUZ.comp
      (natCastIntP.comp (P_N.comp (fst.comp fst)))
      (prim_evalDeltaU.comp
        ((P_l.comp (fst.comp fst)).pair
         ((P_e.comp (fst.comp fst)).pair
          ((nat_sub.comp (P_D.comp (fst.comp fst)) (P_e.comp (fst.comp fst))).pair
           ((snd.comp fst).pair
            (snd.pair
             ((P_Du.comp (fst.comp fst)).pair (P_u.comp (fst.comp fst)))))))))
    have hrhs := prim_mulUZ.comp
      (P_m.comp (fst.comp fst))
      (prim_lookupQ.comp (P_q.comp (fst.comp fst)) ((snd.comp fst).pair snd))
    exact (prim_eqUZB.comp hlhs hrhs).to₂
  have hmid : Primrec₂ (fun (p : BivList × RedCert) (i : ℕ) =>
      allList (List.range (exactDeg p.1 + 1)) (fun j =>
        eqUZB
          (scaleUZ (p.2.2.2.1 : ℤ)
            (evalDeltaU p.1 p.2.1 (exactDeg p.1 - p.2.1) i j p.2.2.1 p.2.2.2.2.2.1))
          (mulUZ p.2.2.2.2.1 (lookupQ p.2.2.2.2.2.2 (i, j))))) :=
    (prim_allList (list_range.comp (succ.comp (P_D.comp fst))) hinner).to₂
  have hbody := prim_allList (list_range.comp (succ.comp P_D)) hmid
  exact (andBoolP.comp hhead hbody).to₂

-- ============================================================
-- 3. Soundness and completeness via GeometricFactorCertificates
-- ============================================================

private lemma checkUnitOneB_sound {l : BivList} {e f : ℕ} {cert : UnitCert1}
    (h : checkUnitOneB l e f cert = true) :
    let R := MvPolynomial VDom ℚ
    let form := fun (b : Bool) (d : ℕ) =>
      ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset,
        (MvPolynomial.monomial m (MvPolynomial.X (b, m)) : MvPolynomial (Fin 2) R)
    let delta := form false e * form true f - MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)
    let S := delta.support.image delta.coeff
    ∃ c : R → R, ∑ q ∈ S, c q * q = 1 := by
  classical
  intro R form delta S
  unfold checkUnitOneB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, isConstMZ_iff] at h
  rcases h with ⟨hNpos, hconst⟩
  have hmap : MvPolynomial.map (Int.castRingHom ℚ)
      (evalMZ (flatMapList cert.2 (fun pair => mulMZ pair.2 (deltaCoeffMZ l e f pair.1.1 pair.1.2)))) =
      MvPolynomial.C (cert.1 : ℚ) := by
    rw [hconst, map_C]
    simp
  have hcomb : ∀ L : List ((ℕ × ℕ) × MPolyZ),
      ∃ c : R → R, ∑ q ∈ S, c q * q =
        MvPolynomial.map (Int.castRingHom ℚ)
          (evalMZ (flatMapList L (fun pair => mulMZ pair.2 (deltaCoeffMZ l e f pair.1.1 pair.1.2)))) := by
    intro L
    induction L with
    | nil => exact ⟨fun _ => 0, by simp [evalMZ]⟩
    | cons a r ih =>
      rcases ih with ⟨cr, hcr⟩
      rw [flatMapList_cons, evalMZ_append, map_add, evalMZ_mulMZ, map_mul, map_evalMZ_deltaCoeffMZ]
      by_cases hz : delta.coeff (key a.1) = 0
      · exact ⟨cr, by rw [hz, mul_zero, zero_add, hcr]⟩
      · have hmem : delta.coeff (key a.1) ∈ S :=
          Finset.mem_image.2 ⟨key a.1, mem_support_iff.2 hz, rfl⟩
        let pa : R := MvPolynomial.map (Int.castRingHom ℚ) (evalMZ a.2)
        refine ⟨fun q => (if q = delta.coeff (key a.1) then pa else 0) + cr q, ?_⟩
        simp only [add_mul, Finset.sum_add_distrib, hcr, ite_mul, zero_mul,
          Finset.sum_ite_eq', hmem, ↓reduceIte]
        rfl
  rcases hcomb cert.2 with ⟨c, hc⟩
  rw [hmap] at hc
  refine ⟨fun q => MvPolynomial.C ((cert.1 : ℚ)⁻¹) * c q, ?_⟩
  have hmul : ∑ q ∈ S, (MvPolynomial.C ((cert.1 : ℚ)⁻¹) * c q) * q =
      MvPolynomial.C ((cert.1 : ℚ)⁻¹) * ∑ q ∈ S, c q * q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => mul_assoc _ _ _)
  rw [hmul, hc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hNpos)), map_one]

private lemma checkUnitOneB_complete {l : BivList} {e f : ℕ}
    (h : let R := MvPolynomial VDom ℚ
         let form := fun (b : Bool) (d : ℕ) =>
           ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset,
             (MvPolynomial.monomial m (MvPolynomial.X (b, m)) : MvPolynomial (Fin 2) R)
         let delta := form false e * form true f - MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)
         let S := delta.support.image delta.coeff
         ∃ c : R → R, ∑ q ∈ S, c q * q = 1) :
    ∃ cert : UnitCert1, checkUnitOneB l e f cert = true := by
  classical
  let R := MvPolynomial VDom ℚ
  let form := fun (b : Bool) (d : ℕ) =>
    ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset,
      (MvPolynomial.monomial m (MvPolynomial.X (b, m)) : MvPolynomial (Fin 2) R)
  let delta := form false e * form true f - MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)
  let S := delta.support.image delta.coeff
  rcases h with ⟨c, hc⟩
  obtain ⟨N, hNpos, hden⟩ := exists_common_den_mvpoly S c
  have hpick : ∀ q ∈ S, ∃ k : ℕ × ℕ, delta.coeff (key k) = q := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨m, _, rfl⟩
    exact ⟨(m 0, m 1), by rw [← fin2_eq_key m]⟩
  have hpair_ex : ∀ q ∈ S, ∃ pair : (ℕ × ℕ) × MPolyZ,
      delta.coeff (key pair.1) = q ∧
      MvPolynomial.map (Int.castRingHom ℚ) (evalMZ pair.2) = (N : ℚ) • c q := by
    intro q hq
    obtain ⟨k, hk⟩ := hpick q hq
    obtain ⟨gZ, hgZ⟩ := hden q hq
    obtain ⟨P, hP⟩ := exists_MPolyZ_of_mvpoly gZ
    exact ⟨(k, P), hk, by rw [hP, hgZ]⟩
  let L : List R := S.toList
  have hex_list : ∀ L' : List R, (∀ q ∈ L', q ∈ S) →
      ∃ pairs : List ((ℕ × ℕ) × MPolyZ),
        MvPolynomial.map (Int.castRingHom ℚ)
          (evalMZ (flatMapList pairs (fun pair => mulMZ pair.2 (deltaCoeffMZ l e f pair.1.1 pair.1.2)))) =
          (L'.map (fun q => ((N : ℚ) • c q) * q)).sum := by
    intro L' hL'
    induction L' with
    | nil => exact ⟨[], by simp [evalMZ]⟩
    | cons a r ih =>
      obtain ⟨pair, hk, hP⟩ := hpair_ex a (hL' a (by simp))
      obtain ⟨pairs, hpairs⟩ := ih (fun x hx => hL' x (List.mem_cons_of_mem a hx))
      refine ⟨pair :: pairs, ?_⟩
      rw [flatMapList_cons, List.map_cons, List.sum_cons,
        evalMZ_append, map_add, evalMZ_mulMZ, map_mul, hP, map_evalMZ_deltaCoeffMZ, hk, hpairs]
  obtain ⟨pairs, hpairs⟩ := hex_list L (fun q hq => Finset.mem_toList.1 hq)
  refine ⟨(N, pairs), ?_⟩
  unfold checkUnitOneB
  rw [Bool.and_eq_true, decide_eq_true_eq, isConstMZ_iff]
  refine ⟨hNpos, ?_⟩
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [hpairs, map_C]
  have hsum_eq : (L.map (fun q => ((N : ℚ) • c q) * q)).sum =
      ∑ q ∈ S, ((N : ℚ) • c q) * q := by
    rw [← List.sum_toFinset _ (Finset.nodup_toList S)]
    have : L.toFinset = S := Finset.toList_toFinset S
    rw [this]
  rw [hsum_eq]
  have hsmul : ∑ q ∈ S, ((N : ℚ) • c q) * q = (N : ℚ) • ∑ q ∈ S, c q * q := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun q _ => smul_mul_assoc _ _ _)
  rw [hsmul, hc, Algebra.smul_def, mul_one]
  simp

private lemma checkAllUnitsB_iff {l : BivList} (hdeg : 0 < (polyQ l).totalDegree) :
    (∃ certs : AllUnitCert, checkAllUnitsB l certs = true) ↔
      Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (polyQ l)) := by
  classical
  have hcert := (Conjectures.CenterManuscripts.GeometricFactorCertificates (polyQ l) hdeg).1
  rw [hcert]
  constructor
  · rintro ⟨certs, hcerts⟩ e he0 heD
    unfold checkAllUnitsB at hcerts
    rw [allList_eq_true] at hcerts
    have hidx : e - 1 ∈ List.range (exactDeg l - 1) := by
      rw [List.mem_range, exactDeg_eq]
      omega
    have h1 := hcerts (e - 1) hidx
    rw [show e - 1 + 1 = e by omega, exactDeg_eq] at h1
    exact checkUnitOneB_sound h1
  · intro hall
    have hex : ∀ idx : ℕ, idx < exactDeg l - 1 →
        ∃ cert : UnitCert1, checkUnitOneB l (idx + 1) (exactDeg l - (idx + 1)) cert = true := by
      intro idx hidx
      have h1 := hall (idx + 1) (by omega) (by rw [← exactDeg_eq]; omega)
      rw [← exactDeg_eq] at h1
      exact checkUnitOneB_complete h1
    let certs : AllUnitCert := (List.range (exactDeg l - 1)).map (fun idx =>
      if h : idx < exactDeg l - 1 then Classical.choose (hex idx h) else (0, []))
    refine ⟨certs, ?_⟩
    unfold checkAllUnitsB
    rw [allList_eq_true]
    intro idx hidx
    have hlt : idx < exactDeg l - 1 := List.mem_range.1 hidx
    have hget : getUnitCert certs idx = Classical.choose (hex idx hlt) := by
      unfold getUnitCert certs
      simp [hlt]
    rw [hget]
    exact Classical.choose_spec (hex idx hlt)

private lemma delta_support_le_deg {l : BivList} {e : ℕ} (he : e < (polyQ l).totalDegree)
    {m : Fin 2 →₀ ℕ} :
    let R := MvPolynomial VDom ℚ
    let form := fun (b : Bool) (d : ℕ) =>
      ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset,
        (MvPolynomial.monomial m (MvPolynomial.X (b, m)) : MvPolynomial (Fin 2) R)
    let delta := form false e * form true ((polyQ l).totalDegree - e) -
      MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)
    m ∈ delta.support → m 0 ≤ (polyQ l).totalDegree ∧ m 1 ≤ (polyQ l).totalDegree := by
  classical
  intro R form delta hm
  have hsum_le : m.sum (fun _ n => n) ≤ (polyQ l).totalDegree := by
    have hdeg_le : delta.totalDegree ≤ (polyQ l).totalDegree := by
      refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
      · refine le_trans (totalDegree_mul _ _) ?_
        have hform_le : ∀ (b : Bool) (d : ℕ), (form b d).totalDegree ≤ d := by
          intro b d
          unfold MvPolynomial.totalDegree
          refine Finset.sup_le (fun k hk => ?_)
          have hne : (form b d).coeff k ≠ 0 := mem_support_iff.1 hk
          dsimp [form] at hne
          rw [coeff_sum] at hne
          simp only [coeff_monomial] at hne
          rw [Finset.sum_ite_eq'] at hne
          split_ifs at hne with hmem
          · have hdegm : k.degree ≤ d := by simpa using (Set.Finite.mem_toFinset _).1 hmem
            simpa [Finsupp.degree_apply, Finsupp.sum] using hdegm
          · exact (hne rfl).elim
        have h1 := hform_le false e
        have h2 := hform_le true ((polyQ l).totalDegree - e)
        omega
      · unfold MvPolynomial.totalDegree
        refine Finset.sup_le (fun k hk => ?_)
        have hne : (polyQ l).coeff k ≠ 0 := by
          intro hz
          have h0 : (MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)).coeff k = 0 := by
            rw [coeff_map, hz, map_zero]
          exact mem_support_iff.1 hk h0
        exact le_totalDegree (mem_support_iff.2 hne)
    exact le_trans (le_totalDegree hm) hdeg_le
  rw [fin2_eq_key m, key_sum] at hsum_le
  omega

private lemma checkRedCertB_iff {l : BivList} (hdeg : 0 < (polyQ l).totalDegree) :
    (∃ cert : RedCert, checkRedCertB l cert = true) ↔
      ¬ Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (polyQ l)) := by
  classical
  have hcert := (Conjectures.CenterManuscripts.GeometricFactorCertificates (polyQ l) hdeg).2
  rw [hcert]
  constructor
  · rintro ⟨cert, hrc⟩
    unfold checkRedCertB at hrc
    simp only [Bool.and_eq_true, decide_eq_true_eq, allList_eq_true, hasPosDegUZB_iff] at hrc
    rcases hrc with ⟨⟨⟨⟨⟨he0, heD⟩, hDu⟩, hN⟩, hm_deg⟩, hgrid⟩
    rw [exactDeg_eq] at heD hgrid
    let e := cert.1
    let Du := cert.2.1
    let N := cert.2.2.1
    let mZ := cert.2.2.2.1
    let uTbl := cert.2.2.2.2.1
    let qTbl := cert.2.2.2.2.2
    let mQ : Polynomial ℚ := Polynomial.map (Int.castRingHom ℚ) (evalUZ mZ)
    let u : VDom → Polynomial ℚ := fun v =>
      ((Du : ℚ)⁻¹) • Polynomial.map (Int.castRingHom ℚ) (evalUZ (lookupU uTbl (fromVar v)))
    refine ⟨e, he0, heD, mQ, u, ?_, ?_, ?_⟩
    · have hmd : mQ.natDegree = (evalUZ mZ).natDegree :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
      rw [hmd]
      exact hm_deg
    · have hsub : Function.support u ⊆ (uTbl.map (fun p => toVar p.1)).toFinset := by
        intro v hv
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        by_contra hnot
        apply hv
        have hnot' : ∀ p ∈ uTbl, p.1 ≠ fromVar v := by
          intro p hp heq
          apply hnot
          refine ⟨p, hp, ?_⟩
          rw [heq, toVar_fromVar]
        simp [u, lookupU_eq_nil_of_not_mem uTbl (fromVar v) hnot', evalUZ]
      exact (Finset.finite_toSet _).subset hsub
    · intro q hq
      rcases Finset.mem_image.1 hq with ⟨m, hm, rfl⟩
      obtain ⟨hm0, hm1⟩ := delta_support_le_deg heD hm
      have h0mem : m 0 ∈ List.range ((polyQ l).totalDegree + 1) := List.mem_range.2 (by omega)
      have h1mem : m 1 ∈ List.range ((polyQ l).totalDegree + 1) := List.mem_range.2 (by omega)
      have heq_ij := (eqUZB_iff _ _).1 (hgrid (m 0) h0mem (m 1) h1mem)
      rw [evalUZ_scaleUZ, evalUZ_mulUZ] at heq_ij
      have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) heq_ij
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        map_evalUZ_evalDeltaU l e ((polyQ l).totalDegree - e) (m 0) (m 1) Du hDu uTbl] at hmap
      have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hN)
      have hDu0 : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hDu)
      refine ⟨((N : ℚ) * (Du : ℚ) ^ 2)⁻¹ • Polynomial.map (Int.castRingHom ℚ) (evalUZ (lookupQ qTbl (m 0, m 1))), ?_⟩
      let R := MvPolynomial VDom ℚ
      let form := fun (b : Bool) (d : ℕ) =>
        ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset,
          (MvPolynomial.monomial m (MvPolynomial.X (b, m)) : MvPolynomial (Fin 2) R)
      let delta := form false e * form true ((polyQ l).totalDegree - e) -
        MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)
      have hmap' : ((N : ℚ) * (Du : ℚ) ^ 2) • MvPolynomial.aeval u (delta.coeff m) =
          mQ * Polynomial.map (Int.castRingHom ℚ) (evalUZ (lookupQ qTbl (m 0, m 1))) := by
        have hmkey : key (m 0, m 1) = m := (fin2_eq_key m).symm
        change Polynomial.C (N : ℚ) * (((Du : ℚ) ^ 2) • MvPolynomial.aeval u (delta.coeff (key (m 0, m 1)))) =
          mQ * Polynomial.map (Int.castRingHom ℚ) (evalUZ (lookupQ qTbl (m 0, m 1))) at hmap
        rw [hmkey, ← Polynomial.smul_eq_C_mul, smul_smul] at hmap
        exact hmap
      rw [mul_smul_comm, ← hmap', smul_smul, inv_mul_cancel₀ (mul_ne_zero hN0 (pow_ne_zero 2 hDu0)), one_smul]
  · rintro ⟨e, he0, heD, mQ, u, hm_deg, hu_fin, hdvd⟩
    let R := MvPolynomial VDom ℚ
    let form := fun (b : Bool) (d : ℕ) =>
      ∑ m ∈ (Finsupp.finite_of_degree_le (σ := Fin 2) d).toFinset,
        (MvPolynomial.monomial m (MvPolynomial.X (b, m)) : MvPolynomial (Fin 2) R)
    let delta := form false e * form true ((polyQ l).totalDegree - e) -
      MvPolynomial.map (MvPolynomial.C : ℚ →+* R) (polyQ l)
    let S := delta.support.image delta.coeff
    -- Clear denominator of mQ
    obtain ⟨Dm, hDm, hmZ_ex⟩ := exists_common_den_poly ({()} : Finset Unit) (fun _ => mQ)
    obtain ⟨mZpoly, hmZpoly⟩ := hmZ_ex () (by simp)
    obtain ⟨mZ, hmZ⟩ := exists_UPolyZ_of_poly mZpoly
    have hmZ_deg : 0 < (evalUZ mZ).natDegree := by
      have h1 : (Polynomial.map (Int.castRingHom ℚ) (evalUZ mZ)).natDegree = (evalUZ mZ).natDegree :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
      rw [hmZ] at h1 ⊢
      rw [hmZpoly, Polynomial.smul_eq_C_mul,
        Polynomial.natDegree_C_mul (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hDm))] at h1
      rw [← h1]
      exact hm_deg
    -- Clear denominator of u on its finite support
    let Ufin : Finset VDom := hu_fin.toFinset
    obtain ⟨Du, hDu, huZ_ex⟩ := exists_common_den_poly Ufin u
    have hu_pair : ∀ v ∈ Ufin, ∃ w : UPolyZ,
        Polynomial.map (Int.castRingHom ℚ) (evalUZ w) = (Du : ℚ) • u v := by
      intro v hv
      obtain ⟨gZ, hgZ⟩ := huZ_ex v hv
      obtain ⟨w, hw⟩ := exists_UPolyZ_of_poly gZ
      exact ⟨w, by rw [hw, hgZ]⟩
    let uTbl : List (Var × UPolyZ) := Ufin.toList.map (fun v =>
      if hv : v ∈ Ufin then (fromVar v, Classical.choose (hu_pair v hv)) else (fromVar v, []))
    have hu_lookup : ∀ v : VDom,
        ((Du : ℚ)⁻¹) • Polynomial.map (Int.castRingHom ℚ) (evalUZ (lookupU uTbl (fromVar v))) = u v := by
      intro v
      have hDu0 : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hDu)
      by_cases hv : v ∈ Ufin
      · have hlookup : lookupU uTbl (fromVar v) = Classical.choose (hu_pair v hv) := by
          have hnodup : (Ufin.toList).Nodup := Finset.nodup_toList Ufin
          have hmem : v ∈ Ufin.toList := Finset.mem_toList.2 hv
          have hgen : ∀ (L : List VDom), L.Nodup → (∀ x ∈ L, x ∈ Ufin) → v ∈ L →
              lookupU (L.map (fun x => if hx : x ∈ Ufin then (fromVar x, Classical.choose (hu_pair x hx)) else (fromVar x, []))) (fromVar v) =
                Classical.choose (hu_pair v hv) := by
            intro L hnd hsub hvm
            induction L with
            | nil => cases hvm
            | cons a r ih =>
              rw [List.map_cons, lookupU_cons]
              have haU : a ∈ Ufin := hsub a (by simp)
              simp only [haU, dite_true]
              rcases List.mem_cons.1 hvm with rfl | hvr
              · simp
              · have hne : fromVar a ≠ fromVar v := by
                  intro h
                  have haeq : a = v := by rw [← toVar_fromVar a, h, toVar_fromVar v]
                  exact (List.nodup_cons.1 hnd).1 (haeq ▸ hvr)
                simp [hne, ih (List.nodup_cons.1 hnd).2 (fun x hx => hsub x (List.mem_cons_of_mem a hx)) hvr]
          exact hgen Ufin.toList hnodup (fun x hx => Finset.mem_toList.1 hx) hmem
        rw [hlookup, Classical.choose_spec (hu_pair v hv), smul_smul, inv_mul_cancel₀ hDu0, one_smul]
      · have hzero : u v = 0 := by
          by_contra hnz
          exact hv (hu_fin.mem_toFinset.2 (Function.mem_support.2 hnz))
        have hnotmem : ∀ p ∈ uTbl, p.1 ≠ fromVar v := by
          intro p hp
          rcases List.mem_map.1 hp with ⟨x, hx, rfl⟩
          have hxU : x ∈ Ufin := Finset.mem_toList.1 hx
          simp only [hxU, dite_true]
          intro h
          have : x = v := by rw [← toVar_fromVar x, h, toVar_fromVar v]
          exact hv (this ▸ hxU)
        rw [lookupU_eq_nil_of_not_mem uTbl (fromVar v) hnotmem, hzero]
        simp [evalUZ]
    -- Choose quotients on the grid (i, j) ∈ [0..D] × [0..D]
    let grid : Finset (ℕ × ℕ) := Finset.range ((polyQ l).totalDegree + 1) ×ˢ Finset.range ((polyQ l).totalDegree + 1)
    have hq_ex : ∀ k : ℕ × ℕ, ∃ qQ : Polynomial ℚ,
        ((Du : ℚ) ^ 2) • MvPolynomial.aeval u (delta.coeff (key k)) =
          Polynomial.map (Int.castRingHom ℚ) (evalUZ mZ) * qQ := by
      intro k
      have hdvd_k : mQ ∣ MvPolynomial.aeval u (delta.coeff (key k)) := by
        by_cases hz : delta.coeff (key k) = 0
        · rw [hz, map_zero]; exact dvd_zero _
        · exact hdvd _ (Finset.mem_image.2 ⟨key k, mem_support_iff.2 hz, rfl⟩)
      rcases hdvd_k with ⟨q0, hq0⟩
      have hDm0 : (Dm : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hDm)
      refine ⟨((Du : ℚ) ^ 2 * (Dm : ℚ)⁻¹) • q0, ?_⟩
      rw [hq0, hmZ, hmZpoly, mul_smul_comm, smul_mul_assoc, smul_smul]
      have : (Du : ℚ) ^ 2 * (Dm : ℚ)⁻¹ * (Dm : ℚ) = (Du : ℚ) ^ 2 := by field_simp [hDm0]
      rw [this]
    choose qQ hqQ using hq_ex
    obtain ⟨N, hN, hqZ_ex⟩ := exists_common_den_poly grid qQ
    have hq_pair : ∀ k ∈ grid, ∃ w : UPolyZ,
        Polynomial.map (Int.castRingHom ℚ) (evalUZ w) = (N : ℚ) • qQ k := by
      intro k hk
      obtain ⟨gZ, hgZ⟩ := hqZ_ex k hk
      obtain ⟨w, hw⟩ := exists_UPolyZ_of_poly gZ
      exact ⟨w, by rw [hw, hgZ]⟩
    let qTbl : List ((ℕ × ℕ) × UPolyZ) := grid.toList.map (fun k =>
      if hk : k ∈ grid then (k, Classical.choose (hq_pair k hk)) else (k, []))
    refine ⟨(e, Du, N, mZ, uTbl, qTbl), ?_⟩
    unfold checkRedCertB
    simp only [Bool.and_eq_true, decide_eq_true_eq, allList_eq_true, hasPosDegUZB_iff, exactDeg_eq]
    refine ⟨⟨⟨⟨⟨he0, heD⟩, hDu⟩, hN⟩, hmZ_deg⟩, ?_⟩
    intro i hi j hj
    rw [eqUZB_iff]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [evalUZ_scaleUZ, evalUZ_mulUZ, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    have hu_fun : (fun v : VDom =>
        ((Du : ℚ)⁻¹) • Polynomial.map (Int.castRingHom ℚ) (evalUZ (lookupU uTbl (fromVar v)))) = u :=
      funext hu_lookup
    have hdelta_eq := map_evalUZ_evalDeltaU l e ((polyQ l).totalDegree - e) i j Du hDu uTbl
    rw [hu_fun] at hdelta_eq
    rw [hdelta_eq]
    have hij_grid : (i, j) ∈ grid := Finset.mem_product.2 ⟨Finset.mem_range.2 (List.mem_range.1 hi),
      Finset.mem_range.2 (List.mem_range.1 hj)⟩
    have hlookupQ : lookupQ qTbl (i, j) = Classical.choose (hq_pair (i, j) hij_grid) := by
      have hnd := Finset.nodup_toList grid
      have hmem := Finset.mem_toList.2 hij_grid
      have hgen : ∀ (L : List (ℕ × ℕ)), L.Nodup → (∀ x ∈ L, x ∈ grid) → (i, j) ∈ L →
          lookupQ (L.map (fun x => if hx : x ∈ grid then (x, Classical.choose (hq_pair x hx)) else (x, []))) (i, j) =
            Classical.choose (hq_pair (i, j) hij_grid) := by
        intro L hnd' hsub hvm
        induction L with
        | nil => cases hvm
        | cons a r ih =>
          rw [List.map_cons, lookupQ_cons]
          have haG : a ∈ grid := hsub a (by simp)
          simp only [haG, dite_true]
          rcases List.mem_cons.1 hvm with rfl | hvr
          · simp
          · have hne : a ≠ (i, j) := fun h => (List.nodup_cons.1 hnd').1 (h ▸ hvr)
            simp [hne, ih (List.nodup_cons.1 hnd').2 (fun x hx => hsub x (List.mem_cons_of_mem a hx)) hvr]
      exact hgen grid.toList hnd (fun x hx => Finset.mem_toList.1 hx) hmem
    rw [hlookupQ, Classical.choose_spec (hq_pair (i, j) hij_grid), hqQ (i, j)]
    simp [Polynomial.smul_eq_C_mul]
    ring

-- ============================================================
-- 4. Unified Partrec absolute irreducibility decider
-- ============================================================

abbrev CertBox := Bool × AllUnitCert × RedCert

def checkAnyB (l : BivList) (n : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := CertBox) n) false
    (fun c => if c.1 = true then checkAllUnitsB l c.2.1 else checkRedCertB l c.2.2)

lemma prim_checkAnyB : Primrec₂ checkAnyB := by
  unfold checkAnyB
  have hdec : Primrec (fun p : BivList × ℕ => Encodable.decode (α := CertBox) p.2) :=
    Primrec.decode.comp snd
  have hcase : Primrec₂ (fun (p : BivList × ℕ) (c : CertBox) =>
      if c.1 = true then checkAllUnitsB p.1 c.2.1 else checkRedCertB p.1 c.2.2) :=
    (Primrec.ite (Primrec.eq.comp (fst.comp snd) (const true))
      (prim_checkAllUnitsB.comp (fst.comp fst) (fst.comp (snd.comp snd)))
      (prim_checkRedCertB.comp (fst.comp fst) (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.option_casesOn hdec (const false) hcase).to₂

def decodeIsLeft (n : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := CertBox) n) false (fun c => c.1)

lemma prim_decodeIsLeft : Primrec decodeIsLeft :=
  Primrec.option_casesOn Primrec.decode (const false) (fst.comp snd).to₂

def checkAnyBTotal (l : BivList) (n : ℕ) : Bool :=
  if exactDeg l = 0 then decide (n = 0) else checkAnyB l n

lemma prim_checkAnyBTotal : Primrec₂ checkAnyBTotal := by
  unfold checkAnyBTotal
  exact (Primrec.ite (Primrec.eq.comp (prim_exactDeg.comp fst) (const 0))
    (eqBoolP.comp snd (const 0))
    prim_checkAnyB).to₂

def decodeOutTotal (l : BivList) (n : ℕ) : Bool :=
  if exactDeg l = 0 then false else decodeIsLeft n

lemma prim_decodeOutTotal : Primrec₂ decodeOutTotal := by
  unfold decodeOutTotal
  exact (Primrec.ite (Primrec.eq.comp (prim_exactDeg.comp fst) (const 0))
    (const false)
    (prim_decodeIsLeft.comp snd)).to₂

def absIrredPart (l : BivList) : Part Bool :=
  (Nat.rfind (fun n => Part.some (checkAnyBTotal l n) : ℕ →. Bool)).map (decodeOutTotal l)

theorem partrec_absIrredPart : Partrec absIrredPart := by
  unfold absIrredPart
  have hr : Partrec (fun l : BivList => Nat.rfind (fun n => Part.some (checkAnyBTotal l n) : ℕ →. Bool)) :=
    Partrec.rfind prim_checkAnyBTotal.to_comp.partrec
  exact hr.map prim_decodeOutTotal.to_comp

theorem absIrredPart_spec (l : BivList) :
    ∃ b ∈ absIrredPart l,
      b = true ↔ Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (polyQ l)) := by
  classical
  let p : ℕ →. Bool := fun n => Part.some (checkAnyBTotal l n)
  by_cases hdeg0 : exactDeg l = 0
  · have hq0 : (polyQ l).totalDegree = 0 := by rw [← exactDeg_eq, hdeg0]
    have hdom : (Nat.rfind p).Dom := by
      rw [Nat.rfind_dom]
      exact ⟨0, by simp [p, checkAnyBTotal, hdeg0], fun _ => trivial⟩
    let n₀ := (Nat.rfind p).get hdom
    have hn₀_mem : n₀ ∈ Nat.rfind p := Part.get_mem hdom
    refine ⟨decodeOutTotal l n₀, Part.mem_map (decodeOutTotal l) hn₀_mem, ?_⟩
    simp only [decodeOutTotal, hdeg0, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hirr
    have hC := totalDegree_eq_zero_iff_eq_C.mp hq0
    have hmapC : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (polyQ l) =
        MvPolynomial.C (algebraMap ℚ (AlgebraicClosure ℚ) ((polyQ l).coeff 0)) := by
      conv_lhs => rw [hC]
      rw [MvPolynomial.map_C]
    rw [hmapC] at hirr
    by_cases hc : algebraMap ℚ (AlgebraicClosure ℚ) ((polyQ l).coeff 0) = 0
    · rw [hc, map_zero] at hirr
      exact hirr.ne_zero rfl
    · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  · have hdeg : 0 < (polyQ l).totalDegree := by rw [← exactDeg_eq]; omega
    have hex : ∃ n : ℕ, checkAnyBTotal l n = true := by
      by_cases habs : Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (polyQ l))
      · obtain ⟨uc, huc⟩ := (checkAllUnitsB_iff hdeg).2 habs
        refine ⟨Encodable.encode ((true, uc, (0, 0, 0, [], [], [])) : CertBox), ?_⟩
        simp [checkAnyBTotal, hdeg0, checkAnyB, Encodable.encodek, huc]
      · obtain ⟨rc, hrc⟩ := (checkRedCertB_iff hdeg).2 habs
        refine ⟨Encodable.encode ((false, [], rc) : CertBox), ?_⟩
        simp [checkAnyBTotal, hdeg0, checkAnyB, Encodable.encodek, hrc]
    have hdom : (Nat.rfind p).Dom := by
      rw [Nat.rfind_dom]
      rcases hex with ⟨n, hn⟩
      exact ⟨n, by simp [p, hn], fun _ => trivial⟩
    let n₀ := (Nat.rfind p).get hdom
    have hn₀_mem : n₀ ∈ Nat.rfind p := Part.get_mem hdom
    have hcheck : checkAnyB l n₀ = true := by
      have h1 := (Nat.mem_rfind.1 hn₀_mem).1
      simpa [p, checkAnyBTotal, hdeg0] using h1
    refine ⟨decodeOutTotal l n₀, Part.mem_map (decodeOutTotal l) hn₀_mem, ?_⟩
    simp only [decodeOutTotal, hdeg0, ↓reduceIte]
    unfold checkAnyB at hcheck
    unfold decodeIsLeft
    cases hdec : Encodable.decode (α := CertBox) n₀ with
    | none => rw [hdec] at hcheck; simp at hcheck
    | some c =>
      rw [hdec] at hcheck
      rcases c with ⟨b, uc, rc⟩
      cases b with
      | true =>
        simp only [↓reduceIte] at hcheck
        simp only [true_iff]
        exact (checkAllUnitsB_iff hdeg).1 ⟨uc, hcheck⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
        simp only [Bool.false_eq_true, false_iff]
        exact (checkRedCertB_iff hdeg).1 ⟨rc, hcheck⟩

end Conjectures.CenterManuscripts.PlaneAbsoluteAux
