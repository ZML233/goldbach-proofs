import Mathlib
import Conjectures.CenterManuscripts.HilbertSingularDecision.Part1
import Conjectures.CenterManuscripts.HilbertSingularDecision.Part2

namespace HilbertSingularDecisionAux

/-! ### Section 7: Conjugate singularity lemma (reused from HilbertConjugateSingularity) -/

private lemma conjugate_singularity (p : MvPolynomial (Fin 2) ℚ) (hp : Irreducible p)
    (hP_not_irred : ¬ Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) p))
    (u : Fin 2 → ℚ) (hu : MvPolynomial.eval u p = 0) (i : Fin 2) :
    MvPolynomial.eval u (MvPolynomial.pderiv i p) = 0 := by
  classical
  have hι : Function.Injective (algebraMap ℚ (AlgebraicClosure ℚ)) :=
    RingHom.injective (algebraMap ℚ (AlgebraicClosure ℚ))
  have totalDegree_map_eq : ∀ g : MvPolynomial (Fin 2) ℚ,
      (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) g).totalDegree = g.totalDegree := by
    intro g
    unfold MvPolynomial.totalDegree
    congr 1; ext m
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  set P : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) :=
    MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) p
  set uK : Fin 2 → AlgebraicClosure ℚ := (algebraMap ℚ (AlgebraicClosure ℚ)) ∘ u
  have hp0 : p ≠ 0 := hp.ne_zero
  have hP0 : P ≠ 0 := by
    intro h0
    apply hp0
    ext m
    apply hι
    have := congrArg (fun f => f.coeff m) h0
    simpa [P, MvPolynomial.coeff_map] using this
  have hP_deg : P.totalDegree = p.totalDegree := totalDegree_map_eq p
  have hp_deg_pos : 0 < p.totalDegree :=
    Nat.pos_of_ne_zero fun h0 => hp.not_isUnit ((isUnit_iff_deg_zero_field hp0).mpr h0)
  have hP_deg_pos : 0 < P.totalDegree := hP_deg ▸ hp_deg_pos
  have huK : MvPolynomial.eval uK P = 0 := by
    have h := MvPolynomial.map_eval (algebraMap ℚ (AlgebraicClosure ℚ)) u p
    rw [hu, map_zero] at h
    exact h.symm
  have hex : ∃ d : ℕ, ∃ q : MvPolynomial (Fin 2) (AlgebraicClosure ℚ),
      q ∣ P ∧ q ≠ 0 ∧ 0 < q.totalDegree ∧ MvPolynomial.eval uK q = 0 ∧ q.totalDegree = d :=
    ⟨P.totalDegree, P, dvd_rfl, hP0, hP_deg_pos, huK, rfl⟩
  obtain ⟨q, hq_dvd, hq0, hq_deg_pos, hq_eval, hq_deg_min⟩ := Nat.find_spec hex
  have hq_min : ∀ q' : MvPolynomial (Fin 2) (AlgebraicClosure ℚ),
      q' ∣ P → q' ≠ 0 → 0 < q'.totalDegree → MvPolynomial.eval uK q' = 0 →
      q.totalDegree ≤ q'.totalDegree := by
    intro q' h1 h2 h3 h4
    rw [hq_deg_min]
    exact Nat.find_min' hex ⟨q', h1, h2, h3, h4, rfl⟩
  have hq_not_unit : ¬ IsUnit q := by
    rw [isUnit_iff_deg_zero_field hq0]
    exact Nat.ne_of_gt hq_deg_pos
  have hq_irred : Irreducible q := by
    refine ⟨hq_not_unit, ?_⟩
    intro a b hab
    by_contra h
    push Not at h
    obtain ⟨ha_nu, hb_nu⟩ := h
    have ha0 : a ≠ 0 := fun ha => hq0 (by rw [hab, ha, zero_mul])
    have hb0 : b ≠ 0 := fun hb => hq0 (by rw [hab, hb, mul_zero])
    have ha_pos : 0 < a.totalDegree :=
      Nat.pos_of_ne_zero fun h0 => ha_nu ((isUnit_iff_deg_zero_field ha0).mpr h0)
    have hb_pos : 0 < b.totalDegree :=
      Nat.pos_of_ne_zero fun h0 => hb_nu ((isUnit_iff_deg_zero_field hb0).mpr h0)
    have hdeg_add : q.totalDegree = a.totalDegree + b.totalDegree := by
      rw [hab, MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0]
    have hab_eval : MvPolynomial.eval uK a * MvPolynomial.eval uK b = 0 := by
      rw [← map_mul, ← hab, hq_eval]
    rcases mul_eq_zero.mp hab_eval with ha_ev | hb_ev
    · have hle := hq_min a (dvd_trans ⟨b, hab⟩ hq_dvd) ha0 ha_pos ha_ev; omega
    · have hle := hq_min b (dvd_trans ⟨a, by rw [hab, mul_comm]⟩ hq_dvd) hb0 hb_pos hb_ev; omega
  obtain ⟨r, hP_eq⟩ := hq_dvd
  have hr0 : r ≠ 0 := fun hr => hP0 (by rw [hP_eq, hr, mul_zero])
  have hr_not_unit : ¬ IsUnit r := by
    intro hr_u
    apply hP_not_irred
    have hassoc : Associated q P := by
      rw [hP_eq]
      exact associated_mul_unit_right q r hr_u
    exact hassoc.irreducible_iff.mp hq_irred
  have hr_deg_pos : 0 < r.totalDegree :=
    Nat.pos_of_ne_zero fun h0 => hr_not_unit ((isUnit_iff_deg_zero_field hr0).mpr h0)
  have hq_deg_lt : q.totalDegree < P.totalDegree := by
    have hadd : P.totalDegree = q.totalDegree + r.totalDegree := by
      rw [hP_eq, MvPolynomial.totalDegree_mul_of_isDomain hq0 hr0]
    omega
  have hr_eval : MvPolynomial.eval uK r = 0 := by
    by_contra hr_ne
    have h_exists_sigma :
        ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          ¬ Associated (MvPolynomial.map σ.toRingHom q) q := by
      by_contra h_all
      push Not at h_all
      have hsupp : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
      obtain ⟨m₀, hm₀⟩ := hsupp
      let c₀ : AlgebraicClosure ℚ := q.coeff m₀
      have hc₀ : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
      let q₁ : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) := MvPolynomial.C c₀⁻¹ * q
      let r₁ : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) := MvPolynomial.C c₀ * r
      have hq₁_coeff : q₁.coeff m₀ = 1 := by
        simp [q₁, c₀, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc₀]
      have hq₁_deg : q₁.totalDegree = q.totalDegree := by
        have hC0 : (MvPolynomial.C c₀⁻¹ : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) ≠ 0 := by
          simp [inv_ne_zero hc₀]
        rw [MvPolynomial.totalDegree_mul_of_isDomain hC0 hq0, MvPolynomial.totalDegree_C, zero_add]
      have hP_eq₁ : P = q₁ * r₁ := by
        calc P = q * r := hP_eq
          _ = (MvPolynomial.C c₀⁻¹ * MvPolynomial.C c₀) * (q * r) := by
            rw [← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
          _ = q₁ * r₁ := by ring
      have hq₁_fix : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          MvPolynomial.map σ.toRingHom q₁ = q₁ := by
        intro σ
        have hC_unit : IsUnit (MvPolynomial.C c₀⁻¹ : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) :=
          (isUnit_iff_ne_zero.mpr (inv_ne_zero hc₀)).map MvPolynomial.C
        have hassoc_q₁_q : Associated q₁ q := by
          simpa [q₁, mul_comm] using
            (associated_mul_unit_right q (MvPolynomial.C c₀⁻¹) hC_unit).symm
        have hassoc_map : Associated (MvPolynomial.map σ.toRingHom q₁)
            (MvPolynomial.map σ.toRingHom q) :=
          hassoc_q₁_q.map (MvPolynomial.map σ.toRingHom)
        have hassoc_q₁ : Associated (MvPolynomial.map σ.toRingHom q₁) q₁ :=
          (hassoc_map.trans (h_all σ)).trans hassoc_q₁_q.symm
        obtain ⟨w, hw⟩ := hassoc_q₁
        have hw_C : (w : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) =
            MvPolynomial.C ((w : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)).coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            ((isUnit_iff_deg_zero_field w.ne_zero).mp w.isUnit)
        let a : AlgebraicClosure ℚ := (w : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)).coeff 0
        have hw' : MvPolynomial.map σ.toRingHom q₁ * MvPolynomial.C a = q₁ := by
          rw [← hw_C]
          exact hw
        have ha : a = 1 := by
          have hc := congrArg (fun f => f.coeff m₀) hw'
          rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hq₁_coeff, map_one,
            mul_one] at hc
          exact hc
        simpa [ha] using hw'
      have hcoeff_range : ∀ m : Fin 2 →₀ ℕ,
          q₁.coeff m ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
        intro m
        rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
        intro σ
        have h := congrArg (fun f => f.coeff m) (hq₁_fix σ)
        simpa [MvPolynomial.coeff_map] using h
      let f : (Fin 2 →₀ ℕ) → ℚ := fun m => (hcoeff_range m).choose
      have hf : ∀ m, algebraMap ℚ (AlgebraicClosure ℚ) (f m) = q₁.coeff m :=
        fun m => (hcoeff_range m).choose_spec
      let q₀ : MvPolynomial (Fin 2) ℚ :=
        ∑ m ∈ q₁.support, MvPolynomial.monomial m (f m)
      have hq₀_map : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) q₀ = q₁ := by
        ext m
        rw [MvPolynomial.coeff_map]
        simp only [q₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
        split_ifs with hm
        · exact hf m
        · rw [map_zero]
          exact (MvPolynomial.notMem_support_iff.mp hm).symm
      have hker : LinearMap.ker (Algebra.linearMap ℚ (AlgebraicClosure ℚ)) = ⊥ :=
        LinearMap.ker_eq_bot.mpr hι
      obtain ⟨π, hπ⟩ :=
        LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ (AlgebraicClosure ℚ)) hker
      have hπ_ι : ∀ a : ℚ, π (algebraMap ℚ (AlgebraicClosure ℚ) a) = a := fun a => by
        have := congrArg (fun g => g a) hπ
        simpa [Algebra.linearMap_apply] using this
      let r₀ : MvPolynomial (Fin 2) ℚ :=
        ∑ m ∈ r₁.support, MvPolynomial.monomial m (π (r₁.coeff m))
      have hr₀_coeff : ∀ m, r₀.coeff m = π (r₁.coeff m) := by
        intro m
        simp only [r₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
        split_ifs with hm
        · rfl
        · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
      have hp_eq : p = q₀ * r₀ := by
        ext m
        have h1 : p.coeff m = π (P.coeff m) := by
          rw [← hπ_ι (p.coeff m)]
          simp [P, MvPolynomial.coeff_map]
        rw [h1, hP_eq₁, ← hq₀_map, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [MvPolynomial.coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, hr₀_coeff]
      have hq₀0 : q₀ ≠ 0 := fun h0 => hp0 (by rw [hp_eq, h0, zero_mul])
      have hr₀0 : r₀ ≠ 0 := fun h0 => hp0 (by rw [hp_eq, h0, mul_zero])
      have hq₀_deg : q₀.totalDegree = q.totalDegree := by
        rw [← totalDegree_map_eq q₀, hq₀_map, hq₁_deg]
      have hq₀_nu : ¬ IsUnit q₀ := by
        rw [isUnit_iff_deg_zero_field hq₀0, hq₀_deg]
        exact Nat.ne_of_gt hq_deg_pos
      have hr₀_nu : ¬ IsUnit r₀ := by
        rw [isUnit_iff_deg_zero_field hr₀0]
        have hdeg_add : p.totalDegree = q₀.totalDegree + r₀.totalDegree := by
          rw [hp_eq, MvPolynomial.totalDegree_mul_of_isDomain hq₀0 hr₀0]
        omega
      rcases hp.isUnit_or_isUnit hp_eq with h | h
      · exact hq₀_nu h
      · exact hr₀_nu h
    obtain ⟨σ, hσ⟩ := h_exists_sigma
    let qσ : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) := MvPolynomial.map σ.toRingHom q
    have hP_fix : MvPolynomial.map σ.toRingHom P = P := by
      have hcomp : σ.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
          algebraMap ℚ (AlgebraicClosure ℚ) := by
        ext a
        exact σ.commutes a
      dsimp only [P]
      rw [MvPolynomial.map_map, hcomp]
    have hqσ_dvd_P : qσ ∣ P := by
      rw [← hP_fix]
      exact map_dvd (MvPolynomial.map σ.toRingHom) ⟨r, hP_eq⟩
    have hqσ_irred : Irreducible qσ := by
      have hinv : ∀ f : MvPolynomial (Fin 2) (AlgebraicClosure ℚ),
          MvPolynomial.map σ.symm.toRingHom (MvPolynomial.map σ.toRingHom f) = f := by
        intro f
        rw [MvPolynomial.map_map]
        have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id _ := by
          ext x
          exact σ.symm_apply_apply x
        rw [hcomp, MvPolynomial.map_id]
      have hinv' : ∀ f : MvPolynomial (Fin 2) (AlgebraicClosure ℚ),
          MvPolynomial.map σ.toRingHom (MvPolynomial.map σ.symm.toRingHom f) = f := by
        intro f
        rw [MvPolynomial.map_map]
        have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id _ := by
          ext x
          exact σ.apply_symm_apply x
        rw [hcomp, MvPolynomial.map_id]
      refine ⟨fun hu => hq_irred.not_isUnit ?_, fun a b hab => ?_⟩
      · have h1 := hu.map (MvPolynomial.map σ.symm.toRingHom)
        rw [hinv q] at h1
        exact h1
      · have hab' : q = MvPolynomial.map σ.symm.toRingHom a * MvPolynomial.map σ.symm.toRingHom b := by
          calc q = MvPolynomial.map σ.symm.toRingHom qσ := (hinv q).symm
            _ = MvPolynomial.map σ.symm.toRingHom (a * b) := by rw [hab]
            _ = MvPolynomial.map σ.symm.toRingHom a * MvPolynomial.map σ.symm.toRingHom b :=
              map_mul _ _ _
        rcases hq_irred.isUnit_or_isUnit hab' with ha | hb
        · left
          have h1 := ha.map (MvPolynomial.map σ.toRingHom)
          rw [hinv' a] at h1
          exact h1
        · right
          have h1 := hb.map (MvPolynomial.map σ.toRingHom)
          rw [hinv' b] at h1
          exact h1
    have hqσ_prime : Prime qσ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqσ_irred
    have hqσ_dvd_qr : qσ ∣ q * r := hP_eq ▸ hqσ_dvd_P
    rcases hqσ_prime.dvd_or_dvd hqσ_dvd_qr with h_dvd_q | h_dvd_r
    · obtain ⟨w, hw⟩ := h_dvd_q
      rcases hq_irred.isUnit_or_isUnit hw with hqσ_u | hw_u
      · exact hqσ_irred.not_isUnit hqσ_u
      · have hassoc : Associated qσ q := by
          have h := associated_mul_unit_right qσ w hw_u
          rw [← hw] at h
          exact h
        exact hσ hassoc
    · have hqσ_eval : MvPolynomial.eval uK qσ = 0 := by
        have hcomp : (σ.toRingHom : AlgebraicClosure ℚ → AlgebraicClosure ℚ) ∘ uK = uK := by
          ext j
          exact σ.commutes (u j)
        have h := MvPolynomial.map_eval σ.toRingHom uK q
        rw [hq_eval, map_zero, hcomp] at h
        exact h.symm
      obtain ⟨s, hs⟩ := h_dvd_r
      apply hr_ne
      rw [hs, map_mul, hqσ_eval, zero_mul]
  have hderiv_P : MvPolynomial.eval uK (MvPolynomial.pderiv i P) = 0 := by
    rw [hP_eq, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hq_eval, hr_eval, mul_zero,
      zero_mul, add_zero]
  apply hι
  rw [map_zero]
  have h1 := MvPolynomial.map_eval (algebraMap ℚ (AlgebraicClosure ℚ)) u (MvPolynomial.pderiv i p)
  rw [h1, ← MvPolynomial.pderiv_map]
  exact hderiv_P

/-! ### Section 8: Combined `Partrec` search procedure -/

private abbrev FullWitness := (Bool × (RedWitness × IrredWitness)) × SingWitness

local instance : Primcodable SingWitness := inferInstance
local instance : Primcodable RedWitness := inferInstance
local instance : Primcodable FullWitness := inferInstance

private noncomputable def checkWitness (l : List (ℤ × ℕ × ℕ)) (w : FullWitness) :
    Option (Bool × List (ℚ × ℚ)) := by
  classical
  exact if checkSing l w.2 ∧ (if w.1.1 = true then checkIrredCert l w.1.2.2 else checkRed l w.1.2.1)
    then some (w.1.1, findSingInBox l (singBoxBound l w.2))
    else none

private noncomputable def searchStep (l : List (ℤ × ℕ × ℕ)) (n : ℕ) :
    Option (Bool × List (ℚ × ℚ)) :=
  (Encodable.decode (α := FullWitness) n).bind (checkWitness l)

private noncomputable def decideSingular (l : List (ℤ × ℕ × ℕ)) : Part (Bool × List (ℚ × ℚ)) :=
  Nat.rfindOpt (searchStep l)

private lemma primrec_checkWitness : Primrec₂ checkWitness := by
  classical
  have hcond : PrimrecRel (fun (l : List (ℤ × ℕ × ℕ)) (w : FullWitness) =>
      checkSing l w.2 ∧ (if w.1.1 = true then checkIrredCert l w.1.2.2 else checkRed l w.1.2.1)) := by
    refine PrimrecPred.and
      (primrec_checkSing.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) ?_
    have hite : Primrec (fun x : List (ℤ × ℕ × ℕ) × FullWitness =>
        if x.2.1.1 = true then decide (checkIrredCert x.1 x.2.1.2.2)
        else decide (checkRed x.1 x.2.1.2.1)) :=
      Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
        ((primrec_checkIrredCert.comp Primrec.fst
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).decide)
        ((primrec_checkRed.comp Primrec.fst
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).decide)
    have hpred : PrimrecPred (fun x : List (ℤ × ℕ × ℕ) × FullWitness =>
        (if x.2.1.1 = true then decide (checkIrredCert x.1 x.2.1.2.2)
         else decide (checkRed x.1 x.2.1.2.1)) = true) :=
      Primrec.eq.comp hite (Primrec.const true)
    refine hpred.of_eq fun x => ?_
    split_ifs <;> simp
  exact Primrec.ite hcond
    (Primrec.option_some.comp
      (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (primrec_findSingInBox.comp Primrec.fst
          (primrec_singBoxBound.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))))
    (Primrec.const Option.none)

private lemma partrec_decideSingular : Partrec decideSingular := by
  have hstep : Primrec₂ searchStep :=
    Primrec.option_bind
      (Primrec.decode.comp Primrec.snd)
      (primrec_checkWitness.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Partrec.rfindOpt hstep.to_comp

end HilbertSingularDecisionAux

theorem Conjectures.CenterManuscripts.HilbertSingularDecision : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; ∃ b : List (ℤ × ℕ × ℕ) →. (Bool × List (ℚ × ℚ)), Partrec b ∧ ∀ l, Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (poly l)) → (∃ v ∈ b l, (v.1 = true ↔ Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l))) ∧ v.2.Nodup ∧ (∀ u, u ∈ v.2 ↔ u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0) ∧ (v.1 = false → ∀ u ∈ Z l, u ∈ v.2))) := by
  classical
  intro _poly _Z
  refine ⟨HilbertSingularDecisionAux.decideSingular,
    HilbertSingularDecisionAux.partrec_decideSingular, ?_⟩
  intro l hpQ
  -- Construct an accepting witness to prove termination
  obtain ⟨w_sing, hw_sing⟩ := HilbertSingularDecisionAux.checkSing_complete hpQ
  have hex_dom : (HilbertSingularDecisionAux.decideSingular l).Dom := by
    rw [HilbertSingularDecisionAux.decideSingular, Nat.rfindOpt_dom]
    by_cases hP_irred :
        Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ))
          (HilbertSingularDecisionAux.poly l))
    · obtain ⟨w_irred, hw_irred⟩ := HilbertSingularDecisionAux.checkIrredCert_complete hpQ hP_irred
      let defaultRed : HilbertSingularDecisionAux.RedWitness :=
        (((([], []), ([], [])), 0), ((((0, 0), ([], [])), 0), (((0, 0), ([], [])), 0)))
      let w : HilbertSingularDecisionAux.FullWitness := ((true, (defaultRed, w_irred)), w_sing)
      refine ⟨Encodable.encode w,
        (true, HilbertSingularDecisionAux.findSingInBox l
          (HilbertSingularDecisionAux.singBoxBound l w_sing)), ?_⟩
      simp only [HilbertSingularDecisionAux.searchStep, Encodable.encodek, Option.bind_some,
        HilbertSingularDecisionAux.checkWitness, w, hw_sing, hw_irred, ↓reduceIte, and_self,
        Option.mem_def]
    · obtain ⟨w_red, hw_red⟩ := HilbertSingularDecisionAux.checkRed_complete hpQ hP_irred
      let w : HilbertSingularDecisionAux.FullWitness := ((false, (w_red, [])), w_sing)
      refine ⟨Encodable.encode w,
        (false, HilbertSingularDecisionAux.findSingInBox l
          (HilbertSingularDecisionAux.singBoxBound l w_sing)), ?_⟩
      simp only [HilbertSingularDecisionAux.searchStep, Encodable.encodek, Option.bind_some,
        HilbertSingularDecisionAux.checkWitness, w, hw_sing, hw_red, Bool.false_eq_true,
        ↓reduceIte, and_self, Option.mem_def]
  set v := (HilbertSingularDecisionAux.decideSingular l).get hex_dom
  have hv_mem : v ∈ HilbertSingularDecisionAux.decideSingular l := Part.get_mem hex_dom
  obtain ⟨n₀, hn₀⟩ := Nat.rfindOpt_spec hv_mem
  simp only [HilbertSingularDecisionAux.searchStep, Option.mem_def] at hn₀
  cases hdec : Encodable.decode (α := HilbertSingularDecisionAux.FullWitness) n₀ with
  | none => simp [hdec] at hn₀
  | some w =>
    rw [hdec, Option.bind_some] at hn₀
    unfold HilbertSingularDecisionAux.checkWitness at hn₀
    by_cases hok : HilbertSingularDecisionAux.checkSing l w.2 ∧
        (if w.1.1 = true then HilbertSingularDecisionAux.checkIrredCert l w.1.2.2
         else HilbertSingularDecisionAux.checkRed l w.1.2.1)
    · simp only [hok, ↓reduceIte] at hn₀
      obtain ⟨hw_sing', hw_irred'⟩ := hok
      injection hn₀ with hv_eq
      have hirr_iff :
          w.1.1 = true ↔
            Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ))
              (HilbertSingularDecisionAux.poly l)) := by
        cases hb : w.1.1
        · rw [hb] at hw_irred'
          simp only [Bool.false_eq_true, ↓reduceIte] at hw_irred'
          simp [HilbertSingularDecisionAux.checkRed_sound hw_irred']
        · rw [hb] at hw_irred'
          simp only [↓reduceIte] at hw_irred'
          simp [HilbertSingularDecisionAux.checkIrredCert_sound hw_irred']
      have hsing_iff : ∀ u : ℚ × ℚ,
          u ∈ HilbertSingularDecisionAux.findSingInBox l
            (HilbertSingularDecisionAux.singBoxBound l w.2) ↔
          MvPolynomial.aeval ![u.1, u.2] (HilbertSingularDecisionAux.poly l) = 0 ∧
          ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2]
            (MvPolynomial.pderiv i (HilbertSingularDecisionAux.poly l)) = 0 := by
        intro u
        rw [HilbertSingularDecisionAux.mem_findSingInBox]
        exact ⟨fun h => h.2, fun ⟨h0, hd⟩ =>
          ⟨HilbertSingularDecisionAux.checkSing_sound hw_sing' h0 hd, h0, hd⟩⟩
      refine ⟨(w.1.1, HilbertSingularDecisionAux.findSingInBox l
          (HilbertSingularDecisionAux.singBoxBound l w.2)), hv_eq.symm ▸ hv_mem, ?_, ?_, ?_, ?_⟩
      · exact hirr_iff
      · exact HilbertSingularDecisionAux.nodup_findSingInBox l _
      · exact hsing_iff
      · intro hfalse u hu
        dsimp only at hfalse
        have hP_not_irred :
            ¬ Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
                (MvPolynomial.map (Int.castRingHom ℚ) (HilbertSingularDecisionAux.poly l))) := by
          rw [MvPolynomial.map_map]
          have hcomp : (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
              Int.castRingHom (AlgebraicClosure ℚ) := by
            ext; simp
          rw [hcomp, ← hirr_iff, hfalse]
          decide
        have hu_eval : MvPolynomial.eval ![u.1, u.2]
            (MvPolynomial.map (Int.castRingHom ℚ) (HilbertSingularDecisionAux.poly l)) = 0 := by
          rw [MvPolynomial.eval_map]
          exact hu
        rw [hsing_iff]
        refine ⟨hu, fun i => ?_⟩
        have hder := HilbertSingularDecisionAux.conjugate_singularity
          (MvPolynomial.map (Int.castRingHom ℚ) (HilbertSingularDecisionAux.poly l))
          hpQ hP_not_irred ![u.1, u.2] hu_eval i
        rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map] at hder
        exact hder
    · simp only [hok, ↓reduceIte] at hn₀
      simp at hn₀
