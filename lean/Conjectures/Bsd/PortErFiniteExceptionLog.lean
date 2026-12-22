import Mathlib

namespace PortErFiniteExceptionLogProof

lemma analyticAt_finset_prod {α : Type*} (S : Finset α) (f : α → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ a ∈ S, AnalyticAt ℂ (f a) z₀) :
    AnalyticAt ℂ (fun z => ∏ a ∈ S, f a z) z₀ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z₀)
  | @insert a s ha ih =>
    have hfa : AnalyticAt ℂ (f a) z₀ := hf a (Finset.mem_insert_self a s)
    have hfs : AnalyticAt ℂ (fun z => ∏ b ∈ s, f b z) z₀ :=
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hmul : AnalyticAt ℂ (fun z => f a z * ∏ b ∈ s, f b z) z₀ := hfa.mul hfs
    have heq : (fun z => ∏ b ∈ insert a s, f b z) =
        (fun z => f a z * ∏ b ∈ s, f b z) := by
      funext z
      exact Finset.prod_insert ha
    rw [heq]
    exact hmul

lemma differentiable_eval₂_int {P : Polynomial ℤ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun s => P.eval₂ (Int.castRingHom ℂ) (f s)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun s => (p + q).eval₂ (Int.castRingHom ℂ) (f s)) =
        (fun s => p.eval₂ (Int.castRingHom ℂ) (f s) + q.eval₂ (Int.castRingHom ℂ) (f s)) := by
      funext s
      exact Polynomial.eval₂_add (Int.castRingHom ℂ) (f s)
    rw [heq]
    exact hp.add hq
  | monomial n c =>
    have heq : (fun s => (Polynomial.monomial n c).eval₂ (Int.castRingHom ℂ) (f s)) =
        (fun s => (c : ℂ) * (f s) ^ n) := by
      funext s
      simp [Polynomial.eval₂_monomial]
    rw [heq]
    exact (differentiable_const (c : ℂ)).mul (hf.pow n)

lemma localPoly_eval_one_ne_zero (E : WeierstrassCurve ℚ) (p : Nat.Primes) :
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
    poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-(1 : ℂ))) ≠ 0 := by
  have _instFact : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  have hp_prime : Nat.Prime (p : ℕ) := p.property
  have hp_pos : 0 < (p : ℕ) := hp_prime.pos
  have hp_gt1 : 1 < (p : ℕ) := hp_prime.one_lt
  have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rw [Complex.cpow_neg_one]
  dsimp [WeierstrassCurve.localPolynomial]
  set W' := (E.baseChange (Padic (p : ℕ))).minimal (PadicInt (p : ℕ))
  have _instNeZero : NeZero (p : ℕ) := ⟨hp_prime.ne_zero⟩
  have hq_nat : Nat.card (IsLocalRing.ResidueField (PadicInt (p : ℕ))) = (p : ℕ) :=
    (Nat.card_congr (PadicInt.residueField (p := (p : ℕ))).toEquiv).trans (Nat.card_zmod (p : ℕ))
  have hFinRes : Finite (IsLocalRing.ResidueField (PadicInt (p : ℕ))) :=
    Finite.of_equiv (ZMod (p : ℕ)) (PadicInt.residueField (p := (p : ℕ))).symm.toEquiv
  let Pt := (W'.reduction (PadicInt (p : ℕ))).toAffine.Point
  have hFinOpt :
      Finite (Option { xy : IsLocalRing.ResidueField (PadicInt (p : ℕ)) ×
        IsLocalRing.ResidueField (PadicInt (p : ℕ)) //
          (W'.reduction (PadicInt (p : ℕ))).toAffine.Nonsingular xy.1 xy.2 }) :=
    inferInstance
  have hFinWZ :
      Finite (WithZero { xy : IsLocalRing.ResidueField (PadicInt (p : ℕ)) ×
        IsLocalRing.ResidueField (PadicInt (p : ℕ)) //
          (W'.reduction (PadicInt (p : ℕ))).toAffine.Nonsingular xy.1 xy.2 }) :=
    hFinOpt
  have hFinPt : Finite Pt :=
    Finite.of_equiv _ ((W'.reduction (PadicInt (p : ℕ))).toAffine.nonsingularPointEquiv).symm
  have hNePt : Nonempty Pt := ⟨.zero⟩
  have hNp_pos : 0 < Nat.card Pt := Nat.card_pos
  split_ifs with hgood hsplit hmult
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_X_pow,
      Int.coe_castRingHom]
    rw [hq_nat]
    push_cast
    intro h0
    have hmul : (((p : ℕ) : ℂ) ^ 2) *
        (1 - (((p : ℕ) : ℂ) + 1 - (Nat.card Pt : ℂ)) * (((p : ℕ) : ℂ))⁻¹ +
          ((p : ℕ) : ℂ) * ((((p : ℕ) : ℂ))⁻¹) ^ 2) = 0 := by
      rw [h0, mul_zero]
    have hsimp : (((p : ℕ) : ℂ) ^ 2) *
        (1 - (((p : ℕ) : ℂ) + 1 - (Nat.card Pt : ℂ)) * (((p : ℕ) : ℂ))⁻¹ +
          ((p : ℕ) : ℂ) * ((((p : ℕ) : ℂ))⁻¹) ^ 2) =
        ((p : ℕ) : ℂ) * (Nat.card Pt : ℂ) := by
      field_simp [hp_ne]
      ring
    rw [hsimp] at hmul
    have hpt_ne : (Nat.card Pt : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNp_pos)
    exact mul_ne_zero hp_ne hpt_ne hmul
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
    intro h0
    have hmul : ((p : ℕ) : ℂ) * (1 - (((p : ℕ) : ℂ))⁻¹) = 0 := by
      rw [h0, mul_zero]
    have hsimp : ((p : ℕ) : ℂ) * (1 - (((p : ℕ) : ℂ))⁻¹) = ((p : ℕ) : ℂ) - 1 := by
      field_simp [hp_ne]
    rw [hsimp] at hmul
    have hp1 : ((p : ℕ) : ℂ) = 1 := sub_eq_zero.mp hmul
    have hp1_nat : (p : ℕ) = 1 := by exact_mod_cast hp1
    omega
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
    intro h0
    have hmul : ((p : ℕ) : ℂ) * (1 + (((p : ℕ) : ℂ))⁻¹) = 0 := by
      rw [h0, mul_zero]
    have hsimp : ((p : ℕ) : ℂ) * (1 + (((p : ℕ) : ℂ))⁻¹) = ((p : ℕ) : ℂ) + 1 := by
      field_simp [hp_ne]
    rw [hsimp] at hmul
    have hp_cast : (((p : ℕ) + 1 : ℕ) : ℂ) = 0 := by simpa using hmul
    have hp_nat : (p : ℕ) + 1 = 0 := Nat.cast_eq_zero.mp hp_cast
    omega
  · simp only [Polynomial.eval₂_one]
    exact one_ne_zero

lemma localFactor_analytic_and_ne_zero (E : WeierstrassCurve ℚ) (p : Nat.Primes) :
    let lf_p := fun s : ℂ =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    AnalyticAt ℂ lf_p 1 ∧ lf_p 1 ≠ 0 := by
  intro lf_p
  have _instFact : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  let g : ℂ → ℂ := fun s => poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s))
  have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hcpow_diff : Differentiable ℂ (fun s : ℂ => ((p : ℕ) : ℂ) ^ (-s)) := by
    have heq : (fun s : ℂ => ((p : ℕ) : ℂ) ^ (-s)) =
        (fun s : ℂ => Complex.exp (Complex.log ((p : ℕ) : ℂ) * (-s))) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero hp_ne]
    rw [heq]
    exact Differentiable.cexp ((differentiable_const _).mul differentiable_id.neg)
  have hg_diff : Differentiable ℂ g := differentiable_eval₂_int hcpow_diff
  have hg_ana : AnalyticAt ℂ g 1 := hg_diff.analyticAt 1
  have hg_ne : g 1 ≠ 0 := localPoly_eval_one_ne_zero E p
  exact ⟨hg_ana.inv hg_ne, inv_ne_zero hg_ne⟩

end PortErFiniteExceptionLogProof

theorem Conjectures.Bsd.PortErFiniteExceptionLog : (by
  classical
  exact
    let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    ∀ (E : WeierstrassCurve ℚ) (S : Finset Nat.Primes),
     let L := fun s : ℂ => ∏ p ∈ S, lf E s p
     Filter.Tendsto (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) := by
  intro lf IsL Euler E S L
  have hL_ana : AnalyticAt ℂ L 1 := by
    dsimp [L]
    refine PortErFiniteExceptionLogProof.analyticAt_finset_prod S (fun p s => lf E s p) 1 ?_
    intro p _
    exact (PortErFiniteExceptionLogProof.localFactor_analytic_and_ne_zero E p).1
  have hL_ne : L 1 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ =>
      (PortErFiniteExceptionLogProof.localFactor_analytic_and_ne_zero E p).2
  have hquot_cont : ContinuousAt (fun s : ℂ => deriv L s / L s) 1 :=
    hL_ana.deriv.continuousAt.div hL_ana.continuousAt hL_ne
  have hemb_cont : ContinuousAt (fun x : ℝ => (1 : ℂ) + (x : ℂ)) 0 :=
    continuousAt_const.add Complex.continuous_ofReal.continuousAt
  have hcomp_cont : ContinuousAt (fun x : ℝ => deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))) 0 :=
    ContinuousAt.comp (g := fun s : ℂ => deriv L s / L s)
      (f := fun x : ℝ => (1 : ℂ) + (x : ℂ)) (by simpa using hquot_cont) hemb_cont
  have hre_cont : ContinuousAt (fun x : ℝ => (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) 0 :=
    Complex.continuous_re.continuousAt.comp hcomp_cont
  have hmul_cont :
      ContinuousAt (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) 0 :=
    continuousAt_id.mul hre_cont
  have htend0 :
      Filter.Tendsto (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re)
        (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
    simpa using hmul_cont.tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds htend0
