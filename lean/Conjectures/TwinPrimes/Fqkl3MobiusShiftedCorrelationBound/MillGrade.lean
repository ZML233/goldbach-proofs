import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillProject
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixMap

/- Adapted from PrimeGap186Kloosterman2Correlation, JGrade, SixGrade and BirchBound.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
open Dwork.Birch.Split

variable {p : ℕ} [Fact p.Prime] (r s : ℕ)
    {m : ℕ → Matrix I9 I9 (TateDisk p (millC p r))} {Z : Matrix I9 I9 ℂ_[p]}
    {A : Matrix I9 I9 (TateDisk p (millC p r))}

private theorem continuous_zero_eval (r : PosReal) :
    Continuous (TateDisk.evalZero (p := p) (r := r)) :=
  (TateDisk.evalZero.toLinearMap.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact TateDisk.norm_eval_le 0 (by simp [r.2.le]) x)).continuous

private def jfrob (p : ℕ) [Fact p.Prime] (r : ℕ) : TateDisk p (millB p r) →ₐ[ℂ_[p]] TateDisk p (millC p r) :=
  TateDisk.frob (r := millC p r) p (Fact.out : p.Prime).pos

private theorem jfrob_zero (x : TateDisk p (millB p r)) :
    TateDisk.evalZero (jfrob p r x) = TateDisk.evalZero x := by
  let y : TateDisk p (PosReal.pow (millC p r) p) := x
  rw [TateDisk.evalZero_apply, TateDisk.evalZero_apply]
  change (TateDisk.frob (r := millC p r) p (Fact.out : p.Prime).pos y).coeff 0 = y.coeff 0
  simp

private def term (a b : ℂ_[p]) (m : ℕ → Matrix I9 I9 (TateDisk p (millC p r))) (k : ℕ) :=
  (row9 r s a b k).map (jfrob p r) * m (p*k)

private theorem term_zero (a b : ℂ_[p]) (m : ℕ → Matrix I9 I9 (TateDisk p (millC p r))) :
    term r s a b m 0 = m 0 := by
  rw [term, row9_zero, Matrix.map_one _ (map_zero _) (map_one _), one_mul, Nat.mul_zero]

private theorem term_grade (hr : 1 ≤ r) (hs : 1 ≤ s) (a b : ℂ_[p]) (hm : ∀ n, ∃ c : ℂ_[p], (m n).map TateDisk.evalZero = c • Z)
    (hz : Graded wt9 (p : ℂ_[p]) Z) (k : ℕ) {i j : I9} (hij : wt9 i ≤ wt9 j) :
    TateDisk.evalZero (term r s a b m (k+1) i j) = 0 := by
  obtain ⟨c, hc⟩ := hm (p*(k+1))
  rw [term, Matrix.mul_apply, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_mul, Matrix.map_apply]
  by_cases hl : wt9 i ≤ wt9 l
  · have he : TateDisk.evalZero (row9 r s a b (k+1) i l) = 0 := row9_succ_evalZero r s hr hs a b k hl
    rw [jfrob_zero, he, zero_mul]
  · have hlt := (not_le.mp hl).trans_le hij
    have he : TateDisk.evalZero (m (p*(k+1)) l j) = 0 := by
      change (m (p*(k+1))).map TateDisk.evalZero l j = 0
      rw [hc, Matrix.smul_apply, hz.zero (ne_of_apply_ne wt9 hlt.ne) hlt.le, smul_zero]
    rw [he, mul_zero]

private theorem quotient_term (a b : ℂ_[p]) (m : ℕ → Matrix I9 I9 (TateDisk p (millC p r))) (k : ℕ) :
    (quotient (R := TateDisk p (millC p r))) * term r s a b m (k+1) = 0 := by
  obtain ⟨H, hH⟩ := row9_succ_factor r s a b k
  let f := (jfrob p r).toRingHom
  have he : (row9 r s a b (k+1)).map f = N9 * H.map f := by
    rw [hH, Matrix.map_mul, JDisk.N9_map]
  change (quotient (R := TateDisk p (millC p r))) * ((row9 r s a b (k+1)).map f * m _) = 0
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, quotient_N9, Matrix.zero_mul, Matrix.zero_mul]

private theorem graded_and_quotient (hr : 1 ≤ r) (hs : 1 ≤ s) (a b : ℂ_[p])
    (hm0 : m 0 = Z.map (algebraMap ℂ_[p] (TateDisk p (millC p r))))
    (hm : ∀ n, ∃ c : ℂ_[p], (m n).map TateDisk.evalZero = c • Z)
    (hz : Graded wt9 (p : ℂ_[p]) Z)
    (hA : ∀ i j, HasSum (fun k => ((row9 r s a b k).map
       (TateDisk.frob (r := millC p r) p (Fact.out : p.Prime).pos) * m (p*k)) i j) (A i j)) :
    Graded wt9 (p : ℂ_[p]) (A.map TateDisk.evalZero) ∧
      (quotient (R := TateDisk p (millC p r))) * A = (quotient (R := TateDisk p (millC p r))) * Z.map (algebraMap ℂ_[p] (TateDisk p (millC p r))) := by
  change ∀ i j, HasSum (fun k => term r s a b m k i j) (A i j) at hA
  constructor
  · intro i j hij
    have h := (hA i j).map TateDisk.evalZero (continuous_zero_eval _)
    have ht : HasSum (fun k => TateDisk.evalZero (term r s a b m k i j))
        (TateDisk.evalZero (term r s a b m 0 i j)) := by
      refine hasSum_single 0 ?_
      rintro (_ | k) hk
      · exact (hk rfl).elim
      exact term_grade r s hr hs a b hm hz k hij
    rw [Matrix.map_apply, h.unique ht, term_zero, hm0, Matrix.map_apply,
      AlgHom.commutes]
    exact hz i j hij
  · ext i j
    have hs : HasSum (fun k => ((quotient (R := TateDisk p (millC p r))) * term r s a b m k) i j) (((quotient (R := TateDisk p (millC p r))) * A) i j) := by
      simp only [Matrix.mul_apply]
      exact hasSum_sum (fun l _ => (hA l j).mul_left _)
    have ht : HasSum (fun k => ((quotient (R := TateDisk p (millC p r))) * term r s a b m k) i j) (((quotient (R := TateDisk p (millC p r))) * term r s a b m 0) i j) := by
      refine hasSum_single 0 ?_
      rintro (_ | k) hk
      · exact (hk rfl).elim
      rw [quotient_term, Matrix.zero_apply]
    rw [hs.unique ht, term_zero, hm0]

section Seed

variable (seed : MillSeed p)

def pairZero := initial seed.K

theorem grade_pairZero : Graded wt9 (p : ℂ_[p]) (pairZero seed) := by
  apply Graded.pair
  intro i j hij
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl, Matrix.map_apply, seed.K_diag]
  rw [ite_eq_right h, Matrix.map_apply, seed.K_lower]
  exact lt_of_le_of_ne (show i ≤ j from hij) h

private lemma pairZero_comm :
    pairZero seed * N9 = (p : ℂ_[p]) • (N9 * pairZero seed) := by
  have h := step 1 1 seed 1 1 1 norm_one.le 0
  have he : evalCoeff 1 1 seed.theta seed.K 1 1 1 norm_one.le 0 = pairZero seed := by
    rw [evalCoeff, m_zero _ _ _ _ _ _ seed.theta_coeff_zero]
    ext i j
    exact AlgHom.commutes (TateDisk.eval (1 : ℂ_[p]) (norm_one.le.trans (millC_gt p 1).le)) _
  simpa only [he, ite_eq_right (lt_irrefl (0 : ℕ)),
    ite_eq_right (not_le.mpr (Fact.out : p.Prime).pos), Nat.cast_zero, zero_smul, add_zero] using h

theorem grade_quotient (hr : 1 ≤ r) (hs : 1 ≤ s) (hsr : s ≤ r)
    {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Graded wt9 (p : ℂ_[p]) ((A9 r s seed a b).map TateDisk.evalZero) ∧
      quotient * A9 r s seed a b =
        (cut3 (pairZero seed)).map (algebraMap ℂ_[p] (TateDisk p (millC p r))) * quotient := by
  have hg := graded_and_quotient r s hr hs (a^p) (b^p)
    (m := m r s seed.theta seed.K a b) (A := A9 r s seed a b) (Z := pairZero seed)
    (m_zero r s seed.theta seed.K a b seed.theta_coeff_zero)
    (fun n => ⟨_, m_evalZero r s seed.theta seed.K a b hr hs n⟩)
    (grade_pairZero seed) (fun i j => (summable_A9Term r s seed hr hsr ha hb i j).hasSum)
  refine ⟨hg.1, ?_⟩
  rw [hg.2]
  have hq := cut3_quotient (quotient_zero_of_comm (pairZero_comm seed))
  have h := congrArg (fun M => M.map (algebraMap ℂ_[p] (TateDisk p (millC p r)))) hq.symm
  simpa only [Matrix.map_mul, quotient_map] using h

end Seed

end Kl3Mill.Nine
end
