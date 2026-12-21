import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Common
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalSupportCauchy
import Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp

/- Write the published sharp additive large sieve in zero-based coordinates.
   The frequency at denominator one is present in both normalizations. -/
namespace E432
open Finset OAI.Ostmann

private lemma shift_sum {α : Type} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    (∑ n : Fin M, f (n.val + 1)) = ∑ n ∈ Icc 1 M, f n := by
  refine sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_Icc]
    omega
  · intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro i hi
    rw [mem_Icc] at hi
    exact ⟨⟨i - 1, by omega⟩, mem_univ _, by simp; omega⟩

private def coeff {M : ℕ} (c : Fin M → ℂ) (n : ℕ) : ℂ :=
  if hn : n - 1 < M then c ⟨n - 1, hn⟩ else 0

private lemma coeff_next {M : ℕ} (c : Fin M → ℂ) (i : Fin M) :
    coeff c (i.val + 1) = c i := by simp [coeff]

private lemma phase_norm (q h : ℕ) (J : ℤ) : ‖sieveAdditivePhase q h J‖ = 1 := by
  rw [sieveAdditivePhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private lemma mv_phase (q h n : ℕ) (J : ℤ) :
    sieveAdditivePhase q h (J + n) =
    sieveAdditivePhase q h (J - 1) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((↑(h * (n+1)) : ℂ) / q)) := by
  unfold sieveAdditivePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma mv_sq {M : ℕ} (c : Fin M → ℂ) (J : ℤ) (q r : ℕ) :
    ‖additiveSieveSum c J q r‖ ^ 2 =
    ‖∑ n ∈ Icc 1 M, coeff c n *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((↑(r * n) : ℂ) / q))‖ ^ 2 := by
  rw [← shift_sum, additiveSieveSum]
  conv_rhs =>
    rw [← one_mul (‖_‖), ← phase_norm q r (J-1), ← norm_mul, mul_sum]
  refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (sum_congr rfl ?_)
  intro i _
  rw [mv_phase, coeff_next]
  ring

private lemma mv_residues {M : ℕ} (c : Fin M → ℂ) (J : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    ∑ h ∈ reducedNumerators q, ‖additiveSieveSum c J q h‖ ^ 2 =
    ∑ h ∈ (Icc 1 q).filter (fun h => h.Coprime q), ‖additiveSieveSum c J q h‖ ^ 2 := by
  by_cases he : q = 1
  · subst q
    have h0 : reducedNumerators 1 = {0} := by decide
    have h1 : (Icc 1 1).filter (fun h : ℕ => h.Coprime 1) = {1} := by decide
    rw [h0,h1,sum_singleton,sum_singleton]
    simp only [additiveSieveSum, sieveAdditivePhase_eq_stdAddChar, Nat.cast_zero,
      Nat.cast_one, show (1:ZMod 1) = 0 from Subsingleton.elim _ _]
  · have hset : reducedNumerators q = (Icc 1 q).filter (fun h => h.Coprime q) := by
      ext h
      simp only [reducedNumerators, mem_filter, mem_range, mem_Icc]
      by_cases h₀ : h = 0
      · subst h
        simp [he]
      by_cases h₁ : h = q
      · subst h
        simp [he]
      omega
    rw [hset]

theorem sharp : PublishedAdditiveLargeSieve := by
  intro M Q hM hQ J c
  have H := Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp M Q hM hQ (coeff c)
  have hsum : (∑ n ∈ Icc 1 M, ‖coeff c n‖^2) = ∑ n, ‖c n‖^2 := by
    rw [← shift_sum]
    simp only [coeff_next]
  rw [hsum] at H
  have hbound : ((M - 1 + Q ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) + (Q : ℝ)^2 := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le M 1) (Q^2)
  refine le_trans (le_of_eq ?_) (H.trans (mul_le_mul_of_nonneg_right hbound (by positivity)))
  refine sum_congr rfl ?_
  intro q hq
  rw [mv_residues c J q (mem_Icc.mp hq).1]
  refine sum_congr ?_ ?_
  · ext r
    simp only [mem_filter]
  · intro r _
    rw [mv_sq]
    push_cast
    rfl

end E432
