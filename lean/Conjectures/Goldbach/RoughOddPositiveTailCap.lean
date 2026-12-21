import Conjectures.Goldbach.RoughOddPositiveTailCap.Total
import Conjectures.Goldbach.RoughOddPositiveTailCap.Tails
import Conjectures.Goldbach.RoughOddPositiveTailCap.Cells
import Conjectures.Goldbach.RoughOddPositiveTailCap.Sieve
import Conjectures.Goldbach.RoughOddPositiveTailCap.Series

/-!
# Positive odd tail for the rough Selberg weight

For rank k we use a homogeneous weight of degree five on the positive orthant.
Its powers in increasing coordinate order are [16,15,12,4,0,…,0,1,4,7,21]/16.
Ordering makes both the gamma and the Fourier integrals one-dimensional
iterations. The mesh uses rational sixteenth roots. Each endpoint and each
propagation step has a kernel-checked integer certificate. Integrating the
triangular correction within a cell retains a factor one half in the recurrence.

The first nine absolute masses cost at most 0.02635. The remaining absolute
series costs at most 0.00024. The signed sum starting at eight is at most
−0.00117. Averaging gives 0.01275 before applying the sieve transfer.

Proof by allezgavin with Codex. GPT-6.3-Astra developed the ordered weight,
integral estimates, certified quadrature and assembly. GPT-6.2-Sol developed
the signed and absolute tail bounds, endpoint estimates and sieve transfer.
The analytical argument also uses our earlier weighted difference energy
and signed Fourier results, with the absolute majorant of wquietshadow.
We adapt the labelled counting argument of jaan1025, the cotangent bounds
of carl-joseph-lee and the alternating-series method of jiuj1u.
-/

theorem Conjectures.Goldbach.RoughOddPositiveTailCap : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let E := fun (η : ℝ) (N : ℕ) => (I N).filter (fun n => good N n η)
    let W := fun n d : ℕ => (max (1 - 2 * Real.log (d:ℝ) / Real.log (n:ℝ)) 0)^2
    let D := fun n : ℕ => ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ)*W n d
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (E η N).filter (fun n => 9 ≤ n.primeFactorsList.length ∧ Odd n.primeFactorsList.length),
        max (D n) 0) ≤ (0.051+ε)*Y N) := by
  exact OTail.transfer (OTail.cap_of_head (OTail.OC.head_total
    OTail.OC.cell_valid OTail.OC.end_bound))
