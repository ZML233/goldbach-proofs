import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillThree
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Contract
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillRadius
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixGrade

/- Interfaces generalized from the verified PrimeGap186Kloosterman2Correlation
   ExactKl, AHTheta, Matrix, PairConnection and PairTrace modules, based on
   gfhdhytghd and Google DeepMind formal-papers, Apache-2.0. -/
open Dwork Dwork.Birch Dwork.Birch.Split
noncomputable section
namespace Kl3Mill

structure MillSeed (p : ℕ) [Fact p.Prime] where
  K : Matrix (Fin 3) (Fin 3) (TateDisk p (millK p))
  theta : TateDisk p (millD p)
  K_ode : ∀ i j, TateDisk.D (K i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos
        (three p ((millK p).pow p) i k) * K k j =
      ∑ k, K i k * TateDisk.restrict (PosReal.le_pow (millK_gt p).le (Fact.out : p.Prime).one_le)
        (three p ((millK p).pow p) k j)
  K_lower : ∀ {i j : Fin 3}, i < j → TateDisk.evalZero (K i j) = 0
  K_diag : ∀ i : Fin 3, TateDisk.evalZero (K i i) = (p : ℂ_[p]) ^ i.val
  K_trace : ∀ {d m : ℕ}, 1 ≤ d → 1 ≤ m → ∀ a : (FqSubfield p d m)ˣ,
    Matrix.trace (frobMatIter (millK_gt p) p K (d*m)
      (teichLift p (a : FqSubfield p d m).1) (norm_teichLift_le_one _)) =
      AddChar.hyperKloostermanSum (canonicalAddChar p d m (dworkTheta p 1) dworkTheta_one_pow_p) 3 a
  D_theta : TateDisk.D theta =
    (dworkGamma p • TateDisk.T - ((p : ℂ_[p]) * dworkGamma p) • TateDisk.T ^ p) * theta
  theta_coeff_zero : theta.coeff 0 = 1
  prod_theta : ∀ {d m : ℕ}, 1 ≤ d → 1 ≤ m → ∀ x : FqSubfield p d m,
    ∏ j ∈ Finset.range (d*m),
      TateDisk.eval ((teichLift p x.1) ^ (p ^ j)) (by
        rw [norm_pow]
        exact (pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)).trans (millD_gt p).le)
        theta =
      canonicalAddChar p d m (dworkTheta p 1) (dworkTheta_one_pow_p (p := p)) x

def gNine {R : Type*} [CommRing R] (r s : ℕ) (x y : R) : Matrix I9 I9 R :=
  (r:R) • N1 + (s:R) • N2 - N9 * (J9 x y * (((r:R)*x) • E1 + ((s:R)*y) • E2))

def millVar {p : ℕ} [Fact p.Prime] (R : PosReal) (r : ℕ) (a : ℂ_[p]) : TateDisk p R :=
  (dworkGamma p ^ 2 * a) • (TateDisk.T ^ r)

def pathNine (p r s : ℕ) [Fact p.Prime] (R : PosReal) (a b : ℂ_[p]) :=
  gNine r s (millVar R r a) (millVar R s b)

def orbitNine {p : ℕ} [Fact p.Prime] {R : PosReal} (hR : 1 < R.1)
    (A : ℂ_[p] → ℂ_[p] → Matrix I9 I9 (TateDisk p R))
    (a b z : ℂ_[p]) (hz : ‖z‖ ≤ 1) : ℕ → Matrix I9 I9 ℂ_[p]
  | 0 => 1
  | n+1 => (A (a^(p^n)) (b^(p^n))).map (TateDisk.eval (z^(p^n)) (by
        rw [norm_pow]
        exact (pow_le_one₀ (norm_nonneg _) hz).trans hR.le)) * orbitNine hR A a b z hz n

structure MillNine (p r s : ℕ) [Fact p.Prime] where
  A : ℂ_[p] → ℂ_[p] → Matrix I9 I9 (TateDisk p (millC p r))
  Z : Matrix (Fin 3) (Fin 3) ℂ_[p]
  gradeZ : Graded Fin.val (p:ℂ_[p]) Z
  grade : ∀ {a b : ℂ_[p]}, ‖a‖ = 1 → ‖b‖ = 1 →
    Graded wt9 (p:ℂ_[p]) ((A a b).map TateDisk.evalZero)
  quot : ∀ {a b : ℂ_[p]}, ‖a‖ = 1 → ‖b‖ = 1 →
    quotient * A a b = Z.map (algebraMap ℂ_[p] (TateDisk p (millC p r))) * quotient
  ode : ∀ {a b : ℂ_[p]}, ‖a‖ = 1 → ‖b‖ = 1 → ∀ i j, TateDisk.D (A a b i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos
        (pathNine p r s (millB p r) (a^p) (b^p) i k) * A a b k j =
      ∑ k, A a b i k * TateDisk.restrict (PosReal.le_pow (millC_gt p r).le (Fact.out : p.Prime).one_le)
        (pathNine p r s (millB p r) a b k j)
  trace : ∀ {d m : ℕ}, 1 ≤ d → 1 ≤ m →
    ∀ (a b : (FqSubfield p d 1)ˣ) (z : (FqSubfield p d m)ˣ),
    Matrix.trace (orbitNine (millC_gt p r) A
      (teichLift p (a : FqSubfield p d 1).1) (teichLift p (b : FqSubfield p d 1).1)
      (teichLift p (z : FqSubfield p d m).1) (norm_teichLift_le_one _) (d*m)) =
    -Dwork.Birch.B (canonicalAddChar p d m (dworkTheta p 1) dworkTheta_one_pow_p)
      (extendU p d m a * z^r) (extendU p d m b * z^s)
end Kl3Mill
end
