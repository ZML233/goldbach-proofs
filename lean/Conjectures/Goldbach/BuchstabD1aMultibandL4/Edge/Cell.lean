import Conjectures.Goldbach.BuchstabD1aMultibandL1.LocalTransform
import Conjectures.Goldbach.BuchstabD1aMultibandL1.LocalTiles

/- The short variable in the new decomposition has a larger lower cutoff.
   Adapted from L1 LocalBridge.FlexSplit (Goldbach-Proofs, Apache-2.0). -/
noncomputable section
namespace L4Edge
open WangS7 FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

def Ready (m : ℝ) (J k : ℕ) (w : ArithmeticFunction ℝ) : Prop :=
  ∀ ν : ℝ, m - 0.0001 ≤ ν → ν ≤ 1/2 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ))^J ∧
      (∀ i, WangS7.APFactor J k ν (α i) (β i) ∧
        WangS7.FourChoice WangS7.hybridShape (2^k) J ν (α i) (β i)) ∧
      ∀ r ∈ r7Above (49999/100000) k, w r = ∑ i, b i * divisorConvolution (α i) (β i) r

def UnitTest : Prop :=
  Goldbach.Dyadic2k.HighModulus.DirichletGRH → ∀ (m : ℝ) (J P a : ℕ),
  ∃ U : ℕ, ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
    ∀ w : ArithmeticFunction ℝ, Ready m J k w →
    ∀ (M D : ℕ) (B A : ArithmeticFunction ℝ),
      R4Physical (2^k) P M D B A → FIGold.Inside L B A →
      m - 0.0001 ≤ Real.log D / Real.log (2^k:ℕ) →
      R4ShortAt (2^k) D U 3 U (fun n => (A n:ℂ)) →
      |weightedError (WangS7.r7Above (49999/100000) k) w
        (fun r => FIGold.apCentered L r (B*A))| ≤
          ((2^k:ℕ):ℝ)/(Real.log (2^k:ℕ))^a

end L4Edge
end
