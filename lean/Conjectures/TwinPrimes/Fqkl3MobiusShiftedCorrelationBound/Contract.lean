import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchDefs
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Slope

/- Generalizes the Family and BirchDefs interfaces in PrimeGap186Kloosterman2Correlation,
   based on gfhdhytghd and Google DeepMind formal-papers under Apache-2.0. -/
open Dwork Dwork.Birch
noncomputable section
namespace Kl3Mill
def extendU (p d m : ℕ) [Fact p.Prime] (a : (FqSubfield p d 1)ˣ) :
    (FqSubfield p d m)ˣ := Units.map (fqSubfieldIncl p d m).toMonoidHom a

def centerAt (p d r s m : ℕ) [Fact p.Prime] (a b : (FqSubfield p d 1)ˣ)
    (z : (FqSubfield p d m)ˣ) {K : Type*} [Field K] (ω : K) (hω : ω^p = 1) : K :=
  Dwork.Birch.C (canonicalAddChar p d m ω hω)
    (extendU p d m a * z^r) (extendU p d m b * z^s)

structure FamilyQ (p d r s : ℕ) [Fact p.Prime] (R : PosReal) (hR : 1 < R.1)
    (a b : (FqSubfield p d 1)ˣ) where
  G : Matrix (Fin 6) (Fin 6) (TateDisk p (R.pow (p^d)))
  M : Matrix (Fin 6) (Fin 6) (TateDisk p R)
  hG0 : ∀ i j, TateDisk.evalZero (G i j) = L6 i j
  hM0_lower : ∀ (i j : Fin 6), i ≠ j → wt6 i ≤ wt6 j → TateDisk.evalZero (M i j) = 0
  hM0_diag : ∀ j, TateDisk.evalZero (M j j) = ((p^d : ℕ) : ℂ_[p]) ^ wt6 j
  hode : ∀ i j, TateDisk.D (M i j) +
        ((p^d : ℕ) : ℂ_[p]) • ∑ l, TateDisk.frob (p^d) (Nat.pow_pos (Fact.out : p.Prime).pos)
          (G i l) * M l j =
      ∑ l, M i l * TateDisk.restrict (PosReal.le_pow hR.le (Nat.pow_pos (Fact.out : p.Prime).pos))
        (G l j)
  hss : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
    (-(G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hR (Nat.pow_pos (Fact.out : p.Prime).pos))))))
  htrace : ∀ (m : ℕ), 1 ≤ m → ∀ z : (FqSubfield p d m)ˣ,
    Matrix.trace (frobMatIter hR (p^d) M m (teichLift p (z : FqSubfield p d m).1)
      (norm_teichLift_le_one _)) = -centerAt p d r s m a b z (dworkTheta p 1) dworkTheta_one_pow_p
def pathG (p r s : ℕ) [Fact p.Prime] (R : PosReal) (a b : ℂ_[p]) :
    Matrix (Fin 6) (Fin 6) (TateDisk p R) :=
  conn r s ((dworkGamma p ^ 2 * a) • (TateDisk.T ^ r))
    ((dworkGamma p ^ 2 * b) • (TateDisk.T ^ s))

end Kl3Mill
end
