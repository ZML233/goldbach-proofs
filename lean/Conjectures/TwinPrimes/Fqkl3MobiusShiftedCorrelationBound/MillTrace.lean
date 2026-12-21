import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillBoundary
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillGrade
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillEval

/- Adapted from PrimeGap186Kloosterman2Correlation.PairTrace and BirchBound.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115 at f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill
open Dwork Dwork.Birch Dwork.Birch.Split

theorem Nine.A9_trace {p : ℕ} [Fact p.Prime] (r s : ℕ) (seed : MillSeed p)
    (hr : 1 ≤ r) (hs : s ≤ r) {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (a b : (FqSubfield p d 1)ˣ) (z : (FqSubfield p d m)ˣ) :
    Matrix.trace (orbitNine (millC_gt p r) (Nine.A9 r s seed)
      (Nine.liftU a) (Nine.liftU b) (Nine.liftU z) (Nine.norm_liftU z).le (d*m)) =
    -Dwork.Birch.B (canonicalAddChar p d m (dworkTheta p 1) dworkTheta_one_pow_p)
      (extendU p d m a * z^r) (extendU p d m b * z^s) := by
  let u := extendU p d m a
  let v := extendU p d m b
  exact (Nine.orbit_eval r s seed hr hs hd hm (Nine.liftU u) (Nine.liftU v) (Nine.liftU z)
    (Nine.norm_liftU u) (Nine.norm_liftU v) (Nine.norm_liftU z).le
    (Nine.close_liftU hd hm u) (Nine.close_liftU hd hm v) (Nine.close_liftU hd hm z)).trans
    (congrArg Neg.neg (Nine.eval_teich r s seed hr hs hd hm u v z))

/-- The lower bound on p belongs to the shared interface. It is needed to construct the seed. -/
def buildNine (p r s : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (hrs : (r = 17 ∧ s = 16) ∨ (r = 19 ∧ s = 18))
    (seed : MillSeed p) : MillNine p r s := by
  have _ := hp
  have hr : 1 ≤ r := by omega
  have hs : 1 ≤ s := by omega
  have hsr : s ≤ r := by omega
  exact {
    A := Nine.A9 r s seed
    Z := cut3 (Nine.pairZero seed)
    gradeZ := (Nine.grade_pairZero seed).cut3_grade
    grade := fun ha hb => (Nine.grade_quotient r s seed hr hs hsr ha hb).1
    quot := fun ha hb => (Nine.grade_quotient r s seed hr hs hsr ha hb).2
    ode := fun ha hb => Nine.A9_ode r s seed hr hsr ha hb
    trace := fun hd hm => Nine.A9_trace r s seed hr hsr hd hm
  }

end Kl3Mill
end
