import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupSpec
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupBoundary
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupOrbit
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupGrade

/- Return to the original pair of coefficients after d steps. -/
open Dwork Dwork.Birch Dwork.Birch.Split
noncomputable section
namespace Kl3Mill
open Kl3Mill.Group

private lemma track_orbit {p : ℕ} [Fact p.Prime] {S : PosReal} (hS : 1 < S.1)
    (A : ℂ_[p] → ℂ_[p] → Matrix I9 I9 (TateDisk p S)) (a b z : ℂ_[p])
    (hz : ‖z‖ ≤ 1) (n : ℕ) :
    track hS (fun i => A (a^(p^i)) (b^(p^i))) z hz n = orbitNine hS A a b z hz n := by
  induction n with
  | zero => rw [track,orbitNine]
  | succ n ih => rw [track, orbitNine,ih]

def groupNine {p r s d : ℕ} [Fact p.Prime] (_hd : 1 ≤ d) (H : MillNine p r s)
    {R : PosReal} (hR : 1 < R.1) (hrad : R.pow (p^d) = millB p r)
    (a b : ℂ_[p]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (fa : a^(p^d) = a) (fb : b^(p^d) = b) :
    GroupedNine d H hR a b := by
  let A (i : ℕ) := H.A (a^(p^i)) (b^(p^i))
  let G (i : ℕ) := pathNine p r s (millB p r) (a^(p^i)) (b^(p^i))
  have ha' (i : ℕ) : ‖a^(p^i)‖ = 1 := by rw [norm_pow, ha, one_pow]
  have hb' (i : ℕ) : ‖b^(p^i)‖ = 1 := by rw [norm_pow, hb, one_pow]
  have period (i : ℕ) : A (i+d) = A i := by
    unfold A
    rw [Nat.add_comm i d, pow_add, pow_mul a, pow_mul b, fa, fb]
  have hr : R.pow (p^d) = (millC p r).pow p := hrad
  refine ⟨pathProd hR hr A d le_rfl, ?_, ?_, ?_, ?_⟩
  · exact grade_prod hR hr (A := A) (fun i => H.grade (ha' i) (hb' i)) d le_rfl
  · exact quotient_prod hR hr (A := A) (fun i => H.quot (ha' i) (hb' i)) d le_rfl
  · have rule : stepRule (millC_gt p r) A G := by
      intro i j k
      unfold A G
      rw [pow_succ p i,pow_mul a,pow_mul b]
      exact H.ode (ha' i) (hb' i) j k
    exact match_endpoints hR hr rule (fun U => pathNine p r s U a b)
      (by simp [G,millB]) (by simp only [G,millB,fa,fb])
  · intro m z hz
    rw [← track_orbit]
    change blockIter hR (p^d) (pathProd hR hr A d le_rfl) m z hz =
      track (millC_gt p r) A z hz (d*m)
    induction m with
    | zero => rw [mul_zero, blockIter, track]
    | succ m ih =>
      rw [blockIter, ih, eval_next hR hr (millC_gt p r) period z hz m]

end Kl3Mill
end
