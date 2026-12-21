import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillIterTrace

/- Adapted from PrimeGap186Kloosterman2Correlation.PairTeichAux and JApply.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115 at f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
variable {p d l : ℕ} [Fact p.Prime]

def liftU (a : (FqSubfield p d l)ˣ) := teichLift p (a : FqSubfield p d l).1

theorem norm_liftU (a : (FqSubfield p d l)ˣ) : ‖liftU a‖ = 1 :=
  norm_teichLift_eq_one (fun h => a.ne_zero (Subtype.ext h))

theorem close_liftU (hd : 1 ≤ d) (hl : 1 ≤ l) (a : (FqSubfield p d l)ˣ) :
    liftU a ^ (p ^ (d*l)) = liftU a :=
  teichLift_pow_eq_self (Nat.mul_pos hd hl) ((mem_fqSubfield_of_pos hd hl).mp
    (a : FqSubfield p d l).2)

theorem liftU_prod (a z j : (FqSubfield p d l)ˣ) (r : ℕ) :
    liftU a * liftU z ^ r * liftU j = liftU (a * z ^ r * j) := by
  simp only [liftU, Units.val_mul, Units.val_pow_eq_pow_val, Subfield.coe_mul,
    teichLift_mul, ← teichLift_pow]
  rfl

theorem norm_power {a : ℂ_[p]} (ha : ‖a‖ = 1) (k : ℕ) : ‖a^k‖ = 1 := by
  rw [norm_pow, ha, one_pow]

theorem D_monomial {R : PosReal} (a : ℂ_[p]) (k : ℕ) :
    TateDisk.D (a • (TateDisk.T : TateDisk p R) ^ k) =
      (k : ℂ_[p]) • (a • TateDisk.T ^ k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [map_smul, TateDisk.D_pow _ k, TateDisk.D_T, ← pow_succ, smul_comm]

theorem pull_pow (a t : ℂ_[p]) (k m : ℕ) :
    a^m * (t^m)^k = (a*t^k)^m := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm m k, pow_mul]

end Kl3Mill.Nine
end
