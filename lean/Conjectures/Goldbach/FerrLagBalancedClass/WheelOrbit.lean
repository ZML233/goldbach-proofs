import Conjectures.Goldbach.FerrLagBalancedClass.WheelMean
import Conjectures.Goldbach.FerrLagBalancedClass.CrossDefs

noncomputable section
open Finset GBLin.Alias GoldbachLiLiuCanonicalPrefix Five.Contract Five.Base
open scoped BigOperators Classical ComplexConjugate
namespace LagBalanced.Moment
open LagBalanced.Quartic

variable {Q d q : ℕ} [NeZero Q] [NeZero d]

def pos (Q d : ℕ) (b : Bool) (i : Fin d) : ZMod Q :=
  2 ^ b.toNat * 4 ^ i.val

def sideD (Q d : ℕ) [NeZero Q] (b : Bool) : ZMod Q → ℝ :=
  d2 (baseWeight Q) (pos Q d b)

omit [NeZero d] in
theorem side_nn (b : Bool) (x : ZMod Q) : 0 ≤ sideD Q d b x :=
  expect_nonneg fun _ _ => by unfold baseWeight; split <;> positivity

theorem mean_side (b : Bool) : (𝔼 x, sideD Q d b x) = 1 := by
  rw [sideD, d2_mean, wmean]

set_option maxHeartbeats 1200000 in
theorem spec_eq (ho : Odd Q) (hp : 2^d ≡ 1 [MOD Q]) (hd : q ∣ Q) (a : ℕ) (b : Bool) :
    spec (pos Q d b) q a = avg q (2^b.toNat*a) := by
  have he : E q ∣ d := by
    have ht : (2 : ZMod q)^d = 1 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hp.of_dvd hd)
    apply orderOf_dvd_of_pow_eq_one
    rw [show (4:ZMod q) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul, ht, one_pow]
  rw [avg_of_multiple (ho.of_dvd_nat hd) (NeZero.pos d) he, spec,
    expect_eq_sum_div_card, card_univ, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pos,show (2:ZMod Q)^b.toNat * 4^i.val =
    ((2^b.toNat*4^i.val : ℕ) : ZMod Q) by push_cast; rfl,slotChar_natCast hd]
  have e : GoldbachLiLiuFourier.phase = crossPhase := rfl
  rw [e]
  apply congrArg crossPhase
  push_cast
  ring

theorem opposite (ho : Odd Q) (hp : 2^d ≡ 1 [MOD Q]) (hd : q ∣ Q) (l : Bool) :
    mass (pair (pos Q d (!l)) (pos Q d l)) q =
      prim4 Cert.Fxy q / (q.totient:ℝ)^2 := by
  unfold mass prim4
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [pair_spec _ _ hd, spec_eq ho hp hd, spec_eq ho hp hd, norm_mul, mul_pow]
  cases l <;> simp [Cert.Fxy,mul_comm]

theorem six_sum (ho : Odd Q) (hp : 2^d ≡ 1 [MOD Q]) (hd : q ∣ Q) (l : Bool) :
    (∑ a ∈ openNumerators q, ‖spec (pos Q d l) q a‖^6) = prim4 Cert.Fsix q := by
  simp_rw [spec_eq ho hp hd]
  cases l
  · simp [prim4, Cert.Fsix]
  · simpa [prim4, Cert.Fsix] using Cert.double_eq (ho.of_dvd_nat hd) 6

private theorem three_le (x y z : ℝ) :
    (x * (y*z))^2 ≤ (x^6 + y^6 + z^6)/3 := by
  have h := mul_nonneg (show 0 ≤ x^2 + y^2 + z^2 by positivity)
    (show 0 ≤ (x^2-y^2)^2+(y^2-z^2)^2+(z^2-x^2)^2 by positivity)
  linarith only [h]

theorem triple_le (ho : Odd Q) (hp : 2^d ≡ 1 [MOD Q]) (hd : q ∣ Q) (r b c : Bool) :
    mass (pair (pos Q d b) (pair (pos Q d c) (pos Q d r))) q ≤
      prim4 Cert.Fsix q / (q.totient:ℝ)^2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∑ a ∈ openNumerators q, (‖spec (pos Q d b) q a‖^6 +
        ‖spec (pos Q d c) q a‖^6 + ‖spec (pos Q d r) q a‖^6)/3 := by
      refine sum_le_sum fun a _ => ?_
      rw [pair_spec _ _ hd, pair_spec _ _ hd, norm_mul, norm_mul]
      exact three_le _ _ _
    _ = _ := by
      rw [← sum_div, sum_add_distrib, sum_add_distrib, six_sum ho hp hd, six_sum ho hp hd,
        six_sum ho hp hd]
      ring

end LagBalanced.Moment
