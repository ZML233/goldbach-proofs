import Conjectures.Bsd.LfunctionRational.Part10
import Conjectures.Bsd.LfunctionRational.Part21
import Conjectures.Bsd.LfunctionRational.Part22
import Conjectures.Bsd.LfunctionRational.Part25
import Conjectures.Bsd.LfunctionRational.Part26

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Terrace -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Analytic North Silk
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)
variable {q : Primes}
section Disk
namespace Tick
variable {w : AbsoluteValue X ℝ} {F R : Span X} {z x y : X}
variable (t : Tick w F R z)
include t
lemma digit (h : x ∈ F) {n : ℕ} (s : w x < w z ^ n) :
    w x ≤ w z ^ (n+1) := by
  have := t.bound (show x / z ^ n ∈ F by exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.slash x (Weave.pow z n); let _d1 := Weave.inv (Weave.pow z n); have _d2 := t.safe; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) n; (fun h ↦ h_1 (Weave.memForward _d0 F h)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) F (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1))) (Weave.slash_atom x (Weave.pow z n))) (Weave.memBackward _d1 F (Weave.safe_inv F (Weave.pow z n) _d2 (Weave.memForward (Weave.pow z n) F (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) (Weave.s_one X) F _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) _d3 (atom_pow z n))) (Weave.m_swap (Weave.s_one X) _d3 F (Weave.m_pre (Weave.s_one X) _d3 F F (Weave.backward (Weave.s_one X) F _d2.1.1) (Weave.m_swap _d3 F F (Weave.m_diag _d3 F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) n) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) F F F (Weave.memBackward z F t.zf) _d2.1.2))))))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) F F F (Weave.memBackward x F h) _d2.1.2)))) (by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 25 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (w (x / z ^ n)))) (Tropic.fork Mist.kit 1 (fun h ↦ Real.log (w (x / z ^ n))) fun h ↦ Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (w z ^ n)) (Real.log (w x))) (Tropic.fork Mist.kit 4 (fun h ↦ Real.log (w x)) fun h ↦ Real.log (w z ^ n)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h ↦ Real.log (Tropic.Op.inv Mist.kit (w (z ^ n)))) (Tropic.fork Mist.kit 7 (fun h ↦ Real.log (w (z ^ n))) fun h ↦ Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 9 (fun h ↦ Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Tropic.fork Mist.kit 10 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) fun h ↦ Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log (w z ^ n)) (Real.log (w x))) 25 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (w z ^ n)) (Real.log (w x)))) (Eq.refl 25); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w z ^ n)) (Real.log (w x))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.radd Mist.kit _d0; have _d6 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (w (x / z ^ n)))) 25 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (w (x / z ^ n))))) (Eq.refl 25); have _d7 := _d1 1 (Real.log (w (x / z ^ n))) 25 (Eq.refl (Real.log (w (x / z ^ n)))) (Eq.refl 25); have _d8 := _d1 2 (Real.log (Tropic.Step.one Mist.kit)) 25 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 25); have _d9 := Tropic.Lin.rzNeg Mist.kit _d0; have _d10 := _d1 4 (Real.log (w x)) 25 (Eq.refl (Real.log (w x))) (Eq.refl 25); have _d11 := _d1 5 (Real.log (w z ^ n)) 25 (Eq.refl (Real.log (w z ^ n))) (Eq.refl 25); have _d12 := _d1 6 (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n)))) 25 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Eq.refl 25); have _d13 := _d1 7 (Real.log (w (z ^ n))) 25 (Eq.refl (Real.log (w (z ^ n)))) (Eq.refl 25); have _d14 := _d1 8 (Tropic.Step.zero Mist.kit) 25 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 25); have _d15 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))); have _d16 := _d1 9 (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) 25 _d15 (Eq.refl 25); have _d17 := _d1 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) 25 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))))) (Eq.refl 25); have _d18 := _d1 11 (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))) 25 (Eq.refl (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) (Eq.refl 25); have _d19 := Tropic.Lin.req Mist.kit _d0; have _d20 := Mist.Abs.div w x (z ^ n); have _d21 := Mist.Abs.pow w z n; have _d22 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w z ^ n)) (Real.log (w x))); have _d23 := _d22 true; have _d24 := _d22 false; have _d25 := (Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) (w (x / z ^ n))).mp ((fun h ↦ Classical.byContradiction fun h_1 ↦ h ((Tropic.Op.ltNot Mist.kit (w (x / z ^ n)) (Tropic.Step.one Mist.kit)).mpr h_1)) h); have _d26 := Tropic.Op.divRow Mist.kit (w x) (w (z ^ n)); have _d27 := Tropic.Step.inv_good Mist.kit (w (z ^ n)) (Tropic.Op.inv Mist.kit (w (z ^ n))) (Eq.refl (Tropic.Op.inv Mist.kit (w (z ^ n)))) true; have _d28 := (fun h h_1 h_2 ↦ h_1 (Tropic.Step.prod_sign Mist.kit (w x) (Tropic.Op.inv Mist.kit (w (z ^ n))) (Tropic.Op.div Mist.kit (w x) (w (z ^ n))) _d26 true false h_2 h)) ((_d27 false).mpr (Mist.Abs.basic w (z ^ n)).left) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign (w (x / z ^ n)) (Tropic.Op.div Mist.kit (w x) (w (z ^ n))) true _d20).mpr h_1)) ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (w (x / z ^ n)) true h h_2)) _d25 (Tropic.Step.pos_one Mist.kit))); have _d29 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (w z ^ n) (w x)).mpr h_1)) ((Tropic.Op.ltNot Mist.kit (w x) (w z ^ n)).mp s); (fun h h_1 h_2 h_3 h_4 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w z ^ n)) (Real.log (w x))) true (Tropic.Pack.spot (Nat.pow 25 3)) _d2 (((((((Tropic.Pack.spot (Nat.pow 25 0)).plus (Tropic.Pack.spot (Nat.pow 25 1))).plus (Tropic.Pack.spot (Nat.pow 25 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 25 3)).plus (Tropic.Pack.spot (Nat.pow 25 4))).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 25 6)).plus (Tropic.Pack.spot (Nat.pow 25 7))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).swap)).plus (((((Tropic.Pack.spot (Nat.pow 25 4)).plus (Tropic.Pack.spot (Nat.pow 25 6))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).plus (((Tropic.Pack.spot (Nat.pow 25 10)).plus (Tropic.Pack.spot (Nat.pow 25 11))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).swap).plus (((Tropic.Pack.spot (Nat.pow 25 1)).plus (Tropic.Pack.spot (Nat.pow 25 11)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 25 7)).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap)))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).plus ((Tropic.Pack.spot (Nat.pow 25 2)).plus ((Tropic.Pack.spot (Nat.pow 25 0)).swap.plus (Tropic.Pack.spot (Nat.pow 25 10))))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 25 0)).plus (Tropic.Pack.spot (Nat.pow 25 1))).plus (Tropic.Pack.spot (Nat.pow 25 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 25 3)).plus (Tropic.Pack.spot (Nat.pow 25 4))).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 25 6)).plus (Tropic.Pack.spot (Nat.pow 25 7))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).swap)).plus (((((Tropic.Pack.spot (Nat.pow 25 4)).plus (Tropic.Pack.spot (Nat.pow 25 6))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).plus (((Tropic.Pack.spot (Nat.pow 25 10)).plus (Tropic.Pack.spot (Nat.pow 25 11))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).swap).plus (((Tropic.Pack.spot (Nat.pow 25 1)).plus (Tropic.Pack.spot (Nat.pow 25 11)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 25 7)).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap)))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap) (_d3 (((((Tropic.Pack.spot (Nat.pow 25 0)).plus (Tropic.Pack.spot (Nat.pow 25 1))).plus (Tropic.Pack.spot (Nat.pow 25 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 25 3)).plus (Tropic.Pack.spot (Nat.pow 25 4))).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 25 6)).plus (Tropic.Pack.spot (Nat.pow 25 7))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).swap)).plus (((((Tropic.Pack.spot (Nat.pow 25 4)).plus (Tropic.Pack.spot (Nat.pow 25 6))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).plus (((Tropic.Pack.spot (Nat.pow 25 10)).plus (Tropic.Pack.spot (Nat.pow 25 11))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).swap).plus (((Tropic.Pack.spot (Nat.pow 25 1)).plus (Tropic.Pack.spot (Nat.pow 25 11)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 25 7)).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap)))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w z ^ n)) (Real.log (w x))) (((((Tropic.Pack.spot (Nat.pow 25 0)).plus (Tropic.Pack.spot (Nat.pow 25 1))).plus (Tropic.Pack.spot (Nat.pow 25 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 25 3)).plus (Tropic.Pack.spot (Nat.pow 25 4))).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 25 6)).plus (Tropic.Pack.spot (Nat.pow 25 7))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).swap)).plus (((((Tropic.Pack.spot (Nat.pow 25 4)).plus (Tropic.Pack.spot (Nat.pow 25 6))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).plus (((Tropic.Pack.spot (Nat.pow 25 10)).plus (Tropic.Pack.spot (Nat.pow 25 11))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).swap).plus (((Tropic.Pack.spot (Nat.pow 25 1)).plus (Tropic.Pack.spot (Nat.pow 25 11)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 25 7)).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap)))) (_d4 ((((Tropic.Pack.spot (Nat.pow 25 0)).plus (Tropic.Pack.spot (Nat.pow 25 1))).plus (Tropic.Pack.spot (Nat.pow 25 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 25 3)).plus (Tropic.Pack.spot (Nat.pow 25 4))).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 25 6)).plus (Tropic.Pack.spot (Nat.pow 25 7))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 25 0)).plus (Tropic.Pack.spot (Nat.pow 25 1))).plus (Tropic.Pack.spot (Nat.pow 25 2)).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (w (x / z ^ n)))) (Tropic.Pack.spot (Nat.pow 25 0)) _d6 (Real.log (w (x / z ^ n))) (Tropic.Pack.spot (Nat.pow 25 1)) _d7 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 25 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (w (x / z ^ n))))) ((((Tropic.Pack.spot (Nat.pow 25 3)).plus (Tropic.Pack.spot (Nat.pow 25 4))).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 25 6)).plus (Tropic.Pack.spot (Nat.pow 25 7))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 25 3)).plus (Tropic.Pack.spot (Nat.pow 25 4))).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap).swap (_d9 (((Tropic.Pack.spot (Nat.pow 25 3)).plus (Tropic.Pack.spot (Nat.pow 25 4))).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log (w z ^ n)) (Real.log (w x))) (Tropic.Pack.spot (Nat.pow 25 3)) _d2 (Real.log (w x)) (Tropic.Pack.spot (Nat.pow 25 4)) _d10 (Real.log (w z ^ n)) (Tropic.Pack.spot (Nat.pow 25 5)) _d11 (Tropic.Op.subRow Mist.kit (Real.log (w z ^ n)) (Real.log (w x))))) (((Tropic.Pack.spot (Nat.pow 25 6)).plus (Tropic.Pack.spot (Nat.pow 25 7))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).swap (_d9 (((Tropic.Pack.spot (Nat.pow 25 6)).plus (Tropic.Pack.spot (Nat.pow 25 7))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap) (_d5 (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n)))) (Tropic.Pack.spot (Nat.pow 25 6)) _d12 (Real.log (w (z ^ n))) (Tropic.Pack.spot (Nat.pow 25 7)) _d13 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 25 8)) _d14 (Mist.Rule.log_inv (w (z ^ n))))))) (((((Tropic.Pack.spot (Nat.pow 25 4)).plus (Tropic.Pack.spot (Nat.pow 25 6))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).plus (((Tropic.Pack.spot (Nat.pow 25 10)).plus (Tropic.Pack.spot (Nat.pow 25 11))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).swap).plus (((Tropic.Pack.spot (Nat.pow 25 1)).plus (Tropic.Pack.spot (Nat.pow 25 11)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 25 7)).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 25 4)).plus (Tropic.Pack.spot (Nat.pow 25 6))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).plus (((Tropic.Pack.spot (Nat.pow 25 10)).plus (Tropic.Pack.spot (Nat.pow 25 11))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 25 4)).plus (Tropic.Pack.spot (Nat.pow 25 6))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap) (_d5 (Real.log (w x)) (Tropic.Pack.spot (Nat.pow 25 4)) _d10 (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n)))) (Tropic.Pack.spot (Nat.pow 25 6)) _d12 (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Tropic.Pack.spot (Nat.pow 25 9)) _d16 _d15) (((Tropic.Pack.spot (Nat.pow 25 10)).plus (Tropic.Pack.spot (Nat.pow 25 11))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).swap (_d9 (((Tropic.Pack.spot (Nat.pow 25 10)).plus (Tropic.Pack.spot (Nat.pow 25 11))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap) (_d5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) (Tropic.Pack.spot (Nat.pow 25 10)) _d17 (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))) (Tropic.Pack.spot (Nat.pow 25 11)) _d18 (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Tropic.Pack.spot (Nat.pow 25 9)) _d16 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))))))) (((Tropic.Pack.spot (Nat.pow 25 1)).plus (Tropic.Pack.spot (Nat.pow 25 11)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 25 7)).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap)) (_d4 ((Tropic.Pack.spot (Nat.pow 25 1)).plus (Tropic.Pack.spot (Nat.pow 25 11)).swap).swap (_d9 ((Tropic.Pack.spot (Nat.pow 25 1)).plus (Tropic.Pack.spot (Nat.pow 25 11)).swap) (_d19 (Real.log (w (x / z ^ n))) (Tropic.Pack.spot (Nat.pow 25 1)) _d7 (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))) (Tropic.Pack.spot (Nat.pow 25 11)) _d18 (Mist.Rule.eq_log (w (x / z ^ n)) (Tropic.Op.div Mist.kit (w x) (w (z ^ n))) _d20))) ((Tropic.Pack.spot (Nat.pow 25 7)).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap) (_d19 (Real.log (w (z ^ n))) (Tropic.Pack.spot (Nat.pow 25 7)) _d13 (Real.log (w z ^ n)) (Tropic.Pack.spot (Nat.pow 25 5)) _d11 (Mist.Rule.eq_log (w (z ^ n)) (w z ^ n) _d21)))))) (Tropic.Pack.spot (Nat.pow 25 8)).swap (_d23 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 25 8)) _d14 h)) ((Tropic.Pack.spot (Nat.pow 25 2)).plus ((Tropic.Pack.spot (Nat.pow 25 0)).swap.plus (Tropic.Pack.spot (Nat.pow 25 10)))) (_d3 (Tropic.Pack.spot (Nat.pow 25 2)) (_d24 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 25 2)) _d8 h_1) ((Tropic.Pack.spot (Nat.pow 25 0)).swap.plus (Tropic.Pack.spot (Nat.pow 25 10))) (_d3 (Tropic.Pack.spot (Nat.pow 25 0)).swap (_d23 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (w (x / z ^ n)))) (Tropic.Pack.spot (Nat.pow 25 0)) _d6 h_2) (Tropic.Pack.spot (Nat.pow 25 10)) (_d24 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) (Tropic.Pack.spot (Nat.pow 25 10)) _d17 h_3)))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 25 0)).plus (Tropic.Pack.spot (Nat.pow 25 1))).plus (Tropic.Pack.spot (Nat.pow 25 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 25 3)).plus (Tropic.Pack.spot (Nat.pow 25 4))).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 25 6)).plus (Tropic.Pack.spot (Nat.pow 25 7))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).swap)).plus (((((Tropic.Pack.spot (Nat.pow 25 4)).plus (Tropic.Pack.spot (Nat.pow 25 6))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).plus (((Tropic.Pack.spot (Nat.pow 25 10)).plus (Tropic.Pack.spot (Nat.pow 25 11))).plus (Tropic.Pack.spot (Nat.pow 25 9)).swap).swap).plus (((Tropic.Pack.spot (Nat.pow 25 1)).plus (Tropic.Pack.spot (Nat.pow 25 11)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 25 7)).plus (Tropic.Pack.spot (Nat.pow 25 5)).swap)))).plus (Tropic.Pack.spot (Nat.pow 25 8)).swap).plus ((Tropic.Pack.spot (Nat.pow 25 2)).plus ((Tropic.Pack.spot (Nat.pow 25 0)).swap.plus (Tropic.Pack.spot (Nat.pow 25 10))))).plus ((Tropic.Pack.spot (Nat.pow 25 3)).swap.times 1).swap) 25 (Eq.refl 25) (Eq.refl true)) h_4) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) (w (x / z ^ n)) false _d25 (Tropic.Step.pos_one Mist.kit)) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) false (Mist.Rule.log_mul (w x) (Tropic.Op.inv Mist.kit (w (z ^ n))) (Tropic.Op.div Mist.kit (w x) (w (z ^ n))) _d26 (Tropic.Step.prod_nz Mist.kit (w x) (Tropic.Op.inv Mist.kit (w (z ^ n))) (Tropic.Op.div Mist.kit (w x) (w (z ^ n))) _d26 ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (w x) true h_1)) _d28) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.inv Mist.kit (w (z ^ n))) true h_1)) ((fun h h_1 ↦ h ((_d27 true).mp h_1)) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign (w (z ^ n)) (w z ^ n) true _d21).mp h_1)) (Mist.Rule.bridge_pn (w z ^ n) (w x) false _d29 (Mist.Abs.basic w x).left))))))) (Mist.Rule.bridge_s (w z ^ n) (w x) false _d29 _d28)))
  rw [pow_succ]
  open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 31 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h ↦ Real.log (w z ^ n)) (Tropic.fork Mist.kit 1 (fun h ↦ Real.log (w z)) fun h ↦ Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) fun h ↦ Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z))) (Tropic.fork Mist.kit 5 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) fun h ↦ Real.log (w x)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (w (x / z ^ n))) (Real.log (w z))) fun h ↦ Real.log (w (x / z ^ n))) (Tropic.fork Mist.kit 9 (fun h ↦ Real.log (Tropic.Op.inv Mist.kit (w (z ^ n)))) fun h ↦ Real.log (w (z ^ n)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h ↦ Tropic.Step.zero Mist.kit) fun h ↦ Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Tropic.fork Mist.kit 13 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) fun h ↦ Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 5 (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z))))) (Eq.refl 31); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 0 (Real.log (w z ^ n)) 31 (Eq.refl (Real.log (w z ^ n))) (Eq.refl 31); have _d8 := _d1 1 (Real.log (w z)) 31 (Eq.refl (Real.log (w z))) (Eq.refl 31); have _d9 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))); have _d10 := _d1 2 (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) 31 _d9 (Eq.refl 31); have _d11 := _d1 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z))))) (Eq.refl 31); have _d12 := _d1 4 (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z))) 31 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) (Eq.refl 31); have _d13 := _d1 6 (Real.log (w x)) 31 (Eq.refl (Real.log (w x))) (Eq.refl 31); have _d14 := _d1 7 (Tropic.Op.sub Mist.kit (Real.log (w (x / z ^ n))) (Real.log (w z))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (w (x / z ^ n))) (Real.log (w z)))) (Eq.refl 31); have _d15 := _d1 8 (Real.log (w (x / z ^ n))) 31 (Eq.refl (Real.log (w (x / z ^ n)))) (Eq.refl 31); have _d16 := _d1 9 (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n)))) 31 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Eq.refl 31); have _d17 := _d1 10 (Real.log (w (z ^ n))) 31 (Eq.refl (Real.log (w (z ^ n)))) (Eq.refl 31); have _d18 := _d1 11 (Tropic.Step.zero Mist.kit) 31 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 31); have _d19 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))); have _d20 := _d1 12 (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) 31 _d19 (Eq.refl 31); have _d21 := _d1 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))))) (Eq.refl 31); have _d22 := _d1 14 (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))) 31 (Eq.refl (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) (Eq.refl 31); have _d23 := Tropic.Lin.req Mist.kit _d0; have _d24 := Mist.Abs.div w x (z ^ n); have _d25 := Mist.Abs.pow w z n; have _d26 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))); have _d27 := _d26 true; have _d28 := Eq.refl (Tropic.Op.mul Mist.kit (w z ^ n) (w z)); have _d29 := (fun h h_1 h_2 ↦ h_1 (h.mp h_2)) (Mist.Abs.basic w z).right ((Iff.refl ¬z = 0).mp t.nz); have _d30 := Tropic.Step.prod_nz Mist.kit (w z ^ n) (w z) (Tropic.Op.mul Mist.kit (w z ^ n) (w z)) _d28 ((fun h h_1 h_2 ↦ h_1 (h.mp h_2)) (Mist.powFacts (w z) n).left ((fun h h_1 ↦ h h_1.left) _d29)) _d29; have _d31 := Mist.Rule.eq_sign (w (x / z ^ n)) (Tropic.Op.div Mist.kit (w x) (w (z ^ n))); have _d32 := Tropic.Op.divRow Mist.kit (w x) (w (z ^ n)); have _d33 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (w x) (Tropic.Op.mul Mist.kit (w z ^ n) (w z))).mpr h_1)) h; have _d34 := Tropic.Step.prod_sign Mist.kit (w z ^ n) (w z) (Tropic.Op.mul Mist.kit (w z ^ n) (w z)) _d28; have _d35 := Mist.Rule.eq_sign (w (z ^ n)) (w z ^ n); have _d36 := (Mist.Abs.basic w z).left; have _d37 := _d34 false false ((_d35 false _d25).mp (Mist.Abs.basic w (z ^ n)).left) _d36; have _d38 := (fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit (Tropic.Op.mul Mist.kit (w z ^ n) (w z)) h h_2)) _d37 _d30; have _d39 := Tropic.Step.prod_nz Mist.kit (w x) (Tropic.Op.inv Mist.kit (w (z ^ n))) (Tropic.Op.div Mist.kit (w x) (w (z ^ n))) _d32 ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (w x) true h_1)) (Mist.Rule.bridge_pn (w x) (Tropic.Op.mul Mist.kit (w z ^ n) (w z)) false _d33 _d37)) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.inv Mist.kit (w (z ^ n))) true h_1)) ((fun h h_1 ↦ h ((Tropic.Step.inv_good Mist.kit (w (z ^ n)) (Tropic.Op.inv Mist.kit (w (z ^ n))) (Eq.refl (Tropic.Op.inv Mist.kit (w (z ^ n)))) true true).mp h_1)) ((fun h h_1 ↦ h ((_d35 true _d25).mp h_1)) ((fun h h_1 h_2 ↦ h_1 (_d34 true false h_2 h)) _d36 _d38)))); (fun h h_1 h_2 h_3 h_4 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) true (Tropic.Pack.spot (Nat.pow 31 5)) _d2 ((((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 7)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 10))).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap).swap)))).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus ((Tropic.Pack.spot (Nat.pow 31 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 31 7)).swap.plus (Tropic.Pack.spot (Nat.pow 31 13)).swap))) (_d3 (((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 7)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 10))).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap).swap)))).plus (Tropic.Pack.spot (Nat.pow 31 11))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 7)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 10))).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap).swap)))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) ((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 7)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 10))).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap).swap)))) (_d4 (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 7)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap) (_d6 (Real.log (w z ^ n)) (Tropic.Pack.spot (Nat.pow 31 0)) _d7 (Real.log (w z)) (Tropic.Pack.spot (Nat.pow 31 1)) _d8 (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) (Tropic.Pack.spot (Nat.pow 31 2)) _d10 _d9)) (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) (Tropic.Pack.spot (Nat.pow 31 3)) _d11 (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z))) (Tropic.Pack.spot (Nat.pow 31 4)) _d12 (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) (Tropic.Pack.spot (Nat.pow 31 2)) _d10 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))))) ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 7)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) (Tropic.Pack.spot (Nat.pow 31 5)) _d2 (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z))) (Tropic.Pack.spot (Nat.pow 31 4)) _d12 (Real.log (w x)) (Tropic.Pack.spot (Nat.pow 31 6)) _d13 (Tropic.Op.subRow Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))))) (((Tropic.Pack.spot (Nat.pow 31 7)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (w (x / z ^ n))) (Real.log (w z))) (Tropic.Pack.spot (Nat.pow 31 7)) _d14 (Real.log (w z)) (Tropic.Pack.spot (Nat.pow 31 1)) _d8 (Real.log (w (x / z ^ n))) (Tropic.Pack.spot (Nat.pow 31 8)) _d15 (Tropic.Op.subRow Mist.kit (Real.log (w (x / z ^ n))) (Real.log (w z)))))) (((((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 10))).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 10))).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 10))).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap) (_d6 (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n)))) (Tropic.Pack.spot (Nat.pow 31 9)) _d16 (Real.log (w (z ^ n))) (Tropic.Pack.spot (Nat.pow 31 10)) _d17 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 31 11)) _d18 (Mist.Rule.log_inv (w (z ^ n)))) (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap) (_d6 (Real.log (w x)) (Tropic.Pack.spot (Nat.pow 31 6)) _d13 (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n)))) (Tropic.Pack.spot (Nat.pow 31 9)) _d16 (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Tropic.Pack.spot (Nat.pow 31 12)) _d20 _d19))) ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) (Tropic.Pack.spot (Nat.pow 31 13)) _d21 (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))) (Tropic.Pack.spot (Nat.pow 31 14)) _d22 (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Tropic.Pack.spot (Nat.pow 31 12)) _d20 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))))) (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap).swap) (_d4 ((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap) (_d23 (Real.log (w (x / z ^ n))) (Tropic.Pack.spot (Nat.pow 31 8)) _d15 (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n)))) (Tropic.Pack.spot (Nat.pow 31 14)) _d22 (Mist.Rule.eq_log (w (x / z ^ n)) (Tropic.Op.div Mist.kit (w x) (w (z ^ n))) _d24)) ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap) (_d23 (Real.log (w (z ^ n))) (Tropic.Pack.spot (Nat.pow 31 10)) _d17 (Real.log (w z ^ n)) (Tropic.Pack.spot (Nat.pow 31 0)) _d7 (Mist.Rule.eq_log (w (z ^ n)) (w z ^ n) _d25)))))))) (Tropic.Pack.spot (Nat.pow 31 11)) (_d26 false (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 31 11)) _d18 h)) ((Tropic.Pack.spot (Nat.pow 31 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 31 7)).swap.plus (Tropic.Pack.spot (Nat.pow 31 13)).swap)) (_d3 (Tropic.Pack.spot (Nat.pow 31 3)).swap (_d27 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) (Tropic.Pack.spot (Nat.pow 31 3)) _d11 h_1) ((Tropic.Pack.spot (Nat.pow 31 7)).swap.plus (Tropic.Pack.spot (Nat.pow 31 13)).swap) (_d3 (Tropic.Pack.spot (Nat.pow 31 7)).swap (_d27 (Tropic.Op.sub Mist.kit (Real.log (w (x / z ^ n))) (Real.log (w z))) (Tropic.Pack.spot (Nat.pow 31 7)) _d14 h_2) (Tropic.Pack.spot (Nat.pow 31 13)).swap (_d27 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) (Tropic.Pack.spot (Nat.pow 31 13)) _d21 h_3)))) 0 (Tropic.checked Mist.kit _d0 (((((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 7)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 10))).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 0)).swap).swap)))).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus ((Tropic.Pack.spot (Nat.pow 31 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 31 7)).swap.plus (Tropic.Pack.spot (Nat.pow 31 13)).swap))).plus ((Tropic.Pack.spot (Nat.pow 31 5)).swap.times 1).swap) 31 (Eq.refl 31) (Eq.refl true)) h_4) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) false (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w z ^ n)) (Real.log (w z))) (Real.log (Tropic.Op.mul Mist.kit (w z ^ n) (w z)))) true (Mist.Rule.log_mul (w z ^ n) (w z) (Tropic.Op.mul Mist.kit (w z ^ n) (w z)) _d28 _d30)) (Mist.Rule.bridge_lr (w (x / z ^ n)) (w z) false ((Tropic.Op.leSub Mist.kit (w (x / z ^ n)) (w z)).mp this) ((fun h h_1 ↦ h ((_d31 true _d24).mp h_1)) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit (Tropic.Op.div Mist.kit (w x) (w (z ^ n))) h h_2)) ((_d31 false _d24).mp (Mist.Abs.basic w (x / z ^ n)).left) _d39))) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w x)) (Real.log (Tropic.Op.inv Mist.kit (w (z ^ n))))) (Real.log (Tropic.Op.div Mist.kit (w x) (w (z ^ n))))) true (Mist.Rule.log_mul (w x) (Tropic.Op.inv Mist.kit (w (z ^ n))) (Tropic.Op.div Mist.kit (w x) (w (z ^ n))) _d32 _d39)) (Mist.Rule.bridge_s (w x) (Tropic.Op.mul Mist.kit (w z ^ n) (w z)) false _d33 _d38))

lemma noeth : Noeth R R :=
  ⟨t.box.over, fun I ov le => by
    classical
    by_cases h : ∀ n : ℕ, I ≤ R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ n))
    · have : I = 0 := le_antisymm (fun _ hi =>
        (t.separated (fun n => h n hi)) ▸ zero_mem _) bot_le
      rw [this]; exact FG.zero _
    push Not at h
    have k := Nat.find_spec h
    generalize e : Nat.find h = n at k
    cases n with
    | zero => simp [le] at k
    | succ n =>
      have prev : I ≤ R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ n)) := not_not.mp (Nat.find_min h (show n < _ by omega))
      obtain ⟨x,hx,nx⟩ : ∃ x ∈ I, x ∉ R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ (n+1))) := by
        by_contra! g; exact k (fun y => g y)
      obtain ⟨y,hy,rfl⟩ := mem_mul_atom.mp (prev hx)
      have : I = R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ n)) := by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d2 := _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)); let _d3 := Weave.times y (Weave.pow z n); let _d4 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z (n.add 1))); have _d5 := Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one X) _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)); let _d6 := _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)); have _d7 := atom_mul y (Weave.pow z n); have _d8 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d6 _d7; let _d9 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)); let _d10 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)); let _d11 := _d10 n; let _d12 := _d10 (n.add 1); let _d13 := _d10 1; (fun h_1 ↦ h (Weave.eqSpan I _d0 (Weave.forward I _d0 (Weave.backward I _d0 prev)) (Weave.forward _d0 I h_1))) (Weave.m_swap (Weave.s_one X) _d0 I (Weave.m_pre (Weave.s_one X) _d0 I _d2 (Weave.backward (Weave.s_one X) _d2 (Weave.inv_ge y fun h ↦ (fun h ↦ (fun h ↦ nx (Weave.memForward _d3 _d4 h)) (_d5 (Weave.s_zero X) _d8 h (Weave.m_swap (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) _d4 (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) _d4)))) (Weave.memBackward y (Weave.s_zero X) ((Weave.van_iff y).mpr h)))) (Weave.m_prod _d2 _d0 I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) I (Weave.ident _d2) (Weave.m_swap _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) I (Weave.m_prod' _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.ident _d0) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d6 _d7)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) R I (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) R I I (Weave.memBackward _d3 I hx) (Weave.m_swap R I I ov))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) I I R (Weave.memBackward (Weave.inv y) R (Weave.local_inv R _d9 y (ring t) (Weave.memForward y R (Weave.memBackward y R hy)) fun h ↦ (fun h ↦ (fun h ↦ nx (Weave.memForward _d3 _d4 h)) (_d5 _d9 _d8 h (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) _d9 _d4 _d11 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) _d11 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z n)) _d11 (atom_pow z n))) (Weave.m_swap _d9 _d11 _d4 (Weave.m_prod' _d9 _d11 _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) R _d12 (Weave.ident _d9) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) _d11 _d12 _d13 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) _d13 (Weave.eqR _d13 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.powOneEx (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))))) (Weave.m_swap _d11 _d13 _d12 (Weave.eqR _d12 (Weave.s_mul _d11 _d13) (Weave.powAdd (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) n 1)))) (Weave.m_swap _d12 R _d4 (Weave.m_pre _d12 R _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z (n.add 1))) (Weave.backward _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z (n.add 1))) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z (n.add 1))) _d12 (atom_pow z (n.add 1)))) (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z (n.add 1))) _d4 (Weave.ident _d4))))))))) (Weave.memBackward y _d9 h))) ov)))))
      rw [this]
      exact FG.atom ..⟩

end Tick
end Disk

namespace Terrace

variable (A : Terrace q)


def C : Span X := stopDelta <| subfield (A.K.map constX)


def O : Span X := stopDelta (A.C ⊓ disk (glow q))

def π : ℂ := stopDelta A.uniformizer.choose

lemma uniform : Uniformizer q A.K A.π := by
  rw [π,stopDelta_eq]
  exact A.uniformizer.choose_spec

def z : X := constX A.π

lemma z_eq : A.z = constX A.π := rfl

lemma mem_C {x} : x ∈ A.C ↔ ∃ c ∈ A.K, constX c = x := by
  rw [C,stopDelta_eq,mem_subfield]; rfl

lemma safeC : Safe A.C := by
  rw [C,stopDelta_eq]; exact safe_subfield _

lemma zc : A.z ∈ A.C := A.mem_C.mpr ⟨_,A.uniform.1,rfl⟩

lemma nz : A.z ≠ 0 := (map_ne_zero _).mpr A.uniform.2.1

variable [FiberAPI]

lemma small_z : glow q A.z < 1 := by
  rw [z,glow_const]; exact A.uniform.2.2.1

lemma integers : Tick (glow q) A.C A.O A.z where
  safe := A.safeC
  mem {_} := by rw [O,stopDelta_eq,Span.mem_inf,mem_disk (glow_na _)]
  zf := A.zc
  nz := A.nz
  small := A.small_z
  bound := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := A.mem_C.mp hx
    rw [z,glow_const,glow_const]
    exact A.uniform.2.2.2 _ hc

lemma boxO : Box A.O := A.integers.box

lemma integral {c} (hc : c ∈ A.K) (s : v q c ≤ 1) : constX c ∈ A.O :=
  A.integers.mem.mpr ⟨A.mem_C.mpr ⟨_,hc,rfl⟩, by rwa [glow_const]⟩

lemma snowO {c} (hc : c ∈ snow q) (s : v q c ≤ 1) : constX c ∈ A.O :=
  A.integral (A.snow_le hc) s

lemma thick : Thick A.z A.O := by
  intro u hu step
  have p : Spools A.z A.O u := ⟨hu,step⟩
  choose c hc e using fun i => A.mem_C.mp (A.integers.le
    (p.mem (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul A.O (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); (fun h_1 ↦ h (Weave.forward _d0 A.O h_1)) (Weave.m_prod' _d0 (Weave.s_one X) A.O (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) A.O A.O (Weave.ident _d0) (Weave.memBackward A.z A.O (Tick.rz (integers A))) (boxO A).2)))) i))
  obtain ⟨x,hx,h⟩ := A.complete _ ((glow q).pos A.nz) A.small_z c
    (fun i => ⟨hc i,by rw [← glow_const,map_sub,e,e]; exact ((A.integers.power _).mp (step i)).2⟩)
  have s (i) : constX x - u i ∈ A.O * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z ^ i)) := by
    rw [A.integers.power,← e,← map_sub,glow_const]
    exact ⟨A.mem_C.mpr ⟨_,sub_mem hx (hc _),rfl⟩,h _⟩
  exact ⟨_,by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul A.O (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)); let _d1 := Weave.minus (DFunLike.coe constX x) (u (OfNat.ofNat 0)); let _d2 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) 0; have _d3 := Weave.powZeroEx (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); have _d4 := Weave.backward _d2; have _d5 := atom_pow A.z 0; have _d6 := Weave.ident _d0; (fun h_1 ↦ h (Weave.memForward (DFunLike.coe constX x) A.O h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX x)) (Weave.s_one X) A.O _d0 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX x)) (Weave.s_one X) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u (OfNat.ofNat 0))) (Weave.triangleZ _d1 (u (OfNat.ofNat 0)) (DFunLike.coe constX x) (Weave.minus_eq (DFunLike.coe constX x) (u (OfNat.ofNat 0)))) (Weave.memBackward _d1 _d0 (s (OfNat.ofNat 0))) (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u (OfNat.ofNat 0))) _d0 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u (OfNat.ofNat 0))) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)) _d2 (Weave.backward (Weave.s_one X) _d2 (Weave.eqR _d2 (Weave.s_one X) _d3)) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)) _d2 _d5))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u (OfNat.ofNat 0))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)) _d0 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u (OfNat.ofNat 0))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)) _d0 A.O (Weave.memBackward (u (OfNat.ofNat 0)) A.O hu) _d6))))) (Weave.m_prod' _d0 (Weave.s_one X) A.O (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)) A.O _d2 _d6 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z 0)) _d2 _d5)) (Weave.m_swap _d2 A.O A.O (Weave.m_pre _d2 A.O A.O (Weave.s_one X) (_d4 (Weave.s_one X) (Weave.eqL _d2 (Weave.s_one X) _d3)) (Weave.m_swap A.O (Weave.s_one X) A.O (Weave.m_refl A.O))))))),s⟩

end Terrace
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Noeth -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

def ACC (R M : Span F) : Prop :=
  ∀ f : ℕ → Span F, Monotone f →
    (∀ n, Over R (f n)) → (∀ n, f n ≤ M) → ∃ n, f (n+1) ≤ f n

lemma ACC.maximal (h : ACC R M) {p : Span F → Prop}
    (sub : ∀ ⦃N⦄, p N → Over R N ∧ N ≤ M) (ne : ∃ N, p N) :
    ∃ N, p N ∧ ∀ ⦃L⦄, p L → N ≤ L → L ≤ N := by
  by_contra! bad
  have s (x : Subtype p) : ∃ y : Subtype p, x.val ≤ y.val ∧ ¬y.val ≤ x.val := by
    obtain ⟨y,hy,g⟩ := bad x.val x.prop
    exact ⟨⟨y,hy⟩,g⟩
  choose f a b using s
  obtain ⟨x,hx⟩ := ne
  let t : ℕ → Subtype p := Nat.rec ⟨x,hx⟩ (fun _ => f)
  obtain ⟨n,g⟩ := h (fun n => (t n).val) (monotone_nat_of_le_succ fun n => a (t n))
    (fun n => (sub (t n).prop).1) (fun n => (sub (t n).prop).2)
  exact b _ g

lemma noeth_of_acc (r : Box R) (o : Over R M) (h : ACC R M) : Noeth R M := by
  refine ⟨o, fun N n le => ?_⟩
  obtain ⟨L,⟨g,v⟩,max⟩ := h.maximal (p := fun L => FG R L ∧ L ≤ N)
    (fun _ ⟨g,v⟩ => ⟨g.overF r, v.trans le⟩)
    ⟨0, FG.zero _, bot_le⟩
  have e : N ≤ L := by
    intro x hx
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); have _d1 := Weave.ident _d0; let _d2 := Weave.s_add L _d0; (fun h_1 ↦ h (Weave.memForward x L h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) L _d0 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 R (Weave.backward (Weave.s_one F) R r.1) _d1)) (Weave.m_pre _d0 (Weave.s_one F) L _d2 (Weave.backward _d0 _d2 (Weave.addRight L _d0)) (Weave.backward _d2 L (max (And.intro (FG.add g (FG.atom R x)) (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.forward _d2 N h_1)) (Weave.m_join _d2 (Weave.s_one F) N L _d0 (Weave.ident _d2) (Weave.backward L N v) (Weave.m_prod' _d0 (Weave.s_one F) N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R N _d1 (Weave.memBackward x N hx) n)))) (Weave.forward L _d2 (Weave.backward L _d2 (Weave.addLeft L _d0)))))))))
  rwa [le_antisymm e v]

namespace Noeth

lemma fg (h : Noeth R M) : FG R M := h.small h.over le_rfl

lemma sub (h : Noeth R M) (n : Over R N) (le : N ≤ M) : Noeth R N :=
  ⟨n, fun _ o w => h.small o (w.trans le)⟩

lemma directed (h : Noeth R M) (r : Box R) {ι : Sort*} [Nonempty ι] {f : ι → Span F}
    (d : Directed (· ≤ ·) f) (o : ∀ i, Over R (f i)) (le : ∀ i, f i ≤ M) :
    ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨i,g⟩ := (h.small (Over.iSup o) (iSup_le le)).compact r d o le_rfl
  exact ⟨i, iSup_le_iff.mp g⟩

lemma acc (h : Noeth R M) (r : Box R) : ACC R M := by
  intro f m o le
  obtain ⟨i,g⟩ := h.directed r m.directed_le o le
  exact ⟨i,g _⟩

lemma zero (R : Span F) : Noeth R 0 :=
  ⟨by focus (rename_i _ri0; exact (Weave.m_swap (Weave.s_zero F) R (Weave.s_zero F) (Weave.m_zero R (Weave.s_zero F)))), fun _ _ le => by rw [le_bot_iff.mp le]; exact FG.zero R⟩




lemma joint (h : Noeth R M) (r : Box R) (o : Over R L) (n : Over R N)
    (glue : Noeth R (L ⊓ N)) (le : L ≤ N + M) :
    Noeth R L := by
  refine noeth_of_acc r o ?_
  intro f u b v
  have d : Monotone (fun i => f i ⊓ N) := fun _ _ q => by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.backward (Weave.s_inf (f _ri1) N); (fun h_1 ↦ h (Weave.forward (Weave.s_inf (f _ri1) N) (Weave.s_inf (f _ri2) N) h_1)) (Weave.m_meet (Weave.s_inf (f _ri1) N) (Weave.s_one F) (Weave.s_inf (f _ri2) N) (f _ri2) N (Weave.ident (Weave.s_inf (f _ri2) N)) (Weave.m_pre (Weave.s_inf (f _ri1) N) (Weave.s_one F) (f _ri2) (f _ri1) (_d0 (f _ri1) (Weave.infLeft (f _ri1) N)) (Weave.backward (f _ri1) (f _ri2) (u q))) (_d0 N (Weave.infRight (f _ri1) N)))))
  have e : Monotone (fun i => (N + f i) ⊓ M) := fun _ _ q => by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_inf (Weave.s_add N (f _ri1)) M; let _d1 := Weave.s_inf (Weave.s_add N (f _ri2)) M; have _d2 := Weave.backward _d0; (fun h_1 ↦ h (Weave.forward _d0 _d1 h_1)) (Weave.m_meet _d0 (Weave.s_one F) _d1 (Weave.s_add N (f _ri2)) M (Weave.ident _d1) (Weave.m_pre _d0 (Weave.s_one F) (Weave.s_add N (f _ri2)) (Weave.s_add N (f _ri1)) (_d2 (Weave.s_add N (f _ri1)) (Weave.infLeft (Weave.s_add N (f _ri1)) M)) (Weave.m_join (Weave.s_add N (f _ri1)) (Weave.s_one F) (Weave.s_add N (f _ri2)) N (f _ri1) (Weave.ident (Weave.s_add N (f _ri1))) (Weave.backward N (Weave.s_add N (f _ri2)) (Weave.addLeft N (f _ri2))) (Weave.m_pre (f _ri1) (Weave.s_one F) (Weave.s_add N (f _ri2)) (f _ri2) (Weave.backward (f _ri1) (f _ri2) (u q)) (Weave.backward (f _ri2) (Weave.s_add N (f _ri2)) (Weave.addRight N (f _ri2)))))) (_d2 M (Weave.infRight (Weave.s_add N (f _ri1)) M)))))
  obtain ⟨i,a⟩ := glue.directed r d.directed_le
    (fun k => by focus (rename_i _ri0; exact (have _d0 := Weave.m_swap (Weave.s_inf (f k) N) R; have _d1 := Weave.m_pre (Weave.s_inf (f k) N) R; have _d2 := Weave.backward (Weave.s_inf (f k) N); Weave.m_meet R (Weave.s_inf (f k) N) (Weave.s_inf (f k) N) (f k) N (Weave.ident (Weave.s_inf (f k) N)) (_d0 (f k) (_d1 (f k) (f k) (_d2 (f k) (Weave.infLeft (f k) N)) (Weave.m_swap R (f k) (f k) (b k)))) (_d0 N (_d1 N N (_d2 N (Weave.infRight (f k) N)) (Weave.m_swap R N N n)))))) (fun k => by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.backward (Weave.s_inf (f k) N); (fun h_1 ↦ h (Weave.forward (Weave.s_inf (f k) N) (Weave.s_inf L N) h_1)) (Weave.m_meet (Weave.s_inf (f k) N) (Weave.s_one F) (Weave.s_inf L N) L N (Weave.ident (Weave.s_inf L N)) (Weave.m_pre (Weave.s_inf (f k) N) (Weave.s_one F) L (f k) (_d0 (f k) (Weave.infLeft (f k) N)) (Weave.backward (f k) L (v k))) (_d0 N (Weave.infRight (f k) N))))))
  obtain ⟨j,c⟩ := h.directed r e.directed_le
    (fun k => by focus (rename_i _ri0; exact (let _d0 := Weave.s_inf (Weave.s_add N (f k)) M; have _d1 := Weave.m_swap _d0 R; have _d2 := Weave.m_pre _d0 R; have _d3 := Weave.backward _d0; Weave.m_meet R _d0 _d0 (Weave.s_add N (f k)) M (Weave.ident _d0) (_d1 (Weave.s_add N (f k)) (_d2 (Weave.s_add N (f k)) (Weave.s_add N (f k)) (_d3 (Weave.s_add N (f k)) (Weave.infLeft (Weave.s_add N (f k)) M)) (Weave.m_join (Weave.s_add N (f k)) R (Weave.s_add N (f k)) N (f k) (Weave.ident (Weave.s_add N (f k))) (Weave.m_post N R (Weave.s_add N (f k)) N (Weave.m_swap R N N n) (Weave.backward N (Weave.s_add N (f k)) (Weave.addLeft N (f k)))) (Weave.m_post (f k) R (Weave.s_add N (f k)) (f k) (Weave.m_swap R (f k) (f k) (b k)) (Weave.backward (f k) (Weave.s_add N (f k)) (Weave.addRight N (f k))))))) (_d1 M (_d2 M M (_d3 M (Weave.infRight (Weave.s_add N (f k)) M)) (Weave.m_swap R M M h.1)))))) (fun _ => inf_le_right)
  let k := i ⊔ j
  have cap : f (k+1) ⊓ N ≤ f k ⊓ N := (a _).trans (d le_sup_left)
  have cup : (N + f (k+1)) ⊓ M ≤ (N + f k) ⊓ M := (c _).trans (e le_sup_right)
  have up := u (Nat.le_succ k)
  have mid : N + f k = N + f (k+1) :=
    eq_of_le_of_inf_le_of_sup_le (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add N (f (k + OfNat.ofNat 1)); (fun h_1 ↦ h (Weave.forward (Weave.s_add N (f k)) _d0 h_1)) (Weave.m_join (Weave.s_add N (f k)) (Weave.s_one F) _d0 N (f k) (Weave.ident (Weave.s_add N (f k))) (Weave.backward N _d0 (Weave.addLeft N (f (k + OfNat.ofNat 1)))) (Weave.m_pre (f k) (Weave.s_one F) _d0 (f (k + OfNat.ofNat 1)) (Weave.backward (f k) (f (k + OfNat.ofNat 1)) up) (Weave.backward (f (k + OfNat.ofNat 1)) _d0 (Weave.addRight N (f (k + OfNat.ofNat 1))))))))) cup (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add N (f (k + OfNat.ofNat 1)); let _d1 := Weave.s_add _d0 M; let _d2 := Weave.s_add (Weave.s_add N (f k)) M; (fun h_1 ↦ h (Weave.forward _d1 _d2 h_1)) (Weave.m_pre _d1 (Weave.s_one F) _d2 (Weave.s_add N M) (Weave.m_join _d1 (Weave.s_one F) (Weave.s_add N M) _d0 M (Weave.ident _d1) (Weave.m_join _d0 (Weave.s_one F) (Weave.s_add N M) N (f (k + OfNat.ofNat 1)) (Weave.ident _d0) (Weave.backward N (Weave.s_add N M) (Weave.addLeft N M)) (Weave.m_pre (f (k + OfNat.ofNat 1)) (Weave.s_one F) (Weave.s_add N M) L (Weave.backward (f (k + OfNat.ofNat 1)) L (v (k + OfNat.ofNat 1))) (Weave.backward L (Weave.s_add N M) le))) (Weave.backward M (Weave.s_add N M) (Weave.addRight N M))) (Weave.m_join (Weave.s_add N M) (Weave.s_one F) _d2 N M (Weave.ident (Weave.s_add N M)) (Weave.m_pre N (Weave.s_one F) _d2 (Weave.s_add N (f k)) (Weave.backward N (Weave.s_add N (f k)) (Weave.addLeft N (f k))) (Weave.backward (Weave.s_add N (f k)) _d2 (Weave.addLeft (Weave.s_add N (f k)) M))) (Weave.backward M _d2 (Weave.addRight (Weave.s_add N (f k)) M)))))))
  exact ⟨k, (eq_of_le_of_inf_le_of_sup_le up cap (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (f k.succ) N; have _d1 := Weave.m_pre _d0 (Weave.s_one F); let _d2 := Weave.s_add N (f k.succ); (fun h_1 ↦ h (Weave.forward _d0 (Weave.s_add (f k) N) h_1)) (_d1 (Weave.s_add (f k) N) (Weave.s_add N (f k)) (_d1 (Weave.s_add N (f k)) _d2 (Weave.m_join _d0 (Weave.s_one F) _d2 (f k.succ) N (Weave.ident _d0) (Weave.backward (f k.succ) _d2 (Weave.addRight N (f k.succ))) (Weave.backward N _d2 (Weave.addLeft N (f k.succ)))) (Weave.backward _d2 (Weave.s_add N (f k)) (Weave.eqR (Weave.s_add N (f k)) _d2 mid))) (Weave.m_join (Weave.s_add N (f k)) (Weave.s_one F) (Weave.s_add (f k) N) N (f k) (Weave.ident (Weave.s_add N (f k))) (Weave.backward N (Weave.s_add (f k) N) (Weave.addRight (f k) N)) (Weave.backward (f k) (Weave.s_add (f k) N) (Weave.addLeft (f k) N)))))))).ge⟩

lemma weave (h : Noeth R M) (r : Box R) (o : Over R L) (n : Over R N)
    (le : L ≤ N + M) (disj : L ⊓ N ≤ 0) : Noeth R L :=
  h.joint r o n ((zero R).sub (by focus (rename_i _ri0; exact (Weave.m_swap (Weave.s_inf L N) R (Weave.s_inf L N) (Weave.m_pre (Weave.s_inf L N) R (Weave.s_inf L N) (Weave.s_zero F) (Weave.backward (Weave.s_inf L N) (Weave.s_zero F) disj) (Weave.m_zero R (Weave.s_inf L N)))))) disj) le

lemma add (h : Noeth R M) (g : Noeth R N) (r : Box R) : Noeth R (M + N) :=
  g.joint r (by focus (rename_i _ri0; exact (Weave.m_swap (Weave.s_add M N) R (Weave.s_add M N) (Weave.m_join (Weave.s_add M N) R (Weave.s_add M N) M N (Weave.ident (Weave.s_add M N)) (Weave.m_post M R (Weave.s_add M N) M (Weave.m_swap R M M h.1) (Weave.backward M (Weave.s_add M N) (Weave.addLeft M N))) (Weave.m_post N R (Weave.s_add M N) N (Weave.m_swap R N N g.1) (Weave.backward N (Weave.s_add M N) (Weave.addRight M N))))))) h.over (h.sub (by focus (rename_i _ri0; exact (let _d0 := Weave.s_inf (Weave.s_add M N) M; Weave.m_post R _d0 _d0 M (Weave.m_swap _d0 R M (Weave.m_pre _d0 R M M (Weave.backward _d0 M (Weave.infRight (Weave.s_add M N) M)) (Weave.m_swap R M M h.1))) (Weave.m_meet M (Weave.s_one F) _d0 (Weave.s_add M N) M (Weave.ident _d0) (Weave.backward M (Weave.s_add M N) (Weave.addLeft M N)) (Weave.m_refl M))))) inf_le_right) le_rfl

lemma enlarge (h : Noeth R M) (r : Box R) (s : Box S) (le : R ≤ S)
    (e : Over S M) : Noeth S M :=
  ⟨e, fun _ o v => (h.small (by focus (rename_i _ri0 _ri1; exact (Weave.m_pre R _ri1 _ri1 S (Weave.backward R S le) o))) v).enlarge r s le o⟩

lemma mul_atom (h : Noeth R M) (x : F) : Noeth R (M * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) := by
  by_cases nx : x = 0
  · rw [nx,atom_zero,mul_zero]
    exact zero R
  refine ⟨by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); have _d1 := Weave.ident _d0; Weave.m_swap _d0 R _d0 (Weave.m_prod _d0 R _d0 M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M _d1 (Weave.m_swap R M M h.1) (Weave.m_swap M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 _d1)))), fun N _ _ => ?_⟩
  have g : FG R (N * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x⁻¹))) := h.small (by focus (rename_i _ri0 _ri1 _; exact (let _d0 := Weave.s_mul N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d1 := Weave.ident _d0; Weave.m_swap _d0 R _d0 (Weave.m_prod _d0 R _d0 N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) N _d1 (Weave.m_swap R N N _ri1) (Weave.m_swap N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d0 _d1))))) (by focus (rename_i _ri0 _ _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); let _d1 := Weave.s_mul M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); (fun h_1 ↦ h (Weave.forward _d0 M h_1)) (Weave.m_prod _d0 (Weave.s_one F) M N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 (Weave.ident _d0) (Weave.backward N _d1 _ri2) (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) M (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M _d2 (Weave.ident _d1) (Weave.ident _d2) (Weave.m_swap _d2 M M (Weave.m_pre _d2 M M (Weave.s_one F) (Weave.backward _d2 (Weave.s_one F) (Weave.inv_le x)) (Weave.m_swap M (Weave.s_one F) M (Weave.m_refl M))))))))))
  rw [show N = N * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x⁻¹)) * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) by focus (rename_i _ri0 _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); let _d1 := Weave.s_mul _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d3 := Weave.ident _d2; have _d4 := Weave.ident _d0; have _d5 := Weave.m_swap _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); have _d6 := Weave.ident _d1; (fun h_1 ↦ h (Weave.eqSpan N _d1 (Weave.forward N _d1 (Weave.m_swap (Weave.s_one F) N _d1 (Weave.m_pre (Weave.s_one F) N _d1 _d2 (Weave.backward (Weave.s_one F) _d2 (Weave.inv_ge x fun h ↦ (fun h ↦ nx ((Weave.van_iff x).mp (Weave.memForward x (Weave.s_zero F) h))) (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr h)))) (Weave.m_prod' _d2 N _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 _d3 (Weave.m_swap N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d0 _d4) (_d5 _d1 _d6))))) (Weave.forward _d1 N h_1))) (Weave.m_prod _d1 (Weave.s_one F) N _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 _d6 (Weave.m_refl _d0) (_d5 N (Weave.m_prod' _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) N _d2 _d4 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d2 _d3) (Weave.m_swap _d2 N N (Weave.m_pre _d2 N N (Weave.s_one F) (Weave.backward _d2 (Weave.s_one F) (Weave.inv_le x)) (Weave.m_swap N (Weave.s_one F) N (Weave.m_refl N)))))))))]
  exact g.mul_atom x

lemma mul_via (h : Noeth R (M * S)) (g : FG S N) (r : Box R) : Noeth R (M * N) := by
  refine FG.induction (p := fun N => Noeth R (M * N)) ?_ ?_ g
  · rw [mul_zero]; exact zero _
  · intro L _ k x
    rw [mul_add, ← mul_assoc]
    exact add (h.mul_atom _) k r

lemma trans (h : Noeth R S) (g : FG S M) (r : Box R) : Noeth R M := by
  rw [← one_mul M]
  exact mul_via (by simpa) g r

lemma mul (h : Noeth R M) (g : FG R N) (r : Box R) : Noeth R (M * N) :=
  mul_via (by rwa [show M * R = M by focus (rename_i _ri0; exact (have _d0 := Weave.ident (Weave.s_mul M R); Weave.eqSpan (Weave.s_mul M R) M (Weave.forward (Weave.s_mul M R) M (Weave.m_prod (Weave.s_mul M R) (Weave.s_one F) M M R M _d0 (Weave.m_refl M) h.1)) (Weave.forward M (Weave.s_mul M R) (Weave.m_swap (Weave.s_one F) M (Weave.s_mul M R) (Weave.m_pre (Weave.s_one F) M (Weave.s_mul M R) R (Weave.backward (Weave.s_one F) R r.1) (Weave.m_swap M R (Weave.s_mul M R) _d0))))))]) g r

lemma ring_of_nonzero (h : Noeth R M) (r : Box R) (ne : M ≠ 0) : Noeth R R := by
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ ne (Weave.eqSpan M (Weave.s_zero F) (Weave.forward M (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.backward M (Weave.s_zero F) h))) (Weave.forward (Weave.s_zero F) M (Weave.m_zero (Weave.s_one F) M))))) : ¬M ≤ 0)
  exact (h.mul_atom x⁻¹).sub r.over (by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d2 := Weave.ident _d0; have _d3 := Weave.m_swap M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d0 _d2; (fun h ↦ h_1 (Weave.forward R _d0 h)) (Weave.m_swap (Weave.s_one F) R _d0 (Weave.m_pre (Weave.s_one F) R _d0 _d0 (Weave.m_pre (Weave.s_one F) (Weave.s_one F) _d0 _d1 (Weave.backward (Weave.s_one F) _d1 (Weave.inv_ge x fun h ↦ (fun h ↦ nx (Weave.memForward x (Weave.s_zero F) h)) (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr h)))) (Weave.m_prod _d1 (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) M (Weave.ident _d1) (Weave.memBackward x M hx) _d3)) (Weave.m_prod _d0 R _d0 M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) M _d2 (Weave.m_swap R M M h.1) _d3))))))

lemma den {s : Set F} (h : Noeth R M) (d : Denom R s) :
    Noeth (den R s) (den M s) := by
  refine ⟨d.overD h.over, fun N n le => ?_⟩
  rw [← d.contract h.over n le]
  exact (h.small (by focus (rename_i _ri0; exact (have _d0 := Weave.m_swap (Weave.s_inf M N); have _d1 := Weave.m_pre (Weave.s_inf M N); have _d2 := Weave.backward (Weave.s_inf M N); Weave.m_meet R (Weave.s_inf M N) (Weave.s_inf M N) M N (Weave.ident (Weave.s_inf M N)) (_d0 R M (_d1 R M M (_d2 M (Weave.infLeft M N)) (Weave.m_swap R M M h.1))) (Weave.m_pre R (Weave.s_inf M N) N (Silk.den R s) (Weave.backward R (Silk.den R s) (Denom.le_den d)) (_d0 (Silk.den R s) N (_d1 (Silk.den R s) N N (_d2 N (Weave.infRight M N)) (Weave.m_swap (Silk.den R s) N N n))))))) inf_le_left).den d

lemma loc (h : Noeth R M) (p : PrimeAt R P) :
    Noeth (loc R P) (loc R P * M) := by
  rw [p.loc_mul_eq_den h.over]
  exact h.den p.surround

lemma loc_self (h : Noeth R R) (p : PrimeAt R P) :
    Noeth (Silk.loc R P) (Silk.loc R P) :=
  h.den p.surround

lemma of_fg (h : Noeth R R) (r : Box R) (g : FG R M) : Noeth R M := h.trans g r

end Noeth

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Guard -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}


def harbor (q : Primes) : Subgroup CX := (rise q).range.comap (Duo.baseHom cyclC)

lemma mem_harbor {a} : a ∈ harbor q ↔ ∃ τ, rise q τ = a.base := Iff.rfl

lemma harbor_base {a : CX} (h : a.base = 1) : a ∈ harbor q :=
  mem_harbor.mpr ⟨1,(map_one _).trans h.symm⟩

lemma harbor_isometry {a} (h : a ∈ harbor q) (c : ℂ) : v q (a.base c) = v q c := by
  obtain ⟨τ,e⟩ := mem_harbor.mp h
  rw [← e,v_rise]

namespace Terrace

variable (A : Terrace q)

def guard : Subgroup CX where
  carrier := {a | Duo.diag cyclC a.base = a ∧ ∀ c ∈ A.K, a.base c = c}
  one_mem' := ⟨map_one _,fun _ _ => rfl⟩
  mul_mem' {x y} hx hy := ⟨by rw [Duo.mul_base,map_mul,hx.1,hy.1],
    fun c h => by change x.base (y.base c) = c; rw [hy.2 c h,hx.2 c h]⟩
  inv_mem' {x} hx := ⟨by rw [Duo.inv_base,map_inv,hx.1],
    fun c h => by simpa using congrArg x.base.symm (hx.2 c h).symm⟩

lemma guard_mem {a} :
    a ∈ A.guard ↔ Duo.diag cyclC a.base = a ∧ ∀ c ∈ A.K, a.base c = c := Iff.rfl

lemma guard_rise {a} (h : a ∈ A.guard) :
    ∃ τ ∈ inertia q, rise q τ = a.base :=
  rise_onto q _ (fun c hc => h.2 c (A.snow_le hc))

lemma guard_le : A.guard ≤ harbor q := by
  intro a h
  obtain ⟨τ,_,e⟩ := A.guard_rise h
  exact mem_harbor.mpr ⟨τ,e⟩

lemma guard_integral {a} (h : a ∈ A.guard) : a.ga ∈ Set.range ig :=
  by rw [← h.1]; exact ⟨_,rfl⟩

lemma guard_base (B : Terrace q) {a} (h : a ∈ A.guard) : ∀ c ∈ B.K, a.base c ∈ B.K :=
  let ⟨_,i,e⟩ := A.guard_rise h
  e ▸ B.inert i

variable [FiberAPI]

lemma quiet {x} : Quiet A.guard x ↔ x ∈ based A.K :=
  ⟨fun h => based_iff.mpr fun _ e => h ⟨rfl,e⟩,
   fun h _ g => by rw [← g.1]; exact based_iff.mp h _ g.2⟩

lemma rolls (B : Terrace q) {R : Span X} (h : ∀ x ∈ R, x ∈ based B.K) : Rolls A.guard R := by
  obtain ⟨s,hs,es⟩ := B.small
  let := hs.fintype
  refine Rolls.of_code (c := fun a (c : s) => a.base c.val) ?_ ?_
  · refine (Set.Finite.pi' (fun c : s => finite_rise q c.val)).subset ?_
    rintro _ ⟨a,ha,rfl⟩ c
    obtain ⟨τ,i,e⟩ := A.guard_rise ha
    exact ⟨⟨τ,i⟩,congrArg (· c.val) e⟩
  intro a ha b hb e x hx
  rw [← inv_smul_eq_iff, ← mul_smul]
  have hab := A.guard.mul_mem (A.guard.inv_mem hb) ha
  refine B.quiet.mpr (h x hx) ⟨hab.1, ?_⟩
  have hk : B.K ≤
      (b⁻¹*a).base.toRingEquiv.toRingHom.eqLocusField (.id ℂ) := by
    rw [es]
    refine sup_le (fun c hc => hab.2 c (A.snow_le hc)) (Subfield.closure_le.mpr ?_)
    intro c hc
    change b.base.symm (a.base c) = c
    rw [show a.base c = b.base c from congrFun e ⟨c,hc⟩, AlgEquiv.symm_apply_apply]
  exact fun _ hc => hk hc

lemma based_some (q) (x : X) : ∃ A : Terrace q, x ∈ based A.K := by
  obtain ⟨_,hs,h⟩ := Passive.based_fg x
  obtain ⟨A,e⟩ := cofinal hs q
  exact ⟨A,based_mono e h⟩

lemma orbit (x : X) : ((fun a : CX => a • x) '' A.guard).Finite := by
  obtain ⟨B,h⟩ := based_some q x
  exact (A.rolls B (fun _ => mem_subfield.mp)).orbit (mem_subfield.mpr h)

lemma staysO (B : Terrace q) : Stays A.guard B.O := by
  intro a ha x hx
  obtain ⟨cc,hs⟩ := B.integers.mem.mp hx
  obtain ⟨c,hc,rfl⟩ := B.mem_C.mp cc
  rw [glow_const] at hs
  rw [smul_constX]
  exact B.integral (A.guard_base B ha c hc) (by rwa [harbor_isometry (A.guard_le ha)])

end Terrace

lemma Rolls.noeth {H : Subgroup CX} {R S : Span X} (r : Rolls H S)
    (stay : Stays H S) (s : Box S)
    (inv : hush H S ≤ R) (le : R ≤ S) (b : Box R) (n : Noeth R R) :
    Noeth R S := by
  obtain ⟨t,h⟩ := r.small stay s
  have := n.of_fg b (FG.hull R t.finite_toSet)
  exact this.sub (by exact (Weave.m_pre R S S S (Weave.backward R S le) s.2)) (by exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul R (hull (SetLike.coe t)); let _d1 := Weave.s_mul (hush H S) (hull (SetLike.coe t)); (fun h ↦ h_1 (Weave.forward S _d0 h)) (Weave.m_pre S (Weave.s_one X) _d0 _d1 (Weave.backward S _d1 h) (Weave.m_prod _d1 (Weave.s_one X) _d0 (hush H S) (hull (SetLike.coe t)) R (Weave.ident _d1) (Weave.backward (hush H S) R inv) (Weave.m_swap R (hull (SetLike.coe t)) _d0 (Weave.ident _d0))))))

namespace Terrace
variable {A B : Terrace q} [FiberAPI]

omit [FiberAPI] in
lemma monoC (h : A ≤ B) : A.C ≤ B.C := by
  intro x hx
  obtain ⟨c,hc,rfl⟩ := A.mem_C.mp hx
  exact B.mem_C.mpr ⟨_,mono h hc,rfl⟩

lemma monoO (h : A ≤ B) : A.O ≤ B.O := by
  intro x hx
  obtain ⟨c,s⟩ := A.integers.mem.mp hx
  exact B.integers.mem.mpr ⟨monoC h c,s⟩

lemma finiteO (h : A ≤ B) : FG A.O B.O := by
  have rolls : Rolls A.guard B.O := by
    refine A.rolls B fun x hx => ?_
    obtain ⟨c,hc,rfl⟩ := B.mem_C.mp (B.integers.le hx)
    exact constX_mem_based.mpr hc
  have le : hush A.guard B.O ≤ A.O := by
    intro x hx
    obtain ⟨xo,quiet⟩ := mem_hush.mp hx
    obtain ⟨xc,s⟩ := B.integers.mem.mp xo
    obtain ⟨c,_,rfl⟩ := B.mem_C.mp xc
    exact A.integral (constX_mem_based.mp (A.quiet.mp quiet)) (by rwa [glow_const] at s)
  exact (rolls.noeth (A.staysO B) B.boxO le (monoO h) A.boxO A.integers.noeth).fg




lemma descent {S : Span X}
    (hs : ∀ x ∈ S, x ∈ based B.K) (st : Stays A.guard S) (ov : Over B.O S) :
    S ≤ B.C * hush A.guard S := by
  refine (A.rolls B hs).descent st B.boxO ov (A.staysO B) ?_ B.safeC B.integers.le
  intro a ha fixed x hx
  refine (B.quiet.mpr (hs x hx)) ⟨ha.1,?_⟩
  have f (c) (hc : c ∈ B.K) (h : v q c ≤ 1) : a.base c = c :=
    constX.injective ((smul_constX a c).symm.trans (fixed (B.integral hc h)))
  intro c hc
  by_cases h : v q c ≤ 1
  · exact f c hc h
  rw [← inv_inj,← map_inv₀]
  exact f _ (inv_mem hc) (by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h_1 ↦ let _d0 := Tropic.Basis.mk 17 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 1 (fun h ↦ Real.log (Tropic.Step.one Mist.kit)) fun h ↦ Real.log ((v q) c⁻¹))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) c)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log ((v q) c)) (Tropic.fork Mist.kit 5 (fun h ↦ Real.log (Tropic.Op.inv Mist.kit ((v q) c))) fun h ↦ Tropic.Step.zero Mist.kit))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit))) 17 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 17); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 17 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 17); have _d8 := _d1 2 (Real.log ((v q) c⁻¹)) 17 (Eq.refl (Real.log ((v q) c⁻¹))) (Eq.refl 17); have _d9 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log ((v q) c)) (Real.log (Tropic.Step.one Mist.kit))) 17 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) c)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 17); have _d10 := _d1 4 (Real.log ((v q) c)) 17 (Eq.refl (Real.log ((v q) c))) (Eq.refl 17); have _d11 := _d1 5 (Real.log (Tropic.Op.inv Mist.kit ((v q) c))) 17 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit ((v q) c)))) (Eq.refl 17); have _d12 := _d1 6 (Tropic.Step.zero Mist.kit) 17 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 17); have _d13 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit))); have _d14 := _d13 false; (fun h h_2 h_3 h_4 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 17 0)) _d2 (((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 2)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 1)).times 2).plus (Tropic.Pack.spot (Nat.pow 17 3)))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 2)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap) (_d3 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 2)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 2)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)) (_d4 ((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 17 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 17 1)) _d7 (Real.log ((v q) c⁻¹)) (Tropic.Pack.spot (Nat.pow 17 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit))))) (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log ((v q) c)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 17 3)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 17 1)) _d7 (Real.log ((v q) c)) (Tropic.Pack.spot (Nat.pow 17 4)) _d10 (Tropic.Op.subRow Mist.kit (Real.log ((v q) c)) (Real.log (Tropic.Step.one Mist.kit)))))) ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 2)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap) (_d6 (Real.log (Tropic.Op.inv Mist.kit ((v q) c))) (Tropic.Pack.spot (Nat.pow 17 5)) _d11 (Real.log ((v q) c)) (Tropic.Pack.spot (Nat.pow 17 4)) _d10 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 17 6)) _d12 (Mist.Rule.log_inv ((v q) c)))) ((Tropic.Pack.spot (Nat.pow 17 2)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 17 2)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap) (Tropic.Lin.req Mist.kit _d0 (Real.log ((v q) c⁻¹)) (Tropic.Pack.spot (Nat.pow 17 2)) _d8 (Real.log (Tropic.Op.inv Mist.kit ((v q) c))) (Tropic.Pack.spot (Nat.pow 17 5)) _d11 (Mist.Rule.eq_log ((v q) c⁻¹) (Tropic.Op.inv Mist.kit ((v q) c)) (Mist.Abs.inv (v q) c))))))) (Tropic.Pack.spot (Nat.pow 17 6)).swap (_d13 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 17 6)) _d12 h)) (((Tropic.Pack.spot (Nat.pow 17 1)).times 2).plus (Tropic.Pack.spot (Nat.pow 17 3))) (_d3 ((Tropic.Pack.spot (Nat.pow 17 1)).times 2) (Tropic.Lin.times Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) c⁻¹)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 17 1)) (_d14 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 17 1)) _d7 h_2) 2) (Tropic.Pack.spot (Nat.pow 17 3)) (_d14 (Tropic.Op.sub Mist.kit (Real.log ((v q) c)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 17 3)) _d9 h_3))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 2)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 1)).times 2).plus (Tropic.Pack.spot (Nat.pow 17 3)))).plus ((Tropic.Pack.spot (Nat.pow 17 0)).swap.times 1).swap) 17 (Eq.refl 17) (Eq.refl true)) h_4) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_l ((v q) c) (Tropic.Step.one Mist.kit) false ((fun h ↦ Classical.byContradiction fun h_2 ↦ h (Tropic.Step.sign_cover Mist.kit (Tropic.Op.sub Mist.kit ((v q) c) (Tropic.Step.one Mist.kit)) h_2)) ((fun h h_2 ↦ h ((Tropic.Op.leSub Mist.kit ((v q) c) (Tropic.Step.one Mist.kit)).mpr h_2)) ((Iff.refl ¬(v q) c ≤ 1).mp h))) (Tropic.Step.pos_one Mist.kit)) (Mist.Rule.bridge_s ((v q) c⁻¹) (Tropic.Step.one Mist.kit) false ((fun h h_2 ↦ h ((Tropic.Op.leSub Mist.kit ((v q) c⁻¹) (Tropic.Step.one Mist.kit)).mpr h_2)) h_1) (Tropic.Step.pos_one Mist.kit))))

end Terrace
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Page -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}


def plinth (q : Primes) : ℕ := if q.val = 3 then 4 else 3

lemma pedestal (q) : Pedestal (plinth q) := by
  unfold plinth
  split
  · exact .inr rfl
  exact .inl rfl

lemma tame_plinth (q : Primes) : ¬ q.val ∣ plinth q := by
  unfold plinth
  split
  next e => rw [e]; decide
  next e => exact fun d => e ((Nat.prime_dvd_prime_iff_eq q.2 (by decide)).mp d)

lemma away_ne {n} (h : ¬ q.val ∣ n) : n ≠ 0 :=
  fun e => h (e ▸ dvd_zero _)

instance (q) : NeZero (plinth q) := ⟨away_ne (tame_plinth q)⟩

lemma zeta_primitive (n) [NeZero n] : IsPrimitiveRoot (arch (zeta n)) n :=
  (primitive_zeta (NeZero.ne n)).map_of_injective arch.injective

lemma roots_away {n} (h : ¬ q.val ∣ n) : HasRoots (snow q) n := by
  have : NeZero n := ⟨away_ne h⟩
  refine HasRoots.of_primitive (zeta_primitive n) ?_
  rw [← pour_via q]
  refine pour_mem_snow q fun _ hg => inertia_root q hg ?_ h
  rw [← map_pow,(primitive_zeta (away_ne h)).pow_eq_one, map_one]

lemma roots_mul {K : Subfield ℂ} {m n : ℕ}
    (hm : HasRoots K m) (hn : HasRoots K n) (h : m.Coprime n) : HasRoots K (m*n) := by
  intro x hx
  by_cases x0 : x = 0
  · simp [x0]
  have a : x ^ m ∈ K := hn _ (by rwa [← pow_mul])
  have b : x ^ n ∈ K := hm _ (by rwa [← pow_mul,mul_comm])
  have e := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one, Nat.cast_one] at e
  rw [← zpow_one x,e,zpow_add₀ x0,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
  exact mul_mem (zpow_mem a _) (zpow_mem b _)

def frostK (q : Primes) (n : ℕ) :=
  snow q ⊔ Subfield.closure {arch (zeta (q.val ^ n))}

lemma snow_frostK (q n) : snow q ≤ frostK q n := le_sup_left

lemma frost_roots (q : Primes) (n) : HasRoots (frostK q n) (q.val ^ n) :=
  HasRoots.of_primitive (zeta_primitive _)
    (Subfield.closure_le.mp le_sup_right (Set.mem_singleton _))

lemma frost_stable (q n τ) :
    ∀ c ∈ frostK q n, rise q τ c ∈ frostK q n :=
  Terrace.inert_adjoin _ (by
    rintro _ rfl
    exact frost_roots _ _ _ (by rw [← map_pow,(zeta_primitive _).pow_eq_one,map_one]))


def frost (q) (n : ℕ) : Terrace q where
  K := frostK q n
  small := ⟨_,Set.finite_singleton _,rfl⟩
  inert _ := frost_stable _ _ _

lemma frost_le {n} {A : Terrace q} (h : HasRoots A.K (q.val ^ n)) :
    frost q n ≤ A :=
  show frostK q n ≤ A.K from
    sup_le A.snow_le (Subfield.closure_le.mpr
      (Set.singleton_subset_iff.mpr (h _ (zeta_primitive _).pow_eq_one)))

lemma frost_mono {m n} (h : m ≤ n) : frost q m ≤ frost q n :=
  frost_le ((frost_roots _ _).of_dvd (pow_dvd_pow _ h))

lemma frost_zero (q) : (frost q 0).K = snow q := by
  apply le_antisymm _ (frost q 0).snow_le
  refine sup_le le_rfl (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_))
  rw [pow_zero]
  have h := (zeta_primitive 1).pow_eq_one
  rw [pow_one] at h
  exact show arch (zeta 1) ∈ snow q by rw [h]; exact one_mem _

instance (q) : Nonempty (Terrace q) := ⟨frost q 0⟩

structure Page (q : Primes) extends Terrace q where
  N : ℕ
  tame : ¬ q.val ∣ N
  step : plinth q ∣ N
  n : ℕ
  ground : frost q n ≤ toTerrace

namespace Page

variable (A : Page q)


def M := A.N * q.val ^ A.n

lemma M_eq : A.M = A.N * q.val ^ A.n := rfl

instance : NeZero A.N := ⟨away_ne A.tame⟩
instance : NeZero A.M := by unfold M; infer_instance

lemma N_dvd : A.N ∣ A.M := dvd_mul_right ..
lemma depth_dvd : q.val ^ A.n ∣ A.M := dvd_mul_left ..
lemma plinth_dvd : plinth q ∣ A.M := A.step.trans A.N_dvd

lemma large : 3 ≤ A.M :=
  (pedestal q).large.trans (Nat.le_of_dvd (NeZero.pos _) A.plinth_dvd)

lemma coprime : q.val.Coprime A.N := q.2.coprime_iff_not_dvd.mpr A.tame

lemma roots : HasRoots A.K A.M :=
  roots_mul ((roots_away A.tame).mono A.snow_le)
    ((frost_roots _ _).mono (Terrace.mono A.ground))
    (A.coprime.pow_left _).symm

lemma roots_plinth : HasRoots A.K (plinth q) :=
  A.roots.of_dvd A.plinth_dvd

lemma depth (k : ℕ) : q.val ^ k ∣ A.M ↔ k ≤ A.n := by
  rw [M_eq,(A.coprime.pow_left _).dvd_mul_left,
    Nat.pow_dvd_pow_iff_le_right q.2.one_lt]

instance : Preorder (Page q) where
  le a b := a.M ∣ b.M ∧ a.toTerrace ≤ b.toTerrace
  le_refl _ := ⟨dvd_rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

lemma mono_n {A B : Page q} (h : A ≤ B) : A.n ≤ B.n :=
  (B.depth _).mp (A.depth_dvd.trans h.1)

lemma cofinal (q) (m : ℕ) (hm : m ≠ 0) (T : Terrace q) :
    ∃ A : Page q, m ∣ A.M ∧ T ≤ A.toTerrace := by
  obtain ⟨n,d,h,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ q.2.ne_one
  obtain ⟨K,t,f⟩ := exists_ge_ge T (frost q n)
  refine ⟨⟨K,plinth q * d,?_,dvd_mul_right ..,n,f⟩,?_,t⟩
  · rw [q.2.dvd_mul]
    exact not_or.mpr ⟨tame_plinth q,h⟩
  rw [M_eq, mul_comm _ d]
  exact mul_dvd_mul (dvd_mul_left ..) dvd_rfl

instance : IsDirectedOrder (Page q) where
  directed a b := by
    obtain ⟨T,s,t⟩ := exists_ge_ge a.toTerrace b.toTerrace
    obtain ⟨c,d,u⟩ := cofinal q (a.M*b.M) (NeZero.ne _) T
    exact ⟨c,⟨(dvd_mul_right ..).trans d,s.trans u⟩,(dvd_mul_left ..).trans d,t.trans u⟩


def first (q) (n : ℕ) : Page q :=
  ⟨frost q n,_,tame_plinth q,dvd_rfl,n,le_rfl⟩

instance : Nonempty (Page q) := ⟨first q 0⟩

lemma first_le {k} (h : k ≤ A.n) : first q k ≤ A :=
  ⟨mul_dvd_mul A.step (pow_dvd_pow _ h),(frost_mono h).trans A.ground⟩

def Minimal := A.toTerrace ≤ frost q A.n

lemma minK (h : A.Minimal) : A.K = frostK q A.n :=
  le_antisymm (Terrace.mono h) (Terrace.mono A.ground)


def bottom : Page q :=
  ⟨frost q A.n,A.N,A.tame,A.step,A.n,le_rfl⟩

lemma bottom_min : A.bottom.Minimal := le_rfl
lemma bottom_le : A.bottom ≤ A := ⟨dvd_rfl,A.ground⟩


def plain : Page q :=
  ⟨A.toTerrace,A.N,A.tame,A.step,0,(frost_mono (Nat.zero_le A.n)).trans A.ground⟩

lemma plain_M : A.plain.M = A.N := by simp [plain,M_eq]
lemma plain_zero : A.plain.n = 0 := rfl
lemma plain_le : A.plain ≤ A := ⟨A.plain_M.symm ▸ A.N_dvd,le_rfl⟩


def F : Span X := stopDelta <| subfield (fiber A.M A.K)

lemma mem_F {x} : x ∈ A.F ↔ x ∈ fiber A.M A.K := by
  rw [F,stopDelta_eq,mem_subfield]

lemma level {x} (h : x ∈ A.F) : x ∈ Analytic.full A.M := (A.mem_F.mp h).1

lemma coeff {x} (h : x ∈ A.F) : x ∈ based A.K := (A.mem_F.mp h).2

lemma safe : Safe A.F := by
  rw [F,stopDelta_eq]; exact safe_subfield _

lemma const_mem {c} (h : c ∈ A.K) : constX c ∈ A.F :=
  A.mem_F.mpr (constX_mem_fiber.mpr h)

lemma C_le : A.C ≤ A.F := by
  intro x hx
  obtain ⟨c,hc,rfl⟩ := A.mem_C.mp hx
  exact A.const_mem hc

lemma zf : A.z ∈ A.F := A.C_le A.zc

lemma mono {A B : Page q} (h : A ≤ B) : A.F ≤ B.F :=
  fun _ hx => B.mem_F.mpr (fiber_mono h.1 (Terrace.mono h.2) (A.mem_F.mp hx))

variable [FiberAPI]

lemma O_le : A.O ≤ A.F := A.integers.le.trans A.C_le

lemma cover (q) (x : X) : ∃ A : Page q, x ∈ A.F := by
  obtain ⟨T,t⟩ := Terrace.based_some q x
  obtain ⟨m,n,h⟩ := full_cover x
  obtain ⟨A,d,u⟩ := cofinal q m n.ne' T
  exact ⟨A,A.mem_F.mpr (fiber_mono d (Terrace.mono u) ⟨h,t⟩)⟩

lemma eventual (q) (x : X) : ∀ᶠ A : Page q in Filter.atTop, x ∈ A.F := by
  obtain ⟨A,h⟩ := cover q x
  exact (Filter.eventually_ge_atTop A).mono (fun _ e => mono e h)

lemma keep {a : CX} (g : a.ga ∈ Set.range ig)
    (k : ∀ c ∈ A.K, a.base c ∈ A.K) {x} (h : x ∈ A.F) :
    a • x ∈ A.F := A.mem_F.mpr (smul_fiber A.roots g k (A.mem_F.mp h))

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Deck -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

def deck (m : ℕ) : Subgroup CX :=
  ((Level.full m).ga.comap (Duo.gaHom cyclC)) ⊓ (Duo.baseHom cyclC).ker

variable {m : ℕ} {a : CX}

lemma mem_deck : a ∈ deck m ↔ a.ga ∈ (Level.full m).ga ∧ a.base = 1 := Iff.rfl

def wind (a : CX) := Function.invFun ig a.ga

namespace Deck

lemma integral (h : a ∈ deck m) : a.ga ∈ Set.range ig :=
  let ⟨_,_,e⟩ := (mem_deck.mp h).1; ⟨_,e⟩

lemma ig_wind (h : a ∈ deck m) : ig (wind a) = a.ga :=
  Function.invFun_eq (integral h)

lemma level (h : a ∈ deck m) : wind a ∈ (Level.full m).ka := by
  rw [← Level.ig_mem_ga, ig_wind h]
  exact (mem_deck.mp h).1

lemma base (h : a ∈ deck m) : a.base = 1 := (mem_deck.mp h).2

lemma det (h : a ∈ deck m) : KA.det (wind a) = 1 := by
  rw [← dpos_ig, ig_wind h, a.eqn, base h, map_one]

lemma in_harbor (h : a ∈ deck m) : a ∈ harbor q :=
  harbor_base (base h)

lemma anti {n} [NeZero n] (d : m ∣ n) : deck n ≤ deck m :=
  fun _ h => mem_deck.mpr
    ⟨Level.ga_mono (Level.full_anti (NeZero.ne n) d) (mem_deck.mp h).1, base h⟩

variable [FiberAPI]

lemma const (h : a ∈ deck m) (c) : a • constX c = constX c := by
  rw [smul_constX, base h]; rfl

lemma fixed [NeZero m] {x} (h : a ∈ deck m) (hx : x ∈ full m) :
    a • x = x := full_fixed hx (mem_deck.mp h).1 (base h)

lemma agree {n} [NeZero n] {b} (ha : a ∈ deck m) (hb : b ∈ deck m)
    (e : KA.res n (wind a) = KA.res n (wind b)) {x} (hx : x ∈ full n) :
    a • x = b • x := by
  rw [← inv_smul_eq_iff, ← mul_smul]
  apply fixed _ hx
  refine mem_deck.mpr ⟨?_, base ((deck m).mul_mem ((deck m).inv_mem hb) ha)⟩
  rw [Duo.mul_ga, Duo.inv_ga, ← ig_wind ha, ← ig_wind hb, ← map_inv, ← map_mul,
    Level.ig_mem_ga, Level.mem_full, map_mul, map_inv, e, inv_mul_cancel]

lemma quiet [NeZero m] {x : X} : Quiet (deck m) x ↔ x ∈ full m :=
  ⟨fun h => full_iff.mpr fun _ g b => h (mem_deck.mpr ⟨g,b⟩),
   fun hx _ h => fixed h hx⟩

end Deck

namespace Page

variable [FiberAPI] (A : Page q)

lemma staysF (m) : Stays (deck m) A.F :=
  fun _ h _ => A.keep (Deck.integral h) (by rw [Deck.base h]; exact fun _ hx => hx)

lemma rollsF (m) : Rolls (deck m) A.F :=
  Rolls.of_code (c := fun a => KA.res A.M (wind a)) (Set.toFinite _)
    (fun _ h _ k e _ hx => Deck.agree h k e (A.level hx))

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

