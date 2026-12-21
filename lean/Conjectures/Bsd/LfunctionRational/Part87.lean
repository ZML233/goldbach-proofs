import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part80
import Conjectures.Bsd.LfunctionRational.Part81
import Conjectures.Bsd.LfunctionRational.Part86
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.NormNum.IsSquare

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Shoal -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Low
open Reef WeierstrassCurve

variable {d : ℕ} {K : Type} [Field K]

def sea (K : Type) [Field K] (d : ℕ) : WeierstrassCurve K :=
  ⟨0,41*d,0,400*(d : K)^2,0⟩

@[local simp] lemma sea_a₁ : (sea K d).a₁ = 0 := rfl
@[local simp] lemma sea_a₂ : (sea K d).a₂ = 41*d := rfl
@[local simp] lemma sea_a₃ : (sea K d).a₃ = 0 := rfl
@[local simp] lemma sea_a₄ : (sea K d).a₄ = 400*(d : K)^2 := rfl
@[local simp] lemma sea_a₆ : (sea K d).a₆ = 0 := rfl

abbrev Sail (K : Type) [Field K] (d : ℕ) := Pt (sea K d)

lemma rod (P : Sail K d) :
    P.y^2 = P.x*(P.x+16*d)*(P.x+25*d) := by
  by_cases h : P = 0
  · simp [h]
  have e := Pt.eqn h
  simp at e
  linear_combination e

lemma y_neg (P : Sail K d) : (-P).y = -P.y := by
  by_cases h : P = 0
  · simp [h]
  rw [Pt.y_neg h]
  simp

variable [CharZero K] {P T : Sail K d}

lemma Near.ell (nd : Near d) : (sea K d).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  unfold Δ b₂ b₄ b₆ b₈ sea
  rcases nd with rfl|rfl <;> norm_num

lemma sail (nd : Near d) (x y : K) (h : y^2 = x*(x+16*d)*(x+25*d)) :
    ∃ P : Sail K d, P ≠ 0 ∧ P.x = x ∧ P.y = y := by
  let := nd.ell (K := K)
  exact ⟨Pt.mk _ x y (by simp; rw [h]; ring),Pt.mk_ne _ _ _ _,rfl,rfl⟩

lemma double : 2 • P = 0 ↔ P.y = 0 := by
  by_cases h : P = 0
  · simp [h]
  rw [two_smul,← Pt.dy_eq_zero_iff h]
  simp [Pt.dy]

omit [CharZero K] in
lemma paddle (ne : P.y ≠ 0) : P ≠ 0 ∧ P.x ≠ 0 ∧ P.x+16*d ≠ 0 ∧ P.x+25*d ≠ 0 := by
  refine ⟨fun h => ne (by simp [h]),?_⟩
  have m := pow_ne_zero 2 ne
  rw [rod,mul_ne_zero_iff,mul_ne_zero_iff,and_assoc] at m
  exact m

lemma twin (h : 2 • P ≠ 0) :
    4*(2 • P).x*(P.x*(P.x+16*d)*(P.x+25*d)) = (P.x^2-400*(d : K)^2)^2 := by
  have n := (paddle (double.not.mp h)).1
  rw [two_smul] at h ⊢
  obtain ⟨m,c⟩ := Pt.exists_chord n n h
  rw [c.x_add]
  have t := c.tangent_eq
  simp [Pt.dx,Pt.dy] at t ⊢
  focus (rename_i _ri0 _; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 4 (Kron.push K m (Kron.push K d.cast (Kron.push K (Pt.x P) (Kron.push K (Pt.y P) (Kron.fallback K))))); have _d1 := _d0.add; have _d2 := Kron.Model.sub _d0; have _d3 := _d0.mul; have _d4 := _d0.num; have _d5 := _d4 4; have _d6 := Kron.Model.pow _d0; have _d7 := Kron.interpret_atom 4 (Kron.push K m (Kron.push K d.cast (Kron.push K (Pt.x P) (Kron.push K (Pt.y P) (Kron.fallback K))))); have _d8 := _d7 0 (Eq.refl true); have _d9 := _d6 m (Kron.atom 0) Kron.Bin.one.twice _d8; have _d10 := _d7 1 (Eq.refl true); have _d11 := _d3 (OfNat.ofNat 41) (Kron.basic.num 41) d.cast (Kron.atom 1) (_d4 41) _d10; have _d12 := _d7 2 (Eq.refl true); have _d13 := _d1 (Pt.x P) (Kron.atom 2); have _d14 := _d3 (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast)) (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Pt.x P + OfNat.ofNat 25 * d.cast) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))) (_d3 (Pt.x P) (Kron.atom 2) (Pt.x P + OfNat.ofNat 16 * d.cast) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1))) _d12 (_d13 (OfNat.ofNat 16 * d.cast) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)) _d12 (_d3 (OfNat.ofNat 16) (Kron.basic.num 16) d.cast (Kron.atom 1) (_d4 16) _d10))) (_d13 (OfNat.ofNat 25 * d.cast) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)) _d12 (_d3 (OfNat.ofNat 25) (Kron.basic.num 25) d.cast (Kron.atom 1) (_d4 25) _d10)); have _d15 := _d6 (Pt.x P) (Kron.atom 2) Kron.Bin.one.twice _d12; have _d16 := _d4 400; have _d17 := _d3 (OfNat.ofNat 400) (Kron.basic.num 400) (d.cast ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) _d16 (_d6 d.cast (Kron.atom 1) Kron.Bin.one.twice _d10); have _d18 := _d0.neg; have _d19 := _d4 3; have _d20 := _d4 2; have _d21 := _d3 m (Kron.atom 0); have _d22 := _d7 3 (Eq.refl true); have _d23 := _d3 (OfNat.ofNat 2) (Kron.basic.num 2); Wind.boom (((-OfNat.ofNat 400 * d.cast + -OfNat.ofNat 82 * Pt.x P) * d.cast + (-OfNat.ofNat 3 * Pt.x P ^ 2 + -OfNat.ofNat 2 * (m * Pt.y P))) * (m * (OfNat.ofNat 2 * Pt.y P) - (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) + OfNat.ofNat 4 * m ^ 2 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast))) (OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x P) * (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) - (Pt.x P ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2) (Wind.eqSum (((-OfNat.ofNat 400 * d.cast + -OfNat.ofNat 82 * Pt.x P) * d.cast + (-OfNat.ofNat 3 * Pt.x P ^ 2 + -OfNat.ofNat 2 * (m * Pt.y P))) * (m * (OfNat.ofNat 2 * Pt.y P) - (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2))) (OfNat.ofNat 4 * m ^ 2 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast))) (Wind.eqScale ((-OfNat.ofNat 400 * d.cast + -OfNat.ofNat 82 * Pt.x P) * d.cast + (-OfNat.ofNat 3 * Pt.x P ^ 2 + -OfNat.ofNat 2 * (m * Pt.y P))) (m * (OfNat.ofNat 2 * Pt.y P) - (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) (Wind.eqDifference (m * (OfNat.ofNat 2 * Pt.y P)) (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) t)) (Wind.eqScale (OfNat.ofNat 4 * m ^ 2) (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) (Wind.eqDifference (Pt.y P ^ OfNat.ofNat 2) (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) (rod P)))) (Wind.neDifference (OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x P) * (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast))) ((Pt.x P ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2) deny) (Kron.Model.finish _d0 (OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x P) * (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) - (Pt.x P ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2 + (((-OfNat.ofNat 400 * d.cast + -OfNat.ofNat 82 * Pt.x P) * d.cast + (-OfNat.ofNat 3 * Pt.x P ^ 2 + -OfNat.ofNat 2 * (m * Pt.y P))) * (m * (OfNat.ofNat 2 * Pt.y P) - (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) + OfNat.ofNat 4 * m ^ 2 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)))) (Kron.basic.add (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2)) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice)) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 400)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 82)) (Kron.atom 2))) (Kron.atom 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 3)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 3))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)))))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 (OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x P) * (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) - (Pt.x P ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2)) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice)) (((-OfNat.ofNat 400 * d.cast + -OfNat.ofNat 82 * Pt.x P) * d.cast + (-OfNat.ofNat 3 * Pt.x P ^ 2 + -OfNat.ofNat 2 * (m * Pt.y P))) * (m * (OfNat.ofNat 2 * Pt.y P) - (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) + OfNat.ofNat 4 * m ^ 2 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast))) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 400)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 82)) (Kron.atom 2))) (Kron.atom 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 3)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 3))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))))) (_d2 (OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x P) * (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2)) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) ((Pt.x P ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice) (_d3 (OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x P)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2)) (Kron.atom 2))) (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)))) (_d3 (OfNat.ofNat 4) (Kron.basic.num 4) (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x P) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2)) (Kron.atom 2)) _d5 (_d2 (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2)) (Pt.x P) (Kron.atom 2) (_d2 (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast) (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Pt.x P) (Kron.atom 2) (_d2 (m ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (OfNat.ofNat 41 * d.cast) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1)) _d9 _d11) _d12) _d12)) _d14) (_d6 (Pt.x P ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice (_d2 (Pt.x P ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) _d15 _d17))) (_d1 (((-OfNat.ofNat 400 * d.cast + -OfNat.ofNat 82 * Pt.x P) * d.cast + (-OfNat.ofNat 3 * Pt.x P ^ 2 + -OfNat.ofNat 2 * (m * Pt.y P))) * (m * (OfNat.ofNat 2 * Pt.y P) - (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 400)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 82)) (Kron.atom 2))) (Kron.atom 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 3)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 3))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))))) (OfNat.ofNat 4 * m ^ 2 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)))))) (_d3 ((-OfNat.ofNat 400 * d.cast + -OfNat.ofNat 82 * Pt.x P) * d.cast + (-OfNat.ofNat 3 * Pt.x P ^ 2 + -OfNat.ofNat 2 * (m * Pt.y P))) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 400)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 82)) (Kron.atom 2))) (Kron.atom 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 3)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))))) (m * (OfNat.ofNat 2 * Pt.y P) - (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 3))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (_d1 ((-OfNat.ofNat 400 * d.cast + -OfNat.ofNat 82 * Pt.x P) * d.cast) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 400)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 82)) (Kron.atom 2))) (Kron.atom 1)) (-OfNat.ofNat 3 * Pt.x P ^ 2 + -OfNat.ofNat 2 * (m * Pt.y P)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 3)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)))) (_d3 (-OfNat.ofNat 400 * d.cast + -OfNat.ofNat 82 * Pt.x P) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 400)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 82)) (Kron.atom 2))) d.cast (Kron.atom 1) (_d1 (-OfNat.ofNat 400 * d.cast) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 400)) (Kron.atom 1)) (-OfNat.ofNat 82 * Pt.x P) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 82)) (Kron.atom 2)) (_d3 (-OfNat.ofNat 400) (Kron.basic.neg (Kron.basic.num 400)) d.cast (Kron.atom 1) (_d18 (OfNat.ofNat 400) (Kron.basic.num 400) _d16) _d10) (_d3 (-OfNat.ofNat 82) (Kron.basic.neg (Kron.basic.num 82)) (Pt.x P) (Kron.atom 2) (_d18 (OfNat.ofNat 82) (Kron.basic.num 82) (_d4 82)) _d12)) _d10) (_d1 (-OfNat.ofNat 3 * Pt.x P ^ 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 3)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (-OfNat.ofNat 2 * (m * Pt.y P)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (_d3 (-OfNat.ofNat 3) (Kron.basic.neg (Kron.basic.num 3)) (Pt.x P ^ 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (_d18 (OfNat.ofNat 3) (Kron.basic.num 3) _d19) _d15) (_d3 (-OfNat.ofNat 2) (Kron.basic.neg (Kron.basic.num 2)) (m * Pt.y P) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) (_d18 (OfNat.ofNat 2) (Kron.basic.num 2) _d20) (_d21 (Pt.y P) (Kron.atom 3) _d8 _d22)))) (_d2 (m * (OfNat.ofNat 2 * Pt.y P)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 3))) (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) (_d21 (OfNat.ofNat 2 * Pt.y P) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 3)) _d8 (_d23 (Pt.y P) (Kron.atom 3) _d20 _d22)) (_d1 (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2 + OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2))) (OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (_d1 (OfNat.ofNat 3 * Pt.x P ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast) * Pt.x P) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Kron.atom 2)) (_d3 (OfNat.ofNat 3) (Kron.basic.num 3) (Pt.x P ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) _d19 _d15) (_d3 (OfNat.ofNat 2 * (OfNat.ofNat 41 * d.cast)) (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1))) (Pt.x P) (Kron.atom 2) (_d23 (OfNat.ofNat 41 * d.cast) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 1)) _d20 _d11) _d12)) _d17))) (_d3 (OfNat.ofNat 4 * m ^ 2) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) (_d3 (OfNat.ofNat 4) (Kron.basic.num 4) (m ^ 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) _d5 _d9) (_d2 (Pt.y P ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 2) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)))) (_d6 (Pt.y P) (Kron.atom 3) Kron.Bin.one.twice _d22) _d14)))) (Kron.Model.zero _d0) (Eq.refl true))))

omit [CharZero K] in
lemma line_sq (p : P ≠ 0) (t : T ≠ 0) (pt : P+T ≠ 0)
    (s : K) (root : s*(16*d-s)*(25*d-s) = 0) :
    IsSquare ((P.x+s)*(T.x+s)*((P+T).x+s)) := by
  obtain ⟨m,c⟩ := Pt.exists_chord p t pt
  use P.y-m*(P.x+s)
  rw [c.x_add]
  have a := c.cross
  simp at a ⊢
  focus (rename_i _ri0; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 7 (Kron.push K (Pt.x P) (Kron.push K s (Kron.push K (Pt.x T) (Kron.push K m (Kron.push K d.cast (Kron.push K (Pt.y P) (Kron.push K (Pt.y T) (Kron.fallback K)))))))); have _d1 := _d0.add; have _d2 := Kron.Model.sub _d0; have _d3 := _d0.mul; have _d4 := _d1 (Pt.x P) (Kron.atom 0); have _d5 := Kron.interpret_atom 7 (Kron.push K (Pt.x P) (Kron.push K s (Kron.push K (Pt.x T) (Kron.push K m (Kron.push K d.cast (Kron.push K (Pt.y P) (Kron.push K (Pt.y T) (Kron.fallback K)))))))); have _d6 := _d5 0 (Eq.refl true); have _d7 := _d5 1 (Eq.refl true); have _d8 := _d4 s (Kron.atom 1) _d6 _d7; have _d9 := _d5 2 (Eq.refl true); have _d10 := Kron.Model.pow _d0; have _d11 := _d5 3 (Eq.refl true); have _d12 := _d0.num; have _d13 := _d5 4 (Eq.refl true); have _d14 := _d3 (OfNat.ofNat 41) (Kron.basic.num 41) d.cast (Kron.atom 4) (_d12 41) _d13; have _d15 := _d2 (Pt.y P) (Kron.atom 5); have _d16 := _d5 5 (Eq.refl true); have _d17 := _d3 m (Kron.atom 3); have _d18 := _d15 (m * (Pt.x P + s)) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 0) (Kron.atom 1))) _d16 (_d17 (Pt.x P + s) (Kron.basic.add (Kron.atom 0) (Kron.atom 1)) _d11 _d8); have _d19 := _d3 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)); have _d20 := Kron.Model.one _d0; have _d21 := _d0.neg (OfNat.ofNat 1) (Kron.basic.num 1) _d20; have _d22 := _d5 6 (Eq.refl true); have _d23 := _d3 (Pt.x P) (Kron.atom 0); have _d24 := _d3 (OfNat.ofNat 16) (Kron.basic.num 16) d.cast (Kron.atom 4) (_d12 16) _d13; have _d25 := _d3 (OfNat.ofNat 25) (Kron.basic.num 25) d.cast (Kron.atom 4) (_d12 25) _d13; Wind.boom ((-OfNat.ofNat 1 * s + -OfNat.ofNat 1 * Pt.x P) * (m * (Pt.y P + Pt.y T) - (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) + (s + Pt.x P) * m * (m * (Pt.x P - Pt.x T) - (Pt.y P - Pt.y T)) + (OfNat.ofNat 1 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) + -OfNat.ofNat 1 * (s * (OfNat.ofNat 16 * d.cast - s) * (OfNat.ofNat 25 * d.cast - s)))) ((Pt.x P + s) * (Pt.x T + s) * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x T + s) - (Pt.y P - m * (Pt.x P + s)) * (Pt.y P - m * (Pt.x P + s))) (Wind.eqSum ((-OfNat.ofNat 1 * s + -OfNat.ofNat 1 * Pt.x P) * (m * (Pt.y P + Pt.y T) - (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) + (s + Pt.x P) * m * (m * (Pt.x P - Pt.x T) - (Pt.y P - Pt.y T))) (OfNat.ofNat 1 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) + -OfNat.ofNat 1 * (s * (OfNat.ofNat 16 * d.cast - s) * (OfNat.ofNat 25 * d.cast - s))) (Wind.eqSum ((-OfNat.ofNat 1 * s + -OfNat.ofNat 1 * Pt.x P) * (m * (Pt.y P + Pt.y T) - (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2))) ((s + Pt.x P) * m * (m * (Pt.x P - Pt.x T) - (Pt.y P - Pt.y T))) (Wind.eqScale (-OfNat.ofNat 1 * s + -OfNat.ofNat 1 * Pt.x P) (m * (Pt.y P + Pt.y T) - (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) (Wind.eqDifference (m * (Pt.y P + Pt.y T)) (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) a)) (Wind.eqScale ((s + Pt.x P) * m) (m * (Pt.x P - Pt.x T) - (Pt.y P - Pt.y T)) (Wind.eqDifference (m * (Pt.x P - Pt.x T)) (Pt.y P - Pt.y T) c.through))) (Wind.eqSum (OfNat.ofNat 1 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast))) (-OfNat.ofNat 1 * (s * (OfNat.ofNat 16 * d.cast - s) * (OfNat.ofNat 25 * d.cast - s))) (Wind.eqScale (OfNat.ofNat 1) (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) (Wind.eqDifference (Pt.y P ^ OfNat.ofNat 2) (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) (rod P))) (Wind.eqScale (-OfNat.ofNat 1) (s * (OfNat.ofNat 16 * d.cast - s) * (OfNat.ofNat 25 * d.cast - s)) root))) (Wind.neDifference ((Pt.x P + s) * (Pt.x T + s) * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x T + s)) ((Pt.y P - m * (Pt.x P + s)) * (Pt.y P - m * (Pt.x P + s))) deny) (Kron.Model.finish _d0 ((Pt.x P + s) * (Pt.x T + s) * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x T + s) - (Pt.y P - m * (Pt.x P + s)) * (Pt.y P - m * (Pt.x P + s)) + ((-OfNat.ofNat 1 * s + -OfNat.ofNat 1 * Pt.x P) * (m * (Pt.y P + Pt.y T) - (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) + (s + Pt.x P) * m * (m * (Pt.x P - Pt.x T) - (Pt.y P - Pt.y T)) + (OfNat.ofNat 1 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) + -OfNat.ofNat 1 * (s * (OfNat.ofNat 16 * d.cast - s) * (OfNat.ofNat 25 * d.cast - s))))) (Kron.basic.add (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.atom 0) (Kron.atom 1)) (Kron.basic.add (Kron.atom 2) (Kron.atom 1))) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4))) (Kron.atom 0)) (Kron.atom 2)) (Kron.atom 1))) (Kron.basic.mul (Kron.basic.diff (Kron.atom 5) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 0) (Kron.atom 1)))) (Kron.basic.diff (Kron.atom 5) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 0) (Kron.atom 1)))))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 5) (Kron.atom 6))) (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (Kron.basic.add (Kron.atom 0) (Kron.atom 2)))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.atom 0)) (Kron.atom 3)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 2))) (Kron.basic.diff (Kron.atom 5) (Kron.atom 6))))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)))))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 1) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)) (Kron.atom 1))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)) (Kron.atom 1))))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 ((Pt.x P + s) * (Pt.x T + s) * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x T + s) - (Pt.y P - m * (Pt.x P + s)) * (Pt.y P - m * (Pt.x P + s))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.atom 0) (Kron.atom 1)) (Kron.basic.add (Kron.atom 2) (Kron.atom 1))) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4))) (Kron.atom 0)) (Kron.atom 2)) (Kron.atom 1))) (Kron.basic.mul (Kron.basic.diff (Kron.atom 5) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 0) (Kron.atom 1)))) (Kron.basic.diff (Kron.atom 5) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 0) (Kron.atom 1)))))) ((-OfNat.ofNat 1 * s + -OfNat.ofNat 1 * Pt.x P) * (m * (Pt.y P + Pt.y T) - (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) + (s + Pt.x P) * m * (m * (Pt.x P - Pt.x T) - (Pt.y P - Pt.y T)) + (OfNat.ofNat 1 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) + -OfNat.ofNat 1 * (s * (OfNat.ofNat 16 * d.cast - s) * (OfNat.ofNat 25 * d.cast - s)))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 5) (Kron.atom 6))) (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (Kron.basic.add (Kron.atom 0) (Kron.atom 2)))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.atom 0)) (Kron.atom 3)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 2))) (Kron.basic.diff (Kron.atom 5) (Kron.atom 6))))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)))))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 1) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)) (Kron.atom 1))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)) (Kron.atom 1)))))) (_d2 ((Pt.x P + s) * (Pt.x T + s) * (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x T + s)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.atom 0) (Kron.atom 1)) (Kron.basic.add (Kron.atom 2) (Kron.atom 1))) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4))) (Kron.atom 0)) (Kron.atom 2)) (Kron.atom 1))) ((Pt.y P - m * (Pt.x P + s)) * (Pt.y P - m * (Pt.x P + s))) (Kron.basic.mul (Kron.basic.diff (Kron.atom 5) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 0) (Kron.atom 1)))) (Kron.basic.diff (Kron.atom 5) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 0) (Kron.atom 1))))) (_d3 ((Pt.x P + s) * (Pt.x T + s)) (Kron.basic.mul (Kron.basic.add (Kron.atom 0) (Kron.atom 1)) (Kron.basic.add (Kron.atom 2) (Kron.atom 1))) (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x T + s) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4))) (Kron.atom 0)) (Kron.atom 2)) (Kron.atom 1)) (_d3 (Pt.x P + s) (Kron.basic.add (Kron.atom 0) (Kron.atom 1)) (Pt.x T + s) (Kron.basic.add (Kron.atom 2) (Kron.atom 1)) _d8 (_d1 (Pt.x T) (Kron.atom 2) s (Kron.atom 1) _d9 _d7)) (_d1 (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P - Pt.x T) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4))) (Kron.atom 0)) (Kron.atom 2)) s (Kron.atom 1) (_d2 (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast - Pt.x P) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4))) (Kron.atom 0)) (Pt.x T) (Kron.atom 2) (_d2 (m ^ OfNat.ofNat 2 - OfNat.ofNat 41 * d.cast) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4))) (Pt.x P) (Kron.atom 0) (_d2 (m ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (OfNat.ofNat 41 * d.cast) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (_d10 m (Kron.atom 3) Kron.Bin.one.twice _d11) _d14) _d6) _d9) _d7)) (_d3 (Pt.y P - m * (Pt.x P + s)) (Kron.basic.diff (Kron.atom 5) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 0) (Kron.atom 1)))) (Pt.y P - m * (Pt.x P + s)) (Kron.basic.diff (Kron.atom 5) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 0) (Kron.atom 1)))) _d18 _d18)) (_d1 ((-OfNat.ofNat 1 * s + -OfNat.ofNat 1 * Pt.x P) * (m * (Pt.y P + Pt.y T) - (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) + (s + Pt.x P) * m * (m * (Pt.x P - Pt.x T) - (Pt.y P - Pt.y T))) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 5) (Kron.atom 6))) (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (Kron.basic.add (Kron.atom 0) (Kron.atom 2)))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.atom 0)) (Kron.atom 3)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 2))) (Kron.basic.diff (Kron.atom 5) (Kron.atom 6))))) (OfNat.ofNat 1 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) + -OfNat.ofNat 1 * (s * (OfNat.ofNat 16 * d.cast - s) * (OfNat.ofNat 25 * d.cast - s))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)))))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 1) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)) (Kron.atom 1))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)) (Kron.atom 1))))) (_d1 ((-OfNat.ofNat 1 * s + -OfNat.ofNat 1 * Pt.x P) * (m * (Pt.y P + Pt.y T) - (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 5) (Kron.atom 6))) (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (Kron.basic.add (Kron.atom 0) (Kron.atom 2)))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice))))) ((s + Pt.x P) * m * (m * (Pt.x P - Pt.x T) - (Pt.y P - Pt.y T))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.atom 0)) (Kron.atom 3)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 2))) (Kron.basic.diff (Kron.atom 5) (Kron.atom 6)))) (_d3 (-OfNat.ofNat 1 * s + -OfNat.ofNat 1 * Pt.x P) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (m * (Pt.y P + Pt.y T) - (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 5) (Kron.atom 6))) (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (Kron.basic.add (Kron.atom 0) (Kron.atom 2)))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice)))) (_d1 (-OfNat.ofNat 1 * s) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 1)) (-OfNat.ofNat 1 * Pt.x P) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0)) (_d19 s (Kron.atom 1) _d21 _d7) (_d19 (Pt.x P) (Kron.atom 0) _d21 _d6)) (_d2 (m * (Pt.y P + Pt.y T)) (Kron.basic.mul (Kron.atom 3) (Kron.basic.add (Kron.atom 5) (Kron.atom 6))) (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T) + OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (Kron.basic.add (Kron.atom 0) (Kron.atom 2)))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice))) (_d17 (Pt.y P + Pt.y T) (Kron.basic.add (Kron.atom 5) (Kron.atom 6)) _d11 (_d1 (Pt.y P) (Kron.atom 5) (Pt.y T) (Kron.atom 6) _d16 _d22)) (_d1 (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2 + OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T)) (Kron.basic.add (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (Kron.basic.add (Kron.atom 0) (Kron.atom 2)))) (OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice)) (_d1 (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T + Pt.x T ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (OfNat.ofNat 41 * d.cast * (Pt.x P + Pt.x T)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (Kron.basic.add (Kron.atom 0) (Kron.atom 2))) (_d1 (Pt.x P ^ OfNat.ofNat 2 + Pt.x P * Pt.x T) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Pt.x T ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (_d1 (Pt.x P ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Pt.x P * Pt.x T) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2)) (_d10 (Pt.x P) (Kron.atom 0) Kron.Bin.one.twice _d6) (_d23 (Pt.x T) (Kron.atom 2) _d6 _d9)) (_d10 (Pt.x T) (Kron.atom 2) Kron.Bin.one.twice _d9)) (_d3 (OfNat.ofNat 41 * d.cast) (Kron.basic.mul (Kron.basic.num 41) (Kron.atom 4)) (Pt.x P + Pt.x T) (Kron.basic.add (Kron.atom 0) (Kron.atom 2)) _d14 (_d4 (Pt.x T) (Kron.atom 2) _d6 _d9))) (_d3 (OfNat.ofNat 400) (Kron.basic.num 400) (d.cast ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice) (_d12 400) (_d10 d.cast (Kron.atom 4) Kron.Bin.one.twice _d13))))) (_d3 ((s + Pt.x P) * m) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.atom 0)) (Kron.atom 3)) (m * (Pt.x P - Pt.x T) - (Pt.y P - Pt.y T)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 2))) (Kron.basic.diff (Kron.atom 5) (Kron.atom 6))) (_d3 (s + Pt.x P) (Kron.basic.add (Kron.atom 1) (Kron.atom 0)) m (Kron.atom 3) (_d1 s (Kron.atom 1) (Pt.x P) (Kron.atom 0) _d7 _d6) _d11) (_d2 (m * (Pt.x P - Pt.x T)) (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 2))) (Pt.y P - Pt.y T) (Kron.basic.diff (Kron.atom 5) (Kron.atom 6)) (_d17 (Pt.x P - Pt.x T) (Kron.basic.diff (Kron.atom 0) (Kron.atom 2)) _d11 (_d2 (Pt.x P) (Kron.atom 0) (Pt.x T) (Kron.atom 2) _d6 _d9)) (_d15 (Pt.y T) (Kron.atom 6) _d16 _d22)))) (_d1 (OfNat.ofNat 1 * (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast))) (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)))))) (-OfNat.ofNat 1 * (s * (OfNat.ofNat 16 * d.cast - s) * (OfNat.ofNat 25 * d.cast - s))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 1) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)) (Kron.atom 1))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)) (Kron.atom 1)))) (_d3 (OfNat.ofNat 1) (Kron.basic.num 1) (Pt.y P ^ OfNat.ofNat 2 - Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4))))) _d20 (_d2 (Pt.y P ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast) * (Pt.x P + OfNat.ofNat 25 * d.cast)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)))) (_d10 (Pt.y P) (Kron.atom 5) Kron.Bin.one.twice _d16) (_d3 (Pt.x P * (Pt.x P + OfNat.ofNat 16 * d.cast)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)))) (Pt.x P + OfNat.ofNat 25 * d.cast) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4))) (_d23 (Pt.x P + OfNat.ofNat 16 * d.cast) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4))) _d6 (_d4 (OfNat.ofNat 16 * d.cast) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)) _d6 _d24)) (_d4 (OfNat.ofNat 25 * d.cast) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)) _d6 _d25)))) (_d19 (s * (OfNat.ofNat 16 * d.cast - s) * (OfNat.ofNat 25 * d.cast - s)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 1) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)) (Kron.atom 1))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)) (Kron.atom 1))) _d21 (_d3 (s * (OfNat.ofNat 16 * d.cast - s)) (Kron.basic.mul (Kron.atom 1) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)) (Kron.atom 1))) (OfNat.ofNat 25 * d.cast - s) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)) (Kron.atom 1)) (_d3 s (Kron.atom 1) (OfNat.ofNat 16 * d.cast - s) (Kron.basic.diff (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)) (Kron.atom 1)) _d7 (_d2 (OfNat.ofNat 16 * d.cast) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 4)) s (Kron.atom 1) _d24 _d7)) (_d2 (OfNat.ofNat 25 * d.cast) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 4)) s (Kron.atom 1) _d25 _d7)))))) (Kron.Model.zero _d0) (Eq.refl true))))

omit [CharZero K] in
lemma line_zero (p : P ≠ 0) (t : T ≠ 0) (pt : P+T ≠ 0) :
    IsSquare (P.x*T.x*(P+T).x) := by
  simpa using line_sq p t pt 0 (by simp)

lemma double_sq (h : 2 • P ≠ 0) :
    IsSquare (2 • P).x ∧ IsSquare ((2 • P).x+16*d) := by
  obtain ⟨p,n,s,_⟩ := paddle (double.not.mp h)
  rw [two_smul] at h ⊢
  exact ⟨cancel ⟨P.x,rfl⟩ (mul_ne_zero n n) (line_zero p p h),
    cancel ⟨P.x+16*d,rfl⟩ (mul_ne_zero s s) (line_sq p p h _ (by simp))⟩

lemma halve (nd : Near d) (n : P ≠ 0) (a : IsSquare P.x)
    (b : IsSquare (P.x+16*d)) (c : IsSquare (P.x+25*d)) :
    ∃ Q, 2 • Q = P := by
  obtain ⟨r,er⟩ := a
  obtain ⟨s,es⟩ := b
  obtain ⟨t,et⟩ := c
  have dn : (d : K) ≠ 0 := by exact_mod_cast nd.pos.ne'
  have rs : r+s ≠ 0 := by grind
  have rt : r+t ≠ 0 := by grind
  have st : s+t ≠ 0 := by grind
  obtain ⟨Q,_,x,y⟩ := sail nd ((r+s)*(r+t)) ((r+s)*(r+t)*(s+t))
    (by grind)
  have q : Q.y ≠ 0 := by rw [y]; exact mul_ne_zero (mul_ne_zero rs rt) st
  have e : Q.x^2-400*(d : K)^2 = 2*r*Q.y := by
    rw [x,y]
    grind
  have nq := double.not.mpr q
  have u := twin nq
  rw [← rod,e] at u
  rcases (Pt.x_eq_iff nq n).mp (by grind) with h|h
  · exact ⟨Q,h⟩
  · exact ⟨-Q,by rw [smul_neg,h,neg_neg]⟩

lemma wake (h : 4 • P ≠ 0) : P.y ≠ 0 := by
  rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul] at h
  intro y; exact h (by rw [double.mpr y,smul_zero])

omit [CharZero K] in
lemma shift (P : Sail K d) (t : 4 • T = 0) : 4 • (P+T) = 4 • P := by
  rw [smul_add,t,add_zero]

lemma anchor (t : T.y = 0) : 4 • T = 0 := by
  rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul,double.mpr t,smul_zero]

lemma twenty : ∃ T : Sail ℚ 1, T ≠ 0 ∧ T.x = 20 ∧ 4 • T = 0 := by
  obtain ⟨T,n,x,y⟩ := sail (d := 1) (.inl rfl) (20 : ℚ) 180 (by norm_num)
  refine ⟨T,n,x,?_⟩
  have t := twin (P := T) (double.not.mpr (by rw [y]; norm_num))
  rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul,double]
  have hx0 : (2 • T).x = 0 := by rw [x, Nat.cast_one] at t; linarith
  have hy2 : (2 • T).y ^ 2 = 0 := by rw [rod (2 • T), hx0]; ring
  exact mul_self_eq_zero.mp (by rw [← sq]; exact hy2)

variable {R : Sail ℚ d}

lemma wave (R : Sail ℚ d) : Wave d R.x := by
  unfold Wave
  rw [← rod]; apply self_sq

lemma step0 (nd : Near d) (h : 4 • R ≠ 0) :
    ∃ A, 4 • A = 4 • R ∧ 0 < A.x := by
  obtain ⟨n,x,_⟩ := paddle (wake h)
  rcases x.lt_or_gt with neg|pos
  · obtain ⟨T,t,e,y⟩ := sail nd (-(16*(d : ℚ))) 0 (by ring)
    have u := shift R (anchor y)
    obtain ⟨z,v,_⟩ := paddle (wake (u.symm ▸ h))
    have s := (line_zero n t z).nonneg
    have dn := nd.pos
    have p := mul_pos_of_neg_of_neg neg (show T.x < 0 by rw [e]; exact neg_lt_zero.mpr (by positivity))
    exact ⟨R+T,u,((mul_nonneg_iff_of_pos_left p).mp s).lt_of_ne' v⟩
  · exact ⟨R,rfl,pos⟩

lemma step1 (nd : Near d) (h : 4 • R ≠ 0) :
    ∃ A, 4 • A = 4 • R ∧ IsSquare A.x := by
  obtain ⟨A,e,pos⟩ := step0 nd h
  obtain ⟨a,x,_⟩ := paddle (wake (e.symm ▸ h))
  rcases first nd pos (wave A) with s|⟨rfl,s⟩
  · exact ⟨A,e,s⟩
  obtain ⟨T,t,f,b⟩ := twenty
  have u := (shift A b).trans e
  obtain ⟨z,_⟩ := paddle (wake (u.symm ▸ h))
  have sq := line_zero a t z
  rw [f] at sq
  exact ⟨A+T,u,cancel s (by positivity) sq⟩

lemma step2 (nd : Near d) (h : 4 • R ≠ 0) :
    ∃ A, 4 • A = 4 • R ∧ IsSquare (A.x+16*d) ∧ IsSquare (A.x+25*d) := by
  obtain ⟨A,e,s⟩ := step1 nd h
  obtain ⟨a,x,_⟩ := paddle (wake (e.symm ▸ h))
  have pos := s.nonneg.lt_of_ne' x
  rcases second nd pos (wave A) s with ok|⟨b,c⟩
  · exact ⟨A,e,ok⟩
  obtain ⟨T,t,f,y⟩ := sail nd (0:ℚ) 0 (by simp)
  have u := (shift A (anchor y)).trans e
  obtain ⟨z,_⟩ := paddle (wake (u.symm ▸ h))
  have p := nd.pos
  refine ⟨A+T,u,cancel b (by positivity) ?_,cancel c (by positivity) ?_⟩
  · simpa only [f,zero_add] using line_sq a t z (16*d) (by simp)
  · simpa only [f,zero_add] using line_sq a t z (25*d) (by simp)

lemma row (nd : Near d) (h : 4 • R ≠ 0) :
    ∃ S, 2 • (4 • S) = 4 • R := by
  obtain ⟨A,e,b,c⟩ := step2 nd h
  obtain ⟨a,_,x,z⟩ := paddle (wake (e.symm ▸ h))
  have s : IsSquare A.x := by
    apply cancel (b.mul c) (mul_ne_zero x z)
    rw [mul_comm,← mul_assoc]
    exact wave A
  obtain ⟨S,f⟩ := halve nd a s b c
  exact ⟨S,by rw [smul_comm,f,e]⟩

lemma climb (nd : Near d) (h : 4 • R ≠ 0) (k : ℕ) :
    2^k ∣ (4 • R).x.den := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    obtain ⟨S,e⟩ := row nd h
    rw [← e] at h ⊢
    obtain ⟨n,x,_⟩ := paddle (double.not.mp h)
    have s : IsSquare (4 • S).x ∧ IsSquare ((4 • S).x+16*d) := by
      rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul] at n ⊢
      exact double_sq n
    exact denom nd (s.1.nonneg.lt_of_ne' x) (wave _) s.1 s.2 (twin h) (ih n)

lemma torsion (nd : Near d) (R : Sail ℚ d) : 4 • R = 0 := by
  by_contra h
  exact Nat.lt_two_pow_self.not_ge (Nat.le_of_dvd (Rat.den_pos _) (climb nd h _))

lemma twenty_only (nd : Near d) (ne : R.y ≠ 0) :
    R.x = 20*d ∨ R.x = -(20*d) := by
  have dn := nd.pos
  have h := double.not.mpr ne
  have n := (double_sq h).1.nonneg
  have b : (2 • R).x+16*d ≠ 0 := by positivity
  have c : (2 • R).x+25*d ≠ 0 := by positivity
  have t := torsion nd R
  rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul,double] at t
  have x : (2 • R).x = 0 := by exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 3 (Kron.push ℚ (Pt.x (OfNat.ofNat 2 • R)) (Kron.push ℚ d.cast (Kron.push ℚ (Pt.y (OfNat.ofNat 2 • R)) (Kron.fallback ℚ)))); have _d1 := _d0.add; have _d2 := _d0.mul; have _d3 := _d1 (Pt.x (OfNat.ofNat 2 • R)) (Kron.atom 0); have _d4 := Kron.interpret_atom 3 (Kron.push ℚ (Pt.x (OfNat.ofNat 2 • R)) (Kron.push ℚ d.cast (Kron.push ℚ (Pt.y (OfNat.ofNat 2 • R)) (Kron.fallback ℚ)))); have _d5 := _d4 0 (Eq.refl true); have _d6 := _d0.num; have _d7 := _d6 16; have _d8 := _d4 1 (Eq.refl true); have _d9 := _d6 25; have _d10 := Kron.Model.one _d0; have _d11 := _d4 2 (Eq.refl true); Wind.boom (-OfNat.ofNat 1 * Pt.y (OfNat.ofNat 2 • R) * Pt.y (OfNat.ofNat 2 • R) + OfNat.ofNat 1 * (Pt.y (OfNat.ofNat 2 • R) ^ OfNat.ofNat 2 - Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast))) ((Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * ((Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast) * Pt.x (OfNat.ofNat 2 • R))) (Wind.eqSum (-OfNat.ofNat 1 * Pt.y (OfNat.ofNat 2 • R) * Pt.y (OfNat.ofNat 2 • R)) (OfNat.ofNat 1 * (Pt.y (OfNat.ofNat 2 • R) ^ OfNat.ofNat 2 - Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast))) (Wind.eqScale (-OfNat.ofNat 1 * Pt.y (OfNat.ofNat 2 • R)) (Pt.y (OfNat.ofNat 2 • R)) t) (Wind.eqScale (OfNat.ofNat 1) (Pt.y (OfNat.ofNat 2 • R) ^ OfNat.ofNat 2 - Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast)) (Wind.eqDifference (Pt.y (OfNat.ofNat 2 • R) ^ OfNat.ofNat 2) (Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast)) (rod (OfNat.ofNat 2 • R))))) (Wind.neMul (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) ((Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast) * Pt.x (OfNat.ofNat 2 • R)) b (Wind.neMul (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast) (Pt.x (OfNat.ofNat 2 • R)) c deny)) (Kron.Model.finish _d0 ((Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * ((Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast) * Pt.x (OfNat.ofNat 2 • R)) + (-OfNat.ofNat 1 * Pt.y (OfNat.ofNat 2 • R) * Pt.y (OfNat.ofNat 2 • R) + OfNat.ofNat 1 * (Pt.y (OfNat.ofNat 2 • R) ^ OfNat.ofNat 2 - Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1))) (Kron.basic.mul (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))) (Kron.atom 0))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 2)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)))))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 ((Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * ((Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast) * Pt.x (OfNat.ofNat 2 • R))) (Kron.basic.mul (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1))) (Kron.basic.mul (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))) (Kron.atom 0))) (-OfNat.ofNat 1 * Pt.y (OfNat.ofNat 2 • R) * Pt.y (OfNat.ofNat 2 • R) + OfNat.ofNat 1 * (Pt.y (OfNat.ofNat 2 • R) ^ OfNat.ofNat 2 - Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 2)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))))) (_d2 (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1))) ((Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast) * Pt.x (OfNat.ofNat 2 • R)) (Kron.basic.mul (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))) (Kron.atom 0)) (_d3 (OfNat.ofNat 16 * d.cast) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)) _d5 (_d2 (OfNat.ofNat 16) (Kron.basic.num 16) d.cast (Kron.atom 1) _d7 _d8)) (_d2 (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))) (Pt.x (OfNat.ofNat 2 • R)) (Kron.atom 0) (_d3 (OfNat.ofNat 25 * d.cast) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)) _d5 (_d2 (OfNat.ofNat 25) (Kron.basic.num 25) d.cast (Kron.atom 1) _d9 _d8)) _d5)) (_d1 (-OfNat.ofNat 1 * Pt.y (OfNat.ofNat 2 • R) * Pt.y (OfNat.ofNat 2 • R)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 2)) (Kron.atom 2)) (OfNat.ofNat 1 * (Pt.y (OfNat.ofNat 2 • R) ^ OfNat.ofNat 2 - Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast))) (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)))))) (_d2 (-OfNat.ofNat 1 * Pt.y (OfNat.ofNat 2 • R)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 2)) (Pt.y (OfNat.ofNat 2 • R)) (Kron.atom 2) (_d2 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (Pt.y (OfNat.ofNat 2 • R)) (Kron.atom 2) (_d0.neg (OfNat.ofNat 1) (Kron.basic.num 1) _d10) _d11) _d11) (_d2 (OfNat.ofNat 1) (Kron.basic.num 1) (Pt.y (OfNat.ofNat 2 • R) ^ OfNat.ofNat 2 - Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) _d10 (Kron.Model.sub _d0 (Pt.y (OfNat.ofNat 2 • R) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)))) (Kron.Model.pow _d0 (Pt.y (OfNat.ofNat 2 • R)) (Kron.atom 2) Kron.Bin.one.twice _d11) (_d2 (Pt.x (OfNat.ofNat 2 • R) * (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 25 * d.cast) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))) (_d2 (Pt.x (OfNat.ofNat 2 • R)) (Kron.atom 0) (Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 16 * d.cast) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1))) _d5 (_d3 (OfNat.ofNat 16 * d.cast) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)) _d5 (_d2 (OfNat.ofNat 16) (Kron.basic.num 16) d.cast (Kron.atom 1) _d7 _d8))) (_d3 (OfNat.ofNat 25 * d.cast) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)) _d5 (_d2 (OfNat.ofNat 25) (Kron.basic.num 25) d.cast (Kron.atom 1) _d9 _d8))))))) (Kron.Model.zero _d0) (Eq.refl true)))
  exact (Classical.byContradiction fun deny ↦ have _d0 := Wind.neMul (Pt.x R - OfNat.ofNat 20 * d.cast); have _d1 := Wind.neDifference (Pt.x R); have _d2 := _d1 (OfNat.ofNat 20 * d.cast) (Wind.denyL (Pt.x R = OfNat.ofNat 20 * d.cast) (Pt.x R = -(OfNat.ofNat 20 * d.cast)) deny); let _d3 := Kron.interpret 3 (Kron.push ℚ (Pt.x R) (Kron.push ℚ d.cast (Kron.push ℚ (Pt.x (OfNat.ofNat 2 • R)) (Kron.fallback ℚ)))); have _d4 := _d3.add; have _d5 := _d3.mul; have _d6 := _d5 (Pt.x R - OfNat.ofNat 20 * d.cast) (Kron.basic.diff (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1))); have _d7 := Kron.Model.sub _d3; have _d8 := _d7 (Pt.x R) (Kron.atom 0); have _d9 := Kron.interpret_atom 3 (Kron.push ℚ (Pt.x R) (Kron.push ℚ d.cast (Kron.push ℚ (Pt.x (OfNat.ofNat 2 • R)) (Kron.fallback ℚ)))); have _d10 := _d9 0 (Eq.refl true); have _d11 := _d3.num; have _d12 := _d9 1 (Eq.refl true); have _d13 := _d5 (OfNat.ofNat 20) (Kron.basic.num 20) d.cast (Kron.atom 1) (_d11 20) _d12; have _d14 := _d8 (OfNat.ofNat 20 * d.cast) (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1)) _d10 _d13; have _d15 := Kron.Model.pow _d3; have _d16 := _d3.neg; have _d17 := _d15 d.cast (Kron.atom 1) Kron.Bin.one.twice _d12; have _d18 := _d11 4; have _d19 := _d9 2 (Eq.refl true); have _d20 := _d4 (Pt.x R) (Kron.atom 0); Wind.boom ((-OfNat.ofNat 1600 * d.cast ^ 2 + (-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) * Pt.x R) * Pt.x R * Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 1 * (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R) * (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast)) - (Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2)) ((Pt.x R - OfNat.ofNat 20 * d.cast) * ((Pt.x R - OfNat.ofNat 20 * d.cast) * (Pt.x R - -(OfNat.ofNat 20 * d.cast)) ^ 2)) (Wind.eqSum ((-OfNat.ofNat 1600 * d.cast ^ 2 + (-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) * Pt.x R) * Pt.x R * Pt.x (OfNat.ofNat 2 • R)) (OfNat.ofNat 1 * (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R) * (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast)) - (Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2)) (Wind.eqScale ((-OfNat.ofNat 1600 * d.cast ^ 2 + (-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) * Pt.x R) * Pt.x R) (Pt.x (OfNat.ofNat 2 • R)) x) (Wind.eqScale (OfNat.ofNat 1) (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R) * (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast)) - (Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2) (Wind.eqDifference (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R) * (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast))) ((Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2) (twin h)))) (_d0 ((Pt.x R - OfNat.ofNat 20 * d.cast) * (Pt.x R - -(OfNat.ofNat 20 * d.cast)) ^ 2) _d2 (_d0 ((Pt.x R - -(OfNat.ofNat 20 * d.cast)) ^ 2) _d2 (Wind.nePow (Pt.x R - -(OfNat.ofNat 20 * d.cast)) 2 (_d1 (-(OfNat.ofNat 20 * d.cast)) (Wind.denyR (Pt.x R = OfNat.ofNat 20 * d.cast) (Pt.x R = -(OfNat.ofNat 20 * d.cast)) deny))))) (Kron.Model.finish _d3 ((Pt.x R - OfNat.ofNat 20 * d.cast) * ((Pt.x R - OfNat.ofNat 20 * d.cast) * (Pt.x R - -(OfNat.ofNat 20 * d.cast)) ^ 2) + ((-OfNat.ofNat 1600 * d.cast ^ 2 + (-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) * Pt.x R) * Pt.x R * Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 1 * (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R) * (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast)) - (Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2))) (Kron.basic.add (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1))) (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1))) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1)))) Kron.Bin.one.twice))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1600)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 164)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 0))) (Kron.atom 0))) (Kron.atom 0)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d4 ((Pt.x R - OfNat.ofNat 20 * d.cast) * ((Pt.x R - OfNat.ofNat 20 * d.cast) * (Pt.x R - -(OfNat.ofNat 20 * d.cast)) ^ 2)) (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1))) (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1))) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1)))) Kron.Bin.one.twice))) ((-OfNat.ofNat 1600 * d.cast ^ 2 + (-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) * Pt.x R) * Pt.x R * Pt.x (OfNat.ofNat 2 • R) + OfNat.ofNat 1 * (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R) * (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast)) - (Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2)) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1600)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 164)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 0))) (Kron.atom 0))) (Kron.atom 0)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice)))) (_d6 ((Pt.x R - OfNat.ofNat 20 * d.cast) * (Pt.x R - -(OfNat.ofNat 20 * d.cast)) ^ 2) (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1))) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1)))) Kron.Bin.one.twice)) _d14 (_d6 ((Pt.x R - -(OfNat.ofNat 20 * d.cast)) ^ 2) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1)))) Kron.Bin.one.twice) _d14 (_d15 (Pt.x R - -(OfNat.ofNat 20 * d.cast)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1)))) Kron.Bin.one.twice (_d8 (-(OfNat.ofNat 20 * d.cast)) (Kron.basic.neg (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1))) _d10 (_d16 (OfNat.ofNat 20 * d.cast) (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 1)) _d13))))) (_d4 ((-OfNat.ofNat 1600 * d.cast ^ 2 + (-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) * Pt.x R) * Pt.x R * Pt.x (OfNat.ofNat 2 • R)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1600)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 164)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 0))) (Kron.atom 0))) (Kron.atom 0)) (Kron.atom 2)) (OfNat.ofNat 1 * (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R) * (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast)) - (Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice))) (_d5 ((-OfNat.ofNat 1600 * d.cast ^ 2 + (-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) * Pt.x R) * Pt.x R) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1600)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 164)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 0))) (Kron.atom 0))) (Kron.atom 0)) (Pt.x (OfNat.ofNat 2 • R)) (Kron.atom 2) (_d5 (-OfNat.ofNat 1600 * d.cast ^ 2 + (-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) * Pt.x R) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1600)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 164)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 0))) (Kron.atom 0))) (Pt.x R) (Kron.atom 0) (_d4 (-OfNat.ofNat 1600 * d.cast ^ 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1600)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) ((-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) * Pt.x R) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 164)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 0))) (Kron.atom 0)) (_d5 (-OfNat.ofNat 1600) (Kron.basic.neg (Kron.basic.num 1600)) (d.cast ^ 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d16 (OfNat.ofNat 1600) (Kron.basic.num 1600) (_d11 1600)) _d17) (_d5 (-OfNat.ofNat 164 * d.cast + -OfNat.ofNat 4 * Pt.x R) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 164)) (Kron.atom 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 0))) (Pt.x R) (Kron.atom 0) (_d4 (-OfNat.ofNat 164 * d.cast) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 164)) (Kron.atom 1)) (-OfNat.ofNat 4 * Pt.x R) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 0)) (_d5 (-OfNat.ofNat 164) (Kron.basic.neg (Kron.basic.num 164)) d.cast (Kron.atom 1) (_d16 (OfNat.ofNat 164) (Kron.basic.num 164) (_d11 164)) _d12) (_d5 (-OfNat.ofNat 4) (Kron.basic.neg (Kron.basic.num 4)) (Pt.x R) (Kron.atom 0) (_d16 (OfNat.ofNat 4) (Kron.basic.num 4) _d18) _d10)) _d10)) _d10) _d19) (_d5 (OfNat.ofNat 1) (Kron.basic.num 1) (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R) * (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast)) - (Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice)) (Kron.Model.one _d3) (_d7 (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R) * (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))))) ((Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice) (_d5 (OfNat.ofNat 4 * Pt.x (OfNat.ofNat 2 • R)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)) (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast) * (Pt.x R + OfNat.ofNat 25 * d.cast)) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)))) (_d5 (OfNat.ofNat 4) (Kron.basic.num 4) (Pt.x (OfNat.ofNat 2 • R)) (Kron.atom 2) _d18 _d19) (_d5 (Pt.x R * (Pt.x R + OfNat.ofNat 16 * d.cast)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)))) (Pt.x R + OfNat.ofNat 25 * d.cast) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1))) (_d5 (Pt.x R) (Kron.atom 0) (Pt.x R + OfNat.ofNat 16 * d.cast) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1))) _d10 (_d20 (OfNat.ofNat 16 * d.cast) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 1)) _d10 (_d5 (OfNat.ofNat 16) (Kron.basic.num 16) d.cast (Kron.atom 1) (_d11 16) _d12))) (_d20 (OfNat.ofNat 25 * d.cast) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 1)) _d10 (_d5 (OfNat.ofNat 25) (Kron.basic.num 25) d.cast (Kron.atom 1) (_d11 25) _d12)))) (_d15 (Pt.x R ^ OfNat.ofNat 2 - OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) Kron.Bin.one.twice (_d7 (Pt.x R ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (OfNat.ofNat 400 * d.cast ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (_d15 (Pt.x R) (Kron.atom 0) Kron.Bin.one.twice _d10) (_d5 (OfNat.ofNat 400) (Kron.basic.num 400) (d.cast ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d11 400) _d17))))))) (Kron.Model.zero _d3) (Eq.refl true)))

lemma bank_rat (R : Sail ℚ 1) : Bank R.x := by
  unfold Bank
  by_cases h : R.y = 0
  · exact (Classical.byContradiction fun deny ↦ have _d0 := Wind.neDifference (Pt.x R); have _d1 := Wind.denyR (Pt.x R = -OfNat.ofNat 20) (Pt.x R = -OfNat.ofNat 16 ∨ Pt.x R = OfNat.ofNat 0 ∨ Pt.x R = OfNat.ofNat 20) (Wind.denyR (Pt.x R = -OfNat.ofNat 25) (Pt.x R = -OfNat.ofNat 20 ∨ Pt.x R = -OfNat.ofNat 16 ∨ Pt.x R = OfNat.ofNat 0 ∨ Pt.x R = OfNat.ofNat 20) deny); have _d2 := Wind.denyR (Pt.x R = -OfNat.ofNat 16) (Pt.x R = OfNat.ofNat 0 ∨ Pt.x R = OfNat.ofNat 20) _d1; let _d3 := Kron.interpret 3 (Kron.push ℚ (Pt.x R) (Kron.push ℚ (Pt.y R) (Kron.push ℚ (Nat.cast (OfNat.ofNat 1)) (Kron.fallback ℚ)))); have _d4 := _d3.add; have _d5 := _d3.mul; have _d6 := Kron.Model.sub _d3; have _d7 := _d6 (Pt.x R) (Kron.atom 0); have _d8 := Kron.interpret_atom 3 (Kron.push ℚ (Pt.x R) (Kron.push ℚ (Pt.y R) (Kron.push ℚ (Nat.cast (OfNat.ofNat 1)) (Kron.fallback ℚ)))); have _d9 := _d8 0 (Eq.refl true); have _d10 := _d3.neg; have _d11 := _d3.num; have _d12 := _d11 25; have _d13 := _d11 16; have _d14 := _d7 (-OfNat.ofNat 16) (Kron.basic.neg (Kron.basic.num 16)) _d9 (_d10 (OfNat.ofNat 16) (Kron.basic.num 16) _d13); have _d15 := _d5 (Pt.x R) (Kron.atom 0); have _d16 := _d11 36; have _d17 := Kron.Model.one _d3; have _d18 := _d8 1 (Eq.refl true); have _d19 := _d4 (Pt.x R) (Kron.atom 0); have _d20 := _d8 2 (Eq.refl true); have _d21 := _d10 (OfNat.ofNat 14400) (Kron.basic.num 14400) (_d11 14400); have _d22 := _d5 (OfNat.ofNat 400) (Kron.basic.num 400); have _d23 := _d11 400; Wind.boom ((OfNat.ofNat 36 + -OfNat.ofNat 1 * (Pt.x R - -OfNat.ofNat 16)) * Pt.y R * Pt.y R + ((-OfNat.ofNat 36 + (Pt.x R - -OfNat.ofNat 16)) * (Pt.y R ^ OfNat.ofNat 2 - Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1))) + (-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) * Pt.x R * (Nat.cast (OfNat.ofNat 1) - OfNat.ofNat 1))) ((Pt.x R - -OfNat.ofNat 25) * (Pt.x R - -OfNat.ofNat 16) * (Pt.x R * (Pt.x R - OfNat.ofNat 20))) (Wind.eqSum ((OfNat.ofNat 36 + -OfNat.ofNat 1 * (Pt.x R - -OfNat.ofNat 16)) * Pt.y R * Pt.y R) ((-OfNat.ofNat 36 + (Pt.x R - -OfNat.ofNat 16)) * (Pt.y R ^ OfNat.ofNat 2 - Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1))) + (-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) * Pt.x R * (Nat.cast (OfNat.ofNat 1) - OfNat.ofNat 1)) (Wind.eqScale ((OfNat.ofNat 36 + -OfNat.ofNat 1 * (Pt.x R - -OfNat.ofNat 16)) * Pt.y R) (Pt.y R) h) (Wind.eqSum ((-OfNat.ofNat 36 + (Pt.x R - -OfNat.ofNat 16)) * (Pt.y R ^ OfNat.ofNat 2 - Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1)))) ((-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) * Pt.x R * (Nat.cast (OfNat.ofNat 1) - OfNat.ofNat 1)) (Wind.eqScale (-OfNat.ofNat 36 + (Pt.x R - -OfNat.ofNat 16)) (Pt.y R ^ OfNat.ofNat 2 - Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1))) (Wind.eqDifference (Pt.y R ^ OfNat.ofNat 2) (Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1))) (rod R))) (Wind.eqScale ((-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) * Pt.x R) (Nat.cast (OfNat.ofNat 1) - OfNat.ofNat 1) (Wind.eqDifference (Nat.cast (OfNat.ofNat 1)) (OfNat.ofNat 1) (Nat.cast_one))))) (Wind.neMul ((Pt.x R - -OfNat.ofNat 25) * (Pt.x R - -OfNat.ofNat 16)) (Pt.x R * (Pt.x R - OfNat.ofNat 20)) (Wind.neMul (Pt.x R - -OfNat.ofNat 25) (Pt.x R - -OfNat.ofNat 16) (_d0 (-OfNat.ofNat 25) (Wind.denyL (Pt.x R = -OfNat.ofNat 25) (Pt.x R = -OfNat.ofNat 20 ∨ Pt.x R = -OfNat.ofNat 16 ∨ Pt.x R = OfNat.ofNat 0 ∨ Pt.x R = OfNat.ofNat 20) deny)) (_d0 (-OfNat.ofNat 16) (Wind.denyL (Pt.x R = -OfNat.ofNat 16) (Pt.x R = OfNat.ofNat 0 ∨ Pt.x R = OfNat.ofNat 20) _d1))) (Wind.neMul (Pt.x R) (Pt.x R - OfNat.ofNat 20) (Wind.denyL (Pt.x R = OfNat.ofNat 0) (Pt.x R = OfNat.ofNat 20) _d2) (_d0 (OfNat.ofNat 20) (Wind.denyR (Pt.x R = OfNat.ofNat 0) (Pt.x R = OfNat.ofNat 20) _d2)))) (Kron.Model.finish _d3 ((Pt.x R - -OfNat.ofNat 25) * (Pt.x R - -OfNat.ofNat 16) * (Pt.x R * (Pt.x R - OfNat.ofNat 20)) + ((OfNat.ofNat 36 + -OfNat.ofNat 1 * (Pt.x R - -OfNat.ofNat 16)) * Pt.y R * Pt.y R + ((-OfNat.ofNat 36 + (Pt.x R - -OfNat.ofNat 16)) * (Pt.y R ^ OfNat.ofNat 2 - Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1))) + (-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) * Pt.x R * (Nat.cast (OfNat.ofNat 1) - OfNat.ofNat 1)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 25))) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 20)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.num 36) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 1)) (Kron.atom 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 36)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 2)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 2)))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.neg (Kron.basic.num 14400)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 14400)) (Kron.atom 2)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 1476)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 0)))) (Kron.atom 0)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1)))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d4 ((Pt.x R - -OfNat.ofNat 25) * (Pt.x R - -OfNat.ofNat 16) * (Pt.x R * (Pt.x R - OfNat.ofNat 20))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 25))) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 20)))) ((OfNat.ofNat 36 + -OfNat.ofNat 1 * (Pt.x R - -OfNat.ofNat 16)) * Pt.y R * Pt.y R + ((-OfNat.ofNat 36 + (Pt.x R - -OfNat.ofNat 16)) * (Pt.y R ^ OfNat.ofNat 2 - Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1))) + (-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) * Pt.x R * (Nat.cast (OfNat.ofNat 1) - OfNat.ofNat 1))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.num 36) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 1)) (Kron.atom 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 36)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 2)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 2)))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.neg (Kron.basic.num 14400)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 14400)) (Kron.atom 2)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 1476)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 0)))) (Kron.atom 0)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1))))) (_d5 ((Pt.x R - -OfNat.ofNat 25) * (Pt.x R - -OfNat.ofNat 16)) (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 25))) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Pt.x R * (Pt.x R - OfNat.ofNat 20)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 20))) (_d5 (Pt.x R - -OfNat.ofNat 25) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 25))) (Pt.x R - -OfNat.ofNat 16) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))) (_d7 (-OfNat.ofNat 25) (Kron.basic.neg (Kron.basic.num 25)) _d9 (_d10 (OfNat.ofNat 25) (Kron.basic.num 25) _d12)) _d14) (_d15 (Pt.x R - OfNat.ofNat 20) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 20)) _d9 (_d7 (OfNat.ofNat 20) (Kron.basic.num 20) _d9 (_d11 20)))) (_d4 ((OfNat.ofNat 36 + -OfNat.ofNat 1 * (Pt.x R - -OfNat.ofNat 16)) * Pt.y R * Pt.y R) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.num 36) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 1)) (Kron.atom 1)) ((-OfNat.ofNat 36 + (Pt.x R - -OfNat.ofNat 16)) * (Pt.y R ^ OfNat.ofNat 2 - Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1))) + (-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) * Pt.x R * (Nat.cast (OfNat.ofNat 1) - OfNat.ofNat 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 36)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 2)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 2)))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.neg (Kron.basic.num 14400)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 14400)) (Kron.atom 2)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 1476)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 0)))) (Kron.atom 0)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1)))) (_d5 ((OfNat.ofNat 36 + -OfNat.ofNat 1 * (Pt.x R - -OfNat.ofNat 16)) * Pt.y R) (Kron.basic.mul (Kron.basic.add (Kron.basic.num 36) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 1)) (Pt.y R) (Kron.atom 1) (_d5 (OfNat.ofNat 36 + -OfNat.ofNat 1 * (Pt.x R - -OfNat.ofNat 16)) (Kron.basic.add (Kron.basic.num 36) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Pt.y R) (Kron.atom 1) (_d4 (OfNat.ofNat 36) (Kron.basic.num 36) (-OfNat.ofNat 1 * (Pt.x R - -OfNat.ofNat 16)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) _d16 (_d5 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (Pt.x R - -OfNat.ofNat 16) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))) (_d10 (OfNat.ofNat 1) (Kron.basic.num 1) _d17) _d14)) _d18) _d18) (_d4 ((-OfNat.ofNat 36 + (Pt.x R - -OfNat.ofNat 16)) * (Pt.y R ^ OfNat.ofNat 2 - Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 36)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 2)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 2)))))) ((-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) * Pt.x R * (Nat.cast (OfNat.ofNat 1) - OfNat.ofNat 1)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.neg (Kron.basic.num 14400)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 14400)) (Kron.atom 2)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 1476)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 0)))) (Kron.atom 0)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1))) (_d5 (-OfNat.ofNat 36 + (Pt.x R - -OfNat.ofNat 16)) (Kron.basic.add (Kron.basic.neg (Kron.basic.num 36)) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Pt.y R ^ OfNat.ofNat 2 - Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1))) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 2)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 2))))) (_d4 (-OfNat.ofNat 36) (Kron.basic.neg (Kron.basic.num 36)) (Pt.x R - -OfNat.ofNat 16) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))) (_d10 (OfNat.ofNat 36) (Kron.basic.num 36) _d16) _d14) (_d6 (Pt.y R ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) * (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1))) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 2)))) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 2)))) (Kron.Model.pow _d3 (Pt.y R) (Kron.atom 1) Kron.Bin.one.twice _d18) (_d5 (Pt.x R * (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1))) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 2)))) (Pt.x R + OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1)) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 2))) (_d15 (Pt.x R + OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) (Kron.basic.add (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 2))) _d9 (_d19 (OfNat.ofNat 16 * Nat.cast (OfNat.ofNat 1)) (Kron.basic.mul (Kron.basic.num 16) (Kron.atom 2)) _d9 (_d5 (OfNat.ofNat 16) (Kron.basic.num 16) (Nat.cast (OfNat.ofNat 1)) (Kron.atom 2) _d13 _d20))) (_d19 (OfNat.ofNat 25 * Nat.cast (OfNat.ofNat 1)) (Kron.basic.mul (Kron.basic.num 25) (Kron.atom 2)) _d9 (_d5 (OfNat.ofNat 25) (Kron.basic.num 25) (Nat.cast (OfNat.ofNat 1)) (Kron.atom 2) _d12 _d20))))) (_d5 ((-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) * Pt.x R) (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.neg (Kron.basic.num 14400)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 14400)) (Kron.atom 2)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 1476)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 0)))) (Kron.atom 0)) (Nat.cast (OfNat.ofNat 1) - OfNat.ofNat 1) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1)) (_d5 (-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) + (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R)) (Kron.basic.add (Kron.basic.add (Kron.basic.neg (Kron.basic.num 14400)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 14400)) (Kron.atom 2)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 1476)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 0)))) (Pt.x R) (Kron.atom 0) (_d4 (-OfNat.ofNat 14400 + (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1))) (Kron.basic.add (Kron.basic.neg (Kron.basic.num 14400)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 14400)) (Kron.atom 2)))) (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) + (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 1476)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 0))) (_d4 (-OfNat.ofNat 14400) (Kron.basic.neg (Kron.basic.num 14400)) (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16) + -OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 14400)) (Kron.atom 2))) _d21 (_d4 (OfNat.ofNat 400 * (Pt.x R - -OfNat.ofNat 16)) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (-OfNat.ofNat 14400 * Nat.cast (OfNat.ofNat 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 14400)) (Kron.atom 2)) (_d22 (Pt.x R - -OfNat.ofNat 16) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))) _d23 _d14) (_d5 (-OfNat.ofNat 14400) (Kron.basic.neg (Kron.basic.num 14400)) (Nat.cast (OfNat.ofNat 1)) (Kron.atom 2) _d21 _d20))) (_d4 (OfNat.ofNat 400 * (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16))) (Kron.basic.mul (Kron.basic.num 400) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) ((-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) * Pt.x R) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 1476)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Kron.atom 0)) (_d22 (Nat.cast (OfNat.ofNat 1) * (Pt.x R - -OfNat.ofNat 16)) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) _d23 (_d5 (Nat.cast (OfNat.ofNat 1)) (Kron.atom 2) (Pt.x R - -OfNat.ofNat 16) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))) _d20 _d14)) (_d5 (-OfNat.ofNat 1476 + OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) (Kron.basic.add (Kron.basic.neg (Kron.basic.num 1476)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))))) (Pt.x R) (Kron.atom 0) (_d4 (-OfNat.ofNat 1476) (Kron.basic.neg (Kron.basic.num 1476)) (OfNat.ofNat 41 * (Pt.x R - -OfNat.ofNat 16)) (Kron.basic.mul (Kron.basic.num 41) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16)))) (_d10 (OfNat.ofNat 1476) (Kron.basic.num 1476) (_d11 1476)) (_d5 (OfNat.ofNat 41) (Kron.basic.num 41) (Pt.x R - -OfNat.ofNat 16) (Kron.basic.diff (Kron.atom 0) (Kron.basic.neg (Kron.basic.num 16))) (_d11 41) _d14)) _d9))) _d9) (_d6 (Nat.cast (OfNat.ofNat 1)) (Kron.atom 2) (OfNat.ofNat 1) (Kron.basic.num 1) _d20 _d17))))) (Kron.Model.zero _d3) (Eq.refl true)))
  rcases twenty_only (.inl rfl) h with e|e <;> rw [e] <;> norm_num

lemma flat_rat (R : Sail ℚ 5) : R.y = 0 := by
  by_contra h
  have w := wave R
  unfold Wave at w
  rcases twenty_only (.inr rfl) h with e|e <;> rw [e] at w <;> norm_num at w

variable (G : Gold K) {Q : Sail K 1}

lemma fixed_bank (fx : G.turn Q.x = Q.x) (fy : G.turn Q.y = Q.y) : Bank Q.x := by
  obtain ⟨x,ex⟩ := G.descend fx
  obtain ⟨y,ey⟩ := G.descend fy
  have r := rod Q
  rw [← ex,← ey] at r
  obtain ⟨S,_,s,_⟩ := sail (.inl rfl) x y (by
    apply Rat.cast_injective (α := K)
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Nat.cast_one, mul_one] using r)
  have b := bank_rat S
  rw [s] at b
  rw [← ex]
  unfold Bank at *
  exact_mod_cast b

lemma flipped_flat (fx : G.turn Q.x = Q.x) (fy : G.turn Q.y = -Q.y) : Q.y = 0 := by
  obtain ⟨x,ex⟩ := G.descend (x := 5*Q.x) (by rw [map_mul,map_ofNat,fx])
  obtain ⟨y,ey⟩ := G.descend (x := 5*(G.d*Q.y)) (by
    rw [map_mul,map_ofNat,map_mul,G.flip,fy,neg_mul_neg])
  have r : (y : K)^2 = x*((x : K)+16*5)*((x : K)+25*5) := by
    rw [ey,ex,mul_pow,mul_pow,G.root,rod,Nat.cast_one]
    ring
  obtain ⟨S,_,_,s⟩ := sail (.inr rfl) x y (by
    apply Rat.cast_injective (α := K)
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Nat.cast_ofNat] using r)
  rw [← s,flat_rat,Rat.cast_zero] at ey
  focus (rename_i _ri0 _ri1 _ _; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 2 (Kron.push K (Pt.y Q) (Kron.push K G.d (Kron.fallback K))); have _d1 := _d0.add; have _d2 := _d0.mul; have _d3 := Kron.interpret_atom 2 (Kron.push K (Pt.y Q) (Kron.push K G.d (Kron.fallback K))); have _d4 := _d3 0 (Eq.refl true); have _d5 := _d0.num; have _d6 := _d2 G.d (Kron.atom 1); have _d7 := _d3 1 (Eq.refl true); have _d8 := Kron.Model.sub _d0; have _d9 := Kron.Model.zero _d0; have _d10 := _d5 5; Wind.boom (G.d * (OfNat.ofNat 0 - OfNat.ofNat 5 * (G.d * Pt.y Q)) + OfNat.ofNat 5 * Pt.y Q * (G.d ^ OfNat.ofNat 2 - OfNat.ofNat 5)) (Pt.y Q * OfNat.ofNat 25) (Wind.eqSum (G.d * (OfNat.ofNat 0 - OfNat.ofNat 5 * (G.d * Pt.y Q))) (OfNat.ofNat 5 * Pt.y Q * (G.d ^ OfNat.ofNat 2 - OfNat.ofNat 5)) (Wind.eqScale G.d (OfNat.ofNat 0 - OfNat.ofNat 5 * (G.d * Pt.y Q)) (Wind.eqDifference (OfNat.ofNat 0) (OfNat.ofNat 5 * (G.d * Pt.y Q)) ey)) (Wind.eqScale (OfNat.ofNat 5 * Pt.y Q) (G.d ^ OfNat.ofNat 2 - OfNat.ofNat 5) (Wind.eqDifference (G.d ^ OfNat.ofNat 2) (OfNat.ofNat 5) G.root))) (Wind.neMul (Pt.y Q) (OfNat.ofNat 25) deny (Wind.neNat 24)) (Kron.Model.finish _d0 (Pt.y Q * OfNat.ofNat 25 + (G.d * (OfNat.ofNat 0 - OfNat.ofNat 5 * (G.d * Pt.y Q)) + OfNat.ofNat 5 * Pt.y Q * (G.d ^ OfNat.ofNat 2 - OfNat.ofNat 5))) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.num 25)) (Kron.basic.add (Kron.basic.mul (Kron.atom 1) (Kron.basic.diff (Kron.basic.num 0) (Kron.basic.mul (Kron.basic.num 5) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 5) (Kron.atom 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.num 5))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 (Pt.y Q * OfNat.ofNat 25) (Kron.basic.mul (Kron.atom 0) (Kron.basic.num 25)) (G.d * (OfNat.ofNat 0 - OfNat.ofNat 5 * (G.d * Pt.y Q)) + OfNat.ofNat 5 * Pt.y Q * (G.d ^ OfNat.ofNat 2 - OfNat.ofNat 5)) (Kron.basic.add (Kron.basic.mul (Kron.atom 1) (Kron.basic.diff (Kron.basic.num 0) (Kron.basic.mul (Kron.basic.num 5) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 5) (Kron.atom 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.num 5)))) (_d2 (Pt.y Q) (Kron.atom 0) (OfNat.ofNat 25) (Kron.basic.num 25) _d4 (_d5 25)) (_d1 (G.d * (OfNat.ofNat 0 - OfNat.ofNat 5 * (G.d * Pt.y Q))) (Kron.basic.mul (Kron.atom 1) (Kron.basic.diff (Kron.basic.num 0) (Kron.basic.mul (Kron.basic.num 5) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))))) (OfNat.ofNat 5 * Pt.y Q * (G.d ^ OfNat.ofNat 2 - OfNat.ofNat 5)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 5) (Kron.atom 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.num 5))) (_d6 (OfNat.ofNat 0 - OfNat.ofNat 5 * (G.d * Pt.y Q)) (Kron.basic.diff (Kron.basic.num 0) (Kron.basic.mul (Kron.basic.num 5) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0)))) _d7 (_d8 (OfNat.ofNat 0) (Kron.basic.num 0) (OfNat.ofNat 5 * (G.d * Pt.y Q)) (Kron.basic.mul (Kron.basic.num 5) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) _d9 (_d2 (OfNat.ofNat 5) (Kron.basic.num 5) (G.d * Pt.y Q) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0)) _d10 (_d6 (Pt.y Q) (Kron.atom 0) _d7 _d4)))) (_d2 (OfNat.ofNat 5 * Pt.y Q) (Kron.basic.mul (Kron.basic.num 5) (Kron.atom 0)) (G.d ^ OfNat.ofNat 2 - OfNat.ofNat 5) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.num 5)) (_d2 (OfNat.ofNat 5) (Kron.basic.num 5) (Pt.y Q) (Kron.atom 0) _d10 _d4) (_d8 (G.d ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (OfNat.ofNat 5) (Kron.basic.num 5) (Kron.Model.pow _d0 G.d (Kron.atom 1) Kron.Bin.one.twice _d7) _d10)))) _d9 (Eq.refl true))))

include G in
lemma double_bank : Bank (2 • Q).x := by
  let f : Sail K 1 →+ Sail K 1 := Pt.map G.turn (by ext <;> simp [map_ofNat])
  have ff : f (f Q) = Q := by apply Pt.ext <;> simp [f,G.twice]
  have anti : f (Q-f Q) = -(Q-f Q) := by rw [map_sub,ff,neg_sub]
  have x := congrArg Pt.x anti
  have y := congrArg Pt.y anti
  rw [show f = _ from rfl,Pt.x_map,Pt.x_neg] at x
  rw [show f = _ from rfl,Pt.y_map,y_neg] at y
  have b : 2 • (Q-f Q) = 0 := double.mpr (flipped_flat G x y)
  rw [smul_sub,← map_nsmul,sub_eq_zero] at b
  refine fixed_bank G ?_ ?_
  · simpa only [f,Pt.x_map] using congrArg Pt.x b.symm
  · simpa only [f,Pt.y_map] using congrArg Pt.y b.symm

include G

lemma light_side {x : K} (b : Bank x) (s : IsSquare x) : x = 0 ∨ x = 20 := by
  obtain ⟨z,e⟩ := s
  have no (q : ℚ) (n : q < 0) (h : x = q) : False :=
    n.not_ge (G.nonneg (x := z) (by rw [sq,← e,h]))
  rcases b with k|k|k|k
  · exact (no (-25) (by norm_num) (by simpa)).elim
  · exact (no (-20) (by norm_num) (by simpa)).elim
  · exact (no (-16) (by norm_num) (by simpa)).elim
  · exact k

lemma join (Q : Sail K 1) : Bank Q.x ∨ Isle Q.x := by
  by_cases y : Q.y = 0
  · left
    unfold Bank
    have r := rod Q
    rw [Nat.cast_one,y] at r
    grind
  have h := double.not.mpr y
  have t := twin h
  rw [Nat.cast_one] at t
  rcases light_side G (double_bank G) (double_sq h).1 with e|e
  · left
    unfold Bank
    grind
  right
  have m :
      (Q.x = -10+6*G.d ∨ Q.x = 50+30*G.d) ∨
      (Q.x = -10+6*(-G.d) ∨ Q.x = 50+30*(-G.d)) := by
    have h1 : (Q.x ^ 2 + 20 * Q.x - 80) * (Q.x ^ 2 - 100 * Q.x - 2000) = 0 := by
      rw [e] at t; linear_combination -t
    rcases mul_eq_zero.mp h1 with hq | hq
    · have h2 : (Q.x - (-10 + 6 * G.d)) * (Q.x - (-10 + 6 * (-G.d))) = 0 := by
        linear_combination hq - 36 * G.root
      rcases mul_eq_zero.mp h2 with hr | hr
      · exact .inl (.inl (sub_eq_zero.mp hr))
      · exact .inr (.inl (sub_eq_zero.mp hr))
    · have h2 : (Q.x - (50 + 30 * G.d)) * (Q.x - (50 + 30 * (-G.d))) = 0 := by
        linear_combination hq - 900 * G.root
      rcases mul_eq_zero.mp h2 with hr | hr
      · exact .inl (.inr (sub_eq_zero.mp hr))
      · exact .inr (.inr (sub_eq_zero.mp hr))
  rcases m with m|m
  · exact ⟨_,G.root,m⟩
  · exact ⟨-G.d,by rw [neg_sq,G.root],m⟩

end Low

theorem lowTide : LowTide where
  pool G x y e := by
    obtain ⟨Q,_,rfl,_⟩ := Low.sail (.inl rfl) x y (by simpa)
    exact Low.join G Q
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Squid -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal
open Nat (Primes)

scoped instance : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace Squid

variable {p : Primes} {r : GRes p} {g h : GQ}




lemma swim {S : Submodule (ZMod p) (Mat (ZMod p))} (tg : r.tr g ≠ 0)
    (a : r.rho (g*h) ∈ S) (b : r.rho (g⁻¹*h) ∈ S) : r.rho h ∈ S := by
  rw [show g*h = g^2*(g⁻¹*h) by group, map_mul, map_pow, Lode.Two.sq,
      sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← map_mul,
      mul_inv_cancel_left] at a
  apply (S.smul_mem_iff tg).mp
  simpa only [Resid.tr, sub_add_cancel] using S.add_mem a (S.smul_mem (r.rho g).det b)

def sump (r : GRes p) := Submodule.span (ZMod p) (r.rho '' {g | cycl₁ p g = 1})

lemma fills (i : r.Irred) (f : ∀ h, r.rho h ∈ sump r) : r.Adequate := by
  refine top_unique (i.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨h,rfl⟩
  exact f h

lemma into (r : GRes p) (e : cycl₁ p h = 1) : r.rho h ∈ sump r :=
  Submodule.subset_span ⟨h,e,rfl⟩

lemma unit_cases {x : (ZMod p)ˣ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have : (x : ZMod p) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val,h]; rfl
  exact (sq_eq_one_iff.mp this).imp Units.ext Units.ext

lemma cross_half (tg : r.tr g ≠ 0) (ng : cycl₁ p g = -1)
    (s : (cycl₁ p h)^2 = 1) : r.rho h ∈ sump r := by
  rcases unit_cases s with e|e
  · exact into r e
  exact swim tg (into r (by simp [ng,e])) (into r (by simp [ng,e]))


def Axial (r : GRes p) :=
  (∀ g, r.rho g 0 1 = 0) ∨ (∀ g, r.rho g 1 0 = 0)

lemma axial (hp : 3 ≤ p.val) (fr : Framed r) (i : ¬ r.Irred) : Axial r := by
  unfold Axial; by_contra! h
  exact i (fr.irred hp h.1 h.2)

lemma reflect (fr : Framed r) (g : GQ) :
    r.tr (conjInf * g) = r.rho g 0 0 - r.rho g 1 1 := by
  rw [Resid.tr, Matrix.trace_fin_two, map_mul, fr.eqn, Matrix.diagonal_mul, Matrix.diagonal_mul]
  simp [tone, sub_eq_add_neg]

def Diag {R : Type*} [Zero R] (M : Mat R) := M 0 1 = 0 ∧ M 1 0 = 0
def Anti {R : Type*} [Zero R] (M : Mat R) := M 0 0 = 0 ∧ M 1 1 = 0

lemma z3sq (x : ZMod p3) : x ≠ 0 → x ^ 2 = 1 := by
  revert x; change ∀ x : ZMod 3, _; decide

lemma z3unit (x : (ZMod p3)ˣ) : x ^ 2 = 1 := Units.ext (z3sq _ x.ne_zero)

section Three
variable {r : GRes p3} (fr : Framed r) (bad : ¬r.Adequate) (i : r.Irred)
include fr bad i

lemma diag_rel (g : GQ) : r.rho g 0 0 = (cycl₁ p3 g : ZMod p3) * r.rho g 1 1 := by
  have tr (h) (n : cycl₁ p3 h = -1) : r.tr h = 0 := by
    by_contra e
    exact bad (fills i (fun k => cross_half e n (z3unit _)))
  rcases unit_cases (z3unit (cycl₁ p3 g)) with e|e
  · rw [e,Units.val_one,one_mul, ← sub_eq_zero, ← reflect fr]
    exact tr _ (by rw [map_mul,e,mul_one,cycl₁_conjInf])
  · rw [e,Units.val_neg,Units.val_one,neg_one_mul, ← add_eq_zero_iff_eq_neg]
    rw [← Matrix.trace_fin_two]
    exact tr _ e

lemma side_rel (g : GQ) : r.rho g 0 1 = 0 ↔ r.rho g 1 0 = 0 := by
  obtain ⟨h,b,c⟩ := Frames.both i
  have a := diag_rel fr bad i (g*h)
  rw [map_mul, map_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, diag_rel fr bad i, diag_rel fr bad i] at a
  have e : r.rho g 0 1 * r.rho h 1 0 =
      (cycl₁ p3 g : ZMod p3) * (cycl₁ p3 h : ZMod p3) * (r.rho g 1 0 * r.rho h 0 1) := by
    linear_combination a
  simpa [b,c] using (congrArg (· = 0) e).to_iff

theorem three (g : GQ) : Diag (r.rho g) ∨ Anti (r.rho g) := by
  by_cases h : r.rho g 1 1 = 0
  · exact .inr ⟨by rw [diag_rel fr bad i,h,mul_zero],h⟩
  have d := r.det_rho g
  rw [Matrix.det_fin_two,diag_rel fr bad i,mul_assoc,← pow_two,z3sq _ h] at d
  simp [side_rel fr bad i] at d
  exact .inl ⟨(side_rel fr bad i g).mpr d,d⟩

end Three

lemma nd (r : GRes p) (g) : (r.rho g).det ≠ 0 := by
  rw [r.det_rho]; exact Units.ne_zero _


def amber : GQ →* (ZMod p5)ˣ := cycl₁ p5 ^ 2

lemma amber_cases (g) : amber g = 1 ∨ amber g = -1 := by
  have h : ∀ x : ZMod 5, x ≠ 0 → (x^2)^2 = 1 := by decide
  exact unit_cases (Units.ext (h _ (cycl₁ p5 g).ne_zero))

lemma amber_conj : amber conjInf = 1 := by
  change (cycl₁ p5 conjInf)^2 = 1
  rw [cycl₁_conjInf]; simp

section Five
variable {r : GRes p5}



lemma jumpHalf (fr : Framed r) (i : r.Irred) (hg : amber g = -1) :
    ∃ h, cycl₁ p5 h = -1 ∧ r.tr h ≠ 0 := by
  by_contra! lost
  have tr (x : GQ) (hx : amber x = -1) :
      r.tr x ^ 2 - 2*(r.rho x).det = 0 := by
    have e := lost (x^2) (by rw [map_pow]; exact hx)
    rwa [Resid.tr,map_pow,Lode.Two.tr_sq] at e
  have tri (x : GQ) (hx : amber x = -1) :
      r.rho x 0 1 * r.rho x 1 0 = 0 := by
    have u := tr x hx
    have v := tr (conjInf*x) (by rw [map_mul,amber_conj,one_mul,hx])
    rw [Resid.tr,Matrix.trace_fin_two,Matrix.det_fin_two] at u
    rw [reflect fr,map_mul,Matrix.det_mul,fr, Frames.det_sign, Matrix.det_fin_two] at v
    refine (mul_eq_zero.mp (show (4:ZMod p5) * _ = 0 from ?_)).resolve_left (by decide)
    linear_combination u-v
  obtain ⟨f,b,c⟩ := Frames.both i
  have sides := mul_ne_zero b c
  have hf := (amber_cases f).resolve_right (fun n => sides (tri f n))
  have u := tri (g*f) (by rw [map_mul,hg,hf,mul_one])
  have v := tri (g*(conjInf*f)) (by rw [map_mul,map_mul,amber_conj,hg,hf,one_mul,mul_one])
  rw [map_mul, Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two] at u v
  rw [map_mul,fr.eqn] at v
  simp [Matrix.diagonal_mul,tone,-mul_eq_zero] at v
  apply mul_ne_zero (mul_ne_zero (show (2:ZMod p5) ≠ 0 from by decide) (nd r g)) sides
  rw [Matrix.det_fin_two,tri g hg]
  linear_combination u - v - 2 * (r.rho f 0 0) * (r.rho f 1 1) * tri g hg

variable (fr : Framed r) (bad : ¬r.Adequate) (i : r.Irred)
include fr bad i

lemma pale (hg : amber g = -1) : r.tr g = 0 := by
  by_contra ne
  obtain ⟨f,n,t⟩ := jumpHalf fr i hg
  have s (h : GQ) (hh : amber h = 1) : r.rho h ∈ sump r := cross_half t n hh
  refine bad (fills i (fun h => ?_))
  rcases amber_cases h with e|e
  · exact s h e
  exact swim ne (s _ (by simp [hg,e])) (s _ (by simp [hg,e]))

theorem fiveNeg (hg : amber g = -1) : Anti (r.rho g) := by
  have t := pale fr bad i hg
  have v := pale fr bad i (g := conjInf*g) (by rw [map_mul,amber_conj,one_mul,hg])
  rw [Resid.tr,Matrix.trace_fin_two] at t
  rw [reflect fr] at v
  have e : r.rho g 0 0 = r.rho g 1 1 := sub_eq_zero.mp v
  rw [e,← two_mul] at t
  have z := (mul_eq_zero.mp t).resolve_left (by decide)
  exact ⟨e.trans z,z⟩

theorem fivePos (hg : amber g = -1) (hh : amber h = 1) : Diag (r.rho h) := by
  obtain ⟨a,d⟩ := fiveNeg fr bad i hg
  have e := fiveNeg fr bad i (g := g*h) (by rw [map_mul, hg, hh, mul_one])
  have n := nd r g
  simp [Matrix.det_fin_two,a] at n
  simpa [map_mul,Diag,Matrix.mul_apply,Fin.sum_univ_two,a,d,n] using e.symm

end Five
end Squid
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Grotto -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North

lemma rational {x : QB} (h : ∀ g : GQ, g x = x) : ∃ q : ℚ, (q : QB) = x := by
  obtain ⟨q,e⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed x).mpr h)
  exact ⟨q, by simpa using e⟩

namespace Grotto

open Squid

def two : Nat.Primes := ⟨2,by decide⟩
def swap : GQ := loc two (frob two)

lemma det_swap : (cycl₁ p5 swap : ZMod p5) = 2 := by
  rw [swap,cycl₁_frob (by decide),two]; rfl

lemma amber_swap : amber swap = -1 := by
  apply Units.ext
  change (cycl₁ p5 swap : ZMod p5)^2 = -1
  rw [det_swap]
  decide

def goldfield : Subfield QB :=
  (IntermediateField.fixedField amber.ker).toSubfield

lemma mem (x : QB) : x ∈ goldfield ↔ ∀ g, amber g = 1 → g x = x :=
  IntermediateField.mem_fixedField_iff ..

lemma swap_mem {x : QB} (h : x ∈ goldfield) : swap x ∈ goldfield := by
  refine (mem _).mpr fun g hg => ?_
  have e := (mem _).mp h (swap⁻¹ * g * swap) (by simp [hg])
  simpa using congrArg swap e

def bat : goldfield →+* goldfield :=
  ((swap : QB →+* QB).comp goldfield.subtype).codRestrict _ fun x => swap_mem x.prop

def radical : QB := 1 + 2 * (zeta 5 + zeta 5 ^ 4)

lemma fpow : zeta 5 ^ 5 = 1 := (primitive_zeta (by decide)).pow_eq_one
lemma fnon : zeta 5 ≠ 1 := (primitive_zeta (by decide)).ne_one (by decide)

lemma radmem : radical ∈ goldfield := by
  refine (mem _).mpr fun g hg => ?_
  rw [radical,map_add,map_one,map_mul,map_ofNat,map_add,map_pow,cycl₁_pow p5 g fpow]
  rcases unit_cases hg with e|e
  · rw [e, Units.val_one, root_one fpow]
  · rw [e,show ((-1 : (ZMod p5)ˣ) : ZMod p5).val = 4 by decide]
    grind [fpow]

def gold : Gold goldfield where
  turn := bat
  twice x := Subtype.ext ((mem _).mp x.prop (swap*swap) (by rw [map_mul,amber_swap]; simp))
  descend {x} h := by
    have f (g : GQ) : g (x : QB) = x := by
      rcases amber_cases g with e|e
      · exact (mem _).mp x.prop g e
      · have s : swap (x : QB) = x := congrArg Subtype.val h
        simpa [s] using ((mem _).mp x.prop (g*swap) (by rw [map_mul,e,amber_swap]; simp))
    obtain ⟨q,hq⟩ := rational f
    exact ⟨q,Subtype.ext (by simpa using hq)⟩
  d := ⟨radical,radmem⟩
  root := Subtype.ext (by
    change radical ^ 2 = goldfield.subtype 5
    rw [radical,map_ofNat]
    grind [fpow,fnon])
  flip := Subtype.ext (by
    change swap radical = -radical
    rw [radical,map_add,map_one,map_mul,map_ofNat,map_add,map_pow,cycl₁_pow p5 swap fpow,
      det_swap,show (2 : ZMod p5).val = 2 by decide]
    grind [fpow,fnon])
end Grotto
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


