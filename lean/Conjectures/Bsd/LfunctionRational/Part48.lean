import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part21
import Conjectures.Bsd.LfunctionRational.Part40
import Conjectures.Bsd.LfunctionRational.Part46
import Conjectures.Bsd.LfunctionRational.Part47

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Joule -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

namespace Page

def posX (A : Page q) : X :=
  (A.peg e₂ - beta q * A.peg e₁) / (alpha q - beta q)
def posY (A : Page q) : X := A.posX - A.peg e₁

lemma peg1 (A : Page q) : A.peg e₁ = A.posX - A.posY :=
  (sub_sub_cancel _ _).symm

lemma peg2 (A : Page q) : A.peg e₂ = alpha q * A.posX - beta q * A.posY := by
  rw [posY]
  have e : A.posX * (alpha q - beta q) = _ :=
    div_mul_cancel₀ _ (alpha_sub_beta q)
  linear_combination -e

abbrev Point.volt {A : Page q} (x : A.Point) (d : ℕ) : Span X :=
  knot x.R A.posX A.posY A.z d

variable [FiberAPI] {A : Page q} {x : A.Point}

namespace Point.Knot

lemma pos_gen (k : x.Knot) : x.m = x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z))) := by
  have m : A.posX ∈ x.m := by
    rw [posX]; focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (beta q) (A.peg e₁); let _d1 := Weave.minus (A.peg e₂) _d0; let _d2 := Weave.minus (alpha q) (beta q); let _d3 := Weave.slash _d1 _d2; let _d4 := Weave.inv _d2; have _d5 := k.all; (fun h_1 ↦ h (Weave.memForward _d3 x.2 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) x.2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4))) (Weave.slash_atom _d1 _d2)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₂)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleX _d1 _d0 (A.peg e₂) (Weave.minus_eq (A.peg e₂) _d0)) (Weave.memBackward (A.peg e₂) x.2 (_d5 e₂)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) x.1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁))) (atom_mul (beta q) (A.peg e₁))) (Weave.memBackward (beta q) x.1 (hub x).2.1.2) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) x.1 x.2 x.2 (Weave.memBackward (A.peg e₁) x.2 (_d5 e₁)) (Weave.m_swap x.1 x.2 x.2 (Local.prime (ring x)).2.1)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) x.2 x.2 x.1 (Weave.memBackward _d4 x.1 (hub x).2.2.3) (Local.prime (ring x)).2.1))))
  have g := k.gen 1
  change x.m = x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib 1)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (1*_))) + _) at g
  rw [one_mul,Page.rib,Page.rib,act_one,
    show act (GL2.turn : Kq q) e₁ = e₂ by rw [act_e₁]; rfl] at g
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)); let _d1 := Weave.s_add _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d2 := Weave.s_mul x.1 _d1; have _d3 := Weave.m_prod _d2; have _d4 := Weave.ident _d2; have _d5 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)); have _d6 := Local.prime (ring x); have _d7 := _d5 x.1 x.2 x.2 (Weave.memBackward A.posX x.2 m) (Weave.m_swap x.1 x.2 x.2 _d6.2.1); let _d8 := Weave.minus A.posX A.posY; have _d9 := Weave.minus_eq A.posX A.posY; let _d10 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₂)); let _d11 := Weave.s_add _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); have _d12 := Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.s_one X); let _d13 := Weave.minus (A.peg e₁) _d8; have _d14 := Weave.minus_eq (A.peg e₁) _d8; have _d15 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) (Weave.s_one X); have _d16 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (Weave.s_one X); have _d17 := Weave.memBackward _d13 (Weave.s_zero X) ((Weave.van_iff _d13).mpr ((Weave.eqEl (A.peg e₁) _d8).mpr (peg1 A))); let _d18 := Weave.s_mul x.1 _d11; have _d19 := Weave.ident _d18; have _d20 := Weave.m_post _d11 x.1 x.2 _d18 (Weave.m_swap x.1 _d11 _d18 _d19) (Weave.backward _d18 x.2 (Weave.eqR x.2 _d18 g)); have _d21 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); have _d22 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); have _d23 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) _d0 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY))); have _d24 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) _d0 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY))); have _d25 := Weave.backward _d0 _d1 (Weave.addLeft _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z))); have _d26 := Weave.m_swap (Weave.s_one X) _d1 _d2 (Weave.m_pre (Weave.s_one X) _d1 _d2 x.1 (Weave.backward (Weave.s_one X) x.1 _d6.1.1) _d4); let _d27 := Weave.times (alpha q) A.posX; let _d28 := Weave.times (beta q) A.posY; let _d29 := Weave.minus _d27 _d28; let _d30 := Weave.minus (A.peg e₂) _d29; (fun h_1 ↦ h (Weave.eqSpan x.2 _d2 (Weave.forward x.2 _d2 h_1) (Weave.forward _d2 x.2 (_d3 (Weave.s_one X) x.2 x.1 _d1 x.1 _d4 (Weave.m_refl x.1) (Weave.m_join _d1 x.1 x.2 _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (Weave.ident _d1) (Weave.m_join _d0 x.1 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) (Weave.ident _d0) _d7 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) x.1 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.triangleY _d8 A.posY A.posX _d9) _d7 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) x.1 x.2 _d11 (_d12 _d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (Weave.triangleY _d13 _d8 (A.peg e₁) _d14) (_d15 _d11 _d10 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) _d10 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₂)))) (Weave.backward _d10 _d11 (Weave.addLeft _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z))))) (_d16 _d11 (Weave.s_zero X) _d17 (Weave.m_zero (Weave.s_one X) _d11))) _d20))) (_d21 x.1 x.2 _d11 (_d22 _d11 (Weave.addRight _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)))) _d20)))))) (Weave.m_pre x.2 (Weave.s_one X) _d2 _d18 (Weave.backward x.2 _d18 (Weave.eqL x.2 _d18 g)) (Weave.m_prod' _d18 (Weave.s_one X) _d2 _d11 x.1 _d2 _d19 (Weave.m_join _d11 (Weave.s_one X) _d2 _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (Weave.ident _d11) (Weave.m_join _d10 (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₂)) (Weave.ident _d10) (_d15 _d2 _d0 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) (Weave.s_one X) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.triangleZ _d13 _d8 (A.peg e₁) _d14) (_d16 _d0 (Weave.s_zero X) _d17 (Weave.m_zero (Weave.s_one X) _d0)) (_d12 _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) (Weave.triangleX _d8 A.posY A.posX _d9) _d23 _d24)) (Weave.m_pre _d0 (Weave.s_one X) _d2 _d1 _d25 _d26)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₂)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d29)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₂)) (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d29)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d30)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d29)) (Weave.triangleZ _d30 _d29 (A.peg e₂) (Weave.minus_eq (A.peg e₂) _d29)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d30)) (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d29)) (Weave.s_zero X) (Weave.memBackward _d30 (Weave.s_zero X) ((Weave.van_iff _d30).mpr ((Weave.eqEl (A.peg e₂) _d29).mpr (peg2 A)))) (Weave.m_zero (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d29)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d29)))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d29)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d27)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d28)) (Weave.triangleX _d29 _d28 _d27 (Weave.minus_eq _d27 _d28)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d27)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d27)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX))) (atom_mul (alpha q) A.posX)) (_d5 (Weave.s_one X) _d1 _d0 _d23 _d25) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) _d1 _d2 x.1 (Weave.memBackward (alpha q) x.1 (hub x).1.2) _d4)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d28)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d28)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY))) (atom_mul (beta q) A.posY)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) (Weave.s_one X) _d1 _d0 _d24 _d25) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) _d1 _d2 x.1 (Weave.memBackward (beta q) x.1 (hub x).2.1.2) _d4))))) (_d21 (Weave.s_one X) _d2 _d1 (_d22 _d1 (Weave.addRight _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)))) _d26)) (Weave.m_swap _d2 x.1 _d2 (_d3 x.1 _d2 x.1 _d1 x.1 _d4 _d6.1.2 (Weave.m_swap x.1 _d1 _d2 _d4)))))))

end Point.Knot


lemma Point.volt_kit (x : A.Point) (d : ℕ) :
    Local x.R x.m ∧ Silk.Over x.R (x.volt d) ∧
    A.posX ∈ x.volt d ∧ A.posY ∈ x.volt d ∧
    A.peg e₁ ∈ x.volt d ∧ A.peg e₂ ∈ x.volt d := by
  unfold volt knot
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)); let _d1 := Weave.s_add _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z d)); let _d2 := Weave.s_mul x.1 _d1; have _d3 := Weave.ident _d2; have _d4 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (Weave.s_one X); have _d5 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) _d0 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY))); have _d6 := Weave.backward _d0 _d1 (Weave.addLeft _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow A.z d))); have _d7 := _d4 _d1 _d0 _d5 _d6; have _d8 := Weave.m_swap (Weave.s_one X) _d1 _d2 (Weave.m_pre (Weave.s_one X) _d1 _d2 x.1 (Weave.backward (Weave.s_one X) x.1 (Local.prime (ring x)).1.1) _d3); have _d9 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) (Weave.s_one X); have _d10 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) _d0 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY))); have _d11 := _d9 _d1 _d0 _d10 _d6; let _d12 := Weave.minus A.posX A.posY; let _d13 := Weave.minus (A.peg e₁) _d12; let _d14 := Weave.times (alpha q) A.posX; let _d15 := Weave.times (beta q) A.posY; let _d16 := Weave.minus _d14 _d15; let _d17 := Weave.minus (A.peg e₂) _d16; (fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ h (And.intro (ring x) h_5)) (And.intro (Weave.m_swap _d2 x.1 _d2 (Weave.m_prod _d2 x.1 _d2 x.1 _d1 x.1 _d3 (Local.prime (ring x)).1.2 (Weave.m_swap x.1 _d1 _d2 _d3))) h_4)) (And.intro (Weave.memForward A.posX _d2 (_d4 _d2 _d1 _d7 _d8)) h_3)) (And.intro (Weave.memForward A.posY _d2 (_d9 _d2 _d1 _d11 _d8)) h_2)) (And.intro (Weave.memForward (A.peg e₁) _d2 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) (Weave.s_one X) _d2 _d0 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) (Weave.s_one X) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d12)) (Weave.triangleZ _d13 _d12 (A.peg e₁) (Weave.minus_eq (A.peg e₁) _d12)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (Weave.s_one X) _d0 (Weave.s_zero X) (Weave.memBackward _d13 (Weave.s_zero X) ((Weave.van_iff _d13).mpr ((Weave.eqEl (A.peg e₁) _d12).mpr (peg1 A)))) (Weave.m_zero (Weave.s_one X) _d0)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d12)) (Weave.s_one X) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) (Weave.triangleX _d12 A.posY A.posX (Weave.minus_eq A.posX A.posY)) _d5 _d10)) (Weave.m_pre _d0 (Weave.s_one X) _d2 _d1 _d6 _d8))) (Weave.memForward (A.peg e₂) _d2 h_1))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₂)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₂)) (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d17)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (Weave.triangleZ _d17 _d16 (A.peg e₂) (Weave.minus_eq (A.peg e₂) _d16)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d17)) (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (Weave.s_zero X) (Weave.memBackward _d17 (Weave.s_zero X) ((Weave.van_iff _d17).mpr ((Weave.eqEl (A.peg e₂) _d16).mpr (peg2 A)))) (Weave.m_zero (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d15)) (Weave.triangleX _d16 _d15 _d14 (Weave.minus_eq _d14 _d15)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX))) (atom_mul (alpha q) A.posX)) _d7 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) _d1 _d2 x.1 (Weave.memBackward (alpha q) x.1 (hub x).1.2) _d3)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d15)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d15)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY))) (atom_mul (beta q) A.posY)) _d11 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) _d1 _d2 x.1 (Weave.memBackward (beta q) x.1 (hub x).2.1.2) _d3))))))

lemma peg_read (e : A.n = 1) {S T : Vec q}
    (fst : Rotor.read q S.1 = Rotor.read q T.1)
    (snd : Rotor.read q S.2 = Rotor.read q T.2) :
    A.peg S = A.peg T := by
  rw [← sub_eq_zero,← (whirl (1 : Reel q)).w.eq_zero,peg_diff_w,(v q).eq_zero,e]
  have x := (read_zero q _).mp (show Rotor.read q (S.1-T.1) = 0 from by rw [map_sub,fst,sub_self])
  have y := (read_zero q _).mp (show Rotor.read q (S.2-T.2) = 0 from by rw [map_sub,snd,sub_self])
  simp only [dew_eq,OneMemClass.coe_one,inv_one,act_one,Prod.fst_sub,Prod.snd_sub,x,y]
  simp

namespace Point.Knot

variable (k : x.Knot)
include k

private lemma parallel (E T S : Vec q) (g : Reel q)
    (u : E ∉ line A.n g.1) (h : T - S ∈ line A.n g.1) :
    (A.peg (T+E) - A.peg T) - (A.peg (S+E) - A.peg S) ∈ x.m * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg E)) := by
  have m (V) : A.peg (V+E) - A.peg V ∈ x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg E)) := by
    have e := k.clear.peg_sub (V+E) V
    rw [add_sub_cancel_left] at e
    exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (A.peg (V + E)) (A.peg V); let _d1 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg E)); let _d2 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)); (fun h_1 ↦ h (Weave.memForward _d0 _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) _d1 _d2 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 x.1 (Weave.backward (Weave.s_one X) x.1 (Local.prime (ring x)).1.1) (Weave.ident _d2))) (Weave.backward _d2 _d1 (Weave.eqR _d1 _d2 e))))
  obtain ⟨c,mc,e⟩ := mem_mul_atom.mp (sub_mem (m T) (m S))
  refine mem_mul_atom.mpr ⟨c,x.small_mem (k.on (whirl g)) mc ?_,e⟩
  rw [sub_sub_sub_comm] at e
  have lt := (A.peg_small ..).mpr h
  have s : (whirl g).w (A.peg (T+E) - A.peg (S+E)) < 1 := by
    rw [peg_diff_w,add_sub_add_right_eq_sub,← peg_w]
    exact lt
  rw [peg_w,← A.peg_diff_w] at lt
  have he := congrArg (whirl g).w e
  rw [map_mul, A.peg_one (g := g) u, mul_one, sub_eq_add_neg] at he
  exact he ▸ (sky_na (whirl g).cut _ _).trans_lt (max_lt s (by rwa [(whirl g).w.map_neg]))

variable (e : A.n = 1) (d : ℕ)
include e

lemma step {E : Vec q} (side : E = e₁ ∨ E = e₂) (T : Vec q) :
    A.peg (T+E) - A.peg T - A.peg E ∈ x.m * x.volt d := by
  have u : E ∉ line A.n (Reel.lower 1).val := by
    rcases side with rfl|rfl <;>
      (simp only [mem_line,e,← read_zero]; simp [Reel.lower,act,e₁,e₂,GL2.inv_c,GL2.inv_d])
  obtain ⟨z,g,p,l⟩ : ∃ (z : ℤ_[q]) (g : Reel q), E ∉ line A.n g.1 ∧
      T - (z,z) ∈ line A.n g.1 := by
    rcases side with rfl|rfl
    · exact ⟨T.1,Reel.turn,by
        simp only [mem_line,e,← read_zero]
        simp [Reel.turn,act,e₁,GL2.inv_c,GL2.inv_d]⟩
    exact ⟨T.2,1,by simp only [mem_line,e,← read_zero]; simp [e₂]⟩
  have a := parallel k E T _ g p l
  have b := parallel k E (z,z) 0 (Reel.lower 1) u
    (by simp [mem_line,Reel.lower,act,GL2.inv_c,GL2.inv_d])
  rw [zero_add,peg_zero,sub_zero] at b
  have i : A.peg E ∈ x.volt d := by
    rcases side with rfl|rfl <;> (first | focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ (fun h_6 ↦ h (Weave.memForward (A.peg e₁) (knot x.R A.posX A.posY A.z d) h_6)) (Weave.memBackward (A.peg e₁) (knot x.R A.posX A.posY A.z d) h_5.1)) h_4.2) h_3.2) h_2.2) h_1.2) (volt_kit x d))) | focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ (fun h_6 ↦ h (Weave.memForward (A.peg e₂) (knot x.R A.posX A.posY A.z d) h_6)) (Weave.memBackward (A.peg e₂) (knot x.R A.posX A.posY A.z d) h_5.2)) h_4.2) h_3.2) h_2.2) h_1.2) (volt_kit x d))))
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (A.peg (T + E)) (A.peg T); let _d1 := Weave.minus _d0; let _d2 := _d1 (A.peg E); let _d3 := Weave.s_mul x.2 (knot x.R A.posX A.posY A.z d); let _d4 := Weave.s_mul x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg E)); let _d5 := Weave.minus (A.peg ((z, z) + E)) (A.peg (z, z)); let _d6 := _d1 _d5; let _d7 := Weave.minus _d5 (A.peg E); have _d8 := Weave.chord0 _d0; (fun h_1 ↦ h (Weave.memForward _d2 _d3 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) _d3 _d4 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.chordThird _d0 _d5 (A.peg E) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (_d8 _d5) (Weave.chord0 _d5 (A.peg E)) (_d8 (A.peg E))) (Weave.memBackward _d6 _d4 a) (Weave.memBackward _d7 _d4 b)) (Weave.m_prod' _d4 (Weave.s_one X) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg E)) x.2 (knot x.R A.posX A.posY A.z d) (Weave.ident _d4) (Weave.memBackward (A.peg E) (knot x.R A.posX A.posY A.z d) i) (Weave.ident _d3))))

private lemma steps {E : Vec q} (side : E = e₁ ∨ E = e₂) (T : Vec q) (i : ℕ) :
    A.peg (T + i • E) - A.peg T - i * A.peg E ∈ x.m * x.volt d := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
    convert add_mem ih (step k e d side (T + i • E)) using 1
    ring


lemma linear (T : Vec q) {u v : X}
    (gu : Glint A u (Rotor.needle q T)) (gv : Glint A v (Rotor.needle q T ^ q.val)) :
    A.peg T - (u * A.posX - v * A.posY) ∈ x.m * x.volt d := by
  have rep (w : ℤ_[q]) : ∃ i : ℕ, Rotor.read q w = i := by
    use (PadicInt.toZMod w).val
    rw [read_eq,← map_natCast (algebraMap (ZMod q.val) (kL q)),ZMod.natCast_zmod_val]
  obtain ⟨i,ei⟩ := rep T.1
  obtain ⟨j,ej⟩ := rep T.2
  have p : A.peg T - (i * A.peg e₁ + j * A.peg e₂) ∈ x.m * x.volt d := by
    rw [peg_read e (T := i • e₁ + j • e₂)
      (by simp [e₁,e₂,ei,nsmul_eq_mul]) (by simp [e₁,e₂,ej,nsmul_eq_mul])]
    have a := steps k e d (Or.inl rfl) 0 i
    rw [zero_add,peg_zero,sub_zero] at a
    convert add_mem a (steps k e d (Or.inr rfl) (i • e₁) j) using 1
    ring
  rw [Rotor.needle,ei,ej] at gu
  rw [needle_pow,ei,ej] at gv
  have m := gu.equal ((Glint.nat A i).add ((Glint.nat A j).mul (alpha_glint A))) x
  have n := gv.equal ((Glint.nat A i).add ((Glint.nat A j).mul (beta_glint A))) x
  rw [A.peg1,A.peg2] at p
  have s : (u - (i+j*alpha q)) * A.posX - (v - (i+j*beta q)) * A.posY ∈ x.m * x.volt d := by
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.plus (Weave.cn X i); let _d1 := Weave.times (Weave.cn X j); let _d2 := Weave.minus u (_d0 (_d1 (alpha q))); let _d3 := Weave.times _d2 A.posX; let _d4 := Weave.minus v (_d0 (_d1 (beta q))); let _d5 := Weave.times _d4 A.posY; let _d6 := Weave.minus _d3 _d5; let _d7 := Weave.s_mul x.2 (knot x.R A.posX A.posY A.z d); have _d8 := Weave.m_swap x.2 (knot x.R A.posX A.posY A.z d) _d7 (Weave.ident _d7); (fun h_1 ↦ h (Weave.memForward _d6 _d7 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.s_one X) _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.triangleX _d6 _d5 _d3 (Weave.minus_eq _d3 _d5)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one X) _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) x.2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX))) (atom_mul _d2 A.posX)) (Weave.memBackward _d2 x.2 m) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) x.2 _d7 (knot x.R A.posX A.posY A.z d) (Weave.memBackward A.posX (knot x.R A.posX A.posY A.z d) (volt_kit x d).2.2.1) _d8)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_one X) _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) x.2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY))) (atom_mul _d4 A.posY)) (Weave.memBackward _d4 x.2 n) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) x.2 _d7 (knot x.R A.posX A.posY A.z d) (Weave.memBackward A.posY (knot x.R A.posX A.posY A.z d) (volt_kit x d).2.2.2.1) _d8)))))
  convert sub_mem p s using 1
  ring

lemma linear_rib (i : ℕ) :
    A.rib (rotor q ^ i) - (alpha q ^ i * A.posX - beta q ^ i * A.posY) ∈
      x.m * x.volt d :=
  k.linear e d _ (by rw [needle_col]; exact (alpha_glint A).pow i)
    (by rw [needle_col,pow_right_comm]; exact (beta_glint A).pow i)

end Point.Knot
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Watt -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

private lemma split_prod {n : ℕ} {ζ : X} (p : 0 < n) (h : IsPrimitiveRoot ζ n) (x y : X) :
    x ^ n - y ^ n = ∏ i : Fin n, (x - ζ ^ i.val * y) := by
  rw [h.pow_sub_pow_eq_prod_sub_mul x y p]
  symm
  refine Finset.prod_bij (fun i _ => ζ ^ i.val) (fun i _ => ?_)
    (fun i _ j _ e => Fin.ext (h.pow_inj i.isLt j.isLt e)) ?_ (fun _ _ => rfl)
  · rw [Polynomial.mem_nthRootsFinset p,pow_right_comm,h.pow_eq_one,one_pow]
  have : NeZero n := ⟨p.ne'⟩
  intro a ha
  obtain ⟨i,l,e⟩ := h.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset p _).mp ha)
  exact ⟨⟨i,l⟩,Finset.mem_univ _,e⟩

private lemma volt_prod (q : Primes) (x y : X) :
    ∏ i : Fin (q.val+1), (alpha q ^ i.val * x - beta q ^ i.val * y) =
      alpha q ^ (∑ i : Fin (q.val+1), i.val) * (x ^ (q.val+1) - y ^ (q.val+1)) := by
  rw [split_prod (by omega) (glimmer_prim q),← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [mul_sub,← mul_assoc,← mul_pow,mul_comm (alpha q),glimmer_mul]

private lemma first_prod {ι : Type*} {m I : Span X} (mi : m * I ≤ I) (f g : ι → X)
    (a : ∀ i, g i ∈ I) (e : ∀ i, f i - g i ∈ m * I) (s : Finset ι) :
    (∏ i ∈ s, g i) ∈ I ^ s.card ∧ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ∈ m * I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, sub_self]
    exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul m (Weave.s_one X); (fun h_1 ↦ h (And.intro (Weave.memForward (Weave.co X) (Weave.s_one X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one))) (Weave.memForward (Weave.cz X) _d0 h_1))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) (Weave.s_one X) _d0 (Weave.s_zero X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) (Weave.s_zero X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) (Weave.s_zero X) atom_zero)) (Weave.m_zero (Weave.s_one X) _d0)))
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h, Finset.card_insert_of_notMem h,pow_succ']
    rw [← sub_add_sub_cancel (f i * _) (f i * ∏ j ∈ s, g j), ← mul_sub, ← sub_mul]
    exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (g i) (∏ x ∈ s, g x); let _d1 := Weave.s_pow I s.card; let _d2 := Weave.s_mul I _d1; let _d3 := Weave.minus (∏ x ∈ s, f x) (∏ x ∈ s, g x); let _d4 := Weave.times (f i) _d3; let _d5 := Weave.minus (f i) (g i); let _d6 := Weave.times _d5 (∏ x ∈ s, g x); let _d7 := Weave.plus _d4 _d6; let _d8 := Weave.s_mul m _d2; have _d9 := Weave.memBackward (g i) I (a i); have _d10 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ x ∈ s, g x)); have _d11 := Weave.memBackward (∏ x ∈ s, g x) _d1 ih.1; have _d12 := Weave.ident _d2; have _d13 := Weave.m_swap I _d1 _d2 _d12; have _d14 := Weave.memBackward _d5 (Weave.s_mul m I) (e i); let _d15 := Weave.s_mul m _d1; have _d16 := Weave.ident _d8; (fun h_1 ↦ h (And.intro (Weave.memForward _d0 _d2 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ x ∈ s, g x)) I (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ x ∈ s, g x))) (atom_mul (g i) (∏ x ∈ s, g x))) _d9 (_d10 I _d2 _d1 _d11 _d13))) (Weave.memForward _d7 _d8 h_1))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.s_one X) _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.triangleZ _d4 _d6 _d7 (Weave.plus_eq _d4 _d6)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one X) _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) I (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (atom_mul (f i) _d3)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) (Weave.s_one X) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g i)) (Weave.triangleZ _d5 (g i) (f i) (Weave.minus_eq (f i) (g i))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_one X) I (Weave.s_mul m I) _d14 (Weave.backward (Weave.s_mul m I) I mi)) _d9) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) I _d8 _d15 (Weave.memBackward _d3 _d15 ih.2) (Weave.m_prod' _d15 I _d8 _d1 m _d2 (Weave.ident _d15) _d13 _d16))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.s_one X) _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ x ∈ s, g x)) (Weave.s_mul m I) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ x ∈ s, g x))) (atom_mul _d5 (∏ x ∈ s, g x))) _d14 (_d10 (Weave.s_mul m I) _d8 _d1 _d11 (Weave.m_swap (Weave.s_mul m I) _d1 _d8 (Weave.m_prod' (Weave.s_mul m I) _d1 _d8 I m _d2 (Weave.ident (Weave.s_mul m I)) _d12 _d16))))))

private lemma divide_unit {R : Span X} {x y : X} (b : Box R) (n : y ≠ 0)
    (e : R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) = R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) : ∃ u, UnitAt R u ∧ x = u * y := by
  obtain ⟨u,h,rfl⟩ := mem_mul_atom.mp (show x ∈ R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) from by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h_1 ↦ h (Weave.memForward x _d0 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one X) _d0 _d1 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d1 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d1 R (Weave.backward (Weave.s_one X) R b.1) (Weave.ident _d1))) (Weave.backward _d1 _d0 (Weave.eqL _d1 _d0 e)))))
  exact ⟨u, by exact (Classical.byContradiction fun h_1 ↦ have _d0 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); have _d1 := _d0 (Weave.s_one X); let _d2 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times u y)); let _d3 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); have _d4 := Weave.ident _d3; have _d5 := Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d3 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d3 R (Weave.backward (Weave.s_one X) R b.1) _d4); have _d6 := _d1 _d2 _d3 _d5 (Weave.backward _d3 _d2 (Weave.eqR _d2 _d3 e)); have _d7 := Weave.m_prod' _d2; have _d8 := Weave.ident _d2; have _d9 := Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times u y)); let _d10 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u)); have _d11 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times u y)) (_d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul u y); let _d12 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)); have _d13 := Weave.ident _d12; let _d14 := _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv u)); have _d15 := Weave.m_swap _d3; (fun h ↦ n ((Weave.van_iff y).mp (Weave.memForward y (Weave.s_zero X) h))) (_d1 (Weave.s_zero X) _d2 _d6 (_d7 (Weave.s_one X) (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times u y)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) _d8 (_d9 (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_zero X) _d11 (Classical.byContradiction fun h_2 ↦ h_1 (UnitAt.mk (fun h ↦ h_2 (Weave.memBackward u (Weave.s_zero X) ((Weave.van_iff u).mpr h))) (Weave.memForward u R (Weave.memBackward u R h)) (Weave.memForward (Weave.inv u) R (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv u)) R (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv u)) R _d12 (Weave.backward (Weave.s_one X) _d12 (Weave.inv_ge y fun h ↦ (fun h ↦ n ((Weave.van_iff y).mp (Weave.memForward y (Weave.s_zero X) h))) (Weave.memBackward y (Weave.s_zero X) ((Weave.van_iff y).mpr h)))) (Weave.m_prod _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv u)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) _d3 _d13 (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv u)) _d3 _d2 _d6 (_d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv u)) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times u y)) R _d3 _d8 (_d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv u)) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_one X) _d11 (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv u)) (Weave.s_one X) _d14 (Weave.ident _d14) (Weave.backward _d14 (Weave.s_one X) (Weave.inv_le u))) _d5) (_d15 R _d3 (Weave.m_prod _d3 R _d3 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R _d4 b.2 (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d3 _d4))))) (_d15 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) R (Weave.m_prod' _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R _d12 _d4 _d13 (Weave.m_swap _d12 R R (Weave.m_pre _d12 R R (Weave.s_one X) (Weave.backward _d12 (Weave.s_one X) (Weave.inv_le y)) (Weave.m_swap R (Weave.s_one X) R (Weave.m_refl R)))))))))))) (Weave.m_swap (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X))))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) R (Weave.s_zero X) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) R (Weave.s_zero X) (Weave.s_zero X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) (Weave.s_zero X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz X)) (Weave.s_zero X) atom_zero)) (Weave.m_zero R (Weave.s_zero X))))))), rfl⟩

namespace Page

variable [FiberAPI] {A : Page q} {d : ℕ} (r : A.Ripe d)
include r

omit [FiberAPI] in
lemma Ripe.cycl {ζ : ℂ} (h : IsPrimitiveRoot ζ (q.val ^ A.n)) :
    v q (ζ-1) = v q A.π ^ (d * (q.val+1)) := by
  have e := v_pow_primitive q (by rw [r.depth]; decide) h
  rw [r.depth,pow_one,Nat.totient_prime q.2] at e
  apply (pow_left_inj₀ (by simp) (by simp) (Nat.sub_ne_zero_of_lt q.2.one_lt)).mp
  rw [e,pow_mul,← pow_mul _ (q.val+1),mul_comm (q.val+1),← fac,← map_pow,r.value]

lemma Ripe.wall {s : Reel q} {g : Kq q} (e : line A.n s.1 = line A.n g) :
    (whirl s).w (A.rib g) = (whirl s).w (A.z ^ (d * (q.val+1))) := by
  rw [rib,peg_w,← act_mul,act_e₁,dew_eq,ite_eq_left (line_eq.mp e.symm),
    ← neg_sub, AbsoluteValue.map_neg, map_pow,A.z_eq,Sail.const]
  exact r.cycl (char_primitive (a_unit (line_eq.mp e.symm)))

namespace Point.Knot

variable {x : A.Point} (k : x.Knot)
include k

lemma circuit :
    ∃ u, UnitAt x.R u ∧
      (∏ i : Fin (q.val+1), A.rib (rotor q ^ i.val)) = u * A.z ^ (d * (q.val+1)) := by
  apply divide_unit x.ring.box (pow_ne_zero _ A.nz)
  refine compare ?_ (A.safe.box.pow_mem A.zf _) ?_ ?_
  · exact A.safe.box.prod_mem (fun _ _ => A.peg_mem _)
  · intro s j
    have seat (g : Kq q) : s.w (A.rib g) = 1 := by
      obtain ⟨_,_,e⟩ := k.seen g
      have n : A.rib g ≠ 0 := by focus (rename_i _ri0 _ri1 _; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ have _d0 := Mist.Abs.basic (whirl _ri1).w; have _d1 := Mist.powFacts ((whirl _ri1).w A.z) (d * (↑q + 1)); have _d2 := _d0 A.z; h ((Iff.refl ¬A.rib g = 0).mpr ((fun h h_1 h_2 ↦ h_1 (h.mpr h_2)) (_d0 (A.rib g)).right ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit ((whirl _ri1).w (A.rib g)) true h_1)) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign ((whirl _ri1).w (A.rib g)) ((whirl _ri1).w (A.z ^ (d * (↑q + 1)))) true (Ripe.wall r e)).mp h_1)) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign ((whirl _ri1).w (A.z ^ (d * (↑q + 1)))) ((whirl _ri1).w A.z ^ (d * (↑q + 1))) true (Mist.Abs.pow (whirl _ri1).w A.z (d * (↑q + 1)))).mp h_1)) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit ((whirl _ri1).w A.z ^ (d * (↑q + 1))) h h_2)) (Tropic.Op.impApp (0 ≤ (whirl _ri1).w A.z) (0 ≤ (whirl _ri1).w A.z ^ (d * (↑q + 1))) _d1.right.left _d2.left) ((fun h h_1 h_2 ↦ h_1 (h.mp h_2)) _d1.left ((fun h h_1 ↦ h h_1.left) ((fun h h_1 h_2 ↦ h_1 (h.mp h_2)) _d2.right ((Iff.refl ¬A.z = 0).mp (Terrace.nz A.toTerrace)))))))))))))
      exact A.peg_place n s (k.clear s j)
    rw [map_prod,map_pow,s.z,one_pow]
    exact Finset.prod_eq_one (fun _ _ => seat _)
  intro s _
  obtain ⟨i,c,u⟩ : ∃! i : Fin (q.val+1), line A.n s.1 = line A.n (rotor q ^ i.val) := by
    rw [r.depth]
    exact Rotor.cycle ..
  rw [map_prod,Fintype.prod_eq_single i,r.wall c]
  exact fun j n => rib_one (fun e => n (u j e))


set_option maxHeartbeats 400000 in
lemma watt :
    ∃ b, UnitAt x.R b ∧
      A.posY ^ (q.val+1) - A.posX ^ (q.val+1) - b * A.z ^ (d * (q.val+1)) ∈
        x.m * x.volt d ^ (q.val+1) := by
  have kit := x.volt_kit d
  have m (i : ℕ) :
      alpha q ^ i * A.posX - beta q ^ i * A.posY ∈ x.volt d := by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (Weave.pow (alpha q) i) A.posX; let _d1 := Weave.times (Weave.pow (beta q) i) A.posY; let _d2 := Weave.minus _d0 _d1; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) i; let _d4 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) i; (fun h_1 ↦ h (Weave.memForward _d2 (knot x.R A.posX A.posY A.z d) h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) (knot x.R A.posX A.posY A.z d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.triangleX _d2 _d1 _d0 (Weave.minus_eq _d0 _d1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) (knot x.R A.posX A.posY A.z d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow (alpha q) i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow (alpha q) i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX))) (atom_mul (Weave.pow (alpha q) i) A.posX)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow (alpha q) i)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow (alpha q) i)) _d3 (atom_pow (alpha q) i))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) _d3 (knot x.R A.posX A.posY A.z d) (knot x.R A.posX A.posY A.z d) (Weave.memBackward A.posX (knot x.R A.posX A.posY A.z d) kit.2.2.1) (Weave.m_swap _d3 (knot x.R A.posX A.posY A.z d) (knot x.R A.posX A.posY A.z d) (Weave.m_diag _d3 (knot x.R A.posX A.posY A.z d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) i) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (alpha q)) (knot x.R A.posX A.posY A.z d) (knot x.R A.posX A.posY A.z d) x.1 (Weave.memBackward (alpha q) x.1 (hub x).1.2) kit.2.1))))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) (knot x.R A.posX A.posY A.z d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow (beta q) i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) _d4 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow (beta q) i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY))) (atom_mul (Weave.pow (beta q) i) A.posY)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow (beta q) i)) _d4 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow (beta q) i)) _d4 (atom_pow (beta q) i))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) _d4 (knot x.R A.posX A.posY A.z d) (knot x.R A.posX A.posY A.z d) (Weave.memBackward A.posY (knot x.R A.posX A.posY A.z d) kit.2.2.2.1) (Weave.m_swap _d4 (knot x.R A.posX A.posY A.z d) (knot x.R A.posX A.posY A.z d) (Weave.m_diag _d4 (knot x.R A.posX A.posY A.z d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) i) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (beta q)) (knot x.R A.posX A.posY A.z d) (knot x.R A.posX A.posY A.z d) x.1 (Weave.memBackward (beta q) x.1 (hub x).2.1.2) kit.2.1))))))))
  have e := (first_prod (m := x.m) (I := x.volt d) (by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul x.2 (knot x.R A.posX A.posY A.z d); (fun h_1 ↦ h (Weave.forward _d0 (knot x.R A.posX A.posY A.z d) h_1)) (Weave.m_prod _d0 (Weave.s_one X) (knot x.R A.posX A.posY A.z d) x.2 (knot x.R A.posX A.posY A.z d) x.1 (Weave.ident _d0) (Weave.backward x.2 x.1 (Local.prime kit.1).2.2) (Weave.m_swap x.1 (knot x.R A.posX A.posY A.z d) (knot x.R A.posX A.posY A.z d) kit.2.1))))
    (fun i : Fin (q.val+1) => A.rib (rotor q ^ i.val))
    (fun i => alpha q ^ i.val * A.posX - beta q ^ i.val * A.posY)
    (fun _ => m _) (fun _ => k.linear_rib r.depth d _) Finset.univ).2
  obtain ⟨u,hu,c⟩ := k.circuit r
  rw [volt_prod,c,Finset.card_univ,Fintype.card_fin] at e
  let t := alpha q ^ (∑ i : Fin (q.val+1), i.val)
  have ht : UnitAt x.R t := UnitAt.pow x.ring.box (hub x).1 _
  refine ⟨-(u / t), by exact (@Classical.byContradiction (@UnitAt X instFieldX (@R q A x) (@Neg.neg X (@NegZeroClass.toNeg X (@SubNegZeroMonoid.toNegZeroClass X (@SubtractionMonoid.toSubNegZeroMonoid X (@SubtractionCommMonoid.toSubtractionMonoid X (@AddCommGroup.toDivisionAddCommMonoid X (@Ring.toAddCommGroup X (@DivisionRing.toRing X (@Field.toDivisionRing X instFieldX)))))))) (@HDiv.hDiv X X X (@instHDiv X (@DivInvMonoid.toDiv X (@DivisionRing.toDivInvMonoid X (@Field.toDivisionRing X instFieldX)))) u t))) fun h ↦ have _d0 : @PrimeAt X instFieldX x.1 x.2 := @Local.prime X instFieldX x.1 x.2 kit.1; let _d1 : @Span X instFieldX → @Span X instFieldX := @Weave.s_mul X instFieldX (@atom X instFieldX u); let _d2 : @Span X instFieldX := _d1 (@atom X instFieldX (@Weave.inv X instFieldX u)); have _d3 : ∀ (C : @Span X instFieldX), @Weave.M X instFieldX (@Weave.s_one X instFieldX) (@atom X instFieldX u) C → @Weave.M X instFieldX (@atom X instFieldX u) (@Weave.s_one X instFieldX) C := @Weave.m_swap X instFieldX (@Weave.s_one X instFieldX) (@atom X instFieldX u); have _d4 : ∀ (C D : @Span X instFieldX), @Weave.M X instFieldX (@Weave.s_one X instFieldX) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 1) (@One.toOfNat1 (@Span X instFieldX) (@AddMonoidWithOne.toOne (@Span X instFieldX) (@AddCommMonoidWithOne.toAddMonoidWithOne (@Span X instFieldX) (@NonAssocSemiring.toAddCommMonoidWithOne (@Span X instFieldX) (@Semiring.toNonAssocSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))))) D → @Weave.M X instFieldX D (@atom X instFieldX u) C → @Weave.M X instFieldX (@Weave.s_one X instFieldX) (@atom X instFieldX u) C := @Weave.m_pre X instFieldX (@Weave.s_one X instFieldX) (@atom X instFieldX u); let _d5 : X := @Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i); let _d6 : X := @Weave.inv X instFieldX _d5; let _d7 : @Span X instFieldX := @Weave.s_mul X instFieldX (@atom X instFieldX _d5) (@atom X instFieldX _d6); have _d8 : Iff (@Membership.mem X (@Span X instFieldX) (@SetLike.instMembership (@Span X instFieldX) X (@Span.instSetLike X instFieldX)) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 0) (@Zero.toOfNat0 (@Span X instFieldX) (@MulZeroClass.toZero (@Span X instFieldX) (@instMulZeroClassOfSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))) (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) (@Weave.van X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) := @Weave.van_iff X instFieldX _d5; have _d9 : ∀ (A : @Span X instFieldX), @Membership.mem X (@Span X instFieldX) (@SetLike.instMembership (@Span X instFieldX) X (@Span.instSetLike X instFieldX)) A (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i)) → @Weave.M X instFieldX (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 1) (@One.toOfNat1 (@Span X instFieldX) (@AddMonoidWithOne.toOne (@Span X instFieldX) (@AddCommMonoidWithOne.toAddMonoidWithOne (@Span X instFieldX) (@NonAssocSemiring.toAddCommMonoidWithOne (@Span X instFieldX) (@Semiring.toNonAssocSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))))) A := @Weave.memBackward X instFieldX _d5; have _d10 : @Weave.M X instFieldX (@Weave.s_one X instFieldX) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 1) (@One.toOfNat1 (@Span X instFieldX) (@AddMonoidWithOne.toOne (@Span X instFieldX) (@AddCommMonoidWithOne.toAddMonoidWithOne (@Span X instFieldX) (@NonAssocSemiring.toAddCommMonoidWithOne (@Span X instFieldX) (@Semiring.toNonAssocSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))))) (@Weave.s_mul X instFieldX (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) (@atom X instFieldX (@Weave.inv X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) := @Weave.backward X instFieldX (@Weave.s_one X instFieldX) _d7 (@Weave.inv_ge X instFieldX _d5 fun h ↦ (fun h ↦ ht.1 (@Iff.mp (@Weave.s_mem X instFieldX _d5 (@Weave.s_zero X instFieldX)) (@Weave.van X instFieldX _d5) _d8 (@Weave.memForward X instFieldX _d5 (@Weave.s_zero X instFieldX) h))) (_d9 (@Weave.s_zero X instFieldX) (@Iff.mpr (@Weave.s_mem X instFieldX _d5 (@Weave.s_zero X instFieldX)) (@Weave.van X instFieldX _d5) _d8 h))); have _d11 : ∀ (C D E T : @Span X instFieldX), @LE.le (@Span X instFieldX) (@Preorder.toLE (@Span X instFieldX) (@PartialOrder.toPreorder (@Span X instFieldX) (@ChainCompletePartialOrder.toPartialOrder (@Span X instFieldX) (@ChainCompletePartialOrder.instOfCompleteLattice (@Span X instFieldX) (@Span.instCompleteLattice X instFieldX))))) (@Weave.s_mul X instFieldX (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) (@atom X instFieldX (@Weave.inv X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) (@HMul.hMul (@Span X instFieldX) (@Span X instFieldX) (@Span X instFieldX) (@instHMul (@Span X instFieldX) (@Distrib.toMul (@Span X instFieldX) (@instDistribOfSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX))))) E D) → @Weave.M X instFieldX D (@atom X instFieldX u) T → @Weave.M X instFieldX E T C → @Weave.M X instFieldX (@Weave.s_mul X instFieldX (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) (@atom X instFieldX (@Weave.inv X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) (@atom X instFieldX u) C := @Weave.m_prod' X instFieldX _d7 (@atom X instFieldX u); let _d12 : X := @Weave.slash X instFieldX u _d5; let _d13 : X := @Weave.opp X instFieldX _d12; have _d14 : @LE.le (@Span X instFieldX) (@Preorder.toLE (@Span X instFieldX) (@PartialOrder.toPreorder (@Span X instFieldX) (@ChainCompletePartialOrder.toPartialOrder (@Span X instFieldX) (@ChainCompletePartialOrder.instOfCompleteLattice (@Span X instFieldX) (@Span.instCompleteLattice X instFieldX))))) (@Weave.s_mul X instFieldX (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) (@atom X instFieldX (@Weave.inv X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) (@Weave.s_mul X instFieldX (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) (@atom X instFieldX (@Weave.inv X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) := @Weave.ident X instFieldX _d7; let _d15 : @Span X instFieldX := _d1 (@atom X instFieldX _d6); have _d16 : @Eq (@Span X instFieldX) (@atom X instFieldX (@HDiv.hDiv X X X (@instHDiv X (@DivInvMonoid.toDiv X (@DivisionRing.toDivInvMonoid X (@Field.toDivisionRing X instFieldX)))) u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i)))) (@HMul.hMul (@Span X instFieldX) (@Span X instFieldX) (@Span X instFieldX) (@instHMul (@Span X instFieldX) (@Distrib.toMul (@Span X instFieldX) (@instDistribOfSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX))))) (@atom X instFieldX u) (@atom X instFieldX (@Inv.inv X (@InvOneClass.toInv X (@DivInvOneMonoid.toInvOneClass X (@DivisionMonoid.toDivInvOneMonoid X (@DivisionCommMonoid.toDivisionMonoid X (@CommGroupWithZero.toDivisionCommMonoid X (@Semifield.toCommGroupWithZero X (@Field.toSemifield X instFieldX))))))) (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) := @Weave.slash_atom X instFieldX u _d5; have _d17 : @Eq (@Span X instFieldX) (@atom X instFieldX (@Neg.neg X (@NegZeroClass.toNeg X (@SubNegZeroMonoid.toNegZeroClass X (@SubtractionMonoid.toSubNegZeroMonoid X (@SubtractionCommMonoid.toSubtractionMonoid X (@AddCommGroup.toDivisionAddCommMonoid X (@Ring.toAddCommGroup X (@DivisionRing.toRing X (@Field.toDivisionRing X instFieldX)))))))) (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) (@atom X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i)))) := @Weave.negEq X instFieldX _d12; have _d18 : @Weave.M X instFieldX (@atom X instFieldX (@Weave.inv X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i)))) (@atom X instFieldX u) (@atom X instFieldX (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) := @Weave.m_post X instFieldX (@atom X instFieldX _d6) (@atom X instFieldX u) (@atom X instFieldX _d13) (@atom X instFieldX _d12) (@Weave.m_swap X instFieldX (@atom X instFieldX u) (@atom X instFieldX _d6) (@atom X instFieldX _d12) (@Weave.eqR X instFieldX (@atom X instFieldX _d12) _d15 _d16)) (@Weave.backward X instFieldX (@atom X instFieldX _d12) (@atom X instFieldX _d13) (@Weave.eqR X instFieldX (@atom X instFieldX _d13) (@atom X instFieldX _d12) _d17)); have _d19 : ∀ (C : @Span X instFieldX), @Weave.M X instFieldX (@atom X instFieldX (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) C → @Weave.M X instFieldX (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) (@atom X instFieldX (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) C := @Weave.m_swap X instFieldX (@atom X instFieldX _d13) (@atom X instFieldX _d5); have _d20 : ∀ (B C D : @Span X instFieldX), @Weave.M X instFieldX (@atom X instFieldX (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 1) (@One.toOfNat1 (@Span X instFieldX) (@AddMonoidWithOne.toOne (@Span X instFieldX) (@AddCommMonoidWithOne.toAddMonoidWithOne (@Span X instFieldX) (@NonAssocSemiring.toAddCommMonoidWithOne (@Span X instFieldX) (@Semiring.toNonAssocSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))))) D → @Weave.M X instFieldX D B C → @Weave.M X instFieldX (@atom X instFieldX (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) B C := @Weave.m_pre X instFieldX (@atom X instFieldX _d13); have _d21 : ∀ (C D : @Span X instFieldX), @Weave.M X instFieldX (@atom X instFieldX (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 1) (@One.toOfNat1 (@Span X instFieldX) (@AddMonoidWithOne.toOne (@Span X instFieldX) (@AddCommMonoidWithOne.toAddMonoidWithOne (@Span X instFieldX) (@NonAssocSemiring.toAddCommMonoidWithOne (@Span X instFieldX) (@Semiring.toNonAssocSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))))) D → @Weave.M X instFieldX D (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) C → @Weave.M X instFieldX (@atom X instFieldX (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) (@atom X instFieldX (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))) C := _d20 (@atom X instFieldX _d5); have _d22 : ∀ (A : @Span X instFieldX), @Membership.mem X (@Span X instFieldX) (@SetLike.instMembership (@Span X instFieldX) X (@Span.instSetLike X instFieldX)) A (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i)))) → @Weave.M X instFieldX (@atom X instFieldX (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i))))) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 1) (@One.toOfNat1 (@Span X instFieldX) (@AddMonoidWithOne.toOne (@Span X instFieldX) (@AddCommMonoidWithOne.toAddMonoidWithOne (@Span X instFieldX) (@NonAssocSemiring.toAddCommMonoidWithOne (@Span X instFieldX) (@Semiring.toNonAssocSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))))) A := @Weave.memBackward X instFieldX _d13; have _d23 : @Membership.mem X (@Span X instFieldX) (@SetLike.instMembership (@Span X instFieldX) X (@Span.instSetLike X instFieldX)) x.1 (@Weave.opp X instFieldX (@Weave.slash X instFieldX u (@Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i)))) := @Weave.memForward X instFieldX _d13 x.1 (_d20 (@Weave.s_one X instFieldX) x.1 (@atom X instFieldX _d12) (@Weave.backward X instFieldX (@atom X instFieldX _d13) (@atom X instFieldX _d12) (@Weave.eqL X instFieldX (@atom X instFieldX _d13) (@atom X instFieldX _d12) _d17)) (@Weave.m_prod X instFieldX (@atom X instFieldX _d12) (@Weave.s_one X instFieldX) x.1 (@atom X instFieldX u) (@atom X instFieldX _d6) x.1 (@Weave.eqL X instFieldX (@atom X instFieldX _d12) _d15 _d16) (@Weave.memBackward X instFieldX u x.1 hu.2) (@Weave.m_pre X instFieldX (@atom X instFieldX _d6) x.1 x.1 x.1 (@Weave.memBackward X instFieldX _d6 x.1 ht.3) _d0.1.2))); let _d24 : X := @Weave.inv X instFieldX _d13; (fun h ↦ _d0.3 (@Weave.forward X instFieldX (@Weave.s_one X instFieldX) x.2 h)) (@Weave.m_pre X instFieldX (@Weave.s_one X instFieldX) (@Weave.s_one X instFieldX) x.2 _d2 (@Weave.backward X instFieldX (@Weave.s_one X instFieldX) _d2 (@Weave.inv_ge X instFieldX u fun h ↦ (fun h ↦ hu.1 (@Iff.mp (@Weave.s_mem X instFieldX u (@Weave.s_zero X instFieldX)) (@Weave.van X instFieldX u) (@Weave.van_iff X instFieldX u) (@Weave.memForward X instFieldX u (@Weave.s_zero X instFieldX) h))) (@Weave.memBackward X instFieldX u (@Weave.s_zero X instFieldX) (@Iff.mpr (@Weave.s_mem X instFieldX u (@Weave.s_zero X instFieldX)) (@Weave.van X instFieldX u) (@Weave.van_iff X instFieldX u) h)))) (@Weave.m_prod X instFieldX _d2 (@Weave.s_one X instFieldX) x.2 (@atom X instFieldX u) (@atom X instFieldX (@Weave.inv X instFieldX u)) x.2 (@Weave.ident X instFieldX _d2) (_d3 x.2 (_d4 x.2 _d7 _d10 (_d11 x.2 (@atom X instFieldX _d6) (@atom X instFieldX _d5) (@atom X instFieldX _d13) _d14 _d18 (_d19 x.2 (_d21 x.2 x.2 (@Classical.byContradiction (@Weave.M X instFieldX (@atom X instFieldX _d13) (@Weave.s_one X instFieldX) x.2) fun h_1 ↦ (fun h_2 ↦ h (@UnitAt.mk X instFieldX x.1 _d13 (fun h ↦ (fun h ↦ (fun h ↦ hu.1 (@Iff.mp (@Weave.s_mem X instFieldX u (@Weave.s_zero X instFieldX)) (@Weave.van X instFieldX u) (@Weave.van_iff X instFieldX u) (@Weave.memForward X instFieldX u (@Weave.s_zero X instFieldX) h))) (_d3 (@Weave.s_zero X instFieldX) (_d4 (@Weave.s_zero X instFieldX) _d7 _d10 (_d11 (@Weave.s_zero X instFieldX) (@atom X instFieldX _d6) (@atom X instFieldX _d5) (@atom X instFieldX _d13) _d14 _d18 (_d19 (@Weave.s_zero X instFieldX) (_d21 (@Weave.s_zero X instFieldX) (@Weave.s_zero X instFieldX) h (@Weave.m_zero X instFieldX (@atom X instFieldX _d5) (@Weave.s_zero X instFieldX)))))))) (_d22 (@Weave.s_zero X instFieldX) (@Iff.mpr (@Weave.s_mem X instFieldX _d13 (@Weave.s_zero X instFieldX)) (@Weave.van X instFieldX _d13) (@Weave.van_iff X instFieldX _d13) h))) _d23 (@Weave.memForward X instFieldX _d24 x.1 h_2))) (@Weave.memBackward X instFieldX _d24 x.1 (@Weave.local_inv X instFieldX x.1 x.2 _d13 kit.1 _d23 fun h ↦ h_1 (_d22 x.2 h)))) (@Weave.m_swap X instFieldX (@atom X instFieldX _d5) x.2 x.2 (@Weave.m_pre X instFieldX (@atom X instFieldX _d5) x.2 x.2 x.1 (_d9 x.1 ht.2) _d0.2.1))))))) (@Weave.m_pre X instFieldX (@atom X instFieldX (@Weave.inv X instFieldX u)) x.2 x.2 x.1 (@Weave.memBackward X instFieldX (@Weave.inv X instFieldX u) x.1 hu.3) _d0.2.1)))), ?_⟩
  have f : (u * A.z ^ (d * (q.val+1)) - t * (A.posX ^ (q.val+1) - A.posY ^ (q.val+1))) / t ∈
      x.m * x.volt d ^ (q.val+1) := by
    change _ - t * _ ∈ _ at e
    exact (@Classical.byContradiction (@Membership.mem X (@Span X instFieldX) (@SetLike.instMembership (@Span X instFieldX) X (@Span.instSetLike X instFieldX)) (@HMul.hMul (@Span X instFieldX) (@Span X instFieldX) (@Span X instFieldX) (@instHMul (@Span X instFieldX) (@Distrib.toMul (@Span X instFieldX) (@instDistribOfSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX))))) (@Point.m q A x) (@HPow.hPow (@Span X instFieldX) Nat (@Span X instFieldX) (@instHPow (@Span X instFieldX) Nat (@NPow.toPow (@Span X instFieldX) (@Monoid.toNPow (@Span X instFieldX) (@Semiring.toMonoid (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))) (@volt q A x d) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HDiv.hDiv X X X (@instHDiv X (@DivInvMonoid.toDiv X (@DivisionRing.toDivInvMonoid X (@Field.toDivisionRing X instFieldX)))) (@HSub.hSub X X X (@instHSub X (@SubNegMonoid.toSub X (@AddGroup.toSubNegMonoid X (@AddGroupWithOne.toAddGroup X (@Ring.toAddGroupWithOne X (@DivisionRing.toRing X (@Field.toDivisionRing X instFieldX))))))) (@HMul.hMul X X X (@instHMul X (@Distrib.toMul X (@instDistribOfSemiring X (@CommSemiring.toSemiring X (@Semifield.toCommSemiring X (@Field.toSemifield X instFieldX)))))) u (@HPow.hPow X Nat X (@instHPow X Nat (@NPow.toPow X (@Monoid.toNPow X (@Semiring.toMonoid X (@CommSemiring.toSemiring X (@Semifield.toCommSemiring X (@Field.toSemifield X instFieldX))))))) (@Terrace.z q (@toTerrace q A)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) d (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@HMul.hMul X X X (@instHMul X (@Distrib.toMul X (@instDistribOfSemiring X (@CommSemiring.toSemiring X (@Semifield.toCommSemiring X (@Field.toSemifield X instFieldX)))))) t (@HSub.hSub X X X (@instHSub X (@SubNegMonoid.toSub X (@AddGroup.toSubNegMonoid X (@AddGroupWithOne.toAddGroup X (@Ring.toAddGroupWithOne X (@DivisionRing.toRing X (@Field.toDivisionRing X instFieldX))))))) (@HPow.hPow X Nat X (@instHPow X Nat (@NPow.toPow X (@Monoid.toNPow X (@Semiring.toMonoid X (@CommSemiring.toSemiring X (@Semifield.toCommSemiring X (@Field.toSemifield X instFieldX))))))) (@posX q A) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HPow.hPow X Nat X (@instHPow X Nat (@NPow.toPow X (@Monoid.toNPow X (@Semiring.toMonoid X (@CommSemiring.toSemiring X (@Semifield.toCommSemiring X (@Field.toSemifield X instFieldX))))))) (@posY q A) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) t)) fun h ↦ let _d0 : X := @Weave.pow X instFieldX (alpha q) (∑ i, @Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i); let _d1 : X := @Weave.minus X instFieldX (@Weave.times X instFieldX u (@Weave.pow X instFieldX (@Terrace.z q (@toTerrace q A)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) d (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Subtype.val Nat (fun p ↦ Nat.Prime p) q) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Weave.times X instFieldX _d0 (@Weave.minus X instFieldX (@Weave.pow X instFieldX (@posX q A) (q.1.add (nat_lit 1))) (@Weave.pow X instFieldX (@posY q A) (q.1.add (nat_lit 1))))); let _d2 : X := @Weave.slash X instFieldX _d1 _d0; let _d3 : @Span X instFieldX := @Weave.s_pow X instFieldX (@knot X instFieldX (@R q A x) (@posX q A) (@posY q A) (@Terrace.z q (@toTerrace q A)) d) (q.1.add (nat_lit 1)); let _d4 : @Span X instFieldX := @Weave.s_mul X instFieldX x.2 _d3; let _d5 : X := @Weave.inv X instFieldX _d0; have _d6 : @LE.le (@Span X instFieldX) (@Preorder.toLE (@Span X instFieldX) (@PartialOrder.toPreorder (@Span X instFieldX) (@ChainCompletePartialOrder.toPartialOrder (@Span X instFieldX) (@ChainCompletePartialOrder.instOfCompleteLattice (@Span X instFieldX) (@Span.instCompleteLattice X instFieldX))))) (@Weave.s_mul X instFieldX x.2 (@Weave.s_pow X instFieldX (@knot X instFieldX (@R q A x) (@posX q A) (@posY q A) (@Terrace.z q (@toTerrace q A)) d) (q.1.add (nat_lit 1)))) (@Weave.s_mul X instFieldX x.2 (@Weave.s_pow X instFieldX (@knot X instFieldX (@R q A x) (@posX q A) (@posY q A) (@Terrace.z q (@toTerrace q A)) d) (q.1.add (nat_lit 1)))) := @Weave.ident X instFieldX _d4; (fun h_1 ↦ h (@Weave.memForward X instFieldX _d2 _d4 h_1)) (@Weave.m_prod X instFieldX (@atom X instFieldX _d2) (@Weave.s_one X instFieldX) _d4 (@atom X instFieldX _d1) (@atom X instFieldX _d5) _d4 (@Weave.eqL X instFieldX (@atom X instFieldX _d2) (@Weave.s_mul X instFieldX (@atom X instFieldX _d1) (@atom X instFieldX _d5)) (@Weave.slash_atom X instFieldX _d1 _d0)) (@Weave.memBackward X instFieldX _d1 _d4 e) (@Weave.m_pre X instFieldX (@atom X instFieldX _d5) _d4 _d4 x.1 (@Weave.memBackward X instFieldX _d5 x.1 ht.3) (@Weave.m_swap X instFieldX _d4 x.1 _d4 (@Weave.m_prod X instFieldX _d4 x.1 _d4 x.2 _d3 x.2 _d6 (@Weave.m_swap X instFieldX x.1 x.2 x.2 (@Local.prime X instFieldX x.1 x.2 kit.1).2.1) (@Weave.m_swap X instFieldX x.2 _d3 _d4 _d6))))))
  rw [sub_div, mul_div_cancel_left₀ _ ht.ne] at f
  convert f using 1
  ring

lemma petal : Petal x.R x.m A.posX A.posY A.z d (q.val+1) where
  dp := r.pos
  big := Nat.succ_lt_succ q.2.pos
  tame := by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (ring x); let _d1 := Weave.cn X (q.1.add 1); let _d2 := Weave.inv _d1; let _d3 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); have _d4 := Fine.nat_unit (fine x) (cool_plus q); have _d5 := Weave.van_iff _d1; have _d6 := Weave.memBackward _d1; (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.2 _d3 (Weave.backward (Weave.s_one X) _d3 (Weave.inv_ge _d1 fun h ↦ (fun h ↦ _d4.1 (_d5.mp (Weave.memForward _d1 (Weave.s_zero X) h))) (_d6 (Weave.s_zero X) (_d5.mpr h)))) (Weave.m_prod _d3 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 (Weave.ident _d3) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (_d6 x.2 h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 x.2 x.1 (Weave.memBackward _d2 x.1 _d4.3) _d0.2.1)))))
  ne := by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h ↦ Terrace.nz A.toTerrace ((Weave.van_iff A.z).mp (Weave.memForward A.z (Weave.s_zero X) h))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (Weave.s_one X) (Weave.s_zero X) x.2 (Weave.memBackward A.z x.2 (z x)) (Weave.backward x.2 (Weave.s_zero X) (Weave.eqL x.2 (Weave.s_zero X) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 h))))))
  gen := k.pos_gen
  relation := by
    obtain ⟨b,h,e⟩ := k.watt r
    exact ⟨1,b,by exact (Classical.byContradiction fun h ↦ have _d0 := Weave.backward (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one); have _d1 := Weave.backward (Weave.s_one X) x.1 (Local.prime (ring x)).1.1; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))); (fun h ↦ Weave.nonzero X (Weave.forward (Weave.s_one X) (Weave.s_zero X) h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) _d0 (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (Weave.memBackward (Weave.co X) (Weave.s_zero X) ((Weave.van_iff (Weave.co X)).mpr h))) (Weave.memForward (Weave.co X) x.1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) x.1 (Weave.s_one X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) _d1)) (Weave.memForward (Weave.inv (Weave.co X)) x.1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) (Weave.s_one X) x.1 _d2 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) _d2 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) _d0 (Weave.ident _d2))) (Weave.m_pre _d2 (Weave.s_one X) x.1 (Weave.s_one X) (Weave.backward _d2 (Weave.s_one X) (Weave.inv_le (Weave.co X))) _d1))))))),h,by rw [one_mul]; exact e⟩
  split _ m _ p := x.split m p

end Point.Knot
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Coil -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

abbrev coil := MulSemiringAction.toRingEquiv CX X

namespace Page.Point.Knot

variable [FiberAPI] {A : Page q} {x : A.Point} (k : x.Knot)
variable {d : ℕ} (r : A.Ripe d) {P : CX}

include k r

lemma rotate_voltage (h : Verse P (tau q) (rotor q)) :
    P • A.posX - alpha q * A.posX ∈ x.m * x.volt d ∧
    P • A.posY - beta q * A.posY ∈ x.m * x.volt d := by
  have e := h.peg A e₁
  rw [rotor_e,A.peg1,A.peg2,smul_sub] at e
  have a : P • A.posX - alpha q * A.posX = P • A.posY - beta q * A.posY := by
    linear_combination e
  have t := k.linear_rib r.depth d 2
  rw [Page.rib,pow_two,act_mul,rotor_e,← h.peg,A.peg2,smul_sub,smul_mul',smul_mul',
    h.alpha_fixed,h.beta_fixed] at t
  have z : (alpha q - beta q) * (P • A.posX - alpha q * A.posX) ∈ x.m * x.volt d := by
    convert t using 1
    linear_combination -(beta q)*a
  focus (rename_i _ri0; exact (let _d0 := Weave.minus (P • A.posX) (Weave.times (alpha q) A.posX); let _d1 := Weave.s_mul x.2 (knot x.R A.posX A.posY A.z d); let _d2 := Weave.minus (P • A.posY) (Weave.times (beta q) A.posY); let _d3 := Weave.minus (alpha q) (beta q); let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)); let _d5 := Weave.inv _d3; let _d6 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)); have _d7 := Weave.van_iff _d3; have _d8 := Weave.backward (Weave.s_one X) _d6 (Weave.inv_ge _d3 fun h ↦ (fun h ↦ (hub x).2.2.1 (_d7.mp (Weave.memForward _d3 (Weave.s_zero X) h))) (Weave.memBackward _d3 (Weave.s_zero X) (_d7.mpr h))); have _d9 := Weave.m_prod _d6; have _d10 := Weave.ident _d6; let _d11 := Weave.times _d3 _d0; have _d12 := Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul _d3 _d0); have _d13 := Weave.memBackward _d11 _d1 z; have _d14 := Weave.ident _d1; have _d15 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) _d1 _d1 x.1 (Weave.memBackward _d5 x.1 (hub x).2.2.3) (Weave.m_swap _d1 x.1 _d1 (Weave.m_prod _d1 x.1 _d1 x.2 (knot x.R A.posX A.posY A.z d) x.2 _d14 (Weave.m_swap x.1 x.2 x.2 (Local.prime (volt_kit x d).1).2.1) (Weave.m_swap x.2 (knot x.R A.posX A.posY A.z d) _d1 _d14))); let _d16 := Weave.minus _d0 _d2; And.intro (Weave.memForward _d0 _d1 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 _d6 _d8 (_d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) _d1 _d10 (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) _d12 _d13) _d15)))) (Weave.memForward _d2 _d1 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 _d6 _d8 (_d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) _d1 _d10 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d1 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (Weave.triangleY _d16 _d2 _d0 (Weave.minus_eq _d0 _d2)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) _d12) _d13) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d1 (Weave.s_zero X) (Weave.memBackward _d16 (Weave.s_zero X) ((Weave.van_iff _d16).mpr ((Weave.eqEl _d0 _d2).mpr a))) (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d1)))) _d15))))))

variable {τ : GLoc q}

omit k in
lemma rotate_wild (h : Verse P τ (mirror q τ)) (w : τ ∈ wild q) :
    P • A.posX = A.posX ∧ P • A.posY = A.posY := by
  have e : Rotor.read q (cycl q (North.loc q τ)) = 1 := by
    rw [read_eq,← cycl₁_val,cycl₁_wild q w]
    simp
  have p (T) : P • A.peg T = A.peg T := by
    rw [h.peg]
    apply peg_read r.depth <;> simp [act,mirror,e]
  simp only [posY,posX,puff_div,smul_sub,smul_mul',p,h.alpha_fixed,h.beta_fixed,and_self]

omit r in
private lemma spin_core {g : Kq q} (h : Verse P τ g) {c η : X} (m : η ∈ x.R)
    (z : A.twirl τ ^ d - c ∈ x.m)
    (a : P • A.posX - c * A.posX ∈ x.m * x.volt d)
    (b : P • A.posY - η * c * A.posY ∈ x.m * x.volt d) :
    Spin x.R x.m A.posX A.posY A.z d (coil P) (A.twirl τ) η where
  unit := twirl_unit x h.inert
  inertia _ a := h.echo k a
  onZ := by
    change P • A.z - _ ∈ _
    rw [A.twirl_action h,sub_self]; exact zero_mem _
  onX := by
    change P • A.posX - _ ∈ x.m * x.volt d
    rw [← sub_add_sub_cancel _ (c * A.posX), ← sub_mul]
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (P • A.posX) (Weave.times c A.posX); let _d1 := Weave.pow (A.twirl τ) d; let _d2 := Weave.minus c _d1; let _d3 := Weave.times _d2 A.posX; let _d4 := Weave.plus _d0 _d3; let _d5 := Weave.s_mul x.2 (knot x.R A.posX A.posY A.z d); let _d6 := Weave.minus _d1 c; (fun h_1 ↦ h (Weave.memForward _d4 _d5 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one X) _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.triangleZ _d0 _d3 _d4 (Weave.plus_eq _d0 _d3)) (Weave.memBackward _d0 _d5 a) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one X) _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) x.2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX))) (atom_mul _d2 A.posX)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.chordSame _d1 c (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.chord0 _d1 c) (Weave.chordFlip c _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.chord0 c _d1))))) (Weave.memBackward _d6 x.2 z)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posX)) x.2 _d5 (knot x.R A.posX A.posY A.z d) (Weave.memBackward A.posX (knot x.R A.posX A.posY A.z d) (volt_kit x d).2.2.1) (Weave.m_swap x.2 (knot x.R A.posX A.posY A.z d) _d5 (Weave.ident _d5)))))))
  onY := by
    change P • A.posY - _ ∈ x.m * x.volt d
    rw [← sub_add_sub_cancel _ (η * c * A.posY), ← sub_mul, ← mul_sub]
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (P • A.posY) (Weave.times (Weave.times η c) A.posY); let _d1 := Weave.pow (A.twirl τ) d; let _d2 := Weave.minus c _d1; let _d3 := Weave.times η _d2; let _d4 := Weave.times _d3 A.posY; let _d5 := Weave.plus _d0 _d4; let _d6 := Weave.s_mul x.2 (knot x.R A.posX A.posY A.z d); let _d7 := Weave.minus _d1 c; have _d8 := volt_kit x d; (fun h_1 ↦ h (Weave.memForward _d5 _d6 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_one X) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.triangleZ _d0 _d4 _d5 (Weave.plus_eq _d0 _d4)) (Weave.memBackward _d0 _d6 b) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one X) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) x.2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY))) (atom_mul _d3 A.posY)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (η)) x.2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (η)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (atom_mul η _d2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.chordSame _d1 c (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.chord0 _d1 c) (Weave.chordFlip c _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.chord0 c _d1))))) (Weave.memBackward _d7 x.2 z)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (η)) x.2 x.2 x.1 (Weave.memBackward η x.1 m) (Local.prime _d8.1).2.1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.posY)) x.2 _d6 (knot x.R A.posX A.posY A.z d) (Weave.memBackward A.posY (knot x.R A.posX A.posY A.z d) _d8.2.2.2.1) (Weave.m_swap x.2 (knot x.R A.posX A.posY A.z d) _d6 (Weave.ident _d6)))))))

lemma spin_rotor (h : Verse P (tau q) (rotor q)) :
    Spin x.R x.m A.posX A.posY A.z d (coil P) (A.twirl (tau q)) (glimmer q) := by
  obtain ⟨a,b⟩ := k.rotate_voltage r h
  exact spin_core k h (spoke x).unit.mem (r.twirl x) a (by rwa [glimmer_mul])

lemma spin_wild (h : Verse P τ (mirror q τ)) (w : τ ∈ wild q) :
    Spin x.R x.m A.posX A.posY A.z d (coil P) (A.twirl τ) 1 := by
  obtain ⟨a,b⟩ := rotate_wild r h w
  exact spin_core k h x.ring.box.one_mem (twirl_wild x h.inert w d)
    (by simp [a]) (by simp [b])

end Page.Point.Knot



namespace Page

variable [FiberAPI] [MicAPI X] {A : Page q} {d : ℕ} (r : A.Ripe d)
variable {n : ℕ} (c : Cool q n) {f : X}

include r c

lemma Ripe.wild_cover {P τ} (h : Verse P τ (mirror q τ)) (w : τ ∈ wild q)
    (m : A.Mild n f) :
    A.Cover n (P • f / f) := by
  have s := m.smul h.mem (h.keeps A)
  refine (s.div m).cover c.pos (fun x k => ?_)
  exact MicAPI.scalar x.sheet (k.petal r) (k.spin_wild r h w)
    ⟨_,spoke x⟩ (by focus (rename_i _ri0 _; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (Point.ring x); let _d1 := Weave.inv (Weave.cn X n); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn X n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d3 := Fine.nat_unit (Point.fine x) c; have _d4 := Weave.van_iff (Weave.cn X n); have _d5 := Weave.memBackward (Weave.cn X n); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.2 _d2 (Weave.backward (Weave.s_one X) _d2 (Weave.inv_ge (Weave.cn X n) fun h ↦ (fun h ↦ _d3.1 (_d4.mp (Weave.memForward (Weave.cn X n) (Weave.s_zero X) h))) (_d5 (Weave.s_zero X) (_d4.mpr h)))) (Weave.m_prod _d2 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn X n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.2 (Weave.ident _d2) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (_d5 x.2 h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.2 x.2 x.1 (Weave.memBackward _d1 x.1 _d3.3) _d0.2.1)))))) (m.cut x) (s.cut x)

lemma Ripe.rotor_cover {P} (h : Verse P (tau q) (rotor q)) (m : A.Mild n f) :
    A.Cover n (∏ i ∈ Finset.range (q.val+1), P ^ i • f) := by
  have u (i : ℕ) : A.Mild n (P ^ i • f) := by
    induction i with
    | zero => rwa [pow_zero,one_smul]
    | succ i ih =>
      rw [pow_succ',mul_smul]
      exact ih.smul h.mem (h.keeps A)
  have a (l : ℕ) : A.Mild n (∏ i ∈ Finset.range l, P ^ i • f) := by
    induction l with
    | zero => simpa using (Mild.one (A := A) (n := n))
    | succ l ih =>
      rw [Finset.prod_range_succ]
      exact ih.mul (u _)
  have e (i : ℕ) : P ^ i • f = (coil P ^ i) f := by rw [← map_pow]; rfl
  refine (a _).cover c.pos (fun x k => ?_)
  simp_rw [e]
  exact MicAPI.norm x.sheet (k.petal r) (k.spin_rotor r h)
    (spoke x) (by focus (rename_i _ri0 _; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (Point.ring x); let _d1 := Weave.inv (Weave.cn X n); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn X n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d3 := Fine.nat_unit (Point.fine x) c; have _d4 := Weave.van_iff (Weave.cn X n); have _d5 := Weave.memBackward (Weave.cn X n); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.2 _d2 (Weave.backward (Weave.s_one X) _d2 (Weave.inv_ge (Weave.cn X n) fun h ↦ (fun h ↦ _d3.1 (_d4.mp (Weave.memForward (Weave.cn X n) (Weave.s_zero X) h))) (_d5 (Weave.s_zero X) (_d4.mpr h)))) (Weave.m_prod _d2 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn X n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.2 (Weave.ident _d2) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (_d5 x.2 h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.2 x.2 x.1 (Weave.memBackward _d1 x.1 _d3.3) _d0.2.1)))))) (fun i => by rw [← e]; exact (u i).cut x)

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Geometry -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

variable [FiberAPI] [MicAPI X]

variable {p : Primes} (pq : p ≠ q)
include pq

lemma wild_cart (w : V p) (h : Glacier.Held q (ball q 1) w)
    (τ) (b : τ ∈ wild q) :
    Glacier.bow q τ (wild_le_inertia q b) • w - w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,e,m⟩ := Page.depth_one pq h
  obtain ⟨_,l,_,ripe⟩ := Page.to_ripe e
  have i := wild_le_inertia q b
  rw [← croon_cv i]
  exact (ripe.wild_cover (o.cool pq) (croon_verse i) b (m.up l)).cartier o ((r.smul _).sub r)

lemma rotor_cart (w : V p) (h : Glacier.Held q (ball q 1) w) :
    ∑ i ∈ Finset.range (q.val+1),
      Glacier.tie q (tau q) (tau_mem q) (rotor q) (det_rotor q) ^ i • w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,e,m⟩ := Page.depth_one pq h
  obtain ⟨_,l,_,ripe⟩ := Page.to_ripe e
  obtain ⟨P,t,c⟩ := Verse.make (tau_mem q) (det_rotor q)
  rw [← c]
  exact (ripe.rotor_cover (o.cool pq) t (m.up l)).cartier o
    (rep_sum _ _ _ (fun _ _ => by rw [← map_pow]; exact r.smul _))

theorem shelf : Glacier.Shelf q (asleep p q) (cart p q) (toll q) where
  pos := toll_pos q
  anchor := Cart.anchored p q
  residue := Asleep.residue
  r_upper := Asleep.upper
  r_inertia := Asleep.inert
  r_froben := Asleep.froben
  graph := detection pq
  plain := plain_cart pq
  lift := lift_mast pq
  differences _ h a b away _ := differences h a b away
  wild := wild_cart pq
  torus := ⟨rotor q,det_rotor q,order_rotor q,rotor_cart pq⟩

omit pq

theorem geometry : Geometry where
  holds _ _ h := ⟨_,_,_,shelf h⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Spec -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology


class Spec : Prop where
  holds : ∀ (p q : Primes), p ≠ q → ∃ b, Case q (Sect (Analytic.V p)) b
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Extend -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology














variable {q : Primes}


lemma detect_away (dense : DenseRange (qrat q))
    {X : Type*} [MulAction QG X] (s : Sect X)
    (P : X → Prop) (inv : ∀ (γ : QG) x, P x → P (γ • x))
    (h : ∀ g, evG q g = 1 → P (s g))
    (g : GA) :
    P (s g) := by
  let m := evG q g
  have t : Tendsto (fun x => hereG q (m⁻¹ * x)) (𝓝 m) (𝓝 1) := by
    simpa [Function.comp_def] using ((continuous_hereG q).comp (continuous_const.mul continuous_id') :
      Continuous (fun x => hereG q (m⁻¹ * x))).tendsto m
  obtain ⟨γ,eq⟩ := dense.mem_nhds (t.eventually s.smooth)
  let k := (irat γ)⁻¹ * (g * hereG q (m⁻¹ * qrat q γ))
  have ke : evG q k = 1 := by simp [k, m]
  have e := s.equiv γ k
  unfold k at e
  rw [mul_inv_cancel_left] at e
  have z : s g = γ • s k := (eq g).symm.trans e
  rw [z]; exact inv γ _ (h k ke)

lemma zero_away (dense : DenseRange (qrat q))
    {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
    (s : Sect X)
    (h : ∀ g, evG q g = 1 → s g = 0) :
    s = 0 :=
  Sect.ext (detect_away dense s (· = 0) (by rintro _ _ rfl; simp) h)

lemma ext_away (dense : DenseRange (qrat q))
    {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
    {s t : Sect X}
    (h : ∀ g, evG q g = 1 → s g = t g) :
    s = t := sub_eq_zero.mp (zero_away dense _ (fun g hg => sub_eq_zero.mpr (h g hg)))

lemma centered_away (dense : DenseRange (qrat q))
    {X : Type*} [MulAction GA X] [AdSmooth X]
    (x : X)
    (away : ∀ z ∈ Subgroup.center GA, evG q z = 1 → z • x = x)
    (rat : ∀ u : ℚˣ, irat (QG.scalar u) • x = x) :
    Centered x := by
  intro z hz
  obtain ⟨u, hu⟩ := (mem_center _).mp ((GA.mem_center _).mp hz q)
  let f (g : Gq q) := hereG q (scalar (u⁻¹ * det g))
  have cf : Continuous f :=
    (continuous_hereG q).comp
      (continuous_scalar.comp (continuous_const.mul continuous_det))
  have t : Tendsto f (𝓝 (diagA u)) (𝓝 1) := by simpa [f] using cf.tendsto (diagA u)
  obtain ⟨γ, eq⟩ := dense.mem_nhds (t.eventually (AdSmooth.smooth x))
  let a := irat (QG.scalar γ.m.det)
  let b := f (qrat q γ)
  have bz : b • x = x := eq
  have ha : a ∈ Subgroup.center GA := by
    rw [GA.mem_center]
    intro r
    unfold a
    rw [evG_irat, qrat_scalar]
    exact scalar_mem_center _
  have e := away (a⁻¹ * (z * b))
    ((Subgroup.center GA).mul_mem ((Subgroup.center GA).inv_mem ha)
      ((Subgroup.center GA).mul_mem hz (hereG_mem_center _ (scalar_mem_center _))))
    (by simp [a, b, f, ← hu])
  rw [mul_smul, mul_smul, bz, inv_smul_eq_iff] at e
  exact e.trans (rat _)

private lemma cover (dense : DenseRange (qrat q)) (g : GA) :
    ∃ (γ : QG) (b : GA) (k : Kq q), evG q b = 1 ∧ g = irat γ * b * hereK q k := by
  let m := evG q g
  have t : Tendsto (fun x => x⁻¹ * m) (𝓝 m) (𝓝 1) := by
    have c : Continuous (fun x => x⁻¹ * m) := continuous_id'.inv.mul continuous_const
    simpa using c.tendsto m
  obtain ⟨γ, k, e⟩ := dense.mem_nhds
    (t ((isOpen_integral q).mem_nhds ((integral q).one_mem)))
  change kin q k = (qrat q γ)⁻¹ * evG q g at e
  exact ⟨γ, (irat γ)⁻¹ * g * (hereK q k)⁻¹, k, by simp [e], by simp [mul_assoc]⟩

variable {X : Type*} [MulAction QG X]

lemma extend_sph (dense : DenseRange (qrat q))
    (v : GA → X)
    (smooth : ∀ᶠ a in 𝓝 (1 : GA), evG q a = 1 → ∀ b, evG q b = 1 → v (b*a) = v b)
    (compat : ∀ γ b k, evG q b = 1 → qrat q γ * kin q k = 1 →
      v (irat γ * b * hereK q k) = γ • v b) :
    ∃ s : Sect X, Sph q s ∧ ∀ b, evG q b = 1 → s b = v b := by
  choose G B K h e using cover dense
  let f g := G g • v (B g)
  have val (g) (γ) (b) (k) (hb : evG q b = 1)
      (eq : g = irat γ * b * hereK q k) : f g = γ • v b := by
    let δ := (G g)⁻¹ * γ
    let l := k * (K g)⁻¹
    have eb : B g = irat δ * b * hereK q l := by
      simp only [δ, l, map_mul, map_inv]
      simpa [mul_assoc] using congrArg
        (fun x => (irat (G g))⁻¹ * x * (hereK q (K g))⁻¹)
        ((e g).symm.trans eq)
    have ep := h g
    rw [eb] at ep
    have he : qrat q δ * kin q l = 1 := by simpa [hb] using ep
    rw [show f g = G g • v (B g) from rfl, eb, compat _ _ _ hb he, ← mul_smul]
    simp [δ]
  have equiv (γ) (g) : f (irat γ * g) = γ • f g := by
    have z : irat γ * g = irat (γ * G g) * B g * hereK q (K g) := by
      simpa [mul_assoc] using congrArg (irat γ * ·) (e g)
    rw [val _ _ _ _ (h g) z, mul_smul]
  have sph (g) (k) : f (g * hereK q k) = f g := by
    apply val _ _ _ (K g * k) (h g)
    simpa [mul_assoc] using congrArg (· * hereK q k) (e g)
  have sm : ∀ᶠ a in 𝓝 (1 : GA), ∀ g, f (g*a) = f g := by
    let u a := a * hereG q (evG q a)⁻¹
    have cu : Continuous u :=
      continuous_id'.mul ((continuous_hereG q).comp (continuous_evG q).inv)
    have tu : Tendsto u (𝓝 1) (𝓝 1) := by simpa [u] using cu.tendsto 1
    have ki : ∀ᶠ a in 𝓝 (1 : GA), evG q a ∈ integral q :=
      ((isOpen_integral q).preimage (continuous_evG q)).eventually_mem
        (show evG q 1 ∈ integral q by simp)
    filter_upwards [tu.eventually smooth, ki] with a ha hi
    obtain ⟨k,hk⟩ := hi
    have ea : u a * hereK q k = a := by simp [u, ←hk]
    have eu : evG q (u a) = 1 := by simp [u]
    intro g
    rw [← ea, ← mul_assoc, sph]
    have c : Commute (u a) (hereK q (K g)) :=
      commute_hereG _ (by rw [eu]; exact Commute.one_left _)
    have eg : g * u a = irat (G g) * (B g * u a) * hereK q (K g) := by
      simpa only [mul_assoc, c.eq] using congrArg (· * u a) (e g)
    rw [val _ _ _ _ (by simp [h, eu]) eg, ha eu _ (h g)]
  refine ⟨⟨f, equiv, sm⟩, ?_, ?_⟩
  · intro k _
    exact Sect.ext fun g => sph g k
  · intro g hg
    change f g = _
    simpa using val g 1 g 1 hg (by simp)
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Model -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

variable (q : Primes)


def double {M : Type*} [SMul GA M] [SMul GQ M]
    (t : GLoc q) (x : M) : M :=
  hereK q (mirror q t) • loc q t • x

def arm : GA := hereG q (diagA (uniformizer q))

variable (M : Type) [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]







structure Model where
  b : ℕ
  pos : 0 < b
  φ : GLoc q
  isFr : φ * (frob q)⁻¹ ∈ inertia q
  C : AddSubgroup M
  J : AddSubgroup M
  R : Type
  D : Type
  [rAdd : AddCommGroup R]
  [dAdd : AddCommGroup D]
  r : M →+ R
  d : M →+ D

  r_detect (x : M) : x ∈ C → (∀ k, r (hereK q k • x) = 0) → x ∈ J
  r_upper (x : M) (z) : r (hereG q (upper z) • x) = r x
  r_double (x : M) (t) : t ∈ inertia q → r (double q t x) = r x
  r_fr (x : M) : r ((arm q)⁻¹ • loc q φ • x) = q.val • r x

  j_shift {x : M} : x ∈ J → ∀ g : GA, g • x ∈ J
  j_loc {x : M} : x ∈ J → ∀ t, loc q t • x ∈ J

  d_detect (x : M) : x ∈ J → (∀ k, d (hereK q k • x) = 0) → x = 0
  d_turn (x : M) : x ∈ J → d (hereG q turn • x) = - d x
  d_manin (x : M) : x ∈ J → ∀ z w, z*w = 1 →
    d (hereG q (upper z) • x) + d (hereG q (lower w) • x) = d x
  d_double (x : M) : x ∈ J → ∀ t, t ∈ inertia q → d (double q t x) = d x
  d_fr (x : M) : x ∈ J → d ((arm q)⁻¹ • loc q φ • x) = q.val • d x

  spherical (x : M) : Stable q det.ker x → b • x ∈ C
  differences : Alt q M ≤ C
  wild (t) : t ∈ North.wild q → ∀ (x : M), Stable q (ball q 1) x →
    spill q t x ∈ C

  band : Kq q
  band_order : orderOf (GL2.map PadicInt.toZMod band) = q.val ^ 2 - 1
  torus (x : M) : Stable q (ball q 1) x → echoTame q band (q.val + 1) x ∈ C

  lower : M → M
  runoff : Runoff q lower
  match_lower (x : M) : Shallow q x → r (lower x) = b • r x

instance {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M] (m : Model q M) : AddCommGroup m.R := m.rAdd
instance {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M] (m : Model q M) : AddCommGroup m.D := m.dAdd
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Dense -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


variable (q : Primes)

lemma exists_pos_rat {x : ℚ_[q]} {U : Set ℚ_[q]} (h : U ∈ 𝓝 x) :
    ∃ r : ℚ, 0 < r ∧ (r : ℚ_[q]) ∈ U := by
  obtain ⟨n,hn⟩ := exists_pow_bounded _ Padic.norm_p_lt_one x
  have hp : (q.val : ℚ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
  let y : ℤ_[q] := ⟨_,hn⟩
  let f (z : ℤ_[q]) := ((z : ℚ_[q]) + 1) / (q.val : ℚ_[q]) ^ n
  have c : Continuous f :=
    (PadicInt.isOpenEmbedding_coe.continuous.add continuous_const).div_const _
  have e : f (y - 1) = x := by
    dsimp only [f]
    rw [PadicInt.coe_sub, PadicInt.coe_one, sub_add_cancel]
    change ((q.val : ℚ_[q]) ^ n * x) / (q.val : ℚ_[q]) ^ n = x
    field_simp
  have m : f ⁻¹' U ∈ 𝓝 (y - 1) := c.continuousAt (e.symm ▸ h)
  obtain ⟨_,hu,a,rfl⟩ := mem_closure_iff_nhds.mp (PadicInt.denseRange_natCast _) _ m
  refine ⟨(a+1) / (q.val : ℚ) ^ n,
    div_pos (by positivity) (pow_pos (by exact_mod_cast q.property.pos) _), ?_⟩
  simpa [f] using hu

lemma dense_pos_unit :
    DenseRange (fun r : {r : ℚˣ // 0 < (r : ℚ)} => fieldUnit q r.val) := by
  intro x
  rw [Units.isEmbedding_val₀.closure_eq_preimage_closure_image, Set.mem_preimage,
    mem_closure_iff_nhds]
  intro U h
  obtain ⟨r,hr,e⟩ := exists_pos_rat q h
  exact ⟨_, e, _, ⟨⟨Units.mk0 r hr.ne',hr⟩,rfl⟩,rfl⟩

lemma dense_qrat : DenseRange (qrat q) := by
  let H := (qrat q).range.topologicalClosure
  have m (g : QG) : qrat q g ∈ H :=
    (qrat q).range.le_topologicalClosure ⟨g,rfl⟩
  have c : IsClosed (H : Set (Gq q)) := Subgroup.isClosed_topologicalClosure _
  have t : GL2.turn ∈ H := by simpa using m QG.turn
  have u (x : ℚ_[q]) : GL2.upper x ∈ H := by
    refine (Padic.denseRange_ratCast _).induction_on x ?_ ?_
    · exact c.preimage GL2.continuous_upper
    · intro r
      simpa using m (QG.upper r)
  have d (x : ℚ_[q]ˣ) : GL2.diagA x ∈ H := by
    refine (dense_pos_unit q).induction_on x ?_ ?_
    · exact c.preimage GL2.continuous_diagA
    · rintro ⟨r,hr⟩
      simpa [fieldUnit] using m (QG.diagA _ hr)
  exact fun x => GL2.mem_of_diagA x H u (GL2.lower_mem_of_upper H t u) (d _)

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Sound -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

variable {q : Primes}
variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]
variable [DistribMulAction QG W] [DistribMulAction GQ (Sect W)]
variable {x : Sect W} {g : GA}
variable {R C J : AddSubgroup W} {b : ℕ} {w : W}
variable (h : Shelf q R C b)



variable (W) in


structure Sound : Prop where
  gal (a : Link) (x : Sect W) (g : GA) :
    (a.base • x) (a.ga * g) = a • x g
  rat (a : Link) (γ : QG) : a.ga = irat γ → a.base = 1 →
    ∀ w : W, γ • w = a • w
  center (u : ℚˣ) (w : W) : QG.scalar u • w = w

namespace Sound

variable (s : Sound W)
include s

lemma carry (a : Link) (e : a.base = 1) (x : Sect W) (g) :
    x (a.ga * g) = a • x g := by
  rw [← s.gal, e, one_smul]

lemma pair (hg : evG q g = 1) (x : Sect W) (a : Link)
    (k : Gq q) (e : a.ga = hereG q k) :
    (hereG q k • a.base • x) g = a • x g := by
  have c : Commute g (hereG q k) :=
    commute_hereG _ (by rw [hg]; exact Commute.one_left _)
  rw [Sect.shift_apply, c.eq, ← e, s.gal]

lemma at_slot (hg : evG q g = 1) (x : Sect W) (k hk) :
    (hereG q k • x) g = slot q k hk • x g := by
  rw [← s.pair hg x _ k rfl, slot_base, one_smul]

lemma at_tab (hg : evG q g = 1) (x : Sect W) (k hk) :
    (hereK q k • x) g = tab q k hk • x g := s.at_slot hg x _ _

lemma at_double (hg : evG q g = 1) (x : Sect W) (t ht) :
    (double q t x) g = bow q t ht • x g :=
  s.pair hg x (bow q t ht) (kin q (mirror q t)) rfl

lemma at_skid (hg : evG q g = 1) (x : Sect W) :
    ((arm q)⁻¹ • loc q (glide q) • x) g = skid q • x g := by
  rw [arm, ← map_inv]
  exact s.pair hg x (skid q) _ (by simp)

lemma held (hg : evG q g = 1) {U} (hx : Stable q U x) :
    Held q U (x g) := by
  intro k _ hk
  rw [← s.at_tab hg, hx k hk]

lemma held_top (hg : evG q g = 1) (hx : Stable q det.ker x) :
    Held q ⊤ (x g) :=
  fun k e _ => s.held hg hx k e e

lemma bound (hg : evG q g = 1) (hx : Inert q x) :
    Bound q (x g) := by
  obtain ⟨N, _, f⟩ := exists_fixed_full x
  refine ⟨N.factorization q, fun t ht l => ?_⟩
  rw [← s.at_double hg, double, hx t ht, f q _ l]

lemma echo (hg : evG q g = 1) (x : Sect W)
    (k e) (n : ℕ) :
    (echoTame q k n x) g =
      ∑ i ∈ Finset.range n, tie q (tau q) (tau_mem q) k e ^ i • x g := by
  rw [echoTame, Sect.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := tie q (tau q) (tau_mem q) k e
  have ga : (a ^ i).ga = hereK q (k ^ i) := by
    rw [map_pow]
    exact map_pow (Duo.gaHom cyclHat) a i
  have base : (a ^ i).base = loc q (tau q) ^ i :=
    map_pow (Duo.baseHom cyclHat) a i
  rw [← base]
  exact s.pair hg x (a ^ i) (kin q (k ^ i)) ga

lemma centered
    (away : ∀ z ∈ Subgroup.center GA, evG q z = 1 → z • x = x) :
    Centered x := by
  refine centered_away (dense_qrat q) x away fun u => Sect.ext fun g => ?_
  rw [Sect.shift_apply, (Subgroup.mem_center_iff.mp (irat_scalar_center u) g),
      Sect.equiv, s.center]

end Sound


def field (J : AddSubgroup W) : AddSubgroup (Sect W) where
        carrier := {x | ∀ g, x g ∈ J}
        zero_mem' := fun _ => J.zero_mem
  /- -/ add_mem' := fun hx hy g => J.add_mem (hx g) (hy g)
        neg_mem' := fun hx g => J.neg_mem (hx g)

omit [DistribMulAction Link W] [DistribMulAction GQ (Sect W)] in
lemma field_shift (hx : x ∈ field J) (g : GA) :
    g • x ∈ field J := fun _ => hx _

variable (s : Sound W)
include s

lemma Anchored.read (h : Anchored q J)
    (away : ∀ g, evG q g = 1 → x g ∈ J) :
    x ∈ field J := by
  refine detect_away (dense_qrat q) x (· ∈ J) ?_ away
  intro γ w hw
  let a : Link := ⟨irat γ, 1, by simp⟩
  rw [s.rat a γ rfl rfl]
  exact h.plain hw rfl

lemma Anchored.gal (h : Anchored q J) (hx : x ∈ field J) (t) :
    loc q t • x ∈ field J := by
  obtain ⟨k, e⟩ := dpos_surjective (cyclHat (loc q t))
  let a : Link := ⟨k, loc q t, e⟩
  intro g
  change (a.base • x) g ∈ J
  rw [← mul_inv_cancel_left a.ga g, s.gal]
  exact h a ⟨t, rfl⟩ _ (hx _)
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Runoff -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

variable {p q : Primes}
variable {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable {N : Type} [AddCommGroup N] [DistribMulAction GA N] [DistribMulAction GQ N]
variable {x y : M}

section Inert
omit [DistribMulAction GA M]

lemma Inert.zero : Inert q (0 : M) := by intro _ _; simp

lemma Inert.add (hx : Inert q x) (hy : Inert q y) : Inert q (x+y) := by
  intro t ht
  rw [smul_add, hx _ ht, hy _ ht]

lemma Inert.neg (hx : Inert q x) : Inert q (-x) := by
  intro t ht
  rw [smul_neg, hx _ ht]

lemma Inert.sub (hx : Inert q x) (hy : Inert q y) : Inert q (x-y) := by
  intro t ht
  rw [smul_sub, hx _ ht, hy _ ht]

lemma Inert.localGal (hx : Inert q x) (u : GLoc q) : Inert q (loc q u • x) := by
  intro t ht
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← map_inv, ← map_mul, ← map_mul]
  apply hx
  simpa [mul_assoc] using (inferInstance : (inertia q).Normal).conj_mem t ht u⁻¹

end Inert

lemma Inert.shift [SMulCommClass GA GQ M] (hx : Inert q x) (g : GA) :
    Inert q (g • x) := by intro t ht; rw [← smul_comm g, hx _ ht]

namespace Alt

lemma diff {g : GA} (e : evG q g = 1) (d : ∀ r, (evG r g).det = 1)
    (hx : Inert q x) : g • x - x ∈ Alt q M :=
  AddSubgroup.subset_closure ⟨g, e, d, x, hx, rfl⟩

lemma induction {P : M → Prop} (mem : x ∈ Alt q M)
    (diff : ∀ (g : GA), evG q g = 1 → (∀ r, (evG r g).det = 1) →
      ∀ x, Inert q x → P (g • x - x))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) (neg : ∀ x, P x → P (-x)) :
    P x := by
  refine AddSubgroup.closure_induction (p := fun x _ => P x) ?_ zero
    (fun x y _ _ => add x y) (fun x _ => neg x) mem
  rintro _ ⟨_, e, d, _, hx, rfl⟩
  exact diff _ e d _ hx

lemma map {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (mem : x ∈ Alt q M) (f : F)
    (a : ∀ (g : GA) x, f (g • x) = g • f x)
    (b : ∀ (s : GQ) x, f (s • x) = s • f x) :
    f x ∈ Alt q N := by
  refine induction (P := fun z => f z ∈ _) mem ?_ ?_ ?_ ?_
  · intro g e d _ hx
    rw [map_sub, a]
    exact diff e d (by intro _ ht; rw [← b, hx _ ht])
  · simp
  · intro _ _; rw [map_add]; exact (Alt q N).add_mem
  · intro _; rw [map_neg]; exact (Alt q N).neg_mem

variable [SMulCommClass GA GQ M]

lemma inert (mem : x ∈ Alt q M) : Inert q x :=
  induction mem
    (fun _ _ _ _ hx => (hx.shift _).sub hx)
    Inert.zero (fun _ _ => Inert.add) (fun _ => Inert.neg)

lemma shift (mem : x ∈ Alt q M) (g : GA) : g • x ∈ Alt q M := by
  refine induction (P := fun z => g • z ∈ _) mem ?_ ?_ ?_ ?_
  · intro k e d x hx
    have s := diff (g := g * k * g⁻¹) (by simp [e]) (by intro; simp [d]) (hx.shift g)
    rw [← mul_smul, inv_mul_cancel_right, mul_smul] at s
    rwa [smul_sub]
  · simp
  · intro _ _; rw [smul_add]; exact (Alt q M).add_mem
  · intro _; rw [smul_neg]; exact (Alt q M).neg_mem

lemma localGal (mem : x ∈ Alt q M) (u : GLoc q) :
    loc q u • x ∈ Alt q M := by
  refine induction (P := fun z => loc q u • z ∈ _) mem ?_ ?_ ?_ ?_
  · intro k e d x hx
    rw [smul_sub, ← smul_comm k]
    exact diff e d (hx.localGal u)
  · simp
  · intro _ _; rw [smul_add]; exact (Alt q M).add_mem
  · intro _; rw [smul_neg]; exact (Alt q M).neg_mem

end Alt

namespace Shallow

lemma zero : Shallow q (0 : M) :=
  ⟨(Alt q M).zero_mem, .zero⟩

lemma add (hx : Shallow q x) (hy : Shallow q y) : Shallow q (x+y) :=
  ⟨(Alt q M).add_mem hx.alt hy.alt, hx.fixed.add hy.fixed⟩

lemma neg (hx : Shallow q x) : Shallow q (-x) :=
  ⟨(Alt q M).neg_mem hx.alt, hx.fixed.neg⟩

lemma sub (hx : Shallow q x) (hy : Shallow q y) : Shallow q (x-y) :=
  ⟨(Alt q M).sub_mem hx.alt hy.alt, hx.fixed.sub hy.fixed⟩

variable (q M) in
def group : AddSubgroup M where
        carrier := {x | Shallow q x}
  /- -/ add_mem' := add
        zero_mem' := zero
        neg_mem' := neg

lemma nsmul (hx : Shallow q x) (n : ℕ) : Shallow q (n • x) :=
  (group q M).nsmul_mem hx n

lemma sum {ι : Type*} {x : ι → M} {s : Finset ι}
    (hx : ∀ i ∈ s, Shallow q (x i)) :
    Shallow q (∑ i ∈ s, x i) :=
  (group q M).sum_mem hx

lemma away [SMulCommClass GA GQ M] (hx : Shallow q x)
    {g} (e : evG q g = 1) : Shallow q (g • x) :=
  ⟨Alt.shift hx.alt g, hx.fixed.shift_of_one e⟩

end Shallow

namespace Runoff

variable {f : M → M} (h : Runoff q f)
include h

lemma zero : f 0 = 0 :=
  /- -/ add_eq_right.mp ((h.add .zero .zero).symm.trans (congrArg f (add_zero _)))

lemma neg (hx : Shallow q x) : f (-x) = - f x := by
  rw [eq_neg_iff_add_eq_zero, ← h.add hx.neg hx, neg_add_cancel, h.zero]

lemma sub (hx : Shallow q x) (hy : Shallow q y) :
    f (x-y) = f x - f y := by
  rw [sub_eq_add_neg, h.add hx hy.neg, h.neg hy, ← sub_eq_add_neg]

lemma nsmul (n : ℕ) (hx : Shallow q x) : f (n • x) = n • f x := by
  induction n with
  | zero => rw [zero_smul, h.zero, zero_smul]
  | succ n ih => rw [succ_nsmul, h.add (hx.nsmul _) hx, ih, ← succ_nsmul]

lemma sum {ι : Type*} {x : ι → M} {s : Finset ι}
    (hx : ∀ i ∈ s, Shallow q (x i)) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hx
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add hx.1 (Shallow.sum hx.2), ih hx.2]

end Runoff
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

