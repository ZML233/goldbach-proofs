import Conjectures.Bsd.LfunctionRational.Part28
import Conjectures.Bsd.LfunctionRational.Part30
import Mathlib.RingTheory.Polynomial.Basic

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Sky -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}


def sky (q : Primes) : Set (AV X) :=
  Set.range (@Seat.w q) ∪ Set.range (@Sail.w q)

lemma Seat.cut (r : Seat q) : r.w ∈ sky q := .inl ⟨r,rfl⟩
lemma Sail.cut (s : Sail q) : s.w ∈ sky q := .inr ⟨s,rfl⟩

variable [FiberAPI]

lemma sky_na {w} (h : w ∈ sky q) : IsNonarchimedean w := by
  rcases h with ⟨r,rfl⟩ | ⟨s,rfl⟩
  · exact r.na
  exact s.na

lemma sky_const {w} (h : w ∈ sky q) (A : Terrace q) {x} (hx : x ∈ A.O) : w x ≤ 1 := by
  rcases h with ⟨r,rfl⟩ | ⟨s,rfl⟩
  · exact r.bound (r.O A hx)
  exact s.bound hx

lemma sky_slide {w} (h : w ∈ sky q) {a} (g : a ∈ harbor q) : slide a w ∈ sky q := by
  rcases h with ⟨r,rfl⟩ | ⟨s,rfl⟩
  · exact (r.push a).cut
  exact (s.push g).cut


def beams (q) (R : Span X) := {w ∈ sky q | R ≤ disk w}

namespace Page

variable (A : Page q)
variable {U : Set (AV X)} {R : Span X} {x : X}

lemma finite_poles (hu : U ⊆ sky q) (x) :
    (cutBall A.F '' poles U x).Finite := by
  by_cases n : x = 0
  · simp [poles,n, not_lt.mpr (zero_le_one : (0:ℝ) ≤ 1)]
  have h := finite_via (g := cutBall A.F)
    (Passive.finite_support n (NeZero.pos A.M)) (by
      intro v _ w _ e
      refine twins_iff.mpr fun y hy => ?_
      have : y ∈ closedUnit (full A.M) v ↔ y ∈ closedUnit (full A.M) w := by rw [e]
      simpa only [closedUnit,Set.mem_ofPred_eq,and_iff_right (A.level hy)] using this)
  refine (h.union A.finite_vertical).subset ?_
  rintro _ ⟨w,⟨uw,p⟩,rfl⟩
  rcases hu uw with ⟨r,rfl⟩ | v
  · exact .inl ⟨_,⟨r.place,p.ne'⟩,rfl⟩
  exact .inr ⟨_,v,rfl⟩


def rim (A : Page q) (U : Set (AV X)) :=
  stopDelta (A.F ⊓ ⨅ w ∈ U, disk w)

lemma mem_rim (hu : U ⊆ sky q) :
    x ∈ A.rim U ↔ x ∈ A.F ∧ ∀ w ∈ U, w x ≤ 1 := by
  rw [rim,stopDelta_eq,Span.mem_inf]
  simp only [Span.mem_iInf]
  exact and_congr Iff.rfl (forall_congr' fun _ =>
    forall_congr' fun h => mem_disk (sky_na (hu h)))

lemma rim_le (hu : U ⊆ sky q) : A.rim U ≤ A.F := fun _ h => ((A.mem_rim hu).mp h).1

lemma box_rim (hu : U ⊆ sky q) : Box (A.rim U) :=
  ⟨Span.one_le.mpr ((A.mem_rim hu).mpr ⟨A.safe.box.one_mem,fun _ _ => by simp⟩),
    Span.mul_le.mpr (by
      simp only [A.mem_rim hu]
      rintro x y ⟨xf,hx⟩ ⟨yf,hy⟩
      exact ⟨A.safe.box.mul_mem xf yf,fun _ h => by focus (rename_i _ri0; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h_1 ↦ let _d0 := Tropic.Basis.mk 23 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (_ri0 (x * y))) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log (_ri0 (x * y))) (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (_ri0 x)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (_ri0 x)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (_ri0 y)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (_ri0 y)) (Tropic.fork Mist.kit 7 (fun h ↦ Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Tropic.fork Mist.kit 8 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)))) fun h ↦ Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (_ri0 (x * y))) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (_ri0 (x * y))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0 (x * y))) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 23 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 23); have _d8 := _d1 2 (Real.log (_ri0 (x * y))) 23 (Eq.refl (Real.log (_ri0 (x * y)))) (Eq.refl 23); have _d9 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log (_ri0 x)) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (_ri0 x)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d10 := _d1 4 (Real.log (_ri0 x)) 23 (Eq.refl (Real.log (_ri0 x))) (Eq.refl 23); have _d11 := _d1 5 (Tropic.Op.sub Mist.kit (Real.log (_ri0 y)) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (_ri0 y)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d12 := _d1 6 (Real.log (_ri0 y)) 23 (Eq.refl (Real.log (_ri0 y))) (Eq.refl 23); have _d13 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))); have _d14 := _d1 7 (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) 23 _d13 (Eq.refl 23); have _d15 := _d1 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y))))) (Eq.refl 23); have _d16 := _d1 9 (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y))) 23 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)))) (Eq.refl 23); have _d17 := Mist.Abs.mul _ri0 x y; have _d18 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0 (x * y))) (Real.log (Tropic.Step.one Mist.kit))); have _d19 := _d18 true; have _d20 := Eq.refl (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)); have _d21 := Tropic.Step.prod_sign Mist.kit (_ri0 x) (_ri0 y) (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)) _d20; have _d22 := (Mist.Abs.basic _ri0 y).left; have _d23 := (fun h h_2 ↦ h ((Tropic.Op.leSub Mist.kit (_ri0 (x * y)) (Tropic.Step.one Mist.kit)).mpr h_2)) h_1; have _d24 := (Tropic.Op.leSub Mist.kit (_ri0 y) (Tropic.Step.one Mist.kit)).mp (hy _ri0 h); have _d25 := (fun h h_2 ↦ h ((Mist.Rule.eq_sign (_ri0 (x * y)) (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)) true _d17).mpr h_2)) (Mist.Rule.bridge_pn (_ri0 (x * y)) (Tropic.Step.one Mist.kit) false _d23 ((fun h h_2 ↦ Classical.byContradiction fun h_3 ↦ Mist.Rule.bridge_np (_ri0 y) (Tropic.Step.one Mist.kit) true h h_3 h_2) _d24 _d22)); have _d26 := (fun h h_2 h_3 ↦ h_2 (_d21 true false h_3 h)) _d22 _d25; have _d27 := (fun h h_2 h_3 ↦ h_2 (_d21 false true h h_3)) (Mist.Abs.basic _ri0 x).left _d25; (fun h h_2 h_3 h_4 h_5 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0 (x * y))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 1)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8))))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 1)).swap) (_d3 (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0 (x * y))) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))) (_d4 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (_ri0 (x * y))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log (_ri0 (x * y))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (_ri0 (x * y))) (Real.log (Tropic.Step.one Mist.kit))))) ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (_ri0 x)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log (_ri0 x)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (_ri0 x)) (Real.log (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (_ri0 y)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log (_ri0 y)) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Tropic.Op.subRow Mist.kit (Real.log (_ri0 y)) (Real.log (Tropic.Step.one Mist.kit)))))) ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d6 (Real.log (_ri0 x)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Real.log (_ri0 y)) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Tropic.Pack.spot (Nat.pow 23 7)) _d14 _d13) ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Tropic.Pack.spot (Nat.pow 23 7)) _d14 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)))))) ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap) (Tropic.Lin.req Mist.kit _d0 (Real.log (_ri0 (x * y))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 (Mist.Rule.eq_log (_ri0 (x * y)) (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)) _d17))))))) (Tropic.Pack.spot (Nat.pow 23 1)).swap (_d19 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 h)) ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8)))) (_d3 (Tropic.Pack.spot (Nat.pow 23 3)).swap (_d19 (Tropic.Op.sub Mist.kit (Real.log (_ri0 x)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 h_2) ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8))) (_d3 (Tropic.Pack.spot (Nat.pow 23 5)).swap (_d19 (Tropic.Op.sub Mist.kit (Real.log (_ri0 y)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 h_3) (Tropic.Pack.spot (Nat.pow 23 8)) (_d18 false (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 h_4)))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 1)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8))))).plus ((Tropic.Pack.spot (Nat.pow 23 0)).swap.times 1).swap) 23 (Eq.refl 23) (Eq.refl true)) h_5) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one) (Mist.Rule.bridge_lr (_ri0 x) (Tropic.Step.one Mist.kit) false ((Tropic.Op.leSub Mist.kit (_ri0 x) (Tropic.Step.one Mist.kit)).mp (hx _ri0 h)) _d26) (Mist.Rule.bridge_lr (_ri0 y) (Tropic.Step.one Mist.kit) false _d24 _d27) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0 x)) (Real.log (_ri0 y))) (Real.log (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)))) false (Mist.Rule.log_mul (_ri0 x) (_ri0 y) (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)) _d20 (Tropic.Step.prod_nz Mist.kit (_ri0 x) (_ri0 y) (Tropic.Op.mul Mist.kit (_ri0 x) (_ri0 y)) _d20 ((fun h h_2 ↦ h (Tropic.Step.of_zero Mist.kit (_ri0 x) true h_2)) _d26) ((fun h h_2 ↦ h (Tropic.Step.of_zero Mist.kit (_ri0 y) true h_2)) _d27)))) (Mist.Rule.bridge_s (_ri0 (x * y)) (Tropic.Step.one Mist.kit) false _d23 ((fun h h_2 h_3 ↦ h_2 (Mist.Rule.bridge_nn (_ri0 y) (Tropic.Step.one Mist.kit) true h h_3)) _d24 _d27))))⟩)⟩

lemma bound_rim (hu : U ⊆ sky q) {w} (h : w ∈ U) (hx : x ∈ A.rim U) :
    w x ≤ 1 := ((A.mem_rim hu).mp hx).2 w h

lemma constants_rim (hu : U ⊆ sky q) : A.O ≤ A.rim U :=
  fun _ h => (A.mem_rim hu).mpr ⟨A.O_le h,fun _ w => sky_const (hu w) A.toTerrace h⟩


lemma clear (hu : U ⊆ sky q) (hx : x ∈ A.F)
    (P : X → Prop) (one : P 1) (mul : ∀ ⦃y z⦄, P y → P z → P (y*z))
    (h : ∀ w ∈ U, 1 < w x → ∃ d ∈ A.rim U, P d ∧ w d < 1) :
    ∃ d ∈ A.rim U, P d ∧ d*x ∈ A.rim U := by
  classical
  have b := A.box_rim hu
  have step (t : Finset (AV X)) (ht : ∀ w ∈ t, w ∈ poles U x) :
      ∃ d ∈ A.rim U, P d ∧ ∀ w ∈ t, w (d*x) ≤ 1 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_,b.one_mem,one,by simp⟩
    | @insert w t _ ih =>
      rw [Finset.forall_mem_insert] at ht
      obtain ⟨d,hd,pd,e⟩ := ih ht.2
      obtain ⟨u,p⟩ := ht.1
      obtain ⟨y,hy,py,s⟩ := h w u p
      have pp (n : ℕ) : P (y ^ n) := by
        induction n with
        | zero => simpa
        | succ n ih => rw [pow_succ]; exact mul ih py
      obtain ⟨n,a⟩ := exists_pow_lt_of_lt_one (show 0 < (w x)⁻¹ by positivity) s
      refine ⟨_,b.mul_mem (b.pow_mem hy n) hd,mul (pp n) pd, ?_⟩
      rw [Finset.forall_mem_insert]
      refine ⟨?_, fun w' m => ?_⟩
      · rw [map_mul, map_mul, map_pow, mul_right_comm]
        have hwx : 0 < w x := zero_lt_one.trans p
        have h1 : w y ^ n * w x < 1 := by simpa [inv_mul_cancel₀ hwx.ne'] using mul_lt_mul_of_pos_right a hwx
        exact ((mul_le_of_le_one_right (mul_nonneg (pow_nonneg (w.nonneg _) _) (w.nonneg _)) (A.bound_rim hu u hd)).trans_lt h1).le
      · rw [mul_assoc, map_mul]
        exact mul_le_one₀ (A.bound_rim hu (ht.2 _ m).1 (b.pow_mem hy n)) (w'.nonneg _) (e _ m)
  obtain ⟨t,m,g,_⟩ := samples (A.finite_poles hu x)
  obtain ⟨d,hd,pd,e⟩ := step t (fun _ h => m h)
  have f := A.safe.box.mul_mem (A.rim_le hu hd) hx
  refine ⟨d,hd,pd,(A.mem_rim hu).mpr ⟨f,fun w u => ?_⟩⟩
  by_cases p : 1 < w x
  · obtain ⟨_,mt,k⟩ := g (mem_poles.mpr ⟨u,p⟩)
    exact (cutBall_le k f).mpr (e _ mt)
  focus (rename_i _ri0 _; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 23 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (w (d * x))) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log (w (d * x))) (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (w x)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (w d)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (w d)) (Tropic.fork Mist.kit 7 (fun h ↦ Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Tropic.fork Mist.kit 8 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Real.log (Tropic.Op.mul Mist.kit (w d) (w x)))) fun h ↦ Real.log (Tropic.Op.mul Mist.kit (w d) (w x)))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (w (d * x))) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (w (d * x))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w (d * x))) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 23 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 23); have _d8 := _d1 2 (Real.log (w (d * x))) 23 (Eq.refl (Real.log (w (d * x)))) (Eq.refl 23); have _d9 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d10 := _d1 4 (Real.log (w x)) 23 (Eq.refl (Real.log (w x))) (Eq.refl 23); have _d11 := _d1 5 (Tropic.Op.sub Mist.kit (Real.log (w d)) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (w d)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d12 := _d1 6 (Real.log (w d)) 23 (Eq.refl (Real.log (w d))) (Eq.refl 23); have _d13 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))); have _d14 := _d1 7 (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) 23 _d13 (Eq.refl 23); have _d15 := _d1 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Real.log (Tropic.Op.mul Mist.kit (w d) (w x)))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Real.log (Tropic.Op.mul Mist.kit (w d) (w x))))) (Eq.refl 23); have _d16 := _d1 9 (Real.log (Tropic.Op.mul Mist.kit (w d) (w x))) 23 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit (w d) (w x)))) (Eq.refl 23); have _d17 := Mist.Abs.mul w d x; have _d18 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w (d * x))) (Real.log (Tropic.Step.one Mist.kit))); have _d19 := _d18 true; have _d20 := (Tropic.Op.leSub Mist.kit (w x) (Tropic.Step.one Mist.kit)).mp ((fun h ↦ Classical.byContradiction fun h_1 ↦ h ((Tropic.Op.ltNot Mist.kit (Tropic.Step.one Mist.kit) (w x)).mpr h_1)) ((Iff.refl ¬1 < w x).mp p)); have _d21 := Eq.refl (Tropic.Op.mul Mist.kit (w d) (w x)); have _d22 := Tropic.Step.prod_sign Mist.kit (w d) (w x) (Tropic.Op.mul Mist.kit (w d) (w x)) _d21; have _d23 := (Mist.Abs.basic w d).left; have _d24 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (w (d * x)) (Tropic.Step.one Mist.kit)).mpr h_1)) h; have _d25 := (Tropic.Op.leSub Mist.kit (w d) (Tropic.Step.one Mist.kit)).mp (bound_rim A hu u hd); have _d26 := (fun h h_1 ↦ h ((Mist.Rule.eq_sign (w (d * x)) (Tropic.Op.mul Mist.kit (w d) (w x)) true _d17).mpr h_1)) (Mist.Rule.bridge_pn (w (d * x)) (Tropic.Step.one Mist.kit) false _d24 ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ Mist.Rule.bridge_np (w d) (Tropic.Step.one Mist.kit) true h h_2 h_1) _d25 _d23)); have _d27 := (fun h h_1 h_2 ↦ h_1 (_d22 false true h h_2)) _d23 _d26; have _d28 := (fun h h_1 h_2 ↦ h_1 (_d22 true false h_2 h)) (Mist.Abs.basic w x).left _d26; (fun h h_1 h_2 h_3 h_4 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w (d * x))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 1)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8))))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 1)).swap) (_d3 (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w (d * x))) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))) (_d4 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (w (d * x))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log (w (d * x))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (w (d * x))) (Real.log (Tropic.Step.one Mist.kit))))) ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log (w x)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (w x)) (Real.log (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (w d)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log (w d)) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Tropic.Op.subRow Mist.kit (Real.log (w d)) (Real.log (Tropic.Step.one Mist.kit)))))) ((((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d6 (Real.log (w d)) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Real.log (w x)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Tropic.Pack.spot (Nat.pow 23 7)) _d14 _d13) ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Real.log (Tropic.Op.mul Mist.kit (w d) (w x)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 (Real.log (Tropic.Op.mul Mist.kit (w d) (w x))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Tropic.Pack.spot (Nat.pow 23 7)) _d14 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Real.log (Tropic.Op.mul Mist.kit (w d) (w x)))))) ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap) (Tropic.Lin.req Mist.kit _d0 (Real.log (w (d * x))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Real.log (Tropic.Op.mul Mist.kit (w d) (w x))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 (Mist.Rule.eq_log (w (d * x)) (Tropic.Op.mul Mist.kit (w d) (w x)) _d17))))))) (Tropic.Pack.spot (Nat.pow 23 1)).swap (_d19 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 h)) ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8)))) (_d3 (Tropic.Pack.spot (Nat.pow 23 3)).swap (_d19 (Tropic.Op.sub Mist.kit (Real.log (w x)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 h_1) ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8))) (_d3 (Tropic.Pack.spot (Nat.pow 23 5)).swap (_d19 (Tropic.Op.sub Mist.kit (Real.log (w d)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 h_2) (Tropic.Pack.spot (Nat.pow 23 8)) (_d18 false (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Real.log (Tropic.Op.mul Mist.kit (w d) (w x)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 h_3)))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 1)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8))))).plus ((Tropic.Pack.spot (Nat.pow 23 0)).swap.times 1).swap) 23 (Eq.refl 23) (Eq.refl true)) h_4) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one) (Mist.Rule.bridge_lr (w x) (Tropic.Step.one Mist.kit) false _d20 _d27) (Mist.Rule.bridge_lr (w d) (Tropic.Step.one Mist.kit) false _d25 _d28) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w d)) (Real.log (w x))) (Real.log (Tropic.Op.mul Mist.kit (w d) (w x)))) false (Mist.Rule.log_mul (w d) (w x) (Tropic.Op.mul Mist.kit (w d) (w x)) _d21 (Tropic.Step.prod_nz Mist.kit (w d) (w x) (Tropic.Op.mul Mist.kit (w d) (w x)) _d21 ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (w d) true h_1)) _d28) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (w x) true h_1)) _d27)))) (Mist.Rule.bridge_s (w (d * x)) (Tropic.Step.one Mist.kit) false _d24 ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (w x) (Tropic.Step.one Mist.kit) true h h_2)) _d20 _d27))))

lemma cuts_rim (hu : U ⊆ sky q)
    (live : ∀ w ∈ U, ∃ x ∈ A.rim U, x ≠ 0 ∧ w x < 1) :
    Cuts U A.F (A.rim U) where
  safe := A.safe
  ultra _ h := sky_na (hu h)
  finite x _ := A.finite_poles hu x
  mem := A.mem_rim hu
  field := by
    have b := A.box_rim hu
    exact le_antisymm ((b.frac_le A.safe).mpr (A.rim_le hu))
      (fun _ h => b.mem_frac.mpr
        (A.clear hu h (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) (fun w u _ => live w u)))

lemma cuts_beams (hu : U ⊆ sky q) (h : Cuts U A.F R) :
    Cuts (beams q R) A.F R where
  safe := A.safe
  field := h.field
  ultra _ b := sky_na b.1
  finite x _ := A.finite_poles (U := beams q R) (fun _ b => b.1) x
  mem := ⟨fun g => ⟨h.le g,fun _ b => (mem_disk (sky_na b.1)).mp (b.2 g)⟩,
    fun ⟨f,j⟩ => h.mem.mpr ⟨f,fun _ u => j _ ⟨hu u,h.le_disk u⟩⟩⟩

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Adj -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

lemma mul_pow_mem_adj (hx : x ∈ M) (y : F) (n : ℕ) : x * y ^ n ∈ adj M y :=
  Span.mul_mem hx (mem_hull ⟨n,rfl⟩)

lemma adj_le : adj M x ≤ N ↔ ∀ a ∈ M, ∀ n : ℕ, a * x ^ n ∈ N := by
  rw [adj, mul_hull_le]
  exact ⟨fun h _ g n => h g ⟨n,rfl⟩, fun h => by rintro _ _ g ⟨_,rfl⟩; exact h _ g _⟩

lemma le_adj (M : Span F) (x : F) : M ≤ adj M x := by
  intro a h
  simpa using mul_pow_mem_adj h x 0

lemma adj_mono (h : M ≤ N) (x : F) : adj M x ≤ adj N x := by
  unfold adj
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul M (hull (Set.range fun n ↦ x ^ n)); let _d1 := Weave.s_mul N (hull (Set.range fun n ↦ x ^ n)); (fun h ↦ h_1 (Weave.forward _d0 _d1 h)) (Weave.m_prod _d0 (Weave.s_one F) _d1 M (hull (Set.range fun n ↦ x ^ n)) N (Weave.ident _d0) (Weave.backward M N h) (Weave.m_swap N (hull (Set.range fun n ↦ x ^ n)) _d1 (Weave.ident _d1)))))

lemma adj_induction {p : F → Prop} (zero : p 0)
    (add : ∀ ⦃a b⦄, p a → p b → p (a+b))
    (base : ∀ a ∈ M, ∀ n : ℕ, p (a * x ^ n))
    (hy : y ∈ adj M x) : p y := by
  refine mul_hull_induction zero add ?_ hy
  rintro a _ h ⟨n,rfl⟩
  exact base a h n

lemma adj_eq_mul (M : Span F) (x : F) : adj M x = M * adj 1 x := by
  simp [adj]

lemma adj_mul (M N : Span F) (x : F) : adj M x * adj N x = adj (M * N) x := by
  let H := hull (Set.range fun k : ℕ => x ^ k)
  have b : Box H := by
    refine ⟨Span.one_le.mpr (mem_hull ⟨0,pow_zero _⟩), hull_mul_hull_le.mpr ?_⟩
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact mem_hull ⟨i+j,pow_add ..⟩
  change M * H * (N * H) = M * N * H
  rw [mul_mul_mul_comm]
  focus (rename_i _ri0; exact (let _d0 := Weave.s_mul (Weave.s_mul M N); let _d1 := Weave.s_mul (hull (Set.range fun k ↦ x ^ k)) (hull (Set.range fun k ↦ x ^ k)); let _d2 := _d0 _d1; let _d3 := _d0 (hull (Set.range fun k ↦ x ^ k)); have _d4 := Weave.ident _d2; have _d5 := Weave.ident _d1; have _d6 := Weave.ident _d3; Weave.eqSpan _d2 _d3 (Weave.forward _d2 _d3 (Weave.m_prod' _d2 (Weave.s_one F) _d3 _d1 (Weave.s_mul M N) (hull (Set.range fun k ↦ x ^ k)) _d4 (Weave.m_prod _d1 (Weave.s_one F) (hull (Set.range fun k ↦ x ^ k)) (hull (Set.range fun k ↦ x ^ k)) (hull (Set.range fun k ↦ x ^ k)) (hull (Set.range fun k ↦ x ^ k)) _d5 (Weave.m_refl (hull (Set.range fun k ↦ x ^ k))) b.2) _d6)) (Weave.forward _d3 _d2 (Weave.m_prod _d3 (Weave.s_one F) _d2 (Weave.s_mul M N) (hull (Set.range fun k ↦ x ^ k)) _d3 _d6 (Weave.m_swap (Weave.s_one F) (Weave.s_mul M N) _d3 (Weave.m_pre (Weave.s_one F) (Weave.s_mul M N) _d3 (hull (Set.range fun k ↦ x ^ k)) (Weave.backward (Weave.s_one F) (hull (Set.range fun k ↦ x ^ k)) b.1) (Weave.m_swap (Weave.s_mul M N) (hull (Set.range fun k ↦ x ^ k)) _d3 _d6))) (Weave.m_swap _d3 (hull (Set.range fun k ↦ x ^ k)) _d2 (Weave.m_prod' _d3 (hull (Set.range fun k ↦ x ^ k)) _d2 (hull (Set.range fun k ↦ x ^ k)) (Weave.s_mul M N) _d1 _d6 _d5 _d4))))))

lemma Over.adj (h : Over R M) (x : F) : Over (adj R x) (adj M x) := by
  rw [Over, adj_mul]
  exact adj_mono h _

lemma adj_add (M N : Span F) (x : F) : adj M x + adj N x = adj (M + N) x := by
  simp [adj, add_mul]

lemma Pocket.adj (h : Pocket R M) (x : F) : Pocket (adj R x) (adj M x) :=
  ⟨h.over.adj _, adj_mono h.le _⟩

lemma Box.box_adj (r : Box R) (x : F) : Box (adj R x) :=
  ⟨r.one.trans (le_adj _ _), r.over.adj _⟩

lemma Box.mem_adj (r : Box R) (x : F) : x ∈ adj R x := by
  simpa using mul_pow_mem_adj r.one_mem x 1

lemma Box.adj_le (r : Box R) (s : Box S) :
    adj R x ≤ S ↔ R ≤ S ∧ x ∈ S :=
  ⟨fun h => ⟨(le_adj _ _).trans h, h (r.mem_adj x)⟩,
    fun ⟨_,_⟩ => Silk.adj_le.mpr fun _ _ _ => by focus (rename_i _ri0 _ _ri2 _ri3 _ri4 _ri5 _ri6; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times _ri4 (Weave.pow x _ri6); let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _ri6; (fun h_1 ↦ h (Weave.memForward _d0 S h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri6)) S (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri6))) (atom_mul _ri4 (Weave.pow x _ri6))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri4)) (Weave.s_one F) S R (Weave.memBackward _ri4 R _ri5) (Weave.backward R S _ri2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri6)) S S _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri6)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri6)) _d1 (atom_pow x _ri6))) (Weave.m_diag _d1 S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _ri6) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) S S S (Weave.memBackward x S _ri3) s.2))))))⟩

lemma Over.adj_eq_mul (h : Over R M) (r : Box R) (x : F) : Silk.adj M x = M * Silk.adj R x := by
  unfold Silk.adj
  focus (rename_i _ri0; exact (let _d0 := Weave.s_mul M (hull (Set.range fun n ↦ x ^ n)); let _d1 := Weave.s_mul R (hull (Set.range fun n ↦ x ^ n)); let _d2 := Weave.s_mul M _d1; have _d3 := Weave.ident _d0; have _d4 := Weave.ident _d1; have _d5 := Weave.ident _d2; Weave.eqSpan _d0 _d2 (Weave.forward _d0 _d2 (Weave.m_prod' _d0 (Weave.s_one F) _d2 (hull (Set.range fun n ↦ x ^ n)) M _d1 _d3 (Weave.m_swap (Weave.s_one F) (hull (Set.range fun n ↦ x ^ n)) _d1 (Weave.m_pre (Weave.s_one F) (hull (Set.range fun n ↦ x ^ n)) _d1 R (Weave.backward (Weave.s_one F) R r.1) _d4)) _d5)) (Weave.forward _d2 _d0 (Weave.m_prod _d2 (Weave.s_one F) _d0 M _d1 M _d5 (Weave.m_refl M) (Weave.m_prod _d1 M _d0 R (hull (Set.range fun n ↦ x ^ n)) M _d4 h (Weave.m_swap M (hull (Set.range fun n ↦ x ^ n)) _d0 _d3))))))

open Polynomial

lemma eval_mem_adj {p : F[X]} (h : ∀ i, p.coeff i ∈ M) (x : F) :
    p.eval x ∈ adj M x := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_pow_mem_adj (h i) x i

lemma mem_adj : y ∈ adj M x ↔ ∃ p : F[X], (∀ i, p.coeff i ∈ M) ∧ p.eval x = y := by
  refine ⟨?_, by rintro ⟨p,h,rfl⟩; exact eval_mem_adj h _⟩
  refine adj_induction (p := fun y => ∃ p : F[X], (∀ i, p.coeff i ∈ M) ∧ p.eval x = y)
    ⟨0,by simp⟩ ?_ ?_
  · rintro a b ⟨p,h,rfl⟩ ⟨q,g,rfl⟩
    exact ⟨p+q,fun i => by rw [coeff_add]; exact add_mem (h i) (g i), eval_add⟩
  · intro a ha n
    refine ⟨monomial n a, ?_, eval_monomial ..⟩
    intro i
    by_cases hni : n = i <;> simp [coeff_monomial, hni, ha]

lemma Box.eval₂_mem_adj (r : Box R) (p : Polynomial r.ring) (x : F) :
    p.eval₂ r.ring.subtype x ∈ adj R x := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_pow_mem_adj (p.coeff i).prop x i

lemma Box.mem_adj_iff (r : Box R) :
    y ∈ adj R x ↔ ∃ p : Polynomial r.ring, p.eval₂ r.ring.subtype x = y := by
  refine ⟨?_, by rintro ⟨p,rfl⟩; exact r.eval₂_mem_adj p x⟩
  refine adj_induction
    (p := fun y => ∃ p : Polynomial r.ring, p.eval₂ r.ring.subtype x = y)
    ⟨0,by simp⟩ ?_ ?_
  · rintro a b ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p+q,eval₂_add ..⟩
  · intro a ha n
    exact ⟨monomial n ⟨a,ha⟩, eval₂_monomial ..⟩

lemma Box.noeth_adj (r : Box R) (h : Noeth R R) (x : F) :
    Noeth (adj R x) (adj R x) := by
  have := r.noetherian_ring.mpr h
  let f := (eval₂RingHom r.ring.subtype x).codRestrict (r.box_adj x).ring
    (fun p => r.eval₂_mem_adj p x)
  refine (r.box_adj x).noetherian_ring.mp (isNoetherianRing_of_surjective _ _ f ?_)
  rintro ⟨y,hy⟩
  obtain ⟨p,e⟩ := r.mem_adj_iff.mp hy
  exact ⟨p,Subtype.ext e⟩

lemma FG.adj (h : FG R M) (r : Box R) (x : F) : FG (adj R x) (adj M x) := by
  rw [(h.overF r).adj_eq_mul r x, mul_comm]
  exact h.extend r (r.box_adj x) (le_adj _ _)

lemma Noeth.adj (h : Noeth R M) (r : Box R) (x : F) : Noeth (adj R x) (adj M x) := by
  by_cases ne : M = 0
  · rw [ne, adj_eq_mul 0, zero_mul]
    exact .zero _
  exact (r.noeth_adj (h.ring_of_nonzero r ne) x).of_fg (r.box_adj x) (h.fg.adj r x)

lemma adj_comm (M : Span F) (x y : F) : adj (adj M x) y = adj (adj M y) x := by
  unfold adj
  focus (rename_i _ri0; exact (let _d0 := Weave.s_mul M (hull (Set.range fun n ↦ x ^ n)); let _d1 := Weave.s_mul _d0 (hull (Set.range fun n ↦ y ^ n)); let _d2 := Weave.s_mul M (hull (Set.range fun n ↦ y ^ n)); let _d3 := Weave.s_mul _d2 (hull (Set.range fun n ↦ x ^ n)); have _d4 := Weave.ident _d1; have _d5 := Weave.ident _d3; Weave.eqSpan _d1 _d3 (Weave.forward _d1 _d3 (Weave.m_prod _d1 (Weave.s_one F) _d3 (hull (Set.range fun n ↦ x ^ n)) _d2 (hull (Set.range fun n ↦ x ^ n)) (Weave.rotateProd _d1 _d0 (hull (Set.range fun n ↦ y ^ n)) (hull (Set.range fun n ↦ x ^ n)) M _d4 (Weave.flipProd _d0 M (hull (Set.range fun n ↦ x ^ n)) (Weave.ident _d0))) (Weave.m_refl (hull (Set.range fun n ↦ x ^ n))) _d5)) (Weave.forward _d3 _d1 (Weave.m_prod _d3 (Weave.s_one F) _d1 (hull (Set.range fun n ↦ y ^ n)) _d0 (hull (Set.range fun n ↦ y ^ n)) (Weave.rotateProd _d3 _d2 (hull (Set.range fun n ↦ x ^ n)) (hull (Set.range fun n ↦ y ^ n)) M _d5 (Weave.flipProd _d2 M (hull (Set.range fun n ↦ y ^ n)) (Weave.ident _d2))) (Weave.m_refl (hull (Set.range fun n ↦ y ^ n))) _d4))))

lemma shift_adj (M : Span F) (x : F) : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * adj M x ≤ adj M x := by
  rw [mul_comm, ← Span.le_div, adj_le]
  intro a ha n
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times a (Weave.pow x n); let _d1 := Weave.s_div (adj M x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); have _d3 := Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d4 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d5 := _d4 (n.add 1); let _d6 := Weave.pow x (n.add 1); let _d7 := Weave.times a _d6; let _d8 := _d4 1; let _d9 := _d4 n; (fun h_1 ↦ h (Weave.memForward _d0 _d1 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (_d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n))) (atom_mul a (Weave.pow x n))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))) (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d1 (Weave.m_div (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj M x) _d5 (Weave.ident _d1) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d5 (adj M x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.m_swap _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.m_pre _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.backward _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) _d5 (atom_pow x (n.add 1)))) (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (_d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6))) (atom_mul a _d6))))) (Weave.memBackward _d7 (adj M x) (mul_pow_mem_adj ha x (n + OfNat.ofNat 1)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d5 _d8 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d8 (Weave.eqR _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.powOneEx (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d8 _d5 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d8 _d5 _d9 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d9 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d9 (atom_pow x n))) (Weave.eqR _d5 (Weave.s_mul _d9 _d8) (Weave.powAdd (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n 1))))))))))

lemma adj_le_of_shift (s : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * N ≤ N) (h : M ≤ N) : adj M x ≤ N :=
  adj_le.mpr fun _ _ _ => by focus (rename_i _ri0 _ri1 _ri2 _ri3; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times _ri1 (Weave.pow x _ri3); let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _ri3; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) N; (fun h ↦ h_1 (Weave.memForward _d0 N h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri3)) N (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri3))) (atom_mul _ri1 (Weave.pow x _ri3))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (Weave.s_one F) N M (Weave.memBackward _ri1 M _ri2) (Weave.backward M N h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri3)) N N _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri3)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri3)) _d1 (atom_pow x _ri3))) (Weave.m_diag _d1 N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _ri3) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) N N _d2 (Weave.ident _d2) (Weave.backward _d2 N s)))))))

lemma adj_eq_of_shift (s : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * M ≤ M) : adj M x = M :=
  le_antisymm (adj_le_of_shift s le_rfl) (le_adj _ _)

lemma adj_step (M : Span F) (x : F) : adj M x = M + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * adj M x := by
  refine le_antisymm (adj_le_of_shift ?_ (by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj M x); let _d1 := Weave.s_add M _d0; Weave.forward M _d1 (Weave.backward M _d1 (Weave.addLeft M _d0)))))) ?_ <;>
    (first | focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := _d0 (adj M x); let _d2 := Weave.s_add M _d1; let _d3 := _d0 _d2; have _d4 := Weave.backward _d1; (fun h_1 ↦ h (Weave.forward _d3 _d2 h_1)) (Weave.m_prod' _d3 (Weave.s_one F) _d2 _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj M x) (Weave.ident _d3) (Weave.m_join _d2 (Weave.s_one F) (adj M x) M _d1 (Weave.ident _d2) (Weave.backward M (adj M x) (le_adj M x)) (_d4 (adj M x) (shift_adj M x))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj M x) _d2 _d1 (Weave.ident _d1) (_d4 _d2 (Weave.addRight M _d1)))))) | focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj M x); let _d1 := Weave.s_add M _d0; (fun h_1 ↦ h (Weave.forward _d1 (adj M x) h_1)) (Weave.m_join _d1 (Weave.s_one F) (adj M x) M _d0 (Weave.ident _d1) (Weave.backward M (adj M x) (le_adj M x)) (Weave.backward _d0 (adj M x) (shift_adj M x))))))

lemma adj_laurent (M : Span F) (x : F) :
    adj (adj M x) x⁻¹ = adj M x + adj M x⁻¹ := by
  refine le_antisymm (adj_le_of_shift ?_ (by focus (rename_i _ri0; exact (let _d0 := Weave.s_add (adj M x) (adj M x⁻¹); Weave.forward (adj M x) _d0 (Weave.backward (adj M x) _d0 (Weave.addLeft (adj M x) (adj M x⁻¹))))))) ?_
  · focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); let _d1 := Weave.s_add (adj M x) (adj M x⁻¹); let _d2 := _d0 _d1; let _d3 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d4 := _d3 (adj M x); let _d5 := Weave.s_add M _d4; have _d6 := Weave.backward (adj M x); let _d7 := _d0 (adj M x⁻¹); have _d8 := Weave.m_post (adj M x⁻¹) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 _d7 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (adj M x⁻¹) _d7 (Weave.ident _d7)) (Weave.m_pre _d7 (Weave.s_one F) _d1 (adj M x⁻¹) (Weave.backward _d7 (adj M x⁻¹) (shift_adj M x⁻¹)) (Weave.backward (adj M x⁻¹) _d1 (Weave.addRight (adj M x) (adj M x⁻¹)))); let _d9 := _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); (fun h_1 ↦ h (Weave.forward _d2 _d1 h_1)) (Weave.m_prod _d2 (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (Weave.ident _d2) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x))) (Weave.m_join _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 (adj M x) (adj M x⁻¹) (Weave.ident _d1) (Weave.m_pre (adj M x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 _d5 (_d6 _d5 (Weave.eqL (adj M x) _d5 (adj_step M x))) (Weave.m_join _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 M _d4 (Weave.ident _d5) (Weave.m_pre M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 (adj M x⁻¹) (Weave.backward M (adj M x⁻¹) (le_adj M x⁻¹)) _d8) (Weave.m_prod _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj M x) _d9 (Weave.ident _d4) (Weave.ident _d9) (Weave.m_swap _d9 (adj M x) _d1 (Weave.m_pre _d9 (adj M x) _d1 (Weave.s_one F) (Weave.backward _d9 (Weave.s_one F) (Weave.inv_le x)) (Weave.m_swap (adj M x) (Weave.s_one F) _d1 (_d6 _d1 (Weave.addLeft (adj M x) (adj M x⁻¹))))))))) _d8))))
  · focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (adj M x) (adj M x⁻¹); (fun h_1 ↦ h (Weave.forward _d0 (adj (adj M x) x⁻¹) h_1)) (Weave.m_join _d0 (Weave.s_one F) (adj (adj M x) x⁻¹) (adj M x) (adj M x⁻¹) (Weave.ident _d0) (Weave.backward (adj M x) (adj (adj M x) x⁻¹) (le_adj (adj M x) x⁻¹)) (Weave.backward (adj M x⁻¹) (adj (adj M x) x⁻¹) (adj_mono (le_adj M x) x⁻¹)))))

lemma fg_adj_iff (r : Box R) :
    FG (adj R x) M ↔ ∃ L, FG R L ∧ adj L x = M := by
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨_, FG.hull R s.finite_toSet, ?_⟩
    unfold adj
    rw [mul_assoc, mul_comm (Silk.hull (s : Set F)), ← mul_assoc]
  · rintro ⟨L,g,rfl⟩
    exact g.adj r x

lemma twist_mono (nx : x ≠ 0) (s : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x⁻¹)) * M ≤ M) :
    Monotone fun n : ℕ => (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x ^ n)) * M := monotone_nat_of_le_succ fun _ => by focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) M; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (_ri1.add 1))) M; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d4 := _d3 1; let _d5 := _d3 (_ri1.add 1); let _d6 := _d3 _ri1; have _d7 := Weave.ident _d1; let _d8 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) M; (fun h_1 ↦ h (Weave.forward _d0 _d1 h_1)) (Weave.m_swap (Weave.s_one F) _d0 _d1 (Weave.m_pre (Weave.s_one F) _d0 _d1 _d2 (Weave.backward (Weave.s_one F) _d2 (Weave.inv_ge x fun h ↦ (fun h ↦ nx ((Weave.van_iff x).mp (Weave.memForward x (Weave.s_zero F) h))) (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr h)))) (Weave.m_prod _d2 _d0 _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 (Weave.ident _d2) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 _d1 _d4 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d4 (Weave.eqR _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.powOneEx (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))))) (Weave.m_swap _d0 _d4 _d1 (Weave.m_prod _d0 _d4 _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) M _d5 (Weave.ident _d0) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) _d4 _d5 _d6 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) _d6 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) _d6 (atom_pow x _ri1))) (Weave.eqR _d5 (Weave.s_mul _d6 _d4) (Weave.powAdd (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _ri1 1))) (Weave.m_swap _d5 M _d1 (Weave.m_pre _d5 M _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (_ri1.add 1))) (Weave.backward _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (_ri1.add 1))) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (_ri1.add 1))) _d5 (atom_pow x (_ri1.add 1)))) _d7))))) (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (_ri1.add 1))) _d8 _d7 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) M _d8 (Weave.ident _d8)) (Weave.m_swap _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (_ri1.add 1))) _d1 (Weave.m_pre _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (_ri1.add 1))) _d1 M (Weave.backward _d8 M s) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (_ri1.add 1))) M _d1 _d7))))))))))

lemma adj_iSup (M : Span F) (x : F) :
    adj M x = ⨆ n : ℕ, (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x ^ n)) * M := by
  refine le_antisymm (adj_le.mpr fun _ _ n => ?_) (iSup_le fun n => ?_)
  · exact Span.mem_iSup n (by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times _ri1 (Weave.pow x n); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) M; (fun h_1 ↦ h (Weave.memForward _d0 _d1 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) M (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n))) (atom_mul _ri1 (Weave.pow x n))) (Weave.memBackward _ri1 M _ri2) (Weave.ident _d1)))))
  · focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) M; let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj M x); (fun h_1 ↦ h (Weave.forward _d0 (adj M x) h_1)) (Weave.m_prod _d0 (Weave.s_one F) (adj M x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) M _d1 (Weave.ident _d0) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d1 (atom_pow x n))) (Weave.m_pre M _d1 (adj M x) (adj M x) (Weave.backward M (adj M x) (le_adj M x)) (Weave.m_swap _d1 (adj M x) (adj M x) (Weave.m_diag _d1 (adj M x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj M x) (adj M x) _d2 (Weave.ident _d2) (Weave.backward _d2 (adj M x) (shift_adj M x)))))))))

lemma mem_adj_twist (nx : x ≠ 0) (s : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x⁻¹)) * M ≤ M) :
    y ∈ adj M x ↔ ∃ n : ℕ, y ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x ^ n)) * M := by
  rw [adj_iSup, Span.directed_mem_iSup (twist_mono nx s).directed_le]

lemma mem_adj_inv (nx : x ≠ 0) (s : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * M ≤ M) :
    y ∈ adj M x⁻¹ ↔ ∃ n : ℕ, x ^ n * y ∈ M := by
  rw [mem_adj_twist (inv_ne_zero nx) (by simpa)]
  exact exists_congr fun n => by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (Weave.inv x) n; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) M; let _d2 := Weave.times (Weave.pow x n) y; have _d3 := Iff.intro; let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)); let _d5 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); have _d6 := atom_mul (Weave.pow x n) y; let _d7 := Weave.inv (Weave.pow x n); let _d8 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)); have _d9 := Weave.ident _d1; let _d10 := Weave.minus _d0 _d7; have _d11 := Weave.minus_eq _d0 _d7; have _d12 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)); have _d13 := Weave.memBackward _d10 (Weave.s_zero F) ((Weave.van_iff _d10).mpr ((Weave.eqEl _d0 _d7).mpr (inv_pow x n))); have _d14 := Weave.ident _d8; let _d15 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n; (fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (_d3 h_3 (Weave.imp2 (Weave.s_mem _d2 M) (Weave.s_mem y _d1) (Weave.memForward y _d1 h_1)))) (Weave.imp2 (Weave.s_mem y _d1) (Weave.s_mem _d2 M) (Weave.memForward _d2 M h_2))) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d5 _d6) h_1 (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) M (Weave.m_prod _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) M _d8 _d9 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.triangleZ _d10 _d7 _d0 _d11) (_d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d8 (Weave.s_zero F) _d13 (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d8)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) _d8 _d14)) (Weave.m_swap _d8 M M (Weave.m_pre _d8 M M (Weave.s_one F) (Weave.backward _d8 (Weave.s_one F) (Weave.inv_le (Weave.pow x n))) (Weave.m_swap M (Weave.s_one F) M (Weave.m_refl M)))))))) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d1 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d1 _d8 (Weave.backward (Weave.s_one F) _d8 (Weave.inv_ge (Weave.pow x n) fun h ↦ (fun h ↦ (fun h ↦ (fun h ↦ nx ((Weave.van_iff x).mp (Weave.memForward x (Weave.s_zero F) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_zero F) (Weave.powZeroBack (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n (Weave.forward _d15 (Weave.s_zero F) h)))) (Weave.m_pre _d15 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.backward _d15 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d15 (atom_pow x n))) h)) (Weave.memBackward (Weave.pow x n) (Weave.s_zero F) ((Weave.van_iff (Weave.pow x n)).mpr h)))) (Weave.m_prod _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d14 (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d5 _d6) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) _d1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) _d1 M (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (_d3 (Weave.imp1 (Weave.s_mem y _d1) (Weave.s_mem _d2 M) fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ (fun h_6 ↦ h (_d3 h_6 (Weave.imp2 (Weave.s_mem _d2 M) (Weave.s_mem y _d1) (Weave.memForward y _d1 h_4)))) (Weave.imp2 (Weave.s_mem y _d1) (Weave.s_mem _d2 M) (Weave.memForward _d2 M h_5))) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d5 _d6) h_4 (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) M (Weave.m_prod _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) M _d8 _d9 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.triangleZ _d10 _d7 _d0 _d11) (_d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d8 (Weave.s_zero F) _d13 (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d8)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) _d8 _d14)) (Weave.m_swap _d8 M M (Weave.m_pre _d8 M M (Weave.s_one F) (Weave.backward _d8 (Weave.s_one F) (Weave.inv_le (Weave.pow x n))) (Weave.m_swap M (Weave.s_one F) M (Weave.m_refl M)))))))) (Weave.memBackward y _d1 h_3)) h_2)) (Weave.imp1 (Weave.s_mem _d2 M) (Weave.s_mem y _d1) fun h ↦ h_1 (Weave.memBackward _d2 M h))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) M _d1 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) M _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (Weave.triangleY _d10 _d7 _d0 _d11) _d9 (_d12 M _d1 (Weave.s_zero F) _d13 (Weave.m_zero M _d1)))))))))))

def powSet (x : F) : Set F := Set.range fun n : ℕ => x ^ n

lemma Box.powSet (r : Box R) (nx : x ≠ 0) (hx : x ∈ R) : Denom R (powSet x) where
  box := r
  le := by rintro _ ⟨n,rfl⟩; exact r.pow_mem hx n
  one := ⟨0,pow_zero x⟩
  mul := by rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩; exact ⟨m+n,pow_add ..⟩
  ne := by rintro _ ⟨n,rfl⟩; exact pow_ne_zero n nx

lemma adj_inv_eq_den (nx : x ≠ 0) (s : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * M ≤ M) :
    adj M x⁻¹ = den M (powSet x) := by
  refine le_antisymm (fun y h => ?_) (den_le.mpr ?_)
  · obtain ⟨n,g⟩ := (mem_adj_inv nx s).mp h
    exact mem_den ⟨n,rfl⟩ g
  · rintro _ _ ⟨n,rfl⟩ g
    exact (mem_adj_inv nx s).mpr ⟨n,g⟩

lemma FG.twist (r : Box R) (nx : x ≠ 0) (h : FG R M)
    (n : Over (Silk.adj R x⁻¹) N) (le : M ≤ Silk.adj N x) :
    ∃ d : ℕ, ∀ k ≥ d, M ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x ^ k)) * N := by
  have m := twist_mono (M := N) nx (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) N; (fun h_1 ↦ h (Weave.forward _d0 N h_1)) (Weave.m_prod _d0 (Weave.s_one F) N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) N (Silk.adj R x⁻¹) (Weave.ident _d0) (Weave.memBackward (Weave.inv x) (Silk.adj R x⁻¹) (Box.mem_adj r x⁻¹)) (Weave.m_swap (Silk.adj R x⁻¹) N N n)))))
  rw [adj_iSup] at le
  obtain ⟨d,g⟩ := h.compact r m.directed_le (fun _ => by focus (rename_i _ri0 _ri1; exact (let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) N; have _d1 := Weave.ident _d0; Weave.m_pre R _d0 _d0 (Silk.adj R x⁻¹) (Weave.backward R (Silk.adj R x⁻¹) (le_adj R x⁻¹)) (Weave.m_swap _d0 (Silk.adj R x⁻¹) _d0 (Weave.m_prod' _d0 (Silk.adj R x⁻¹) _d0 N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) N _d1 (Weave.m_swap (Silk.adj R x⁻¹) N N n) _d1))))) le
  exact ⟨d,fun _ w => g.trans (m w)⟩

lemma FG.overlap (r : Box R) (nx : x ≠ 0) (h : FG (Silk.adj R x) M)
    (n : Over (Silk.adj R x⁻¹) N) (le : M ≤ Silk.adj N x) :
    ∃ d : ℕ, ∀ k ≥ d, Silk.adj M x⁻¹ ≤ M + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x ^ k)) * N := by
  obtain ⟨L,g,rfl⟩ := (fg_adj_iff r).mp h
  obtain ⟨d,t⟩ := g.twist r nx n ((le_adj L x).trans le)
  refine ⟨d, fun k w => ?_⟩
  have v := adj_le_of_shift (x := x⁻¹) (h := t k w) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k)) N; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d0; have _d2 := Weave.ident _d0; (fun h_1 ↦ h (Weave.forward _d1 _d0 h_1)) (Weave.m_prod _d1 (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d0 (Silk.adj R x⁻¹) (Weave.ident _d1) (Weave.memBackward (Weave.inv x) (Silk.adj R x⁻¹) (Box.mem_adj r x⁻¹)) (Weave.m_prod' _d0 (Silk.adj R x⁻¹) _d0 N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k)) N _d2 (Weave.m_swap (Silk.adj R x⁻¹) N N n) _d2)))))
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (Silk.adj L x); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k)) N; let _d2 := _d0 _d1; let _d3 := _d0 (Silk.adj L x⁻¹); (fun h_1 ↦ h (Weave.forward (Silk.adj (Silk.adj L x) x⁻¹) _d2 h_1)) (Weave.m_pre (Silk.adj (Silk.adj L x) x⁻¹) (Weave.s_one F) _d2 _d3 (Weave.backward (Silk.adj (Silk.adj L x) x⁻¹) _d3 (Weave.eqL (Silk.adj (Silk.adj L x) x⁻¹) _d3 (adj_laurent L x))) (Weave.m_join _d3 (Weave.s_one F) _d2 (Silk.adj L x) (Silk.adj L x⁻¹) (Weave.ident _d3) (Weave.backward (Silk.adj L x) _d2 (Weave.addLeft (Silk.adj L x) _d1)) (Weave.m_pre (Silk.adj L x⁻¹) (Weave.s_one F) _d2 _d1 (Weave.backward (Silk.adj L x⁻¹) _d1 v) (Weave.backward _d1 _d2 (Weave.addRight (Silk.adj L x) _d1)))))))

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


