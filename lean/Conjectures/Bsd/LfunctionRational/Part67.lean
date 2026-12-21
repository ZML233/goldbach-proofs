import Conjectures.Bsd.LfunctionRational.Part61
import Conjectures.Bsd.LfunctionRational.Part62
import Conjectures.Bsd.LfunctionRational.Part63
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.LfunctionRational.Part66
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Gale -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical
open Zeta Real MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace Hecke
variable {K : Type} [Field K] [NumberField K] (H : Hecke K)
variable [IsTotallyComplex K]
lemma numerator_rises : Rises H.numerator := by
  unfold numerator
  apply (Rises.const _).mul
  split
  · unfold xi
    refine (Rises.const _).add (rises_poly.mul ((Rises.of_bdd ?_).add (Rises.of_bdd ?_)))
    · exact fun _ b ↦ ⟨_, fun s _ h ↦ ray_bound K
        (h.trans (le_max_left _ 2)) (finite _ (by grind))⟩
    · exact fun a _ ↦ ⟨_, fun s h _ ↦ ray_bound K (x := max (1-a) 2)
        (by rw [Complex.sub_re,Complex.one_re]; grind) (finite _ (by grind))⟩
  · refine (Rises.of_bdd ?_).add ((Rises.const _).mul (Rises.of_bdd ?_))
    · intro _ b; obtain ⟨C,h⟩ := H.squall_bound b
      exact ⟨C,fun s _ ↦ h s⟩
    · intro a _; obtain ⟨C,h⟩ := H.squall_bound (1-a)
      exact ⟨C,fun s hs _ ↦ by rw [flip,Complex.norm_conj]; exact h _ (by simp; linarith)⟩

omit [IsTotallyComplex K] in
lemma anchor_denom : Anchor H.denom := by
  unfold denom
  split
  · exact Anchor.of_lower (by norm_num : (0:ℝ) < 1/2) fun s h ↦ by
      have := Complex.re_le_norm (s-1)
      rw [Complex.sub_re,Complex.one_re] at this
      rw [norm_mul]; exact (@Classical.byContradiction (@LE.le Real instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@Norm.norm Complex Complex.instNorm s) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)))))) fun h_1 ↦ have _d0 : ∀ (a b : Cash.Proof.Kind) (x y r : Real), @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a x → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b y → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y r → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (a.add b) r := @Cash.Proof.hadd Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d1 : ∀ (b : Cash.Proof.Kind) (x y r : Real), @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt x → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b y → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y r → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Kind.gt.add b) r := _d0 Cash.Proof.Kind.gt; let _d2 : Real → Real → Real := @Cash.Proof.node Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d3 : Cash.Proof.Q → Real → Real := @Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d4 : Real → Real := _d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)); let _d5 : Real → Nat → Real → Real := @Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d6 : Real := @Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d7 : Real := _d5 (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)))) (nat_lit 1) _d6; let _d8 : Real := _d4 _d7; let _d9 : Real → Real := _d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)); let _d10 : Real → Real := _d5 (@Norm.norm Complex Complex.instNorm s) (nat_lit 1); let _d11 : Real := _d10 _d7; let _d12 : Real := _d9 _d11; let _d13 : Real := _d2 _d8 _d12; let _d14 : Real := _d9 _d7; let _d15 : Real := _d4 _d11; let _d16 : Real := _d2 _d14 _d15; let _d17 : Real := @Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d18 : ∀ (x y r : Real), @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt x → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt y → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y r → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Kind.gt.mul Cash.Proof.Kind.gt) r := @Cash.Proof.hmul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt Cash.Proof.Kind.gt; let _d19 : Real := _d4 _d6; let _d20 : Real → Real := _d2 _d19; let _d21 : Real := _d10 _d6; let _d22 : Real := _d9 _d21; let _d23 : Real := _d20 _d22; let _d24 : Real := _d5 s.re (nat_lit 1) _d6; let _d25 : Real := _d9 _d24; let _d26 : Real := _d20 _d25; have _d27 : ∀ (y r : Real), @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt (@Cash.Proof.node Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))) → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.ge y → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.node Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))) y r → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Kind.gt.add Cash.Proof.Kind.ge) r := _d1 Cash.Proof.Kind.ge _d26; let _d28 : Real := _d4 _d24; let _d29 : Real := _d2 _d28 _d22; let _d30 : Real := _d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d6; let _d31 : Real := _d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 3) (nat_lit 1)) _d6; let _d32 : Real := _d2 _d31 _d25; let _d33 : Real := _d9 _d6; have _d34 : ∀ (a : Cash.Proof.Q), @Eq Bool ((a.n.add (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).ble a.p) true → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) := @Cash.Proof.hpos Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d35 : ∀ (m n r : Real) (a b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) m n r → @Eq Bool (Cash.Proof.okMul a b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a m) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b n) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) c r) := @Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d36 : ∀ (n r : Real) (a b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) n r → @Eq Bool (Cash.Proof.okMul a b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b n) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) c r) := _d35 _d6; have _d37 : ∀ (a b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) → @Eq Bool (Cash.Proof.okMul a b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) c (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) := _d36 _d6 _d6; have _d38 : ∀ (x : Real), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) x x := @Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d39 : @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) := _d38 _d6; @Cash.Proof.hfalse Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d1 Cash.Proof.Kind.gt _d13 _d16 _d17 (_d18 _d23 _d14 _d13 (_d27 _d29 _d23 (_d1 Cash.Proof.Kind.eq _d30 _d32 _d26 (_d18 _d33 _d30 _d30 (_d34 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) (_d34 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool true)) (_d37 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d39 (@Eq.refl Bool true))) (@Cash.Proof.heqMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28) _d19 _d32 (@Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.eq s.re (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28) (@Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) s.re (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28 (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28) (@Eq.trans Real (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) (@Cash.Rules.div_rule Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Cash.Proof.normMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 0)) _d6) _d30 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) (@Cash.Proof.normNat Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (nat_lit 3)) (@Cash.Proof.invConst Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) _d6) _d30 (@Cash.Proof.normNat Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (nat_lit 2)) (_d37 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _d39 (@Eq.refl Bool true))) (_d37 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d39 (@Eq.refl Bool true)))) (@Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re _d25 _d28 (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28)) h) (@Cash.Proof.mulL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28 _d19 _d31 _d25 _d32 (_d37 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 3) (nat_lit 1)) _d39 (@Eq.refl Bool true)) (_d35 _d24 _d6 _d24 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.epsR Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24) (@Eq.refl Bool true)) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d31 _d25))) (@Cash.Proof.right0 Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d31 _d25 _d30 _d19 _d26 (@Cash.Proof.aLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 3) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d19 _d25))) (@Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.ge s.re (@Norm.norm Complex Complex.instNorm s) _d29 (@Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm s) s.re _d22 _d28 _d29 (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm s)) (@Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re _d25 _d28 (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) (@Cash.Proof.ajs Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d22 _d28)) (Complex.re_le_norm s)) (@Cash.Proof.right0 Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d28 _d22 _d26 _d19 _d23 (@Cash.Proof.left1 Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d19 _d25 _d28 _d17 _d19 (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.azr Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d19)) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d19 _d22))) (_d27 (_d2 (_d2 _d33 _d28) _d14) _d14 (_d1 Cash.Proof.Kind.eq _d30 _d32 _d26 (_d18 _d33 _d30 _d30 (_d34 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) (_d34 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool true)) (_d37 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d39 (@Eq.refl Bool true))) (@Cash.Proof.heqMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28) _d19 _d32 (@Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.eq s.re (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28) (@Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) s.re (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28 (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28) (@Eq.trans Real (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) (@Cash.Rules.div_rule Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Cash.Proof.normMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 0)) _d6) _d30 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) (@Cash.Proof.normNat Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (nat_lit 3)) (@Cash.Proof.invConst Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) _d6) _d30 (@Cash.Proof.normNat Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (nat_lit 2)) (_d37 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _d39 (@Eq.refl Bool true))) (_d37 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d39 (@Eq.refl Bool true)))) (@Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re _d25 _d28 (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28)) h) (@Cash.Proof.mulL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28 _d19 _d31 _d25 _d32 (_d37 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 3) (nat_lit 1)) _d39 (@Eq.refl Bool true)) (_d35 _d24 _d6 _d24 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.epsR Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24) (@Eq.refl Bool true)) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d31 _d25))) (@Cash.Proof.right0 Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d31 _d25 _d30 _d19 _d26 (@Cash.Proof.aLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 3) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d19 _d25))) (@Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.ge (@HSub.hSub Real Real Real (@instHSub Real instSub) s.re (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne))) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)))) (_d2 (_d2 _d33 _d28) _d14) (@Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real instSub) s.re (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne))) _d14 (_d2 _d33 _d28) (_d2 (_d2 _d33 _d28) _d14) (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))))) (@Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@HSub.hSub Real Real Real (@instHSub Real instSub) s.re (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne))) _d26 (_d2 _d33 _d28) (@Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) _d25 _d19 _d26 (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re) (@Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) _d33 _d19 (@Cash.Proof.normOne Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) (@Cash.Proof.ajs Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d25 _d19)) (@Cash.Proof.both Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d19 _d25 _d33 _d28 _d17 _d17 _d17 (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d6 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d17))) (@Cash.Proof.ajs Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d14 (_d2 _d33 _d28))) this) (@Cash.Proof.right0 Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d2 _d33 _d28) _d14 _d26 _d17 _d14 (@Cash.Proof.both Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d19 _d25 _d33 _d28 _d17 _d17 _d17 (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d6 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d17)) (@Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d14))) (@Cash.Proof.mulL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d19 _d22 _d14 _d8 _d12 _d13 (_d36 _d7 _d7 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (_d38 _d7) (@Eq.refl Bool true)) (_d35 _d21 _d7 _d11 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.preL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm s) _d6 _d7 _d7 (nat_lit 1) (_d38 _d7)) (@Eq.refl Bool true)) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8 _d12))) (_d0 Cash.Proof.Kind.ge Cash.Proof.Kind.gt (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6) _d14) (_d2 _d30 _d15) _d16 (_d0 Cash.Proof.Kind.eq Cash.Proof.Kind.ge _d32 (_d2 (_d2 _d33 _d28) _d14) (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6) _d14) (@Cash.Proof.heqMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28) _d19 _d32 (@Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.eq s.re (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28) (@Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) s.re (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28 (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28) (@Eq.trans Real (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) (@Cash.Rules.div_rule Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Cash.Proof.normMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 0)) _d6) _d30 (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) (@Cash.Proof.normNat Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (nat_lit 3)) (@Cash.Proof.invConst Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) _d6) _d30 (@Cash.Proof.normNat Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (nat_lit 2)) (_d37 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _d39 (@Eq.refl Bool true))) (_d37 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d39 (@Eq.refl Bool true)))) (@Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re _d25 _d28 (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28)) h) (@Cash.Proof.mulL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) _d6) _d28 _d19 _d31 _d25 _d32 (_d37 (Cash.Proof.Q.mk (nat_lit 3) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 3) (nat_lit 1)) _d39 (@Eq.refl Bool true)) (_d35 _d24 _d6 _d24 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.epsR Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24) (@Eq.refl Bool true)) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d31 _d25))) (@Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.ge (@HSub.hSub Real Real Real (@instHSub Real instSub) s.re (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne))) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)))) (_d2 (_d2 _d33 _d28) _d14) (@Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real instSub) s.re (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne))) _d14 (_d2 _d33 _d28) (_d2 (_d2 _d33 _d28) _d14) (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))))) (@Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@HSub.hSub Real Real Real (@instHSub Real instSub) s.re (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne))) _d26 (_d2 _d33 _d28) (@Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) _d25 _d19 _d26 (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s.re) (@Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) _d33 _d19 (@Cash.Proof.normOne Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) (@Cash.Proof.ajs Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d25 _d19)) (@Cash.Proof.both Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d19 _d25 _d33 _d28 _d17 _d17 _d17 (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d6 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d17))) (@Cash.Proof.ajs Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d14 (_d2 _d33 _d28))) this) (@Cash.Proof.right0 Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d2 _d33 _d28) _d14 _d32 (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6) (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6) _d14) (@Cash.Proof.both Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d31 _d25 _d33 _d28 (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6) _d17 (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6) (@Cash.Proof.aLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d6 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 3) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool true)) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.azr Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6))) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6) _d14))) (@Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt (@HMul.hMul Real Real Real (@instHMul Real instMul) (@Norm.norm Complex Complex.instNorm s) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d2 _d30 _d15) (@Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@Norm.norm Complex Complex.instNorm s) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))))) _d30 _d15 (_d2 _d30 _d15) (@Eq.trans Real (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) _d30 (@Cash.Rules.div_rule Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Cash.Proof.normMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) _d33 _d30 _d30 (@Cash.Proof.normOne Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.invConst Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) _d6) _d30 (@Cash.Proof.normNat Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (nat_lit 2)) (_d37 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _d39 (@Eq.refl Bool true))) (_d37 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d39 (@Eq.refl Bool true)))) (@Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@Norm.norm Complex Complex.instNorm s) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))))) _d12 _d15 (@Cash.Proof.normMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm s) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)))) _d22 _d14 _d12 (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm s)) (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))))) (_d35 _d21 _d7 _d11 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.preL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Norm.norm Complex Complex.instNorm s) _d6 _d7 _d7 (nat_lit 1) (_d38 _d7)) (@Eq.refl Bool true))) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d11 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d30 _d15)) (@Cash.Proof.negLE Real linearOrder (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@Norm.norm Complex Complex.instNorm s) (@Norm.norm Complex Complex.instNorm (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) s (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))))) h_1)) (@Cash.Proof.right0 Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d30 _d15 (_d2 (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6) _d14) _d14 _d16 (@Cash.Proof.left0 Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d6) _d14 _d30 _d17 _d14 (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d6 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool true)) (@Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d14)) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d14 _d15))) (@Cash.Proof.both Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8 _d12 _d14 _d15 _d17 _d17 _d17 (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d7 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d11 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d17))))
  · exact Anchor.one

lemma mirror : Mirror H.echo (slots K) H.cond H.root := by
  refine ⟨H.numerator, H.denom, H.cond_pos, H.numerator_diff, H.denom_diff, H.numerator_rises,
    ?_, ?_, H.anchor_denom, H.numerator_eq, ?_, ?_⟩
  · unfold denom
    split
    · exact rises_poly
    · exact Rises.const _
  · obtain ⟨B,h⟩ := (anchor_completed H.echo (slots K) H.cond).mul H.anchor_denom
    exact ⟨B,fun s hs ↦ by rw [H.numerator_eq s (by linarith)]; exact h s hs⟩
  · intro s hs
    have h (z : ℂ) (hz : z.re ≤ 1) : s ≠ z := fun e ↦ (hz.trans_lt hs).ne (by rw [e])
    unfold denom
    split
    · exact mul_ne_zero (h 0 (by simp)) (sub_ne_zero.mpr (h 1 (by simp)))
    · exact one_ne_zero
  · intro s
    have : flip H.denom s = H.denom s := by
      unfold flip denom; split <;> simp; ring
    rw [this,numerator_flip]

theorem entire : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f (-1) = 0 ∧
    ∀ s : ℂ, 1 < s.re → f s = H.echo.L s * (if H = 0 then s-1 else 1) := by
  obtain ⟨d, hd⟩ : ∃ d, slots K = d + 1 := Nat.exists_eq_succ_of_ne_zero (slots_pos K).ne'
  let r := -Real.log (2*π)
  refine ⟨fun s ↦ H.numerator s * (scale H.cond s)⁻¹ * (diskGamma s)⁻¹ ^ d *
    (diskGamma (s+1))⁻¹ * wave r 1 * (if H = 0 then 1 else s), ?_, ?_, ?_⟩
  · exact ((((H.numerator_diff.mul ((diff_scale _).inv (scale_ne _))).mul
      (diff_diskGamma_inv.pow _)).mul (diff_diskGamma_inv.comp (by fun_prop))).mul_const _).mul
      (show Differentiable ℂ (fun s : ℂ ↦ if H = 0 then 1 else s) from by split <;> fun_prop)
  · simp [diskGamma]
  · intro s h
    have ne : s ≠ 0 := by rintro rfl; norm_num at h
    have g : diskGamma (s+1) = diskGamma s * s * wave r 1 := by
      unfold diskGamma r Seed.wave
      rw [Complex.Gamma_add_one _ ne, add_mul, Complex.exp_add]
      ring
    beta_reduce
    rw [H.numerator_eq s h, lambda, completed, zpow_natCast, hd, pow_succ, g, inv_pow]
    unfold denom
    have := scale_ne H.cond s
    have := diskGamma_ne (s := s) (by linarith)
    have := wave_ne r 1
    split <;> field_simp
end Hecke
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Bright -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open DirSeries
open scoped ComplexOrder



private def Clears (E : Echo) (P : Prop) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f (-1) = 0 ∧
    ∀ s : ℂ, 1 < s.re → f s = E.L s * (if P then s-1 else 1)

private lemma shines (E : Echo) (hn : ∀ q, 0 ≤ E q)
    {f : ℂ → ℂ} (d : Differentiable ℂ f) (z : f (-1) = 0)
    (h : ∀ s : ℂ, 1 < s.re → f s = E.L s * (s-1)) : f 1 ≠ 0 := by
  intro ne
  have dd : Differentiable ℂ (dslope f 1) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      d.differentiableOn)
  have p : 0 < dslope f 1 ((-1:ℝ):ℂ) := LSeries.positive_of_differentiable_of_eqOn
    (a := E.coeff) (E.coeff_nn hn) (by simp) dd (x := 1)
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun _ hs ↦ (E.lSeries hs).summable))
    (fun s (hs : 1 < s.re) ↦ by
      have ns : s ≠ 1 := by rintro rfl; simp at hs
      rw [dslope_of_ne _ ns, slope_def_field, h s hs, ne, sub_zero,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr ns)]
      exact (E.lSeries hs).tsum_eq.symm)
    (-1)
  push_cast at p
  rw [dslope_of_ne _ (by norm_num),slope_def_field,z,ne] at p
  simp at p

private lemma bright_load {I : Type*} [Fintype I] [Zero I]
    (F : I → Echo) (pos : ∀ q, 0 ≤ (∑ i, F i) q)
    (h : ∀ i, Clears (F i) (i = 0)) (i : I) :
    (F i).Load (if i = 0 then 1 else 0) := by
  choose g d z e using h
  have n : (∏ j, g j 1) ≠ 0 := shines _ pos (f := fun s ↦ ∏ j, g j s) (by fun_prop)
    (Finset.prod_eq_zero (Finset.mem_univ 0) (z 0)) (fun s hs ↦ by
      simp_rw [fun j ↦ e j s hs]
      rw [Echo.L_sum _ _ hs, Finset.prod_mul_distrib]; simp)
  exact load_entire _ _ (d i)
    (fun eq ↦ n (Finset.prod_eq_zero (Finset.mem_univ _) eq)) (e i)

private lemma Clears.erase {E : Echo} {P : Prop} (h : Clears E P) (a : Leaf) :
    Clears (E - a.echo) P :=
  let ⟨f,d,z,e⟩ := h
  ⟨_,d.mul a.diff_pol,by simp [z],fun s hs ↦ by
    simp only [Pi.mul_apply, e s hs, Echo.L_sub _ _ hs, a.L_eq (one_pos.trans hs),
      div_inv_eq_mul, mul_right_comm (E.L _) _ (a.pol _)]⟩

open Paint

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {t : Finset (V K)}

private lemma hecke_clears (H : Hecke K) (s : H.F.bad ⊆ t) :
    Clears (echo t H.χ) (H = 0) := by
  rw [← Finset.union_eq_left.mpr s]
  clear s
  induction t using Finset.induction with
  | empty => rw [Finset.empty_union]; exact H.entire
  | insert _ _ _ ih => rw [Finset.insert_union,echo_insert]; exact ih.erase _

variable {A : Type*} [AddCommGroup A] {q : D K →+ A}

private lemma clears_tone (h : IsSmoothQuot t q) (χ : A →+ Phase) :
    Clears (echo t (χ.comp q)) (χ = 0) := by
  by_cases n : χ = 0
  · subst χ
    simpa using hecke_clears (0 : Hecke K) (t := t) (by simp)
  obtain ⟨F,s,r,p,c⟩ := (h.smooth.post χ).primary
  let H : Hecke K := ⟨F,r,p⟩
  have nh : H ≠ 0 := by
    intro e
    refine n (AddMonoidHom.ext fun a ↦ ?_)
    obtain ⟨J,away,rfl⟩ := h.onto a
    change χ.comp q J = 0
    rw [← c J away, show r = H.χ from rfl, e]
    rfl
  rw [← echo_congr t H.χ _ (fun v hv ↦ c _ (Away.atom hv))]
  simpa [n,nh] using hecke_clears H s

theorem IsSmoothQuot.tone_load (h : IsSmoothQuot t q) (χ : A →+ Phase) :
    (echo t (χ.comp q)).Load (if χ = 0 then 1 else 0) := by
  have := h.finite
  let := Fintype.ofFinite (A →+ Phase)
  refine bright_load _ ?_ (clears_tone h) χ
  intro pp
  simp_rw [Echo.sum_apply,echo_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  by_cases hv : v ∈ t
  · simp [leaf_zero _ _ hv]
  simp_rw [leaf_apply, val_atom, ite_eq_right hv, AddMonoidHom.comp_apply,
    ← glow_nsmul, ← map_nsmul]
  split
  · rw [← Finset.mul_sum, tone_sum]
    split <;> positivity
  · simp
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Density -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Filter

variable {K : Type} [Field K] [NumberField K]

lemma V.p_cofinite : Tendsto (V.p (K := K)) cofinite cofinite := by
  intro s hs
  exact ((mem_cofinite.mp hs).biUnion (fun p _ ↦ (above K p).finite_toSet)).subset
    (fun v hv ↦ Set.mem_iUnion₂.mpr ⟨v.p,hv,mem_above.mpr rfl⟩)

lemma V.above_cofinite {P : V K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p in cofinite, ∀ v : V K, v.p = p → P v :=
  (h.image V.p).subset (fun _ hp ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hp
    obtain ⟨v,e,n⟩ := hp
    exact ⟨v,n,e⟩)

lemma fresh {α : Type*} (t : Finset α) : ∀ᶠ a in cofinite, a ∉ t :=
  t.finite_toSet.subset (fun _ h ↦ not_not.mp h)

def rows (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :=
  (above K p).filter fun v ↦ v.f = 1

@[simp] lemma mem_rows {p : Nat.Primes} {v : V K} :
    v ∈ rows K p ↔ v.p = p ∧ v.f = 1 := by simp [rows]

def Density (P : V K → Prop) (x : ℝ) :=
  Score (fun p ↦ ∑ v ∈ rows K p, if P v then 1 else 0) x

variable {P Q R : V K → Prop} {x y z : ℝ}

lemma Density.congr (a : Density P x) (e : ∀ᶠ v in cofinite, P v ↔ Q v) :
    Density Q x :=
  Score.congr a ((V.above_cofinite e).mono fun p h ↦ Finset.sum_congr rfl
    (fun v hv ↦ by simp only [h v (mem_rows.mp hv).1]))

lemma Density.le (a : Density P x) (b : Density Q y)
    (h : ∀ᶠ v in cofinite, v.f = 1 → P v → Q v) : x ≤ y :=
  Score.le a b ((V.above_cofinite h).mono fun p hp ↦ by
    simp only [Complex.re_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    obtain ⟨e,f⟩ := mem_rows.mp hv
    specialize hp v e f
    split_ifs <;> simp; grind)

lemma Density.freq (a : Density P x) (pos : 0 < x) :
    ∃ᶠ v in cofinite, v.f = 1 ∧ P v := by
  refine fun h ↦ Score.freq a pos ((V.above_cofinite h).mono fun p hp nz ↦ nz ?_)
  exact Finset.sum_eq_zero fun v hv ↦ ite_eq_right (fun pv ↦ hp v
    (mem_rows.mp hv).1 ⟨(mem_rows.mp hv).2,pv⟩)

lemma Density.inter (a : Density P x) (b : Density Q y) (c : Density R z)
    (hp : ∀ᶠ v in cofinite, P v → R v) (hq : ∀ᶠ v in cofinite, Q v → R v)
    (lt : z < x+y) : ∃ᶠ v in cofinite, v.f = 1 ∧ P v ∧ Q v := by
  intro nh
  exact lt.not_ge ((Score.add a b).le c
    ((V.above_cofinite (hp.and (hq.and nh))).mono fun p h ↦ by
      rw [← Finset.sum_add_distrib,Complex.re_sum,Complex.re_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      obtain ⟨e,f⟩ := mem_rows.mp hv
      specialize h v e
      split_ifs <;> simp <;> grind))

variable {t : Finset (V K)} {A : Type*} [AddCommGroup A] {q : D K →+ A}
variable [IsTotallyComplex K]

lemma IsSmoothQuot.score (h : IsSmoothQuot t q) (χ : A →+ Phase) :
    Score (fun p ↦ ∑ v ∈ rows K p, glow (χ (q v.atom))) (if χ = 0 then 1 else 0) := by
  refine ⟨_, h.tone_load χ, ?_⟩
  filter_upwards [V.above_cofinite (fresh t)] with p hp
  rw [Paint.echo_apply, rows, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have e : p = v.p := (mem_above.mp hv).symm
  subst p
  simp [Paint.leaf_apply, Paint.val_atom, DirSeries.PP.p, DirSeries.PP.k, hp v rfl]
  by_cases hf : v.f = 1 <;> simp [hf]

lemma IsSmoothQuot.density (h : IsSmoothQuot t q) (a : A) :
    Density (fun v ↦ q v.atom = a) (Nat.card A : ℝ)⁻¹ := by
  have := h.finite
  let := Fintype.ofFinite (A →+ Phase)
  have sc := Score.sum Finset.univ (fun χ _ ↦ (h.score χ).mul (glow (χ (-a))))
  simp only [mul_ite,mul_one,mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, AddMonoidHom.zero_apply, glow_zero] at sc
  have wt := sc.mul (Nat.card A : ℂ)⁻¹
  rw [mul_one] at wt
  rw [Density, Complex.ofReal_inv, Complex.ofReal_natCast]
  refine wt.congr (Eventually.of_forall fun p ↦ ?_)
  simp_rw [Finset.mul_sum, ← glow_add, ← map_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.mul_sum, tone_sum, neg_add_eq_zero]
  have ne : (Nat.card A : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  by_cases e : q v.atom = a
  · simp [e, ne]
  · simp [e, Ne.symm e]

lemma IsSmoothQuot.find (h : IsSmoothQuot t q) (a : A) :
    ∃ᶠ v : V K in cofinite, v.f = 1 ∧ q v.atom = a :=
  have := h.finite
  (h.density a).freq (inv_pos.mpr (by exact_mod_cast Nat.card_pos))

lemma density_all : Density (fun _ : V K ↦ True) 1 := by
  have h : IsSmoothQuot ∅ (0 : D K →+ Unit) :=
    ⟨⟨0,fun _ _ ↦ rfl⟩,fun _ ↦ ⟨0,Away.zero _,rfl⟩⟩
  simpa using h.density ()

lemma Smooth.density (h : Smooth t q) {J : D K} (hj : Away t J) :
    ∃ x : ℝ, 0 < x ∧ Density (fun v ↦ q v.atom = q J) x := by
  have := h.toImage_quot.finite
  refine ⟨_,inv_pos.mpr (by exact_mod_cast Nat.card_pos),
    (h.toImage_quot.density (toImage t q J)).congr ?_⟩
  filter_upwards [fresh t] with v hv
  rw [Subtype.ext_iff,(Away.atom hv).toImage_val,hj.toImage_val]

lemma Smooth.find (h : Smooth t q) {J : D K} (hj : Away t J) :
    ∃ᶠ v : V K in cofinite, v.f = 1 ∧ q v.atom = q J :=
  let ⟨_,p,d⟩ := h.density hj
  d.freq p

variable {B : Type*} [AddCommGroup B] {r : D K →+ B}

omit [IsTotallyComplex K] in
lemma Smooth.prod (h : Smooth t q) (g : Smooth t r) : Smooth t (q.prod r) :=
  let ⟨n,u⟩ := h; let ⟨m,v⟩ := g
  ⟨max n m,fun x hx ↦ Prod.ext (u x (hx.mono (deep_mono le_rfl (le_max_left ..))))
    (v x (hx.mono (deep_mono le_rfl (le_max_right ..))))⟩


lemma IsSmoothQuot.meet (h : IsSmoothQuot t q)
    (p : Density P x) (e : ∀ᶠ v in cofinite, P v → q v.atom = 0)
    (le : (Nat.card A : ℝ)⁻¹ ≤ x)
    (g : Smooth t r) {J : D K} (hj : Away t J) (hz : q J = 0) :
    ∃ᶠ v : V K in cofinite, v.f = 1 ∧ P v ∧ r v.atom = r J := by
  obtain ⟨z,pos,d⟩ := (h.smooth.prod g).density hj
  exact (p.inter d (h.density 0) e
    (Eventually.of_forall fun _ he ↦ (congrArg Prod.fst he).trans hz)
    (by linarith)).mono (fun _ ⟨f,a,b⟩ ↦ ⟨f,a,congrArg Prod.snd b⟩)
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Palette -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter Topology

namespace Hum
variable {K : Type} [Field K] [NumberField K] (χ : Hum K)

lemma tint_mem (J) : χ.tint J ∈ χ.tones := by
  induction J using D.induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | neg _ a => rw [map_neg]; exact neg_mem a
  | atom v => rw [atom]; exact ping_tone χ v

def palette : D K →+ χ.tones :=
  χ.tint.codRestrict _ χ.tint_mem

lemma palette_val (J) : (χ.palette J).val = χ.tint J := rfl

end Hum


class Ells : Prop where
  law {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    {χ : Hum K} {S : Finset Nat.Primes} (nonempty : S.Nonempty) (h : χ.On S) :
    IsSmoothQuot (overP K S) χ.palette



class Scout : Prop where
  score {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (π : GQ →* G) (lc : IsLocallyConstant π) (surj : Function.Surjective π)
    (g : G) (dark : ∀ x : G, x⁻¹ * π conjInf * x ∉ Subgroup.zpowers g) :
    Score (fun p ↦ ∑ x : G, if x⁻¹ * π (fr p) * x = g then 1 else 0) 1

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Amplifier -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter Topology

lemma replica {G A B : Type*} [Group G] [Group A] [Group B]
    (f : G →* A) (g : G →* B) (sf : Function.Surjective f) (sg : Function.Surjective g)
    (h : ∀ x, f x = 1 ↔ g x = 1) :
    ∃ e : A ≃* B, ∀ x, e (f x) = g x := by
  have k (x y) : f x = f y ↔ g x = g y := by simpa [div_eq_one] using h (x/y)
  choose i hi using fun a ↦ sf a
  let r := g ∘ i
  have rf (x) : r (f x) = g x := (k ..).mp (hi _)
  have bij : Function.Bijective r :=
    ⟨fun _ _ e ↦ by simpa only [hi] using (k ..).mpr e, fun b ↦ by
      obtain ⟨x,rfl⟩ := sg b; exact ⟨_,rf x⟩⟩
  refine ⟨{ Equiv.ofBijective r bij with
    map_mul' := ?_
  }, rf⟩
  change ∀ a b, r _ = r a * r b
  intro a b
  obtain ⟨x,rfl⟩ := sf a
  obtain ⟨y,rfl⟩ := sf b
  rw [← map_mul,rf,rf,rf,map_mul]

lemma cyclic_of_phase {G : Type*} [Group G] {Q : Subgroup G} [Finite Q]
    {T : AddSubgroup Phase} (e : Q ≃* Multiplicative T) :
    Nat.card Q = Nat.card T ∧ ∃ τ, Subgroup.zpowers τ = Q := by
  have eqv := e.toEquiv.trans Multiplicative.toAdd
  let n := Nat.card T
  have : Finite T := Finite.of_equiv _ eqv
  have hn : 0 < n := Nat.card_pos
  obtain ⟨t,ht⟩ := e.surjective (Multiplicative.ofAdd ⟨twine n,
    (phase_iff T).mpr (by rw [show Nat.card T = addOrderOf (twine n) from
      (twine_order hn).symm]; exact addOrderOf_nsmul_eq_zero _)⟩)
  refine ⟨Nat.card_congr eqv, t.val, le_antisymm
    (Subgroup.zpowers_le.mpr t.prop) (fun g hg ↦ ?_)⟩
  obtain ⟨k,hk⟩ := twine_multiple hn ((phase_iff T).mp (e ⟨g,hg⟩).toAdd.prop)
  have eq : (⟨g,hg⟩ : Q) = t ^ k := e.injective (by
    rw [map_pow,ht]
    exact Multiplicative.toAdd.injective (Subtype.ext hk))
  exact ⟨k, by dsimp only; rw [zpow_natCast]; exact congrArg Subtype.val eq.symm⟩

namespace Hum
variable {K L : Type} [Field K] [NumberField K] (χ : Hum K)
  [Field L] [NumberField L]

def pitch (a : Emb K) : a.den →* Multiplicative χ.tones where
  toFun g := .ofAdd ⟨_,χ.tone g.prop⟩
  map_one' := Multiplicative.toAdd.injective (Subtype.ext (χ.one a))
  map_mul' g h := Multiplicative.toAdd.injective (Subtype.ext (χ.mul g.prop h.prop))

lemma pitch_surj (a : Emb K) : Function.Surjective (χ.pitch a) := fun x ↦
  let ⟨g,hg,e⟩ := χ.hits a x.toAdd
  ⟨⟨g,hg⟩, Multiplicative.toAdd.injective (Subtype.ext e)⟩


structure Amplifies (i : K →+* L) (Q : Subgroup (Deck L)) : Prop where
  cover : Cover i Q
  iso : Nonempty (Q ≃* Multiplicative χ.tones)
  den (c : Emb L) : c.den = χ.hush (c.comp i)

lemma amplify :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : K →+* L)
      (Q : Subgroup (Deck L)), χ.Amplifies i Q := by
  obtain ⟨a⟩ : Nonempty (Emb K) := inferInstance
  obtain ⟨L,f,n,b,e⟩ := Emb.nest _ (χ.hush_open a)
  obtain ⟨π,s⟩ := b.sender a.den.subtype (fun g ↦ b.sends_exists g.val (by
    rw [e]
    intro z hz
    apply (χ.hush_smul ..).mp
    rwa [show g.val • a = a from g.prop]))
  obtain ⟨i,ei,h⟩ := a.cover b (by rw [e]; exact fun _ h ↦ h.1) π s
  refine ⟨L, f, n, i, _, h, ?_, fun c ↦ ?_⟩
  · obtain ⟨u,_⟩ := replica π.rangeRestrict (χ.pitch a)
      π.rangeRestrict_surjective (χ.pitch_surj a) (fun g ↦ by
        rw [Subtype.ext_iff]
        change π g = 1 ↔ _
        rw [(s g).ker,e,← Multiplicative.toAdd.injective.eq_iff, Subtype.ext_iff]
        exact and_iff_right g.prop)
    exact ⟨u⟩
  · obtain ⟨t,rfl⟩ := b.trans c
    ext z
    rw [b.den_smul,e,Emb.smul_comp,ei,χ.hush_smul]

instance tones_finite : Finite χ.tones :=
  let ⟨_,_,_,_,_,h⟩ := χ.amplify
  Finite.of_equiv _ (h.iso.some.toEquiv.trans Multiplicative.toAdd)

lemma order_pos : 0 < χ.order := Nat.card_pos

lemma tones_iff {x : Phase} : x ∈ χ.tones ↔ χ.order • x = 0 := phase_iff _

lemma tones_knots : χ.tones = knots χ.order := by ext; rw [tones_iff,knots_iff χ.order_pos]

namespace Amplifies
variable {χ} {i : K →+* L} {Q : Subgroup (Deck L)} (h : χ.Amplifies i Q)
include h

section
omit [NumberField K]
lemma card : Nat.card Q = χ.order := (cyclic_of_phase h.iso.some).1

lemma cyclic : ∃ τ, Subgroup.zpowers τ = Q := (cyclic_of_phase h.iso.some).2

lemma glass {p} (g : χ.Pure p) : Glassy L p := fun t ht c ↦ by
  change _ ∈ c.den
  rw [h.den]
  exact g t ht _

end

lemma split (v : V K) (g : χ.Pure v.p) :
    Split i v ↔ χ.ping v = 0 := by
  obtain ⟨a,e⟩ := send (v := v) rfl
  obtain ⟨b,rfl⟩ := a.extend i
  have t := h.cover.split_post (h.glass g) b
  rw [e] at t
  rw [t,χ.ping_eq g.glass _ e]
  change _ ∈ b.den ↔ _
  rw [h.den]
  refine and_iff_right ?_
  change _ • b.comp i = b.comp i
  simpa only [e] using g.glass.fixes (b.comp i)

end Amplifies
end Hum
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Etch -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



variable {K : Type} [Field K] [NumberField K]

def enter : Blank K →+ Scroll K :=
  (stamps K).subtype.prodMap (AddMonoidHom.id _)

lemma enter_sync : clean.Sync scrolls (enter (K := K)) := fun _ _ ↦ rfl

lemma enter_split :
    ∃ f : Scroll K →+ Blank K, ∃ d : ℕ, 0 < d ∧ ∀ b, f (enter b) = d • b := by
  let d := Nat.card (0 : D K).Ray
  have := (0 : D K).ray_finite le_rfl
  have atom (v : V K) : ∃ x : Token K, divAdd x = d • v.atom := by
    obtain ⟨x,_,e⟩ := (D.ray_zero (F := 0) (I := d • v.atom) (by simp [Away])).mp
      (by rw [map_nsmul]; exact card_nsmul_eq_zero')
    exact ⟨.ofMul x,e⟩
  choose x hx using atom
  let r := (Finsupp.linearCombination ℤ x).toAddMonoidHom
  have hr (J : D K) : divAdd (r J) = d • J := by
    induction J using D.induction with
    | zero => simp
    | add _ _ i j => rw [map_add,map_add,i,j,smul_add]
    | neg _ i => rw [map_neg,map_neg,i,smul_neg]
    | atom v => simpa [r,V.atom] using hx v
  let t : Scroll K →+ Blank K :=
    ((d • AddMonoidHom.id _ - r.comp divAdd).codRestrict (stamps K)
      (fun x ↦ show divAdd (d • x - r (divAdd x)) = 0 by rw [map_sub,map_nsmul,hr,sub_self])).prodMap
      (d • AddMonoidHom.id _)
  refine ⟨t,d,Nat.card_pos,fun b ↦ Prod.ext (Subtype.ext ?_) rfl⟩
  change d • b.1.val - r (divAdd b.1) = d • b.1.val
  rw [show divAdd b.1.val = 0 from b.1.2,map_zero,sub_zero]

namespace Dance

variable {G A B : Type*} [Group G] [Fintype G] [AddCommGroup A] [AddCommGroup B]
    (r : Dance G A) (s : Dance G B)

def average (f : A →+ B) : A →+ B where
  toFun x := ∑ g : G, s g (f (r g⁻¹ x))
  map_zero' := by simp
  map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]

lemma average_apply (f : A →+ B) (x : A) :
    r.average s f x = ∑ g, s g (f (r g⁻¹ x)) := rfl

lemma average_sync (f : A →+ B) : r.Sync s (r.average s f) := by
  intro g x
  rw [average_apply, ← Equiv.sum_comp (Equiv.mulLeft g), average_apply,map_sum]
  simp [r.mul,s.mul]

end Dance

lemma enter_return :
    ∃ f : Scroll K →+ Blank K, scrolls.Sync clean f ∧
    ∃ d : ℕ, 0 < d ∧ ∀ b, f (enter b) = d • b := by
  let := Fintype.ofFinite (Deck K)
  obtain ⟨r,d,h,e⟩ := enter_split (K := K)
  refine ⟨_, Dance.average_sync _ _ r, Fintype.card (Deck K) * d,
    Nat.mul_pos Fintype.card_pos h, fun b ↦ ?_⟩
  simp [Dance.average_apply,← enter_sync _ _, e,map_nsmul,mul_smul]

lemma etches :
    ∃ f : Scroll K →+ Face K, scrolls.Sync faces f ∧
    ∃ k : ℕ, 0 < k ∧
      (∀ x : Scroll K, divAdd x.1 = 0 → f x = 0 → k • x = 0) ∧
      ∀ w, ∃ x : Scroll K, divAdd x.1 = 0 ∧ f x = k • w := by
  obtain ⟨i,ih,inj⟩ := inscribe (K := K)
  obtain ⟨r,rh,d,pos,e⟩ := enter_return (K := K)
  have := blank_quot inj
  let n := Nat.card (Blank K ⧸ i.range)
  have hit (x) : n • r x ∈ i.range := by
    rw [← QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero'
  choose f hf using hit
  let m : Scroll K →+ Face K :=
    ⟨⟨f,inj (by rw [hf,map_zero,smul_zero,map_zero])⟩, fun x y ↦ inj (by
      change i (f _) = i (f x + f y)
      rw [map_add,hf,hf,hf,map_add]
      exact nsmul_add ..)⟩
  refine ⟨m, fun g x ↦ inj ?_, n*d,Nat.mul_pos Nat.card_pos pos,?_,?_⟩
  · change i (f _) = i (faces g (f x))
    rw [ih,hf,hf,map_nsmul,rh]
  · intro x hx hm
    let b : Blank K := (⟨x.1,hx⟩,x.2)
    change (n*d) • enter b = _
    change f (enter b) = _ at hm
    rw [← map_nsmul,mul_smul,← e b,← hf, hm,map_zero,map_zero]
  · exact fun w ↦ ⟨enter (i w),(i w).1.2,inj (by
      change i (f _) = _
      rw [hf,e,map_nsmul,mul_smul])⟩

def etch : Scroll K →+ Face K := etches.choose

lemma etch_sync : scrolls.Sync faces (etch (K := K)) := etches.choose_spec.1

lemma etch_kill : ∃ k : ℕ, 0 < k ∧
    ∀ x : Scroll K, divAdd x.1 = 0 → etch x = 0 → k • x = 0 :=
  let ⟨k,n,h,_⟩ := (etches (K := K)).choose_spec.2; ⟨k,n,h⟩

lemma etch_hit : ∃ k : ℕ, 0 < k ∧
    ∀ w, ∃ x : Scroll K, divAdd x.1 = 0 ∧ etch x = k • w :=
  let ⟨k,n,_,h⟩ := (etches (K := K)).choose_spec.2; ⟨k,n,h⟩
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Defect -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical



variable {G A : Type*} [Group G] [Finite G] [AddCommGroup A]

abbrev Slice (U V : AddSubgroup A) := U ⧸ (V.addSubgroupOf U)

def slice (U V : AddSubgroup A) : U →+ Slice U V :=
  QuotientAddGroup.mk' _

lemma slice_zero {U V : AddSubgroup A} (x : U) :
    slice U V x = 0 ↔ x.val ∈ V := QuotientAddGroup.eq_zero_iff _

namespace Dance

variable (r : Dance G A) (Q : Subgroup G)

abbrev Plus := Slice (r.fixed Q) (r.sweep Q).range

abbrev Minus (g : G) := Slice (r.sweep Q).ker (r.delta g).range

def plus := slice (r.fixed Q) (r.sweep Q).range
def minus (g : G) := slice (r.sweep Q).ker (r.delta g).range

open AddSubgroup

lemma defect_size [Finite A] {g : G} (gen : Subgroup.zpowers g = Q) :
    Nat.card (r.Plus Q) = Nat.card (r.Minus Q g) := by
  have h := relIndex_mul_index (r.delta_zero Q (gen ▸ Subgroup.mem_zpowers g))
  have e : (r.delta g).ker = r.fixed Q := by rw [← gen,r.fixed_powers]
  rw [index_ker,index_range,e,mul_comm] at h
  have k := relIndex_mul_relIndex ⊥ _ _ bot_le (r.sweep_le Q)
  rw [relIndex_bot_left,relIndex_bot_left] at k
  exact mul_left_cancel₀ Nat.card_pos.ne' (k.trans h.symm)

lemma defect_vanish [Finite A] {g : G} (gen : Subgroup.zpowers g = Q) :
    r.fixed Q ≤ (r.sweep Q).range ↔ (r.sweep Q).ker ≤ (r.delta g).range := by
  rw [← relIndex_eq_one,← relIndex_eq_one]
  change Nat.card (r.Plus Q) = 1 ↔ Nat.card (r.Minus Q g) = 1
  rw [r.defect_size Q gen]

omit [Finite G] in
lemma delta_le {g h : G} (m : h ∈ Subgroup.zpowers g) :
    (r.delta h).range ≤ (r.delta g).range := by
  let U : Subgroup G :=
    { carrier := {k | ∀ x, r k x - x ∈ (r.delta g).range}
      one_mem' := fun x ↦ by simp
      mul_mem' := fun {k l} a b x ↦ by
        rw [r.mul, ← sub_add_sub_cancel _ (r l x)]
        exact add_mem (a _) (b _)
      inv_mem' := fun {k} a x ↦ by simpa using neg_mem (a (r k⁻¹ x)) }
  have u : Subgroup.zpowers g ≤ U := Subgroup.zpowers_le.mpr (fun x ↦ ⟨x,rfl⟩)
  rintro _ ⟨x,rfl⟩; exact u m x

lemma card_delta {g : G} (gen : Subgroup.zpowers g = Q) {x : A} (h : r.sweep Q x = 0) :
    Nat.card Q • x ∈ (r.delta g).range := by
  let := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const,
    ← sub_zero (∑ _ : Q, x), ← h, sweep_apply, ← Finset.sum_sub_distrib]
  exact sum_mem fun k _ ↦ r.delta_le (gen.symm ▸ k.2)
    (neg_sub (r k x) x ▸ neg_mem (show r k x - x ∈ (r.delta k).range from ⟨x,rfl⟩))

lemma cop_mem {d n : ℕ} (h : d.Coprime n) {U : AddSubgroup A} {x : A}
    (a : d • x ∈ U) (b : n • x ∈ U) : x ∈ U := by
  rw [← QuotientAddGroup.eq_zero_iff] at a b ⊢
  rw [QuotientAddGroup.mk_nsmul] at a b
  rw [← AddMonoid.addOrderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd
    (addOrderOf_dvd_of_nsmul_eq_zero a) (addOrderOf_dvd_of_nsmul_eq_zero b))

lemma transfer [Finite A] {g : G} (gen : Subgroup.zpowers g = Q)
    {e : A →+ A} (sync : r.Sync r e) {d : ℕ}
    (idem : ∀ x, e (e x) = d • e x) (cop : d.Coprime (Nat.card Q))
    (minusH : ∀ x, r.sweep Q x = 0 → e x ∈ (r.delta g).range) :
    ∀ x ∈ r.fixed Q, e x ∈ (r.sweep Q).range := by
  let s := r.sub sync.stable_range
  have vk : s.Sync r e.range.subtype := r.sync_sub sync.stable_range
  have mv : (s.sweep Q).ker ≤ (s.delta g).range := by
    intro x (hx : s.sweep Q x = 0)
    obtain ⟨y,hy⟩ := minusH (e.range.subtype x) (by simpa only [hx,map_zero] using
      (vk.map_sweep Q x).symm)
    refine cop_mem (cop.mul_left cop) ?_ (s.card_delta Q gen hx)
    refine ⟨⟨e y,y,rfl⟩,Subtype.ext ?_⟩
    change (r.delta g) y = e x.val at hy
    change r g (e y) - e y = (d*d) • x.val
    obtain ⟨z,hz⟩ := x.2
    rw [← sync, ← map_sub, ← delta_apply,hy,← hz,idem,idem,mul_smul]
  intro x hx
  obtain ⟨a,ha⟩ := (s.defect_vanish Q gen).mpr mv
    (show (⟨e x,x,rfl⟩ : e.range) ∈ s.fixed Q from
      fun k hk ↦ Subtype.ext (sync.map_fixed hx k hk))
  exact ⟨a, (vk.map_sweep Q a).symm.trans (congrArg Subtype.val ha)⟩

lemma minus_surj (g : G) : Function.Surjective (r.minus Q g) :=
  QuotientAddGroup.mk'_surjective _

lemma plus_surj : Function.Surjective (r.plus Q) := QuotientAddGroup.mk'_surjective _

lemma minus_zero (g : G) (x) :
    r.minus Q g x = 0 ↔ x.val ∈ (r.delta g).range := slice_zero _

lemma plus_zero (x) : r.plus Q x = 0 ↔ x.val ∈ (r.sweep Q).range := slice_zero _

lemma central_sweep {z : G} (hz : ∀ g ∈ Q, Commute z g) (x : A) :
    r z (r.sweep Q x) = r.sweep Q (r z x) := by
  let := Fintype.ofFinite Q
  simp only [sweep_apply,map_sum,fun g : Q ↦ r.commute (hz _ g.2)]

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

structure Short (r : Dance G A) (s : Dance G B) (t : Dance G C)
    (i : A →+ B) (p : B →+ C) : Prop where
  left : r.Sync s i
  right : s.Sync t p
  inj : Function.Injective i
  surj : Function.Surjective p
  exact : ∀ b, p b = 0 ↔ ∃ a, i a = b

namespace Short

variable {r} {s : Dance G B} {t : Dance G C} {i : A →+ B} {p : B →+ C}
variable (ses : Short r s t i p)

include ses

omit [Finite G] in
lemma vanish (a : A) : p (i a) = 0 := (ses.exact _).mpr ⟨_,rfl⟩





lemma detects [Finite C] {g : G} (gen : Subgroup.zpowers g = Q)
    (mark : A →+ ℤ) (inv : ∀ h a, mark (r h a) = mark a)
    (hits : ∀ m, ∃ a, mark a = m ∧ i a ∈ (s.sweep Q).range) :
    Nat.card Q ≤ Nat.card (t.Plus Q) ∧
    (Nat.card (t.Plus Q) ≤ Nat.card Q →
      ∀ z : G, (∀ h ∈ Q, Commute z h) →
      ∀ c, t.sweep Q c = 0 → t z c - c ∈ (t.delta g).range) := by
  let k := ZMod (Nat.card Q)
  have : NeZero (Nat.card Q) := ⟨Nat.card_pos.ne'⟩
  let u := t.minus Q g
  have mark_zero (b) (a) (e : i a = s.sweep Q b)
      (v : p b ∈ (t.delta g).range) : (mark a : k) = 0 := by
    obtain ⟨c,hc⟩ := v
    obtain ⟨y,rfl⟩ := ses.surj c
    obtain ⟨d,hd⟩ := (ses.exact (b-s.delta g y)).mp (by
      rw [map_sub,delta_apply,map_sub,ses.right,← delta_apply,hc,sub_self])
    have ea : r.sweep Q d = a := ses.inj (by
      rw [ses.left.map_sweep,hd,map_sub,delta_apply,map_sub,
        sweep_act _ _ (gen ▸ Subgroup.mem_zpowers g),sub_self,sub_zero,e])
    let := Fintype.ofFinite Q
    rw [← ea,sweep_apply,map_sum]
    simp only [inv,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card]
    simp only [k,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  choose a ma ha using (fun x : ZMod (Nat.card Q) ↦ hits (↑x.val))
  choose b hb using ha
  let c (x : k) : (t.sweep Q).ker := ⟨p (b x), by
    rw [AddMonoidHom.mem_ker, ← ses.right.map_sweep, hb,ses.vanish]⟩
  have unique (x : k) (d : (t.sweep Q).ker) (y : B) (l : A)
      (eq : u (c x) = u d) (e : p y = d) (f : i l = s.sweep Q y) :
      x = (mark l : k) := by
    have key := mark_zero (b x-y) (a x-l) (by rw [map_sub,map_sub,hb,f]) (by
      rw [map_sub,e]
      exact (t.minus_zero Q g (c x-d)).mp
        (show u _ = _ from by rw [map_sub,eq,sub_self]))
    simpa [ma,k, sub_eq_zero] using key
  have inj : Function.Injective (u ∘ c) := by
    intro x y eq
    simpa [ma,k] using unique x (c y) (b y) (a y) eq rfl (hb _).symm
  rw [t.defect_size Q gen]
  have ck : Nat.card k = Nat.card Q := by simp [k,Nat.card_eq_fintype_card,ZMod.card]
  have le := Nat.card_le_card_of_injective _ inj
  refine ⟨ck.symm.trans_le le, fun ge z hz d hd ↦ ?_⟩
  have surj := (inj.bijective_of_nat_card_le (ge.trans_eq ck.symm)).surjective
  have eq (y : B) (l : A) (D : (t.sweep Q).ker) (e : p y = D) (f : i l = s.sweep Q y) :
      u D = u (c (mark l)) := by
    obtain ⟨x,hx⟩ := surj (u D)
    rw [← unique x D y l hx e f]
    exact hx.symm
  obtain ⟨y,hy⟩ := ses.surj d
  obtain ⟨l,hl⟩ := (ses.exact (s.sweep Q y)).mp (by rw [ses.right.map_sweep,hy,hd])
  let D : (t.sweep Q).ker := ⟨d,hd⟩
  let Z : (t.sweep Q).ker := ⟨t z d, by
    rw [AddMonoidHom.mem_ker, ← t.central_sweep Q hz, hd, map_zero]⟩
  exact (t.minus_zero Q g (Z-D)).mp (show u (Z-D) = 0 from by
    rw [map_sub,eq y l D hy hl,eq (s z y) (r z l) Z (by rw [ses.right,hy])
      (by rw [ses.left,hl,s.central_sweep Q hz]), inv, sub_self])

end Short


def Clear : Prop :=
  ∀ b : Q → A, (∀ g h, b (g*h) = b g + r g (b h)) →
    ∃ a : A, ∀ g : Q, b g = r g a - a

omit [Finite G] in
lemma Clear.prod {r : Dance G A} {s : Dance G B} {Q : Subgroup G}
    (h : r.Clear Q) (j : s.Clear Q) : (r.prod s).Clear Q := by
  intro b hb
  obtain ⟨x,hx⟩ := h (fun g ↦ (b g).1) (fun g k ↦ congrArg Prod.fst (hb g k))
  obtain ⟨y,hy⟩ := j (fun g ↦ (b g).2) (fun g k ↦ congrArg Prod.snd (hb g k))
  exact ⟨(x,y),fun g ↦ Prod.ext (hx g) (hy g)⟩

lemma clear_int : (trivial G ℤ).Clear Q := by
  let := Fintype.ofFinite Q
  intro b hb
  refine ⟨0, fun g ↦ ?_⟩
  have h : ∑ k, b (g*k) = ∑ k, b k := Equiv.sum_comp (Equiv.mulLeft g) b
  simp [hb,Finset.sum_add_distrib] at h
  simp [h]

omit [Finite G] in
lemma Short.lift_fixed {r : Dance G A} {s : Dance G B} {t : Dance G C}
    {i : A →+ B} {p : B →+ C} (ses : Short r s t i p)
    {Q : Subgroup G} (h : r.Clear Q) {c : C} (hc : c ∈ t.fixed Q) :
    ∃ b ∈ s.fixed Q, p b = c := by
  obtain ⟨b,e⟩ := ses.surj c
  choose u hu using (fun g : Q ↦ (ses.exact (s g b-b)).mp
    (by rw [map_sub,ses.right,e,hc _ g.2,sub_self]))
  obtain ⟨a,f⟩ := h u (fun g k ↦ ses.inj (by
    rw [hu,map_add,ses.left,hu,hu,map_sub,Q.coe_mul,s.mul]
    exact (add_comm .. |>.trans (sub_add_sub_cancel ..)).symm))
  refine ⟨b-i a, fun g hg ↦ ?_, by rw [map_sub,ses.vanish,e,sub_zero]⟩
  have t := hu ⟨g,hg⟩
  rw [f,map_sub,ses.left] at t
  rw [map_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mpr t.symm)
end Dance
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Breath -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



structure Breath (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) where
  U : AddSubgroup (Token K)
  stable : tokens.Stable U
  calm : ∀ x ∈ U, Calm S x.raw
  open_ball : ∃ r > 0, ∀ x : Token K, Soft S r (x.raw - 1) → x ∈ U
  rises (Q : Subgroup (Deck K)) : (tokens.sub stable).Clear Q
  faithful : ∀ x : Scroll K, x.1 ∈ U → divAdd x.1 = 0 → etch x = 0 → x = 0

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset Nat.Primes}

def Breath.action (b : Breath K S) : Dance (Deck K) b.U :=
  tokens.sub b.stable

def Breath.Thin (b : Breath K S) (r : ℝ) : Prop :=
  ∀ x ∈ b.U, Soft S r (x.raw - 1)
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Registry -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Dance


abbrev Cardboard (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) :=
  Track K S × Face K

variable {K : Type} [Field K] [NumberField K] {S : Finset Nat.Primes}

def cardboard : Dance (Deck K) (Cardboard K S) := tracks.prod faces

lemma softSmooth {A : Type*} [AddCommGroup A] (q : D K →+ A) :
    Smooth (overP K S) q ↔ ∃ r > 0, ∀ x : Token K, Soft S r (x.raw-1) → q (divAdd x) = 0 := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨r,pos,b⟩ := near_of_soft (S := S) (F := deep (overP K S) n) (by simp)
    exact ⟨r,pos,fun x hx ↦ h x.toMul (b x.raw hx)⟩
  · rintro ⟨r,pos,h⟩
    obtain ⟨n,b⟩ := soft_of_near K S pos
    exact ⟨n,fun x hx ↦ h (.ofMul x) (b _ hx)⟩

namespace Breath
variable (b : Breath K S)

def ink : b.U →+ Track K S :=
  (lay S).comp (divAdd.comp b.U.subtype)

lemma ink_val (x : b.U) : (b.ink x).val = divAdd x.val :=
  ((calm_away x.val.ne).mp (b.calm _ x.prop)).lay

lemma ink_sync : b.action.Sync tracks b.ink := fun g x ↦ (tracks_div S g x.val.raw).symm

lemma ink_quot {A : Type*} [AddCommGroup A] (q : Track K S →+ A)
    (surj : Function.Surjective q) (kill : ∀ x, q (b.ink x) = 0) :
    IsSmoothQuot (overP K S) (q.comp (lay S)) where
  smooth := by
    obtain ⟨r,hr,h⟩ := b.open_ball
    exact (softSmooth _).mpr ⟨r,hr,fun x hx ↦ kill ⟨x,h _ hx⟩⟩
  onto a := by
    obtain ⟨J,e⟩ := surj a
    exact ⟨J.val,J.prop,by simpa⟩

def motion := b.action.prod (trivial (Deck K) ℤ)

lemma clear (Q : Subgroup (Deck K)) : b.motion.Clear Q :=
  (b.rises Q).prod (clear_int Q)

variable (d : ℕ+)

def pass : b.U × ℤ →+ Scroll K :=
  b.U.subtype.prodMap (d.val • AddMonoidHom.id ℤ)

lemma pass_apply (x) : b.pass d x = (x.1.val,d.val • x.2) := rfl

def print : b.U × ℤ →+ Cardboard K S :=
  (b.ink.comp (AddMonoidHom.fst _ _)).prod
    (Nat.card (Deck K) • (etch.comp (b.pass d)))

lemma print_apply (x) :
    b.print d x = (b.ink x.1, Nat.card (Deck K) • etch (b.pass d x)) := rfl

lemma print_sync : b.motion.Sync cardboard (b.print d) := by
  intro g x
  exact Prod.ext (b.ink_sync g x.1) (show Nat.card (Deck K) • etch (scrolls g (b.pass d x)) =
    faces g (Nat.card (Deck K) • etch (b.pass d x)) by rw [etch_sync,map_nsmul])

abbrev Registry := Cardboard K S ⧸ (b.print d).range

def record : Cardboard K S →+ b.Registry d := QuotientAddGroup.mk' _

def turn : Dance (Deck K) (b.Registry d) :=
  cardboard.quotient (b.print_sync d).stable_range

lemma short : Short b.motion cardboard (b.turn d) (b.print d) (b.record d) where
  left := b.print_sync d
  right := cardboard.sync_quot _
  surj := QuotientAddGroup.mk'_surjective _
  exact _ := QuotientAddGroup.eq_zero_iff _
  inj := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    rw [b.print_apply, Prod.mk_eq_zero] at e
    have h := b.faithful (b.pass d x) x.1.prop (show divAdd x.1.val = 0 by
      rw [← ink_val,e.1]; rfl) ((smul_eq_zero.mp e.2).resolve_left Nat.card_pos.ne')
    rw [pass_apply, Prod.mk_eq_zero] at h
    exact Prod.ext (Subtype.ext h.1) ((smul_eq_zero.mp h.2).resolve_left d.pos.ne')

def file : Track K S →+ b.Registry d := (b.record d).comp (AddMonoidHom.inl _ _)
def bind : Face K →+ b.Registry d := (b.record d).comp (AddMonoidHom.inr _ _)

lemma file_sync : tracks.Sync (b.turn d) (b.file d) := by
  intro g x
  change b.record d (_,_) = b.turn d g (b.record d (_,_))
  rw [← (b.short d).right]
  simp [cardboard,Dance.prod_apply]

lemma bind_sync : faces.Sync (b.turn d) (b.bind d) := by
  intro g x
  change b.record d (_,_) = b.turn d g (b.record d (_,_))
  rw [← (b.short d).right]
  simp [cardboard,Dance.prod_apply]

lemma join (J) (w) : b.file d J + b.bind d w = b.record d (J,w) := by
  change b.record d (J,0) + b.record d (0,w) = _
  rw [← map_add]
  simp

lemma ink_join (x) :
    b.file d (b.ink x.1) +
      b.bind d (Nat.card (Deck K) • etch (b.pass d x)) = 0 := by
  rw [join]; exact (b.short d).vanish x

lemma multiples {x : Token K} (hx : divAdd x = 0) :
    ∃ z : ℤ, z ≠ 0 ∧ z • x ∈ b.U := by
  obtain ⟨r,hr,p⟩ := b.open_ball
  obtain ⟨n,h⟩ := soft_of_near K S hr
  let F := deep (overP K S) n
  have nn := deep_nn (overP K S) n
  have e (z : ℤ) : divisor (Token.raw (z • x)) = 0 := by rw [← div_token,map_zsmul,hx,smul_zero]
  choose i hi using fun z ↦ D.rep_cover 0 nn
    ((lat_iff (Token.ne _)).mpr (e z).ge)
  obtain ⟨a,c,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite i
  refine ⟨a-c,sub_ne_zero.mpr ne,p _ (h _ ?_)⟩
  have hc : Tight F.bad 0 (Token.raw (c • x)) := Tight.of_away (Token.ne _)
    (by rw [e,sub_self]; exact Away.zero _)
  have := sub_mem (hi a) (hi c)
  rw [eq, sub_sub_sub_cancel_right] at this
  rw [sub_smul,Token.sub]
  exact hc.near_div (fun v _ ↦ V.lat.mp this v)

lemma finite_bind : Finite (b.bind d).range := by
  have fg : Module.Finite ℤ (b.bind d).range := Module.Finite.of_surjective
    (b.bind d).rangeRestrict.toIntLinearMap (b.bind d).rangeRestrict_surjective
  obtain ⟨k,hk,t⟩ := etch_hit (K := K)
  apply Module.finite_of_fg_torsion
  rintro ⟨v,w,rfl⟩
  obtain ⟨x,hx,e⟩ := t w
  obtain ⟨z,ne,hz⟩ := b.multiples hx
  let y : b.U × ℤ := (⟨_,b.U.nsmul_mem hz d.val⟩, z • x.2)
  have ep : b.pass d y = d.val • (z • x) := rfl
  have zero : b.ink y.1 = 0 := Subtype.ext (by
    rw [ink_val]
    change divAdd (_ • (_ • _)) = 0
    rw [map_nsmul,map_zsmul,hx,smul_zero,smul_zero])
  have h := b.ink_join d y
  rw [zero,map_zero,zero_add,ep,map_nsmul etch,map_zsmul,e,map_nsmul,map_nsmul,
    map_zsmul,map_nsmul] at h
  refine ⟨⟨(Nat.card (Deck K) : ℤ) * (d.val * (z * k)), mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩,
    Subtype.ext ?_⟩
  · exact mul_ne_zero (Int.natCast_ne_zero.mpr Nat.card_pos.ne') (mul_ne_zero
      (Int.natCast_ne_zero.mpr d.pos.ne') (mul_ne_zero ne (Int.natCast_ne_zero.mpr hk.ne')))
  · change (_ * (_ * (_ * _)) : ℤ) • b.bind d w = 0
    simpa only [mul_smul,natCast_zsmul]

instance : Finite (b.Registry d) := by
  have := b.finite_bind d
  let q := QuotientAddGroup.mk' (b.bind d).range
  have zero w : q (b.bind d w) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  have : Finite (b.Registry d ⧸ (b.bind d).range) := by
    refine (b.ink_quot (q.comp (b.file d)) ?_ ?_).finite
    · intro x
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (b.bind d).range x
      obtain ⟨⟨J,w⟩,rfl⟩ := (b.short d).surj x
      exact ⟨J,show q _ = q _ by rw [← join,map_add,zero]; exact (add_zero (q _)).symm⟩
    · intro x
      have := congrArg q (b.ink_join d (x,0))
      rw [map_add,zero,map_zero] at this
      exact (add_zero (q _)).symm.trans this
  exact Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
    (s := (b.bind d).range)).symm

end Breath

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Clasp -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open scoped Classical

namespace Dance



variable {G A B C : Type*} [Group G] [Finite G]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C} {i : A →+ B} {p : B →+ C}

lemma Short.clasp (ses : Short r s t i p)
    (Q : Subgroup G) {g : G} (gen : Subgroup.zpowers g = Q)
    {X : Type*} (a : X → A) (sep : ∀ x y, a x - a y ∈ (r.sweep Q).range → x = y)
    (hit : ∀ x, i (a x) ∈ (s.sweep Q).range) :
    Nonempty (X ↪ t.Minus Q g) := by
  choose b hb using hit
  let c (x) : (t.sweep Q).ker := ⟨p (b x), by
    rw [AddMonoidHom.mem_ker, ← ses.right.map_sweep,hb,ses.vanish]⟩
  refine ⟨⟨(t.minus Q g) ∘ c, fun x y e ↦ sep x y ?_⟩⟩
  obtain ⟨l,hl⟩ := (t.minus_zero Q g (c x - c y)).mp
    (by rw [map_sub]; exact sub_eq_zero.mpr e)
  obtain ⟨z,rfl⟩ := ses.surj l
  obtain ⟨d,hd⟩ := (ses.exact (b x - b y - s.delta g z)).mp (by
    rw [map_sub,map_sub,delta_apply,map_sub,ses.right,← delta_apply,hl]; exact sub_self _)
  exact ⟨d,ses.inj (by rw [ses.left.map_sweep,hd,map_sub,delta_apply,map_sub,map_sub,
    s.sweep_act Q
    (gen ▸ Subgroup.mem_zpowers g), sub_self,sub_zero,hb,hb,map_sub])⟩

lemma brace {P F : Type*} [AddCommGroup P] [AddCommGroup F]
    (H : A →+ P) (σ : A →+ F) (surj : Function.Surjective σ)
    (φ : P →+ C) (ψ : F →+ C)
    (kill : ∀ a, φ (H a) = 0)
    (gen : ∀ c, ∃ p f, c = φ p + ψ f)
    (q : P →+ B) (ker : ∀ p, q p = 0 ↔ p ∈ σ.ker.map H) :
    ∃ k : B → C, Function.Surjective
      (fun x : B × H.ker ↦ k x.1 + ψ (σ x.2.val)) := by
  let s := Function.invFun φ
  let e (x : P × A) := q (s (φ x.1) + H x.2)
  let t := Function.invFun e
  refine ⟨fun b ↦ φ (t b).1 + ψ (σ (t b).2), fun c ↦ ?_⟩
  obtain ⟨p,f,rfl⟩ := gen c
  obtain ⟨a,rfl⟩ := surj f
  let b := e (p,a)
  have eq : q (s (φ p) + H a) = q (s (φ (t b).1) + H (t b).2) :=
    (Function.invFun_eq (f := e) ⟨(p,a),rfl⟩).symm
  obtain ⟨u, hu, eu⟩ := (ker _).mp ((map_sub q _ _).trans (sub_eq_zero.mpr eq))
  have sp (p) : φ (s (φ p)) = φ p := Function.invFun_eq ⟨p,rfl⟩
  have pe : φ (t b).1 = φ p := by
    have := congrArg φ eu
    symm; simpa [kill,sp,sub_eq_zero] using this.symm
  rw [pe, add_sub_add_left_eq_sub] at eu
  refine ⟨⟨b, a-(t b).2-u, by rw [AddMonoidHom.mem_ker,map_sub,map_sub,eu,sub_self]⟩, ?_⟩
  simp [pe,show σ u = 0 from hu]

lemma sandwich {d : ℕ} {F : Type*} [AddCommGroup F]
    [Finite C] [Finite B] (σ : A →+ F) (ψ : F →+ C)
    (finite : Finite A)
    (low : d * Nat.card A ≤ Nat.card C)
    (high : ∃ k : B → C, Function.Surjective (fun x : B × A ↦ k x.1 + ψ (σ x.2)))
    (upper : Nat.card B ≤ d) :
    Nat.card B = d ∧ Function.Injective σ ∧ Nat.card C = d * Nat.card A := by
  obtain ⟨k,s⟩ := high
  have eq : Nat.card (B × A) = Nat.card C :=
    le_antisymm (by rw [Nat.card_prod]; exact (Nat.mul_le_mul_right _ upper).trans low)
      (Nat.card_le_card_of_surjective _ s)
  have he : Nat.card B = d := le_antisymm upper ((mul_le_mul_iff_left₀
    (Nat.card_pos (α := A))).mp (by simpa [← eq,Nat.card_prod] using low))
  refine ⟨he, fun x y e ↦ ?_, by rw [← eq,Nat.card_prod,he]⟩
  suffices (0,x) = ((0,y) : B × A) by exact congrArg Prod.snd this
  exact (s.bijective_of_nat_card_le eq.le).injective (by simp [e])

def Sync.up (h : r.Sync s i) (Q : Subgroup G) : r.Plus Q →+ s.Plus Q :=
  QuotientAddGroup.lift _
    ((s.plus Q).comp ((i.comp (r.fixed Q).subtype).codRestrict (s.fixed Q)
      (fun x ↦ h.map_fixed x.prop))) (by
        rintro x ⟨y,e⟩
        exact (s.plus_zero ..).mpr ⟨_,(h.map_sweep Q y).symm.trans (congrArg i e)⟩)

lemma Sync.up_plus (h : r.Sync s i) (Q : Subgroup G) (x) :
    h.up Q (r.plus Q x) = s.plus Q ⟨i x.val,h.map_fixed x.prop⟩ := rfl

lemma plus_trivial {Q : Subgroup G} (gen : ∀ x ∈ r.fixed Q, x ∈ (r.sweep Q).range)
    (x : r.Plus Q) : x = 0 := by
  obtain ⟨x,rfl⟩ := r.plus_surj Q x
  exact (r.plus_zero Q x).mpr (gen _ x.prop)

lemma int_mod {Q : Subgroup G} {x : ℤ} (h : x ∈ ((trivial G ℤ).sweep Q).range) :
    (x : ZMod (Nat.card Q)) = 0 := by
  obtain ⟨a,rfl⟩ := h
  rw [sweep_card _ _ (show a ∈ (trivial G ℤ).fixed Q from fun _ _ ↦ rfl)]
  simp

end Dance

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Mint -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Dance
namespace Breath

variable {K : Type} [Field K] [NumberField K] {S : Finset Nat.Primes}
variable (b : Breath K S) (d : ℕ+) (Q : Subgroup (Deck K))

def high : b.action.Plus Q →+ (tracks (S := S)).Plus Q :=
  b.ink_sync.up Q

lemma high_plus (x) :
    b.high Q (b.action.plus Q x) = tracks.plus Q ⟨b.ink x.val,b.ink_sync.map_fixed x.prop⟩ :=
  rfl

lemma etch_sweeps (x : b.action.fixed Q) (z : ℤ) :
    Nat.card (Deck K) • etch (b.pass d (x.val,z)) ∈ (faces.sweep Q).range := by
  have e : b.pass d (x.val,z) ∈ scrolls.fixed Q :=
    fun g hg ↦ Prod.ext (congrArg Subtype.val (x.prop g hg)) rfl
  obtain ⟨m,hm⟩ := Subgroup.card_subgroup_dvd_card Q
  rw [hm,mul_comm,mul_smul,← faces.sweep_card _ (etch_sync.map_fixed e)]
  exact (faces.sweep Q).range.nsmul_mem ⟨_,rfl⟩ _

lemma print_sweeps (x : b.action.fixed Q) (z : ℤ)
    (hx : b.high Q (b.action.plus Q x) = 0) :
    b.print d (x.val,z) ∈ (cardboard.sweep Q).range := by
  rw [high_plus,plus_zero] at hx
  obtain ⟨J,e⟩ := hx
  obtain ⟨w,g⟩ := b.etch_sweeps d Q x z
  exact ⟨(J,w), by rw [cardboard,product_sweep]; exact Prod.ext e g⟩

lemma low {g} (gen : Subgroup.zpowers g = Q) :
    Finite (b.high Q).ker ∧
    Nat.card Q * Nat.card (b.high Q).ker ≤ Nat.card ((b.turn d).Plus Q) := by
  let R := ZMod (Nat.card Q)
  choose x e using fun k : (b.high Q).ker ↦ b.action.plus_surj Q k.val
  have h : Nonempty ((R × (b.high Q).ker) ↪ (b.turn d).Minus Q g) := by
    let a (p : ZMod (Nat.card Q) × (b.high Q).ker) : b.U × ℤ := ((x p.2).val,p.1.val)
    apply (b.short d).clasp Q gen a
    · rintro ⟨z,k⟩ ⟨t,l⟩ ⟨⟨y,n⟩,eq⟩
      rw [motion,product_sweep] at eq
      refine Prod.ext (?_ : z = t) (Subtype.ext ?_)
      · have ez : (((z.val : ℤ) - t.val : ℤ) : ZMod (Nat.card Q)) = 0 :=
          int_mod ⟨n,congrArg Prod.snd eq⟩
        simpa [sub_eq_zero] using ez
      · rw [← e,← e,← sub_eq_zero,← map_sub,plus_zero]
        exact ⟨y,congrArg Prod.fst eq⟩
    · exact fun p ↦ b.print_sweeps d Q (x p.2) _ (by rw [e]; exact p.2.prop)
  obtain ⟨f⟩ := h
  have : NeZero (Nat.card Q) := ⟨Nat.card_pos.ne'⟩
  have card : Nat.card R = Nat.card Q := by
    rw [Nat.card_eq_fintype_card (α := R)]; exact ZMod.card _
  exact ⟨Finite.of_injective (fun x ↦ f (0,x)) (fun _ _ e ↦
      congrArg Prod.snd (f.injective e)),
    by rw [defect_size _ _ gen, ← card, ← Nat.card_prod]
       exact Nat.card_le_card_of_injective _ f.injective⟩

lemma xkill (a) : ((b.file_sync d).up Q) (b.high Q a) = 0 := by
  obtain ⟨x,rfl⟩ := b.action.plus_surj Q a
  rw [high_plus,Sync.up_plus,plus_zero]
  change b.file d (b.ink x.val) ∈ ((b.turn d).sweep Q).range
  obtain ⟨w,hw⟩ := b.etch_sweeps d Q x 0
  refine ⟨-b.bind d w,?_⟩
  rw [map_neg, ← (b.bind_sync d).map_sweep, hw, eq_comm, eq_neg_iff_add_eq_zero]
  exact b.ink_join d (x.val,0)

lemma span (z : (b.turn d).Plus Q) :
    ∃ J w, z = ((b.file_sync d).up Q) J + ((b.bind_sync d).up Q) w := by
  obtain ⟨x,rfl⟩ := (b.turn d).plus_surj Q z
  obtain ⟨⟨J,w⟩,m,e⟩ := (b.short d).lift_fixed (b.clear Q) x.prop
  refine ⟨tracks.plus Q ⟨J,fun g hg ↦ congrArg Prod.fst (m g hg)⟩,
    faces.plus Q ⟨w,fun g hg ↦ congrArg Prod.snd (m g hg)⟩, ?_⟩
  rw [Sync.up_plus,Sync.up_plus,← map_add]
  exact congrArg _ (Subtype.ext (e.symm.trans (b.join d J w).symm))

variable (σ : b.action.Plus Q →+ faces.Plus Q)




abbrev Mint := (tracks (S := S)).Plus Q ⧸ σ.ker.map (b.high Q)

def coin : (tracks (S := S)).Plus Q →+ b.Mint Q σ := QuotientAddGroup.mk' _

lemma coin_zero (J) : b.coin Q σ J = 0 ↔ J ∈ σ.ker.map (b.high Q) :=
  QuotientAddGroup.eq_zero_iff _

lemma sharp {g} (gen : Subgroup.zpowers g = Q) (surj : Function.Surjective σ)
    [Finite (b.Mint Q σ)]
    (upper : Nat.card (b.Mint Q σ) ≤ Nat.card Q) :
    Nat.card (b.Mint Q σ) = Nat.card Q ∧
    Function.Injective (σ.comp (b.high Q).ker.subtype) ∧
    Nat.card ((b.turn d).Plus Q) = Nat.card Q * Nat.card (b.high Q).ker := by
  obtain ⟨fin,lo⟩ := b.low d Q gen
  have hi := brace (B := b.Mint Q σ) (b.high Q) σ surj _ _ (b.xkill d Q) (b.span d Q)
    (b.coin Q σ) (b.coin_zero Q σ)
  exact sandwich _ ((b.bind_sync d).up Q) fin lo hi upper

lemma sharp_sweep {g} (gen : Subgroup.zpowers g = Q) (surj : Function.Surjective σ)
    [Finite (b.Mint Q σ)]
    (upper : Nat.card (b.Mint Q σ) ≤ Nat.card Q)
    (x) (hx : σ (b.action.plus Q x) = 0) (hd : b.ink x.val ∈ (tracks.sweep Q).range) :
    x.val ∈ (b.action.sweep Q).range := by
  have mem : b.action.plus Q x ∈ (b.high Q).ker := by
    rw [AddMonoidHom.mem_ker,high_plus,plus_zero]; exact hd
  rw [← plus_zero]
  exact congrArg Subtype.val (show (⟨_,mem⟩ : (b.high Q).ker) = 0 from
    (b.sharp 1 Q σ gen surj upper).2.1 (by rw [map_zero]; exact hx))

end Breath

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Split -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Filter
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {p : Nat.Primes}

lemma Glassy.sum_fixed (g : Glassy K p) {A : Type*} [AddCommMonoid A] (f : V K → A) :
    (∑ a : Emb K, if fr p • a = a then f (post p a) else 0) =
      ∑ v ∈ rows K p, f v := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ post p a) (fun _ m ↦ mem_rows.mpr
    ⟨post_p .., (g.fixed _).mp (Finset.mem_filter.mp m).2⟩) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha b _ e
    obtain ⟨z,rfl⟩ := (g.fiber ..).mp e
    symm
    rw [g.zperiod,(g.fixed _).mp (Finset.mem_filter.mp ha).2]
    simp
  · intro v hv
    obtain ⟨hp,hf⟩ := mem_rows.mp hv
    obtain ⟨a,rfl⟩ := send hp
    exact ⟨a,by simpa [g.fixed],rfl⟩

omit [NumberField K] [NumberField L] in
lemma night [IsTotallyComplex K] (i : K →+* L) : IsTotallyComplex L :=
  letI := i.toAlgebra
  isTotallyComplex_of_algebra K L

namespace Cover
variable {i : K →+* L} {Q : Subgroup (Deck L)} (h : Cover i Q)
include h

lemma fold {A : Type*} [AddCommMonoid A] (f : Emb K → A) :
    (∑ b : Emb L, f (b.comp i)) = Nat.card Q • ∑ a, f a := by
  rw [← Finset.sum_fiberwise _ (fun b : Emb L ↦ b.comp i), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f a) (fun _ m ↦ congrArg f
    (Finset.mem_filter.mp m).2),Finset.sum_const,← Set.ncard_coe_finset,← h.fiber_card a]
  congr 2
  ext; simp

lemma active (g : Glassy L p) (b : Emb L) :
    fr p • b = b ↔ fr p • b.comp i = b.comp i ∧ Split i (post p (b.comp i)) := by
  rw [g.fixed,(g.below i).fixed,← below_post,h.above_split]
  have d := g.f_dvd i _ (post_p p b)
  constructor
  · intro e
    rw [e,Nat.dvd_one] at d
    exact ⟨d,e.trans d.symm⟩
  · rintro ⟨d,e⟩; exact e.trans d

lemma density_split [IsTotallyComplex L] :
    Density (Split i) (Nat.card Q : ℝ)⁻¹ := by
  unfold Density
  have src := Score.mul (density_all (K := L)) (Nat.card Q : ℂ)⁻¹
  simp only [Complex.ofReal_one,mul_one,↓reduceIte] at src
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  refine src.congr ((glassy L).mono fun p g ↦ ?_)
  beta_reduce
  rw [← g.sum_fixed (fun _ ↦ (1:ℂ)), ← (g.below i).sum_fixed (fun v ↦ if Split i v then (1:ℂ) else 0),
    inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    ← nsmul_eq_mul,← h.fold]
  exact Finset.sum_congr rfl fun b _ ↦ by by_cases e : fr p • b.comp i = b.comp i <;> simp [h.active g,e]

lemma upper [IsTotallyComplex K] {A : Type*} [AddCommGroup A]
    {t : Finset (V K)} {q : D K →+ A}
    (hq : IsSmoothQuot t q) (e : ∀ᶠ v in cofinite, Split i v → q v.atom = 0) :
    Nat.card A ≤ Nat.card Q := by
  have := hq.finite
  have := night i
  have d := h.density_split.le (hq.density 0) (e.mono fun _ f _ ↦ f)
  exact_mod_cast (inv_le_inv₀ (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_pos.mpr Nat.card_pos)).mp d

omit [NumberField K] in
lemma rims_free [IsTotallyComplex K] (w : Rim L) : rims.Free Q w := by
  rw [← w.mk_embedding]
  generalize w.embedding = a
  intro g hg e
  change g • _ = _ at e
  rw [InfinitePlace.smul_mk] at e
  rcases InfinitePlace.mk_eq_iff.mp e.symm with e|e
  · ext x; apply a.injective; simpa using (DFunLike.congr_fun e (g x))
  · exact False.elim (IsTotallyComplex.complexEmbedding_not_isReal (a.comp i)
      (RingHom.ext fun x ↦ (DFunLike.congr_fun e (i x)).trans
        (congrArg a (h.fix _ (Q.inv_mem hg) x))))

end Cover

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

