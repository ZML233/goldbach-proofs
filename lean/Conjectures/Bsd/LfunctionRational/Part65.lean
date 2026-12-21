import Conjectures.Bsd.LfunctionRational.Part64
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Moments.ComplexMGF

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Zeta.Mellin -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory NumberField Module
open scoped ENNReal

variable (K : Type*) [Field K] [NumberField K]

open Classical in

def k : ℕ := if ∃ w : InfinitePlace K, w.IsReal then 2 else 1

def d : ℝ := finrank ℚ K
def copies := Fintype.card (InfinitePlace K)
def C : ℝ := d K / 2 * (rdLog K - log (2*π / k K))

lemma d_pos : 0 < d K := deg_cast_pos K

lemma k_cases : k K = 1 ∨ k K = 2 := by unfold k; split <;> simp

lemma k_pos : 0 < (k K : ℝ) := by focus (rename_i _ri0 _ri1; exact (@Classical.byContradiction (@LT.lt Real instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@Nat.cast Real instNatCast (@k K _ri0 _ri1))) fun h ↦ let _d0 : Real → Prop := @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.eq; let _d1 : Real → Real → Real := @Cash.Proof.node Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d2 : Cash.Proof.Q → Real → Real := @Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d3 : Real → Real := _d2 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)); let _d4 : Real := @Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d5 : Real := _d3 _d4; let _d6 : Real → Real := _d2 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)); let _d7 : Real := @Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (nat_lit 1) _d4; let _d8 : Real := _d6 _d7; let _d9 : Real := _d1 _d5 _d8; let _d10 : Real := _d2 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) _d4; let _d11 : Real := _d1 _d10 _d8; have _d12 : ∀ (k : Cash.Proof.Kind) (x y r : Real), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) y x) r → @Cash.Proof.cmp Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) k x y → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) k r := @Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d13 : ∀ (y r : Real), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) y (@Nat.cast Real instNatCast (@k K _ri0 _ri1))) r → @Cash.Proof.cmp Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) Cash.Proof.Kind.eq (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) y → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.eq r := _d12 Cash.Proof.Kind.eq (@Nat.cast Real instNatCast (@k K _ri0 _ri1)); have _d14 : ∀ (x y p q r : Real), @Eq Real x p → @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))))) y) q → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) p q r → @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) x y) r := @Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d15 : ∀ (n : Nat), @Eq Real (@Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddGroupWithOne.toAddMonoidWithOne Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))) n) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) := @Cash.Proof.normNat Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d16 : Real := _d3 _d7; have _d17 : ∀ (m : Real) (a b : Cash.Proof.Q), @Eq Bool (Cash.Proof.okAdd a b (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) true → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a m) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b m) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) := @Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d18 : ∀ (a b : Cash.Proof.Q), @Eq Bool (Cash.Proof.okAdd a b (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) true → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) := _d17 _d7; have _d19 : @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))))) (@Nat.cast Real instNatCast (@k K _ri0 _ri1))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) := @Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) _d16 _d8 (@Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1))) (_d18 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)); have _d20 : ∀ (x y : Real), @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y (@Cash.Proof.node Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y) := @Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d21 : ∀ (y : Nat), @Cash.Proof.cmp Nat (@Cash.Embedding.order Nat Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.embeddingNat Real instField linearOrder instIsStrictOrderedRing)) Cash.Proof.Kind.eq (@k K _ri0 _ri1) y → @Cash.Proof.cmp Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) Cash.Proof.Kind.eq (@Cash.Embedding.send Nat Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.embeddingNat Real instField linearOrder instIsStrictOrderedRing) (@k K _ri0 _ri1)) (@Cash.Embedding.send Nat Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.embeddingNat Real instField linearOrder instIsStrictOrderedRing) y) := @Cash.Proof.sendCmp Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Nat (@Cash.embeddingNat Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.eq (@k K _ri0 _ri1); have _d22 : @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) → False := @Cash.Proof.hfalse Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d23 : ∀ (a b : Cash.Proof.Kind) (x y r : Real), @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a x → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b y → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y r → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (a.add b) r := @Cash.Proof.hadd Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d24 : Real := @Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d25 : ∀ (x : Real), @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) x x := @Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d26 : @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Kind.ge.add Cash.Proof.Kind.gt) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) := _d23 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _d8 _d16 _d24 (_d12 Cash.Proof.Kind.ge (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) _d8 (_d14 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) _d24 _d8 _d8 (@Cash.Proof.normZero Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) _d19 (_d25 _d8)) (@Cash.Proof.negLT Real linearOrder (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) h)); have _d27 : ∀ (x y r : Real), @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt x → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.eq y → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y r → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Kind.gt.add Cash.Proof.Kind.eq) r := _d23 Cash.Proof.Kind.gt Cash.Proof.Kind.eq; let _d28 : Real := _d6 _d4; let _d29 : Real := _d1 _d28 _d16; have _d30 : ∀ (a : Cash.Proof.Q), @Eq Bool ((a.n.add (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).ble a.p) true → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) := @Cash.Proof.hpos Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d31 : @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) := _d30 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true); have _d32 : ∀ (x y r : Real), @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.eq x → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y r → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.eq r := @Cash.Proof.heqMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d33 : ∀ (x y u s t r : Real), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x u s → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) y u t → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) s t r → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.node Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y) u r := @Cash.Proof.mulL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d34 : ∀ (m n r : Real) (a b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) m n r → @Eq Bool (Cash.Proof.okMul a b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a m) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b n) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) c r) := @Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d35 : ∀ (a b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) → @Eq Bool (Cash.Proof.okMul a b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) c (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) := _d34 _d4 _d4 _d4; have _d36 : ∀ (b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) → @Eq Bool (Cash.Proof.okMul (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) c (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) := _d35 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)); have _d37 : @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) := @Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d4; have _d38 : @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) := _d34 _d7 _d4 _d7 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.epsR Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d7) (@Eq.refl Bool true); have _d39 : ∀ (x y u t r : Real), @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) u x t → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) t y r → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) u (@Cash.Proof.node Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y) r := @Cash.Proof.right0 Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); @Or.elim (_d0 _d9) (_d0 _d11) False (@Or.imp (@Eq Nat (@k K _ri0 _ri1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (_d0 _d9) (@Eq Nat (@k K _ri0 _ri1) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (_d0 _d11) (fun h ↦ _d13 (@Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddGroupWithOne.toAddMonoidWithOne Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real instField))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) _d9 (_d14 (@Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddGroupWithOne.toAddMonoidWithOne Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real instField))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) _d5 _d8 _d9 (_d15 (nat_lit 1)) _d19 (_d20 _d5 _d8)) (_d21 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) h)) (fun h ↦ _d13 (@Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddGroupWithOne.toAddMonoidWithOne Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real instField))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) _d11 (_d14 (@Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddGroupWithOne.toAddMonoidWithOne Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real instField))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real instNatCast (@k K _ri0 _ri1)) _d10 _d8 _d11 (_d15 (nat_lit 2)) _d19 (_d20 _d10 _d8)) (_d21 (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) h)) (@k_cases K _ri0 _ri1)) (fun h ↦ _d22 (_d26 (_d27 _d5 _d29 _d16 _d31 (_d32 _d9 _d28 _d29 h (_d33 _d5 _d8 _d28 _d28 _d16 _d29 (_d36 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _d37 (@Eq.refl Bool true)) _d38 (_d20 _d28 _d16))) (_d39 _d28 _d16 _d5 _d24 _d16 (_d17 _d4 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (_d25 _d16))) (_d18 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)))) fun h ↦ _d22 (_d26 (_d27 _d10 (_d1 (_d2 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) _d4) _d16) _d16 (@Cash.Proof.hmul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt Cash.Proof.Kind.gt _d5 _d10 _d10 _d31 (_d30 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) (_d36 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) _d37 (@Eq.refl Bool true))) (_d32 _d11 _d28 (_d1 (_d2 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) _d4) _d16) h (_d33 _d10 _d8 _d28 (_d2 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) _d4) _d16 (_d1 (_d2 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) _d4) _d16) (_d35 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) _d37 (@Eq.refl Bool true)) _d38 (_d20 (_d2 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) _d4) _d16))) (_d39 (_d2 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) _d4) _d16 _d10 _d24 _d16 (_d17 _d4 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) (@Eq.refl Bool true)) (_d25 _d16))) (_d18 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)))))

lemma k_rat : k ℚ = 2 := ite_eq_left ⟨.mk (Rat.castHom _),
  InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim ..))⟩

lemma k_complex [IsTotallyComplex K] : k K = 1 := by
  refine ite_eq_right ?_
  rintro ⟨w,h⟩
  have : w.mult = 2 := IsTotallyComplex.mult_eq w
  exact (by decide : ¬ (1:ℕ) = 2) ((InfinitePlace.mult_isReal ⟨w,h⟩).symm.trans this)

variable [IsGalois ℚ K]

lemma mult_k (w : InfinitePlace K) : w.mult * k K = 2 := by
  classical
  unfold k
  split
  · next h =>
      obtain ⟨v,hv⟩ := h
      have hw : w.IsReal := by
        obtain ⟨σ,h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
          v.embedding w.embedding (Subsingleton.elim ..)
        rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff] at hv
        rw [← InfinitePlace.mk_embedding w, ← h, InfinitePlace.isReal_mk_iff]
        exact hv.comp _
      simp [InfinitePlace.mult, hw]
  · next h =>
      have hw : ¬ w.IsReal := fun hw ↦ h ⟨w,hw⟩
      simp [InfinitePlace.mult, hw]

lemma copies_eq : (copies K : ℝ) = d K * k K / 2 := by
  rw [eq_div_iff (by norm_num)]
  unfold d copies
  norm_cast
  rw [← InfinitePlace.sum_mult_eq, Finset.sum_mul]
  simp [mult_k]

lemma mult_val (w : InfinitePlace K) : (w.mult : ℝ) = 2 / k K := by
  rw [eq_div_iff (k_pos K).ne']
  exact_mod_cast mult_k K w

lemma log_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, exp (2*a*x - r*(exp x)^2)) = exp (-a * log r) * Gamma a / 2 := by
  rw [eq_div_iff (by norm_num), ← integral_mul_const]
  rw [show exp (-a * log r) = (1/r)^a by
    rw [Real.rpow_def_of_pos (by positivity), one_div, log_inv]; congr 1; ring]
  rw [← integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  have him : (fun x : ℝ ↦ exp (2*x)) '' univ = Ioi 0 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨log y / 2, trivial, by
      beta_reduce; rw [mul_div_cancel₀ _ (by simp), exp_log hy]⟩⟩
    rintro ⟨x,-,rfl⟩; exact exp_pos _
  rw [← him, integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (f := fun x ↦ exp (2*x))
    (f' := fun x ↦ exp (2*x) * (2*1))
    (fun x _ ↦ ((hasDerivAt_id' x).const_mul 2).exp.hasDerivWithinAt)
    (fun x _ y _ h ↦ exp_le_exp.mpr (by linarith)), setIntegral_univ]
  congr 1; funext x
  rw [Real.rpow_def_of_pos (exp_pos _), log_exp, smul_eq_mul, mul_one,
    mul_right_comm (exp (2*x)), ← exp_add, ← exp_add, two_mul x, exp_add x]
  congr 2; ring

def infFactor (s : ℝ) :=
  exp (C K * s) * (Gamma (s / k K) / 2)^copies K

omit [IsGalois ℚ K] in
lemma infFactor_pos {s : ℝ} (hs : 0 < s) : 0 < infFactor K s := by
  have := Gamma_pos_of_pos (div_pos hs (k_pos K))
  unfold infFactor; positivity

lemma cell_mellin (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫ y : Y K, exp (s * deg J y) * Point.weight y) =
      infFactor K s * exp (s * mass J) := by
  let r := 2*π / k K
  have hr : 0 < r := by have := k_pos K; unfold r; positivity
  let a := s / k K
  have ha : 0 < a := div_pos hs (k_pos K)
  let c := s * (offset K + mass J)
  have cell (y) : exp (s * deg J y) * Point.weight y = exp c *
      ∏ w, exp (2*a*y w - r*(exp (y w))^2) := by
    rw [Point.weight, ← exp_add, ← exp_sum, ← exp_add, deg,
      mul_add, add_assoc, sumArch, sumArch,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun w _ ↦ by rw [mult_val]; unfold a r; ring
  simp_rw [cell]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (f := fun (_ : InfinitePlace K) x ↦ exp (2*a*x - r*(exp x)^2))]
  rw [Finset.prod_const, Finset.card_univ, log_integral ha hr, mul_div_assoc, mul_pow,
    ← exp_nat_mul, ← mul_assoc, ← exp_add, infFactor, mul_right_comm (exp (C K * s)),
    ← exp_add]
  congr 2
  rw [← copies, copies_eq]
  unfold c a r C offset d
  have := k_pos K
  field_simp; ring

open Classical in
lemma cell_charge (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫⁻ y : Y K, ep (s * Point.b ⟨J,y⟩) * Point.W ⟨J,y⟩) =
      if 1 ≤ J then ENNReal.ofReal (infFactor K s) * ep (s * mass J) else 0 := by
  simp only [Point.W]
  split
  · have hi : Integrable (fun y ↦ exp (s * deg J y) * Point.weight y) := by
      by_contra hn
      exact (mul_pos (infFactor_pos K hs) (exp_pos _)).ne'
        ((cell_mellin K J hs).symm.trans (integral_undef hn))
    rw [ep, ← ENNReal.ofReal_mul (infFactor_pos K hs).le, ← cell_mellin K J hs,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (exp_pos _).le (exp_pos _).le)]
    simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
    rfl
  · simp

omit [IsGalois ℚ K] in
lemma tsum_entire (f : FI K → ℝ≥0∞) :
    (∑' J, {J : FI K | 1 ≤ J}.indicator f J) =
      ∑' I : II K, f (entire I).val := by
  rw [← tsum_subtype]
  exact (entire.tsum_eq (fun J ↦ f J.val)).symm

lemma moment_mellin {s : ℝ} (hs : 0 < s) :
    moment K s = ENNReal.ofReal (infFactor K s) *
      ∑' I : II K, ep (-s * log (Ideal.absNorm I.val)) := by
  classical
  rw [moment, lintegral_charge K (show Measurable (fun t ↦ ep (s*t)) from continuous_ep.measurable.fun_comp (measurable_const.fun_mul measurable_id)),
    Point.integrate
      ((continuous_ep.measurable.fun_comp
        (measurable_const.fun_mul Point.meas_b)).fun_mul Point.meas_W)]
  simp_rw [cell_charge K _ hs]
  refine (tsum_entire K (fun J ↦ ENNReal.ofReal (infFactor K s) *
    ep (s * mass J))).trans ?_
  simp_rw [entire_mass, mul_neg, neg_mul, ENNReal.tsum_mul_left]

end OAI.NumberTheory.RankCircuits.Zeta
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Total -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Zeta Real MeasureTheory
open scoped ComplexConjugate

variable (K : Type) [Field K] [NumberField K]

def slots := Fintype.card (InfinitePlace K)

lemma slots_pos : 0 < slots K := Fintype.card_pos

lemma slots_double [IsTotallyComplex K] : slots K * 2 = deg K := by
  rw [deg, ← InfinitePlace.sum_mult_eq]
  simp [IsTotallyComplex.mult_eq, slots]

variable {K}

lemma countable_D : Countable (D K) := by
  have h : Countable (V K) := Set.countable_univ_iff.mp
    ((Set.countable_iUnion (fun p ↦ (above K p).countable_toSet)).mono
      (fun v _ ↦ Set.mem_iUnion.mpr ⟨v.p, mem_above.mpr rfl⟩))
  unfold D
  infer_instance

lemma pt_weigh {f : Point K → ℂ} (mf : Measurable f)
    {a : Y K → ℂ} (ha : Integrable a)
    {c : D K → ℂ} {C : ℂ} (hc : HasSum c C)
    (he : ∀ J t, f (pt J t) = a t * c J) :
    Integrable f Point.vol ∧ (∫ p, f p ∂Point.vol) = (∫ t, a t) * C := by
  rw [vol_pt]
  have : Countable (D K) := countable_D
  have h : Integrable f (Measure.sum (fun J ↦ volume.map (pt J))) := by
    refine integrable_sum_measure (fun J ↦
      (integrable_map_measure mf.aestronglyMeasurable (pt_meas J).aemeasurable).mpr
        (by simpa [Function.comp_def, he] using ha.mul_const (c J))) ?_
    simp_rw [integral_map (pt_meas _).aemeasurable mf.norm.aestronglyMeasurable, he, norm_mul,
      integral_mul_const]
    exact hc.summable.norm.mul_left _
  refine ⟨h, ?_⟩
  rw [integral_sum_measure h]
  simp_rw [integral_map (pt_meas _).aemeasurable mf.aestronglyMeasurable,
    he, integral_mul_const, tsum_mul_left, hc.tsum_eq]

def fringe (s : ℝ) (t : Y K) := exp (s * sumArch t) * Point.weight t

variable [IsTotallyComplex K]


lemma fringe_int {s : ℝ} (hs : 0 < s) :
    (∫ t : Y K, (fringe s t : ℂ)) = diskGamma s ^ slots K / 2 ^ slots K := by
  have cell (t : Y K) : fringe s t =
      ∏ w, exp (2*s*t w - (2*π)*(exp (t w))^2) := by
    rw [fringe, Point.weight, ← exp_add, ← exp_sum, sumArch, sumArch,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [IsTotallyComplex.mult_eq]; push_cast; ring
  rw [integral_complex_ofReal]
  simp_rw [cell]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun (_ : InfinitePlace K) x ↦ exp (2*s*x - (2*π)*(exp x)^2)),
    Finset.prod_const, Finset.card_univ, log_integral hs (by positivity),
    diskGamma, Seed.wave, slots, ← div_pow]
  push_cast
  rw [neg_mul, mul_neg]
  rw [Complex.Gamma_ofReal]

namespace Hecke
variable (H : Hecke K)

def lambda := completed H.echo (slots K) H.cond

lemma total {s : ℝ} (hs : 1 < s) :
    Integrable (H.rain (fun r ↦ wave r s)) Point.vol ∧
    (∫ p, H.rain (fun r ↦ wave r s) p ∂Point.vol) = H.lambda s / 2 ^ slots K := by
  have pos : 0 < s := one_pos.trans hs
  have hi : Integrable (fun t : Y K ↦ (fringe s t : ℂ)) := by
    by_contra nh
    exact div_ne_zero (pow_ne_zero _ (diskGamma_ne (s := s) pos)) (pow_ne_zero _ (by norm_num))
      ((fringe_int pos).symm.trans (integral_undef nh))
  have h := pt_weigh
    (H.rain_meas (g := fun r ↦ wave r s) (by unfold Seed.wave; fun_prop)) hi
    (((Equiv.neg (D K)).hasSum_iff.mpr
      (Paint.hasSum H.F.bad H.χ (s := s) hs)).mul_left (scale H.cond s))
    (fun J t ↦ by
      simp only [rain,b_pt,drip,pj_pt,pt_y,fringe,Function.comp_apply,
        show Equiv.neg _ J = -J from rfl,D.ln_neg,wave_add]
      rw [Complex.ofReal_neg,neg_mul_neg,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul]
      unfold scale Seed.wave; ring)
  rw [fringe_int pos] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [lambda,completed,echo,zpow_natCast]; ring

lemma unit : ‖H.root‖ = 1 :=
  H.rain_unit (g := fun r ↦ wave r ((2:ℝ):ℂ)) (by unfold Seed.wave; fun_prop) (by
    rw [(H.total (by norm_num : (1:ℝ) < 2)).2]
    exact div_ne_zero (completed_ne _ _ _ (by norm_num)) (pow_ne_zero _ (by norm_num)))

omit [IsTotallyComplex K] in
lemma drip_base (p : Point K) :
    (0 : Hecke K).drip p = p.W.toReal ∧ p.W ≠ ⊤ := by
  induction p using pt_rec
  rename_i J t
  have hj : 1 ≤ J.fi ↔ 0 ≤ -J := by rw [← D.fi_zero,D.fi_le,neg_nonneg]
  simp [drip, Point.W, pt, pj, hj, Paint.ink, Paint.val, Away]
  split <;> simp [ENNReal.toReal_ofReal (show 0 ≤ Point.weight t from (exp_pos _).le)]

lemma base_total {s : ℝ} (hs : 1 < s) : moment K s < ⊤ ∧
    ((moment K s).toReal : ℂ) = (0 : Hecke K).lambda s / 2 ^ slots K := by
  let r (p : Point K) := exp (s * p.b) * p.W.toReal
  have hr (p) : 0 ≤ r p := by unfold r; positivity
  have h := (0 : Hecke K).total hs
  have g : (0 : Hecke K).rain (fun x ↦ wave x s) = fun p ↦ (r p : ℂ) := by
    funext p
    simp [rain, Seed.wave, b, (drip_base p).1, r]
  rw [g] at h
  have hi : Integrable r Point.vol := h.1.re
  have e : ENNReal.ofReal (∫ p, r p ∂Point.vol) = moment K s := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hr),
      moment, lintegral_charge K (show Measurable (fun t ↦ ep (s*t)) from continuous_ep.measurable.fun_comp (measurable_const.fun_mul measurable_id))]
    simp only [r, ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_toReal (drip_base _).2, ep]
  rw [← e, ENNReal.toReal_ofReal (integral_nonneg hr), ← integral_complex_ofReal]
  exact ⟨ENNReal.ofReal_lt_top,h.2⟩
end Hecke
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Zeta.Xi -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal


def cut (μ : Measure ℝ) (S : Set ℝ) (s : ℝ) :=
  ∫⁻ t in S, ep (s*t) ∂μ

lemma cut_add (μ ν : Measure ℝ) (S) (s) :
    cut (μ+ν) S s = cut μ S s + cut ν S s := by
  simp [cut]

lemma cut_neg {s : ℝ} (h : 0 < s) :
    cut volume (Iic 0) s = ENNReal.ofReal s⁻¹ := by
  unfold cut ep
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic h _)
    (Eventually.of_forall fun _ ↦ (exp_pos _).le), integral_exp_mul_Iic h]
  simp

lemma cut_pos {s : ℝ} (h : 1 < s) :
    cut volume (Ici 0) (1-s) = ENNReal.ofReal (s-1)⁻¹ := by
  have h' : 1 - s < 0 := by linarith
  unfold cut ep
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h' _)
      (Eventually.of_forall fun _ ↦ (exp_pos _).le),
    integral_exp_mul_Ioi h', mul_zero, exp_zero, ← neg_div_neg_eq, neg_neg, neg_sub, one_div]

variable (K : Type*) [Field K] [NumberField K]

lemma cut_reflect (s : ℝ) :
    cut (haar K + charge K) (Iic 0) s = cut (haar K + charge K) (Ici 0) (1-s) := by
  unfold cut
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
    reflect K ((show Measurable (fun t ↦ ep (s*t)) from continuous_ep.measurable.fun_comp (measurable_const.fun_mul measurable_id)).indicator measurableSet_Iic)]
  congr 1; funext t
  by_cases ht : 0 ≤ t
  · simp only [indicator_of_mem (show -t ∈ Iic 0 by simpa),
      indicator_of_mem (show t ∈ Ici 0 by simpa), ← ep_add]
    congr 1; ring
  · simp [ht]

lemma cut_haar (h : moment K 2 < ⊤) (S) (s) :
    cut (haar K) S s = ENNReal.ofReal (pole K) * cut volume S s := by
  simp [cut, haar_eq K h]

lemma moment_reflect (h : moment K 2 < ⊤) {s} (hs : 1 < s) :
    moment K s = ENNReal.ofReal (pole K) * ENNReal.ofReal (s*(s-1))⁻¹ +
      (cut (charge K) (Ici 0) s + cut (charge K) (Ici 0) (1-s)) := by
  have h0 : 0 < s := by linarith
  have h1 : 0 < s-1 := by linarith
  have h2 := cut_reflect K s
  rw [cut_add, cut_add, cut_haar K h, cut_haar K h, cut_neg h0, cut_pos hs] at h2
  rw [show (s-1)⁻¹ = s⁻¹ + (s*(s-1))⁻¹ by field_simp; ring,
    ENNReal.ofReal_add (by positivity) (by positivity), mul_add, add_assoc] at h2
  have h3 := (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)).mp h2
  have hp : moment K s = cut (charge K) (Iic 0) s + cut (charge K) (Ici 0) s := by
    have : NullSingletonClass (charge K) := ⟨charge_atomless K h⟩
    unfold cut moment
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← compl_Iic,
      lintegral_add_compl _ measurableSet_Iic]
  rw [hp, h3]
  ac_rfl


def ray := complexMGF id ((charge K).restrict (Ici 0))


def xi (s : ℂ) := (pole K : ℂ) + s * (s-1) * (ray K s + ray K (1-s))

lemma xi_symm (s : ℂ) : xi K (1-s) = xi K s := by
  rw [xi, xi, sub_sub_cancel]; ring

lemma xi_one : xi K 1 = pole K := by simp [xi]

lemma cut_le_moment {s t : ℝ} (h : s ≤ t) :
    cut (charge K) (Ici 0) s ≤ moment K t := by
  refine le_trans (b := cut (charge K) (Ici 0) t)
    (lintegral_mono_ae ?_) (setLIntegral_le_lintegral ..)
  exact ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
    ep_mono (mul_le_mul_of_nonneg_right h hx)

lemma mgf_eq_cut (s : ℝ) :
    mgf id ((charge K).restrict (Ici 0)) s = (cut (charge K) (Ici 0) s).toReal := by
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (exp_pos _).le)
    (by fun_prop)]
  rfl

lemma ray_real (s : ℝ) : ray K s = (cut (charge K) (Ici 0) s).toReal := by
  rw [ray, complexMGF_ofReal, mgf_eq_cut]

lemma ray_bound {s : ℂ} {x : ℝ} (h : s.re ≤ x) (hx : moment K x < ⊤) :
    ‖ray K s‖ ≤ (moment K x).toReal := by
  refine norm_complexMGF_le_mgf.trans ?_
  rw [mgf_eq_cut]
  exact ENNReal.toReal_mono hx.ne (cut_le_moment K h)

def FinMoments := ∀ s, 1 < s → moment K s < ⊤

lemma entire_ray (h : FinMoments K) : Differentiable ℂ (ray K) := by
  intro s
  refine (analyticAt_complexMGF ?_).differentiableAt
  have hI : integrableExpSet id ((charge K).restrict (Ici 0)) = univ := by
    refine eq_univ_of_forall fun x ↦ ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (exp_pos _).le)]
    exact (cut_le_moment K (le_max_left x 2)).trans_lt (h _ (by grind))
  simp [hI]

lemma entire_xi (h : FinMoments K) : Differentiable ℂ (xi K) := by
  have := entire_ray K h
  unfold xi; fun_prop

lemma xi_real (h : FinMoments K) {s : ℝ} (hs : 1 < s) :
    xi K s = ↑(s*(s-1) * (moment K s).toReal) := by
  rw [xi, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ray_real, ray_real]
  norm_cast
  rw [moment_reflect K (h 2 (by norm_num)) hs]
  have hp : 0 < s*(s-1) := by nlinarith
  have h1 := ((cut_le_moment K (le_refl s)).trans_lt (h s hs)).ne
  have h2 := ((cut_le_moment K (show 1-s ≤ s by linarith)).trans_lt (h s hs)).ne
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add h1 h2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ pole K from ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (by positivity)]
  grind

end OAI.NumberTheory.RankCircuits.Zeta
end
end
end


