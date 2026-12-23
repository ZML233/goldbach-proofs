import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureExportRadcomC04Full2b
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureExportRadcomC10C13f
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomC07C08

/-!
BSD desk C04Exact2: P15 provider layer over C04Exact/C04Full3/C04Full2b.

Carrier: BookData.Wire.card (C02/Book/Page.lean) inlined as a Mathlib-only
cardinality formula.

Exports:
* SeedC04.restrictionTheory : RestrictionTheory from [RFTransport] [RTheory] [KDTheory]
  (C04/Exact/Proof/Service.lean:29);
* SeedC04.SlotTheory, SeedC04.SlotAffine, SeedC03.Sheet.Ob.Colengths,
  SeedC03.Sheet.Table.{crossKer, PairOverlap, ThreeCollision, MaxEval,
  SharpRF.degree_slope, WeakRF.maxEval} and SeedC04.Band.Weighted
  (C04/Slot/Theory.lean + C04/Slot/Affine.lean);
* Sheet.Map cut/object helpers: ob_zero, cut_bot, cut_sup, cut_inf, cut_full,
  cut_map, cut_comap.

Not exported (see REPORT): rfTransport / rTheory (need the PreservesRF and
regular_of_ops proof stacks: C04/Slot/Ops/*, C04/Slot/SharpMap, Proof/Regular
+ Proof/{Morphism,Balanced,Pack,Degree}, C03/Coh/Saturation, Cat/Diagram/Wide),
RackAPI/RackMap, Generic/vertex-gv.
-/

noncomputable section

open scoped BigOperators Classical

open Filter
open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box SlotV RadialE SlotE rfNet Band)
open Conjectures.Bsd.SeedC07 (logPrime)

namespace Conjectures.Bsd

/-- Carrier: the number of bit words of length n is 2^n. -/
theorem ClosureExportRadcomC04Exact2 (n : ℕ) :
    Nat.card (Fin n → Bool) = 2 ^ n := by
  simp [Nat.card_eq_fintype_card]

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC04

namespace Band

/-- A band charge and its frequency-weighted version. -/
structure Weighted (I : Band) (m mν : Band → ℝ) : Prop where
  nonneg {J} (h : J ≤ I) : 0 ≤ m J
  lo {J} (h : J ≤ I) : m J * J.nuLo ≤ mν J
  hi {J} (h : J ≤ I) : mν J ≤ m J * J.nuHi
  add {J} (h : J ≤ I) {ι : Type} [Fintype ι] {f : ι → Band} (part : J.Subdivision f) :
    ∑ i, m (f i) = m J
  addν {J} (h : J ≤ I) {ι : Type} [Fintype ι] {f : ι → Band} (part : J.Subdivision f) :
    ∑ i, mν (f i) = mν J

end Band

/-- Sharp slopes: slot degrees are affine in duration. -/
class SlotAffine : Prop where
  slope {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.SharpRF P)
      (B : Box) (u v : ℝ) :
    W.d (F.S B v) - W.d (F.S B u) = F.ρ * B.vol * (v - u)

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC03.Sheet

namespace Map
variable {C D : Sheet} (F : C.Map D)

/-- Strict additive functors preserve the zero object. -/
theorem ob_zero [F.StrictAdd] : F.ob 0 = 0 := (inferInstance : F.StrictAdd).zero

theorem cut_bot [F.PP] : F.cut ⊥ = ⊥ := (inferInstance : F.PP).bot

theorem cut_sup [F.PP] (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V :=
  (inferInstance : F.PP).sup U V

theorem cut_inf [F.PP] {X : C.Ob} (hX : F.Dom X) {U V : C.Cut}
    (hU : U ≤ X.full) (hV : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  (inferInstance : F.PP).inf U V hX hU hV

theorem cut_full [F.PP] {X : C.Ob} (hX : F.Dom X) :
    F.cut X.full = (F.ob X).full :=
  (inferInstance : F.PP).full X hX

theorem cut_map [F.PP] (f : C.Arr) (U : C.Cut) (hs : F.Dom f.src) (ht : F.Dom f.tgt)
    (hU : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) :=
  (inferInstance : F.PP).map f U hs ht hU

theorem cut_comap [F.PP] (f : C.Arr) (U : C.Cut) (hs : F.Dom f.src) (ht : F.Dom f.tgt)
    (hU : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) :=
  (inferInstance : F.PP).comap f U hs ht hU

end Map

namespace Ob

/-- Lower and upper masked colengths. -/
structure Colengths {C : Sheet} (X : C.Ob) (L U : C.Cut → ℝ) : Prop where
  le {a} : a ≤ X.full → L a ≤ U a
  anti_L {a b} : a ≤ b → b ≤ X.full → L b ≤ L a
  anti_U {a b} : a ≤ b → b ≤ X.full → U b ≤ U a
  super_L {a b} : a ≤ X.full → b ≤ X.full → L a + L b ≤ L (a ⊔ b) + L (a ⊓ b)
  sub_U {a b} : a ≤ X.full → b ≤ X.full → U (a ⊔ b) + U (a ⊓ b) ≤ U a + U b

end Ob

namespace Table

open Conjectures.Bsd.SeedC04 (Band Box SlotAffine)
open Conjectures.Bsd.SeedC03.Coh (Place)

variable {W : Coh} [W.Here]

/-- Vanishing on box B at duration d inside slot M at duration D. -/
def crossKer (F : W.C.RF) (p : Nat.Primes) (w : ℝ)
    (M : Box) (D : ℝ) (B : Box) (d : ℝ) : W.C.Cut :=
  (Arr.comp (F.cross p d M B w) ((W.place p).down D d (F.S M w))).ker

/-- Two-band inclusion inside a common slot. -/
def PairOverlap (F : W.C.RF) (p : Nat.Primes) (w : ℝ) : Prop :=
  ∀ {I J : Band} (_ : J = I.translate (logPrime p))
    {M : Box} {D a b : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b)
    (_ : (a + b) * (logPrime p * I.nuHi) ≤ D)
    (_ : Box.Cross p D M (I.box (a + b))) (_ : Box.Cross p D M (J.box (a + b)))
    {c d : ℝ} (_ : 0 ≤ c) (_ : 0 ≤ d) (_ : d ≤ (a + b - c) * (logPrime p * I.nuLo)),
    F.crossKer p w M D (I.box a) D ⊓ F.crossKer p w M D (J.box b) D ≤
      F.crossKer p w M D (I.box c) d ⊓ F.crossKer p w M D (J.box c) d

/-- Three-band collision lower bound. -/
def ThreeCollision (F : W.C.RF) (p : Nat.Primes) (w : ℝ) : Prop :=
  ∀ {I J K : Band} (_ : J = I.translate (logPrime p)) (_ : K = J.translate (logPrime p))
    {M : Box} {D a b c H : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : 0 ≤ c) (_ : a + b + c ≤ H)
    (_ : H * (logPrime p * J.nuHi) ≤ D)
    (_ : Box.Cross p D M (I.box H)) (_ : Box.Cross p D M (J.box H))
    (_ : Box.Cross p D M (K.box H))
    {m mν : Band → ℝ} (_ : I.Weighted m mν)
    {L U : W.C.Cut → ℝ} (_ : ((W.place p).red D (F.S M w)).Colengths L U)
    (_ : ∀ (j : ℕ), j ≤ 2 → ∀ (I' : Band), I' ≤ I →
           ∀ t ∈ Set.Icc 0 H, ∀ d ∈ Set.Icc 0 D,
           let x := F.crossKer p w M D ((I'.translate (j * logPrime p)).box t) d
           L x = m I' * t * d ∧ U x = m I' * t * d),
    logPrime p * mν I * (a + p.val * b) * c ≤ L
      (F.crossKer p w M D (K.box c) D ⊔
       (F.crossKer p w M D (I.box a) D ⊓ F.crossKer p w M D (J.box b) D))

/-- Slot evaluation maximum principles. -/
structure MaxEval (F : W.C.RF) : Prop where
  joint_epi {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
    (disj : Pairwise fun i j ↦ (B i).band.Disj (B j).band)
    (mass : ∑ i, (B i).mass ≤ w) : (W.η.arr (F.joint B w)).Epi
  joint_mono {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
    (disj : Pairwise fun i j ↦ (B i).band.Disj (B j).band)
    (mass : w ≤ ∑ i, (B i).mass) : (W.η.arr (F.joint B w)).Mono
  eval_epi {B : Box} {w : ℝ} (mass : B.mass ≤ w) : (W.η.arr (F.eval B w)).Epi
  eval_mono {B : Box} {w : ℝ} (mass : w ≤ B.mass) : (W.η.arr (F.eval B w)).Mono

variable [SlotAffine] {P : GoodSet} {F : W.C.RF}

/-- Slope of slot degrees under the sharp bounds. -/
theorem SharpRF.degree_slope (h : F.SharpRF P) (B : Box) (u v : ℝ) :
    W.d (F.S B v) - W.d (F.S B u) = F.ρ * B.vol * (v - u) :=
  SlotAffine.slope h B u v

end Table

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC04

/-- Slot evaluation theory: max principles, upgrade, overlap and collision. -/
class SlotTheory : Prop where
  maxEval {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P) : F.MaxEval
  upgrade {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P)
    (lower : ∀ (B : Box) (p : Nat.Primes), p ∈ P → ∀ u v, u ≤ v →
      ((F.slot B).rad p u v).im ≤ (W.place p).power (B.lowDepth p (v - u)) (F.S B v))
    (slope : ∀ (B : Box) (u v : ℝ), u ≤ v →
      W.d (F.S B v) - W.d (F.S B u) ≤ F.ρ * B.vol * (v - u)) :
    F.SharpRF P
  pairOverlap {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (w : ℝ) : F.PairOverlap p w
  threeCollision {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (w : ℝ) : F.ThreeCollision p w

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC03.Sheet.Table

open Conjectures.Bsd.SeedC04 (SlotTheory)

/-- Maximum principles from the slot theory. -/
theorem WeakRF.maxEval [SlotTheory] {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) : F.MaxEval :=
  SlotTheory.maxEval h

end Conjectures.Bsd.SeedC03.Sheet.Table

namespace Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh (RTheory KDTheory)

/-- The restriction theory instance from transport, regularity and KD theory
(C04/Exact/Proof/Service.lean:29). -/
theorem restrictionTheory [RFTransport] [RTheory] [KDTheory] : RestrictionTheory where
  regular_here W _ _ _ P := by
    have := KDTheory.kd W P
    exact RTheory.regular W P

end Conjectures.Bsd.SeedC04
