import Conjectures.Erdos.Oai14OrderTriple.Bundle
import Conjectures.Erdos.Oai14OrderTriple.Neutral
import Conjectures.Erdos.Oai14OrderTriple.Pivots

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
OAI/NumberTheory/Beal/WindowPrice/Reduce. Limits of common angular tap extensions.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
section Grow

variable {J' T : Sector} (a : Tap K A) (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)

def grow : Tap K (A.prod (Env.atom T (ModO K a.m))) :=
  ⟨⟨a.cut.I, J', hi⟩, fun z => (modO_surjective (modO a.m (a.x z.1) + z.2)).choose,
    by
      intro x y e
      dsimp only
      rw [a.typed e.1, e.2 (s.right_le.trans hi)],
    a.m⟩

variable  [Finite X] [Nonempty X]

theorem grow_cost [NeZero a.m]
    {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ) (t : Test K A) (h : ℝ) :
    b.cost (t.pull Env.local_fst + Test.tap (grow a s hi) h) =
      b.cost (t + Test.tap a h) +
        T.mass * max h 0 * Real.log (Nat.card (ModO K a.m)) := by
  refine hb.eq (.cost _) (.add (.cost _) (.const _)) fun L => ?_
  rw [← Asymptotic.const_inj (u := L.U), map_add, L.const_testPrice, L.const_testPrice]
  simp only [Test.read_add, Test.read_tap, Test.read_pull]
  rcases le_total h 0 with hh|hh
  · rw [Tap.read_bot _ _ hh, Tap.read_bot _ _ hh, sup_bot_eq, sup_bot_eq]
    simpa [hh] using Read.cost_left (fun _ => Env.atom T (ModO K a.m)) (t.read L)
  rw [max_eq_left hh]
  simp only [Tap.read, grow]
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simp only [(modO_surjective _).choose_spec]
  exact grow_mask _ (a.typed.post (modO a.m)) s hi hh

end Grow

section
variable [Finite X] [Nonempty X]
lemma tap_limit {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0) :
    Tendsto (fun n => b.cost (t + Test.tap {a with m := n+1} h)) atTop
      (𝓝 (b.cost (t + Test.tap a h))) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hxy, hy⟩ := exists_between hx
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (Read.tapMod_ub a.typed h _ (sub_pos.mpr hy))] with n hn
    refine hxy.trans_le (sub_le_sub_iff_left (b.cost (t + Test.tap a h)) |>.mp ?_)
    refine sub_le_iff_le_add'.mpr (hb.le (.cost _) (.add (.cost _) (.const _))
      (fun L => L.testPrice_le_of_ub ?_))
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact (hn L.series).sup_left _
  · refine .of_forall fun n =>
      lt_of_le_of_lt (hb.le (.cost _) (.cost _) (fun L => L.testPrice_le ?_)) hx
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact sup_le_sup_left (Read.tapMod_dvd a.typed (dvd_zero _)) _


end
def gaps (I J : Sector) : ℕ :=
  (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1

lemma grow_sector {I J : Sector} (h : J ≤ I) (hne : J ≠ I) :
    ∃ J' T : Sector, J'.Bisect J T ∧ J' ≤ I ∧ gaps I J' < gaps I J := by
  obtain ⟨hl, hu⟩ := Sector.le_iff.mp h
  rcases hl.eq_or_lt with he | hlt
  · have hlt : J.hi < I.hi := hu.lt_of_ne (fun e => hne (Sector.ext he.symm e))
    obtain ⟨T, ht⟩ := Sector.split_of_left he hlt
    exact ⟨I, T, .inl ht, le_rfl, by simp [gaps, he, hlt.ne]⟩
  · let J' : Sector := ⟨I.lo, J.hi, hlt.trans J.lt⟩
    obtain ⟨T, ht⟩ := Sector.split_of_right (I := J') hlt rfl
    exact ⟨J', T, .inr ht, Sector.le_iff.mpr ⟨le_rfl, hu⟩,
      by simp [J', gaps, hlt.ne']⟩

def weight : Cmd K A → ℕ
  | .win _ _ => 0
  | .tap a => gaps a.cut.I a.cut.J + (if a.m = 0 then 1 else 0)

def fuel : Test K A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => weight ch.1)

omit [NumberField K] in
lemma fuel_run (c : Cmd K A) (h : ℝ) : fuel (Test.run c h) = weight c := by
  simp [fuel, Test.run]

omit [NumberField K] in
lemma fuel_pull (t : Test K A)
    {Y : Type} {E : Env Y} {f} (hf : E.Local A f) :
    fuel (t.pull hf) = fuel t := by
  induction t using Test.induct2 <;> simp_all [fuel_run, weight]; rfl

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
A common tap can be approximated on both sides of the window inequality.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Finset
variable {P : PriceSystem K} {κ fee : ℝ} {V : Finset (FinPlace K)}
  [Finite X] [Nonempty X] {a b t : Test K A} {x : Tap K A} {h : ℝ}

def Estimate (P : PriceSystem K) (κ : ℝ) (V : Finset (FinPlace K))
    (a b t : Test K A) (fee : ℝ) : Prop :=
  (∑ v ∈ V, v.place.weight * (P.C.cost (a+t) - (P.W v κ).cost (a+t))) ≤
    P.C.cost (b+t) - P.C.cost (a+t) + fee

lemma estimate_limit (hk : 0 < κ) (hx : x.m = 0)
    (ih : ∀ n : ℕ, Estimate P κ V a b (t+Test.tap {x with m:=n+1} h) fee) :
    Estimate P κ V a b (t+Test.tap x h) fee := by
  simp only [Estimate,← add_assoc] at ih ⊢
  have ha := tap_limit P.C_transfer (a+t) x h hx
  have hb := tap_limit P.C_transfer (b+t) x h hx
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum V (fun v _ =>
    (ha.sub (tap_limit (P.W_transfer v hk) (a+t) x h hx)).const_mul v.place.weight))
    ((hb.sub ha).add_const fee) (.of_forall ih)

lemma estimate_grow (hk : 0 < κ) [NeZero x.m] {J' T : Sector}
    (s : J'.Bisect x.cut.J T) (hi : J' ≤ x.cut.I)
    (ih : Estimate P κ V (a.pull Env.local_fst) (b.pull Env.local_fst)
      (t.pull Env.local_fst+Test.tap (grow x s hi) h) fee) :
    Estimate P κ V a b (t+Test.tap x h) fee := by
  simpa only [Estimate,← add_assoc,← map_add,grow_cost x s hi P.C_transfer,
    grow_cost x s hi (P.W_transfer _ hk), add_sub_add_right_eq_sub] using ih

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Extending a two-test estimate from literal readings to all finite lists of common taps.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Finset
variable {P : PriceSystem K} {κ fee : ℝ} {V : Finset (FinPlace K)}
  [Finite X] [Nonempty X] {a b t : Test K A} {x : Tap K A} {h : ℝ}

abbrev PairRule (K : Type) [Field K] :=
  ∀ ⦃X : Type⦄ [Finite X] [Nonempty X] ⦃A : Env X⦄, Test K A → Test K A → Prop

def Holds (R : PairRule K) (P : PriceSystem K) (κ : ℝ)
    (V : Finset (FinPlace K)) (fee : ℝ) : Prop :=
  ∀ ⦃X : Type⦄ [Finite X] [Nonempty X] ⦃A : Env X⦄ ⦃a b t : Test K A⦄,
    R a b → t.Taps → t.Literal → Estimate P κ V a b t fee

def Stable (R : PairRule K) : Prop :=
  ∀ ⦃X Y : Type⦄ [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] ⦃A : Env X⦄ (B : Env Y)
      ⦃a b : Test K A⦄, R a b →
    R (a.pull (Env.local_fst (B:=B))) (b.pull Env.local_fst)

lemma extend (R : PairRule K) (hk : 0 < κ) (hr : Stable R) (hp : Holds R P κ V fee)
    (hab : R a b) (ht : t.Taps) : Estimate P κ V a b t fee := by
  induction he : fuel t using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · exact hp hab ht hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨x,d,hm,hbad⟩ := hl
    obtain ⟨t',ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Test.tap x d at ht'
    subst t
    have ht'' : Test.Taps t' := ((Test.all_add ..).mp ht).1
    by_cases hx : x.m = 0
    · refine estimate_limit hk hx fun m => ih _ ?_ hab ?_ rfl
      · simp [← he,fuel_run,weight,hx]
      exact (Test.all_add ..).mpr ⟨ht'',Test.all_tap _ _ _⟩
    have : NeZero x.m := ⟨hx⟩
    obtain ⟨J',T,s,hi,hg⟩ := grow_sector x.cut.le (fun e => hbad ⟨hx,e⟩)
    refine estimate_grow hk s hi (ih _ ?_ (hr _ hab) ?_ rfl)
    · simpa [← he,fuel_run,weight,fuel_pull,grow] using hg
    exact (Test.all_add ..).mpr ⟨Tree.taps_pull _ ht'',Test.all_tap _ _ _⟩

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Realizing the literal part of the experiment by a single list.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset
variable [Finite X] [Nonempty X] {t : Test K A} {I : Type} [Fintype I]
def Runs (a : TapList X) (t : Test K A) : Prop :=
  ∀ {v : FinPlace K} {κ} (L : ScaledModel v κ) (g d : ℝ),
    ((t.discount d).scale g).read L = (a.scale g).read L.series A

lemma tap_solo (ht : t.Taps) (hl : t.Literal) : ∃ a : TapList X, Runs a t := by
  induction t using Test.induct2 with
  | zero => exact ⟨0, by intro v κ L g d; simp⟩
  | win => simp [Test.Taps] at ht
  | tap a h =>
    obtain ⟨hm,hj⟩ := hl a h (by simp [Test.tap, Test.run])
    have : NeZero a.m := ⟨hm⟩
    refine ⟨TapList.ask (fun x => modO a.m (a.x x)) h, ?_⟩
    intro v κ L g d
    simp [Tap.read, Read.tapMod_ne_zero, hj]
    exact Probe.read_tap (.of_forall fun _ => a.typed.post (modO _)) _
  | add t u it iu =>
    obtain ⟨a,ha⟩ := it ((Test.all_add ..).mp ht).1 (fun x d h => hl x d (by simp [h]))
    obtain ⟨b,hb⟩ := iu ((Test.all_add ..).mp ht).2 (fun x d h => hl x d (by simp [h]))
    refine ⟨a+b,?_⟩
    intro v κ L g d
    rw [map_add,map_add,Test.read_add,ha,hb,map_add,TapList.read_add]

omit [Nonempty X] in
lemma tap_fee (ht : t.Taps) : t.fee = 0 := by
  induction t using Test.induct2 <;> simp_all [Test.Taps]

def lights (w : I → Win K A) (B : I → Band) (h : I → ℝ) : Test K A :=
  ∑ i, Test.win (w i) (B i) (h i)

lemma lit_match (w : I → Win K A) (B : I → Band) (h : I → ℝ) {a : TapList X}
    (ht : t.Taps) (ha : Runs a t) :
    (solo a w B h).Match (lights w B h + t) := by
  constructor
  · simp [lights,solo]
    exact fun _ h _ => h
  · simp [lights,solo,tap_fee ht]
  · intro v κ L g d
    rw [map_add,map_add,Test.read_add,ha,sup_comm]
    simp [lights,solo,windows]

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Matching the requested temperature reduction at the upper endpoint.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset
variable [Finite X] [Nonempty X] {t : Test K A} {I : Type} [Fintype I]
open Cascade
lemma lit_cost (w : I → Win K A) (B : I → Band) (h : I → ℝ) {a : TapList X}
    (ha : Runs a t) {v : FinPlace K} {k₀ κ : ℝ} (L : ScaledModel v k₀)
    (m : I → Bool) (η d : I → ℝ)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, change m κ η i = -(B i).hi * d i) :
    (solo a w B h).cost L (change m κ η) ≤ L.testPrice.cost (lights w B (h-d)+t) := by
  rw [solo_cost]
  suffices le : ((solo a w B h).read L (change m κ η) ()).cost ≤
        Asymptotic.const L.U (L.testPrice.cost (lights w B (h-d)+t)) by
    rw [← Asymptotic.const_le (u := L.U), Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) le]
    exact le
  rw [L.const_testPrice]
  apply Read.cost_mono
  have hh := ha L 1 0
  have ee : t.discount 0 = t := by
    clear ha hh
    induction t using Test.induct <;> simp_all
  rw [ee,Test.scale_one] at hh
  simp only [Test.read_add,hh,solo_read,lights,Test.read_sum,Test.read_win,solo,Pi.sub_apply]
  rw [sup_comm]
  have hx : a.scale 1 = a := by clear ha hh; induction a using TapList.induct <;> simp_all
  rw [hx]
  refine sup_le_sup ?_ le_rfl
  refine Finset.sup_mono_fun fun i _ => Win.read_mono_top L _ fun r hr => ?_
  rw [he,add_div,← add_assoc,neg_mul,neg_div,← sub_eq_add_neg]
  exact add_le_add (sub_le_sub le_rfl
    ((le_div_iff₀ ((B i).mem_pos hr)).mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr.2.le (hd i)))) le_rfl

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Local data for one equal-ratio group and additivity across groups.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
structure Lot (K : Type) [Field K] {X : Type} (A : Env X) where
  I : Type
  [fin : Fintype I]
  w : I → Win K A
  B : I → Band
  h : I → ℝ
  d : I → ℝ
  m : I → Bool
  η : I → ℝ
  r : Factor

instance (L : Lot K A) : Fintype L.I := L.fin
namespace Lot
variable (L : Lot K A)
def mux := solo 0 L.w L.B L.h
def start := lights L.w L.B L.h
def stop := lights L.w L.B (L.h - L.d)

variable [Nonempty X]
structure Priced (κ fee : ℝ) : Prop where
  down : ∀ i, 0 ≤ L.d i
  change_eq : ∀ i, change L.m κ L.η i = -(L.B i).hi * L.d i
  whole : Whole L.mux L.m
  reg : EvenGrid L.mux L.r
  lt : L.r.val < 1
  cost : ∀ [Fintype X], ∃ F : PlaceC K → BasisPair L.I,
    (∀ τ, (F τ).Aligned L.mux L.m) ∧
    κ * (𝔼 τ, (F τ).charge L.mux L.m L.r L.η τ) ≤ fee
end Lot

variable {a b : Test K A}
def Budget (κ : ℝ) (a b : Test K A) (fee : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (L : J → Lot K A) (f : J → ℝ),
    (∀ j, (L j).Priced κ (f j)) ∧ ∑ j, f j ≤ fee ∧
    (∑ j, (L j).start) = a ∧ (∑ j, (L j).stop) = b

lemma Lot.Priced.budget {L : Lot K A} (h : L.Priced κ fee) :
    Budget κ L.start L.stop fee :=
  ⟨Unit,inferInstance,fun _ => L,fun _ => fee,fun _ => h,by simp,by simp,by simp⟩

lemma Budget.sum {J : Type} [Fintype J] (a b : J → Test K A) (f : J → ℝ)
    (h : ∀ j, Budget κ (a j) (b j) (f j)) :
    Budget κ (∑ j, a j) (∑ j, b j) (∑ j, f j) := by
  choose D fin L c hp hc ha hb using h
  refine ⟨Σ j, D j, inferInstance,fun i => L i.1 i.2,fun i => c i.1 i.2,
    fun i => hp i.1 i.2,?_,?_,?_⟩
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hc i
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ha i
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => hb i

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Concatenating lots into the single protocol used in the product grid.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
variable {J : Type} [Fintype J] (L : J → Lot K A)

abbrev Lamps := Σ j, (L j).I
def collect {Z : Type} (f : ∀ j, (L j).I → Z) : Lamps L → Z := fun i => f i.1 i.2
def bright := collect L fun j => (L j).w
def band := collect L fun j => (L j).B
def heat := collect L fun j => (L j).h
def drop := collect L fun j => (L j).d
def mask := collect L fun j => (L j).m
def shift := collect L fun j => (L j).η
def path := fun j => (L j).r
def joint (a : TapList X) := solo a (bright L) (band L) (heat L)

omit [NumberField K] in
lemma fold_start : (∑ j, (L j).start) = lights (bright L) (band L) (heat L) := by
  unfold lights
  rw [Fintype.sum_sigma]
  rfl
omit [NumberField K] in
lemma fold_stop : (∑ j, (L j).stop) = lights (bright L) (band L) (heat L - drop L) := by
  unfold lights
  rw [Fintype.sum_sigma]
  rfl

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Adding an independent finite variable leaves every window charge unchanged.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
variable {Y : Type} (B : Env Y) (L : Lot K A)
namespace Lot

def lift : Lot K (A.prod B) where
  I := L.I
  w i := (L.w i).pull Env.local_fst
  B := L.B
  h := L.h
  d := L.d
  m := L.m
  η := L.η
  r := L.r

omit [NumberField K] in
lemma start_lift :
    (L.lift B).start = L.start.pull Env.local_fst := by simp [start,lights,lift,Test.win]; rfl
omit [NumberField K] in
lemma stop_lift :
    (L.lift B).stop = L.stop.pull Env.local_fst := by simp [stop,lights,lift,Test.win]; rfl

omit [NumberField K] in
lemma price_lift [Fintype X] [Fintype Y] [Nonempty Y] (τ : PlaceC K) (F : BasisPair L.I) :
    F.charge (L.lift B).mux L.m L.r L.η τ = F.charge L.mux L.m L.r L.η τ := by
  unfold BasisPair.charge BasisPair.price
  rw [BasisPair.product_avg]
  change (𝔼 x : X, 𝔼 _ : Y, 𝔼 z, F.energy (F.input L.mux L.m L.η τ x z)) + _ = _
  simp only [Fintype.expect_const]
  rfl

lemma Priced.lift [Finite X] [Finite Y] [Nonempty Y] (h : L.Priced κ fee) :
    (L.lift B).Priced κ fee := by
  refine ⟨h.down,h.change_eq,h.whole,h.reg,h.lt,?_⟩
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  intro p
  have ep : p = instFintypeProd X Y := Subsingleton.elim _ _
  subst p
  obtain ⟨F,ha,hf⟩ := h.cost
  refine ⟨F,fun τ => ?_,?_⟩
  · obtain ⟨a,b,c,d,u,v,w,t⟩ := ha τ
    exact ⟨a,b,c,d,u,v,w,t⟩
  change κ * (𝔼 τ, (F τ).charge (L.lift B).mux L.m L.r L.η τ) ≤ fee
  simpa only [price_lift] using (show κ * (𝔼 τ, (F τ).charge L.mux L.m L.r L.η τ) ≤ fee from hf)

end Lot

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
The joint product formula for fixed literal side readings.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pool OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis
variable {V : Finset (FinPlace K)} {a b t : Test K A}
variable [IsGalois ℚ K]
    {E : Type} [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]
    {e : K →+* E} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    (sheet : Z.WindowProtocol)
variable [Fintype X] [Nonempty X]
lemma lot_rule (core : Core S) (hd : ∀ τ : PlaceC K, DenseRange (intEmb τ)) (hk : 0 < κ)
    (hb : Budget κ a b fee) (hc : a.Covered V) (ht : t.Taps) (hl : t.Literal) :
    Estimate (pooled Z v₀ sheet) κ V a b t fee := by
  obtain ⟨J,_,L,f,hp,hf,rfl,rfl⟩ := hb
  rw [fold_start,fold_stop] at *
  choose F ha he using fun j => (hp j).cost (X:=X)
  obtain ⟨z,hz⟩ := tap_solo ht hl
  have hm : (joint L z).Match (lights (bright L) (band L) (heat L) + t) := lit_match _ _ _ ht hz
  have hr : Bundle.regular (joint L z) (path L) := fun j => (hp j).reg
  have hu : (lights (bright L) (band L) (heat L) + t).Covered V :=
    (Test.all_add ..).mpr ⟨hc,fun _ _ _ e => (ht _ _ _ e).elim⟩
  refine (Bundle.multi_page (joint L z) (path L) Z v₀ hr sheet hm V hk (mask L) (shift L)
    (fun τ j => F j τ) (t':=lights (bright L) (band L) (heat L - drop L) + t)
    core hd (fun j => (hp j).lt) hu (fun i => (hp i.1).whole i.2)
    (fun τ j => ha j τ) ?_).trans (add_le_add le_rfl ((sum_le_sum fun j _ => he j).trans hf))
  intro g
  exact lit_cost (bright L) (band L) (heat L) hz _ (mask L) (shift L) (drop L)
    (fun i => (hp i.1).down i.2) (fun i => (hp i.1).change_eq i.2)

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Bookkeeping for finite collections of price certificates.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pool OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis
variable {V : Finset (FinPlace K)} {a b t : Test K A}
lemma Budget.mono {fee' : ℝ} (h : Budget κ a b fee) (he : fee ≤ fee') :
    Budget κ a b fee' := by
  obtain ⟨J,_,L,f,hp,hf,rfl,rfl⟩ := h
  exact ⟨J,inferInstance,L,f,hp,hf.trans he,rfl,rfl⟩

lemma Budget.add {a' b' : Test K A} {fee' : ℝ}
    (h : Budget κ a b fee) (h' : Budget κ a' b' fee') :
    Budget κ (a+a') (b+b') (fee+fee') := by
  obtain ⟨J,_,L,f,hp,hf,rfl,rfl⟩ := h
  obtain ⟨I,_,M,g,hq,hg,rfl,rfl⟩ := h'
  refine ⟨J ⊕ I,inferInstance,Sum.elim L M,Sum.elim f g,?_,?_,?_,?_⟩
  · exact Sum.rec hp hq
  · rw [Fintype.sum_sum_type]
    exact add_le_add hf hg
  · rw [Fintype.sum_sum_type]
    rfl
  · rw [Fintype.sum_sum_type]
    rfl

lemma Budget.zero : Budget κ (0 : Test K A) 0 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun j => j.elim,by simp,by simp,by simp⟩

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
The full finite product inequality with arbitrary common taps.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pool OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis
variable {V : Finset (FinPlace K)} {a b t : Test K A}
def Rule (κ fee : ℝ) (V : Finset (FinPlace K)) : PairRule K :=
  fun _ _ _ _ a b => Budget κ a b fee ∧ a.Covered V

lemma stable (κ fee : ℝ) (V : Finset (FinPlace K)) : Stable (Rule κ fee V) := by
  intro X Y _ _ _ _ A B a b h
  obtain ⟨⟨J,_,L,f,hp,hf,rfl,rfl⟩,hc⟩ := h
  refine ⟨⟨J,inferInstance,fun j => (L j).lift B,f,fun j =>
    Lot.Priced.lift B _ (hp j),hf,?_,?_⟩,?_⟩
  · simp only [map_sum,Lot.start_lift]
  · simp only [map_sum,Lot.stop_lift]
  simp [Lot.start,lights,Test.Covered,Test.win] at hc ⊢
  exact hc

def Formula (P : WindowPrice.PriceSystem K) : Prop :=
  ∀ ⦃X : Type⦄ [Finite X] [Nonempty X] ⦃A : Env X⦄ ⦃a b t : Test K A⦄ ⦃κ fee : ℝ⦄
    ⦃V : Finset (FinPlace K)⦄, 0 < κ → Budget κ a b fee → a.Covered V → t.Taps →
    Estimate P κ V a b t fee

variable [IsGalois ℚ K]
    {E : Type} [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]
    {e : K →+* E} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    (sheet : Z.WindowProtocol)

theorem formula (core : Core S) (hd : ∀ τ : PlaceC K, DenseRange (intEmb τ)) :
    Formula (pooled Z v₀ sheet) := by
  intro X _ _ A a b t κ fee V hk hb hc ht
  refine extend (Rule κ fee V) hk (stable ..) ?_ (a:=a) (b:=b) ⟨hb,hc⟩ ht
  intro X' _ _ A' a' b' t' hh ht' hl
  let := Fintype.ofFinite X'
  exact lot_rule Z v₀ sheet core hd hk hh.1 hh.2 ht' hl

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
The rank-one archimedean price, normalized to have right endpoint one.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pivots Pivots.Side Real
variable {r : Factor} {h d C E : ℝ}
def bare (z : ℝ) := (Energy.F 1 - Energy.F z +
  (-eulerMascheroniConstant) * (1-z) - Energy.F (1-z))/2

def interval (hr : r.val < 1) : Line Unit where
  a _ := r.val
  b _ := 1
  pos _ := hr
  same := Eq
  eqv := eq_equivalence
  sep e ne := (ne e).elim

def endpt (hr : r.val < 1) : Side (interval hr) where
  neg _ := false
  ord h := ((interval hr).lt_ne h h.1).elim

lemma bare_fee (hr : r.val < 1) (c : Unit → ℝ) :
    (endpt hr).premium c = c () * bare r.val := by
  simp [premium]
  exact Or.inl rfl

lemma bare_form (hr : r.val < 1) : (interval hr).form () () = 1-r.val := by
  change (interval hr).form () () = (interval hr).w ()
  simpa [Matrix.mulVec,dotProduct] using congrFun (interval hr).form_one ()

variable (P : Mux K A Unit Unit 1) (m : Unit → Bool)
    (τ : K →+* ℂ) (μ : Unit → ℂ) (Z : Unit → ℝ)

omit [NumberField K] in
lemma lone (hr : r.val < 1) (hz : ∀ i, 0 < Z i) :
    (endpt hr).Admissible P m τ μ r P.weight Z := by
  have hn : ∀ {i j}, (interval hr).lt i j → False := fun h => (interval hr).lt_ne h h.1
  refine ⟨⟨fun _ _ h => Or.inl h,fun _ _ h => (hn h).elim,fun _ _ h => (hn h).elim⟩,
    ⟨fun i => ?_,fun _ => zero_lt_one,fun i => (mul_one _).symm,fun _ => (mul_one _).symm⟩,
    fun _ _ h => congrArg P.weight h,hz,?_⟩
  · exact div_pos (P.win i).cut.I.mass_pos (P.base i).pos
  · intro x i j he
    change i = j at he
    subst j
    simp

def flatFee (z E C : ℝ) (l : ℕ) := bare z + (1-z)*(E+(C+l)/2)

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform bound using the number of pieces and the normalized second moment.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pivots Pivots.Side Real
variable {r : Factor} {h d C E : ℝ}
variable (P : Mux K A Unit Unit 1) (m : Unit → Bool)
    (τ : K →+* ℂ) (μ : Unit → ℂ) (Z η : Unit → ℝ)
    [Fintype X] [Nonempty X]

omit [NumberField K] [Nonempty X] in
lemma solo_price (hr : r.val < 1) (hz : 0 < Z ())
    (he : log (Z ()) - dues P m η τ () ≤ E)
    (hc : rms2 P τ μ () ≤ C * Z ()^2)
    (hn : ‖amplitude P m τ η ()‖ ≤ Z ()) :
    (endpt hr).fare P m η τ μ P.weight Z ≤
      P.weight () * flatFee r.val E C (Fintype.card (P.Piece ())) := by
  rw [fare,bare_fee,Fintype.sum_unique,flatFee,← mul_add]
  have hw : 0 < P.weight () := div_pos (P.win ()).cut.I.mass_pos (P.base ()).pos
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hw.le
  rw [extras,bare_form,show (interval hr).w () = 1-r.val from rfl,mul_add (1-r.val) E]
  have hp := sub_nonneg.mpr hr.le
  refine add_le_add (mul_le_mul_of_nonneg_left he hp) ?_
  have hx := mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg _) hz.le |>.mpr hn)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (P.Piece ())))
  apply (div_le_iff₀ (by positivity : 0 < 2 * Z ()^2)).mpr
  refine (add_le_add (mul_le_mul_of_nonneg_left hc hp) (mul_le_mul_of_nonneg_left hx hp)).trans ?_
  exact le_of_eq (by ring)

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
A singleton group with a chosen shift and an explicit energy allowance.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pivots Pivots.Side Real
variable {r : Factor} {h d C E : ℝ}
variable (w : Win K A) (D : Band) (t d η : ℝ) (m : Bool)

def soloLot : Lot K A where
  I := Unit
  w _ := w
  B _ := D
  h _ := t
  d _ := d
  m _ := m
  η _ := η
  r := ⟨ratio D,div_pos D.pos D.hi_pos⟩

def priceOne (w : Win K A) (D : Band) (κ E C : ℝ) :=
  κ * (w.cut.I.mass / D.lo * flatFee (ratio D) E C (Fintype.card ↥w.cut.parts))

def allowance [Fintype X] (E C : ℝ) : Prop :=
  ∀ τ : PlaceC K, ∃ (u : ℂ) (Z : ℝ), 0 < Z ∧
    log Z - ((if m then η else 0) + log ‖τ w.d‖) ≤ E ∧
    (𝔼 x, ‖τ (w.x x) - u‖^2) ≤ C * Z^2 ∧ exp (if m then η else 0) * ‖τ w.d‖ ≤ Z

lemma small_lot [Nonempty X] [Fintype X] (hk : 0 < κ) (hd : 0 ≤ d)
    (hh : (if m then κ * η else 0) = -D.hi * d) (hw : m = false → w.cut.J = w.cut.I)
    (hc : allowance w η m E C) :
    (soloLot w D t d η m).Priced κ (priceOne w D κ E C) := by
  let P := solo 0 (fun _ : Unit => w) (fun _ => D) (fun _ => t)
  let r : Factor := ⟨ratio D,div_pos D.pos D.hi_pos⟩
  have hr : r.val < 1 := (div_lt_one D.hi_pos).mpr D.lt
  refine ⟨fun _ => hd,fun _ => hh,fun _ => hw,fun _ => rfl,hr,?_⟩
  intro ft
  rename_i fx
  have e : ft = fx := Subsingleton.elim _ _
  subst ft
  choose u Z hz he hb hn using hc
  let Y τ := lone P (fun _ => m) τ (fun _ => u τ) (fun _ => Z τ) hr (fun _ => hz τ)
  refine ⟨fun τ => (Y τ).basis,fun τ => (Y τ).aligned,?_⟩
  refine mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun τ _ => ?_) hk.le
  refine le_trans ((Y τ).exact (η:=fun _ => η)).le ?_
  refine solo_price P (fun _ => m) τ (fun _ => u τ) (fun _ => Z τ) (fun _ => η)
    hr (hz τ) (he τ) (hb τ) ?_
  change ‖(↑(if m then exp η else (1:ℝ)) : ℂ) * τ w.d‖ ≤ Z τ
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by split <;> positivity)]
  simpa [apply_ite exp] using hn τ

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
The rank-one formula in terms of the original window and its reduced height.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pivots Pivots.Side Real
variable {r : Factor} {h d C E : ℝ}
variable [Nonempty X] [Fintype X] (w : Win K A) (D : Band) (t d η : ℝ) (m : Bool)
lemma win_budget (hk : 0 < κ) (hd : 0 ≤ d)
    (hh : (if m then κ * η else 0) = -D.hi * d) (hw : m = false → w.cut.J = w.cut.I)
    (hc : allowance w η m E C) :
    Budget κ (Test.win w D t) (Test.win w D (t-d)) (priceOne w D κ E C) := by
  have hb := (small_lot w D t d η m hk hd hh hw hc).budget
  change Budget κ (∑ _ : Unit, Test.win w D t) (∑ _ : Unit, Test.win w D (t-d)) _ at hb
  simpa only [Fintype.sum_unique] using hb

omit [Nonempty X] [Fintype X] [NumberField K] in
lemma price_scale {z : ℝ} (hk : 0 < κ) (hz : ratio D = z) :
    priceOne w (D.scale κ hk) κ E C =
      w.cut.I.mass * flatFee z E C (Fintype.card ↥w.cut.parts) / D.lo := by
  have he : ratio (D.scale κ hk) = z := by
    rw [← hz,ratio,ratio,Band.scale]
    exact mul_div_mul_left _ _ hk.ne'
  rw [priceOne,he]
  change κ * (w.cut.I.mass / (κ*D.lo) * _) = _
  have := D.pos
  field_simp

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
The exponential shrinkage of the selected basis rows cancels the active shift.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pivots Pivots.Side Real
variable {r : Factor} {h d C E : ℝ}
open Neutral OrderTriple.Sym
variable {J H : Type} {n k : ℕ} {rank : H → ℕ} {z ε : ℝ}
variable [Fintype X] [Nonempty X] [Fintype J] (Y : Track K A J n)

lemma row_allowance :
    ∃ C : ℝ, ∀ (j : J) (σ : Gal(K/ℚ)) (χ : N n → K) (t : ℝ) (ht : 0 ≤ t),
      (∀ (τ : PlaceC K) (i : N n), ‖τ (χ i)‖ ≤ exp (-t)) →
      allowance (Y.rowWin j σ χ t ht) (-t) true 0 C := by
  let f (p : J × X × Gal(K/ℚ) × PlaceC K) : ℝ :=
    ∑ i, ‖p.2.2.2 ((p.2.2.1 • Y.y p.1 p.2.1 i : 𝓞 K) : K)‖
  obtain ⟨c,hc⟩ := (Set.finite_range f).bddAbove
  refine ⟨c^2,?_⟩
  intro j σ χ t ht ha τ
  let w := Y.rowWin j σ χ t ht
  have hw : 0 < ‖τ w.d‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff τ τ.injective).mpr (by exact_mod_cast w.ne))
  refine ⟨0,exp (-t)*‖τ w.d‖,mul_pos (exp_pos _) hw,?_,?_,le_rfl⟩
  · simp [log_mul (exp_pos _).ne' hw.ne',w]
  rw [← mul_pow]
  apply expect_le univ_nonempty
  intro x _
  rw [sub_zero]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← mul_assoc,← div_le_iff₀ hw,← norm_div,← map_div₀,Y.rowWin_value,map_sum,mul_comm c]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (hc (Set.mem_range_self (f:=f) (j,x,σ,τ))) (exp_pos _).le))
  unfold f
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => by
    rw [map_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (ha τ i) (norm_nonneg _)

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform summation of vanishing price bounds on fixed finite sets.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
variable {J Y : Type} [Fintype J] {ε : ℝ}
def Vanishes (κ : ℝ) (E : ℝ → Y → Prop) (a b : Y → Test K A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ y, E B y → Budget κ (a y) (b y) ε

lemma vanish_sum {E : ℝ → Y → Prop} {a b : Y → J → Test K A}
    (h : ∀ j, Vanishes κ E (fun y => a y j) (fun y => b y j)) :
    Vanishes κ E (fun y => ∑ j, a y j) (fun y => ∑ j, b y j) := by
  intro ε he
  let n : ℝ := Fintype.card J
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 < n+1 := by positivity
  have hg : ∀ᶠ B in atTop, ∀ j y, E B y → Budget κ (a y j) (b y j) (ε/(n+1)) :=
    eventually_all.mpr fun j => h j _ (div_pos he hm)
  filter_upwards [hg] with B hB y hy
  refine (Budget.sum (a y) (b y) (fun _ => ε/(n+1)) fun j => hB j y hy).mono ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc]
  exact (div_le_iff₀ hm).mpr (by change n*ε ≤ _; nlinarith)

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
All short auxiliary rows together have arbitrarily small price at sufficiently high bands.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pivots Pivots.Side Real
variable {r : Factor} {h d C E : ℝ}
open Neutral OrderTriple.Sym
variable {J H : Type} {n k : ℕ} {rank : H → ℕ} {z ε : ℝ}
variable [Fintype J] [Fintype H] [Finite X] [Nonempty X]
    {u : H → ℝ} (Y : Family K A J rank) (hu : ∀ h, 0 ≤ u h) (hk : 0 < κ)
def Outer (z B : ℝ) (a : Album K rank k u) : Prop :=
  (∀ h i, B ≤ ((a h).D i).lo) ∧ (∀ h i, ((a h).D i).lo / ((a h).D i).hi = z)

lemma fade (k : ℕ) (z : ℝ) :
    Vanishes κ (Outer (K:=K) (rank:=rank) (k:=k) (u:=u) z)
      (Y.stars hu hk) (fun a => (Y.stars hu hk a).discount κ) := by
  let := Fintype.ofFinite X
  simp only [Family.stars,map_sum]
  apply vanish_sum
  intro h
  obtain ⟨C,hc⟩ := row_allowance (Y h)
  simp only [Track.star_discount]
  simp only [Track.star,Track.starAt]
  apply vanish_sum
  intro i
  apply vanish_sum
  intro l
  apply vanish_sum
  intro j
  apply vanish_sum
  intro σ ε he
  let W := (Y h).cut
  let c := W.I.mass * flatFee z 0 C (Fintype.card ↥W.parts)
  filter_upwards [eventually_ge_atTop (c / ε)] with B hB a ha
  let w := (Y h).auxWin (a h) (hu h) i l j σ
  let D := (a h).D i
  have hw : allowance w (-(D.hi * u h)) true 0 C :=
    hc j σ _ _ _ fun τ j' => by
      rw [← neg_mul]
      exact (a h).small i σ τ l j'
  have hv := win_budget w (D.scale κ hk) ((Y h).t j) (u h) (-(D.hi * u h)) true hk
    (hu h) (by simp [mul_assoc]) (by simp) hw
  refine hv.mono ?_
  rw [price_scale w D hk (ha.2 h i)]
  exact (div_le_iff₀ D.pos).mpr (by rw [mul_comm ε]; exact (div_le_iff₀ he).mp (hB.trans (ha.1 h i)))

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Reindexing a group of marker windows along a projection with uniform fibres.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
variable {Y : Type} {B : Env Y} {p : Y → X} (l : B.Local A p)
def Uniform (p : Y → X) := ∀ [Fintype X] [Fintype Y] (g : X → ℝ), (𝔼 y, g (p y)) = 𝔼 x, g x

namespace Lot
variable (L : Lot K A)

def index : Lot K B where
  I := L.I
  w i := (L.w i).pull l
  B := L.B
  h := L.h
  d := L.d
  m := L.m
  η := L.η
  r := L.r

omit [NumberField K] in
lemma index_start : (L.index l).start = L.start.pull l := by simp [start,lights,index,Test.win]; rfl
omit [NumberField K] in
lemma index_stop : (L.index l).stop = L.stop.pull l := by simp [stop,lights,index,Test.win]; rfl

omit [NumberField K] in
lemma price_index [Fintype X] [Fintype Y] (hp : Uniform p) (τ : PlaceC K) (F : BasisPair L.I) :
    F.charge (L.index l).mux L.m L.r L.η τ = F.charge L.mux L.m L.r L.η τ := by
  unfold BasisPair.charge BasisPair.price
  exact congrArg (· + ∑ i, F.stepFee L.mux L.m L.r L.η τ i)
    (hp (fun x => 𝔼 z, F.energy (F.input L.mux L.m L.η τ x z)))

lemma Priced.index [Finite X] (hp : Uniform p) (h : L.Priced κ fee) :
    (L.index l).Priced κ fee := by
  refine ⟨h.down,h.change_eq,h.whole,h.reg,h.lt,?_⟩
  let := Fintype.ofFinite X
  intro ft
  obtain ⟨F,ha,hf⟩ := h.cost
  refine ⟨F,fun τ => ?_,?_⟩
  · obtain ⟨a,b,c,d,u,v,w,t⟩ := ha τ
    exact ⟨a,b,c,d,u,v,w,t⟩
  change κ * (𝔼 τ, (F τ).charge (L.index l).mux L.m L.r L.η τ) ≤ fee
  simp only [price_index l L hp]
  exact hf
end Lot

lemma Budget.pull [Finite X] {a b : Test K A} (hp : Uniform p) (h : Budget κ a b fee) :
    Budget κ (a.pull l) (b.pull l) fee := by
  obtain ⟨J,_,L,f,hp',hf,rfl,rfl⟩ := h
  exact ⟨J,inferInstance,fun j => (L j).index l,f,fun j => Lot.Priced.index l _ hp (hp' j),
    hf,by simp only [map_sum,Lot.index_start],by simp only [map_sum,Lot.index_stop]⟩

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Product coordinates and separate finite readings preserve price bounds.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open OrderTriple.Tree
variable {Y : Type} {B : Env Y} {p : Y → X}

omit [NumberField K] in
lemma Uniform.separate [Nonempty Y] (hs : Separate A B p) : Uniform p := by
  intro _ _ g
  obtain ⟨U,hf,hu,E,e,_,he⟩ := hs.finite
  let := Fintype.ofFinite U
  calc
    _ = (𝔼 y : X × U, g y.1) := Fintype.expect_equiv e _ _ (fun _ => by rw [he])
    _ = _ := by rw [← univ_product_univ,expect_product]; simp

omit [NumberField K] in
lemma Uniform.eval {J : Type} [Fintype J] {Y : J → Type}
    [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] (j : J) :
    Uniform (fun x : (∀ j, Y j) => x j) := by
  intro hx hy g
  let fx : ∀ i, Fintype (Y i) := fun i => Fintype.ofFinite _
  obtain rfl : hx = fx j := Subsingleton.elim _ _
  exact expect_pi_eval (X:=Y) j g

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Cutting a band at an internal endpoint preserves every observation.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
inductive Refines : Test K A → Test K A → Prop
  | idem (a) : Refines a a
  | cut (w : Win K A) {D L R : Band} (h : ℝ)
      (hl : L.lo = D.lo) (ha : D.lo ≤ R.lo) (hm : R.lo ≤ L.hi) (hb : L.hi ≤ D.hi) (hr : R.hi = D.hi) :
      Refines (Test.win w D h) (Test.win w L h + Test.win w R h)
  | plus {a b c d} : Refines a b → Refines c d → Refines (a+c) (b+d)
  | seq {a b c} : Refines a b → Refines b c → Refines a c

variable {t t' : Test K A}

lemma Refines.cover {V : Finset (FinPlace K)} (h : Refines t t') (hc : t.Covered V) :
    t'.Covered V := by
  induction h with
  | idem => exact hc
  | cut => simpa [Test.Covered,Test.win] using hc
  | plus _ _ hp hq =>
    exact (Test.all_add ..).mpr ⟨hp ((Test.all_add ..).mp hc).1,hq ((Test.all_add ..).mp hc).2⟩
  | seq _ _ hp hq => exact hq (hp hc)

omit [NumberField K]
lemma Refines.pull {Y : Type} {B : Env Y} {p : Y → X} (h : Refines t t') (l : B.Local A p) :
    Refines (t.pull l) (t'.pull l) := by
  induction h with
  | idem => exact .idem _
  | cut w hh a aa b bb c => rw [map_add]; exact .cut (w.pull l) hh a aa b bb c
  | plus _ _ hp hq => rw [map_add,map_add]; exact hp.plus hq
  | seq _ _ hp hq => exact hp.seq hq

lemma Refines.total {J : Type} (S : Finset J) {a b : J → Test K A}
    (h : ∀ i ∈ S, Refines (a i) (b i)) : Refines (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .idem _
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j (by simp)).plus (ih (fun i hi => h i (by simp [hi])))

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
Refinement preserves the read at both cold and warm scales.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [Finite X] [Nonempty X] {v : FinPlace K} {κ : ℝ}
    {t t' : Test K A} (L : ScaledModel v κ) [L.WindowLaws]

lemma Refines.read (h : Refines t t') : t.read L = t'.read L := by
  induction h with
  | idem => rfl
  | plus _ _ hp hq => rw [Test.read_add,Test.read_add,hp,hq]
  | seq _ _ hp hq => exact hp.trans hq
  | @cut w D A₁ A₂ hh hl ha hm hb hr =>
    rw [Test.read_add,Test.read_win,Test.read_win,Test.read_win]
    unfold Win.read
    rw [← Probe.read_sup w.glob_typed,
      ScaledModel.view_sup (A₁.window_lid ..).toRadial (A₂.window_lid ..).toRadial]
    congr 2
    funext r
    simp only [Band.lid,show r ∈ A₁ ↔ D.lo ≤ r ∧ r < A₁.hi from by
      change A₁.lo ≤ r ∧ r < A₁.hi ↔ _; rw [hl],
      show r ∈ A₂ ↔ A₂.lo ≤ r ∧ r < D.hi from by
        change A₂.lo ≤ r ∧ r < A₂.hi ↔ _; rw [hr],
      show r ∈ D ↔ D.lo ≤ r ∧ r < D.hi from Iff.rfl]
    have hu := A₁.lt
    have hu' := A₂.lt
    split_ifs <;> grind

lemma Refines.price {P : TestPrice K} (hp : P.At v κ) (h : Refines t t') (x y : Test K A) :
    P.cost (t+x+y) = P.cost (t'+x+y) := by
  apply le_antisymm <;> refine hp.cost_le fun E => ?_
  all_goals rw [Test.read_add,Test.read_add,Test.read_add,Test.read_add,h.read E]

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
A collection of windows billed after a finite refinement.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Finset
variable {P : PriceSystem K} {κ fee : ℝ} {V : Finset (FinPlace K)}

variable {t t' : Test K A} {fee' : ℝ}
def Parcel (κ : ℝ) (t : Test K A) (fee : ℝ) :=
  ∃ b, Refines t b ∧ Budget κ b b fee

lemma Budget.parcel (h : Budget κ t t fee) : Parcel κ t fee := ⟨_,.idem _,h⟩

lemma Parcel.mono (h : Parcel κ t fee) (hh : fee ≤ fee') : Parcel κ t fee' := by
  obtain ⟨a,hp,hb⟩ := h
  exact ⟨a,hp,hb.mono hh⟩

lemma Parcel.add (h : Parcel κ t fee) (h' : Parcel κ t' fee') :
    Parcel κ (t+t') (fee+fee') := by
  obtain ⟨a,hp,hb⟩ := h
  obtain ⟨b,hp',hb'⟩ := h'
  exact ⟨_,hp.plus hp',hb.add hb'⟩

lemma Parcel.pull [Finite X] {Y : Type} {B : Env Y} {p : Y → X}
    (h : Parcel κ t fee) (l : B.Local A p) (hu : Uniform p) :
    Parcel κ (t.pull l) fee := by
  obtain ⟨a,hp,hb⟩ := h
  exact ⟨_,hp.pull l,hb.pull l hu⟩

lemma Parcel.sum {J : Type} [Fintype J] (a : J → Test K A) (f : J → ℝ)
    (h : ∀ j, Parcel κ (a j) (f j)) : Parcel κ (∑ j, a j) (∑ j, f j) := by
  choose u hp ht using h
  exact ⟨_,Refines.total _ (fun i _ => hp i),Budget.sum u u f ht⟩

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
The neutral-substitution joint hypothesis follows from the marker price alone.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pivots Pivots.Side Real
variable {r : Factor} {h d C E : ℝ}
open Neutral OrderTriple.Sym
variable {J H : Type} {n k : ℕ} {rank : H → ℕ} {z ε : ℝ}
variable [Fintype J] [Fintype H] [Finite X] [Nonempty X]
    {u : H → ℝ} (Y : Family K A J rank) (hu : ∀ h, 0 ≤ u h) (hk : 0 < κ)
variable {P : WindowPrice.PriceSystem K} {T s t : Test K A}

lemma joint_budget (hp : Formula P) (hs : Parcel κ s fee) (ht : t.Taps) (he : T = s+t) :
    Y.Joint hu hk P T fee := by
  intro ε hε k z
  obtain ⟨B,hB⟩ := (fade Y hu hk k z ε hε).exists
  refine ⟨B,fun a hlo hz V hc => ?_⟩
  let x := Y.stars hu hk a
  have hh : T+x = s+x+t := by rw [he,add_right_comm]
  rw [hh] at hc ⊢
  obtain ⟨u₀,hr,hb⟩ := hs
  have hl := hp hk (hb.add (hB a ⟨hlo,hz⟩)) ((hr.plus (.idem _)).cover ((Test.all_add ..).mp hc).1) ht
  simp only [Estimate,← hr.price P.C_transfer,← fun v => hr.price (P.W_transfer v hk)] at hl
  refine hl.trans ?_
  rw [← add_assoc]
  have hm : P.C.cost (s+x.discount κ+t) ≤ P.C.cost (T+Y.taps u) := by
    rw [add_right_comm,← he]
    refine P.C_transfer.cost_le fun E => ?_
    rw [Test.read_add,Test.read_add]
    refine sup_le_sup le_rfl ?_
    simp only [x,Family.stars,Family.taps,map_sum,Test.read_sum]
    exact sup_mono_fun fun h _ => (Y h).lowered (a h) (hu h) hk E
  exact add_le_add (add_le_add (sub_le_sub hm le_rfl) le_rfl) le_rfl

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
A priced test may contain an arbitrary tap part, and is closed under sums and projections.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
variable {t t' : Test K A} {fee' : ℝ}
def Paid (κ : ℝ) (t : Test K A) (fee : ℝ) :=
  ∃ a b, Parcel κ a fee ∧ b.Taps ∧ t = a+b

lemma Paid.mono (h : Paid κ t fee) (hh : fee ≤ fee') : Paid κ t fee' := by
  obtain ⟨a,b,hp,hb,e⟩ := h
  exact ⟨a,b,hp.mono hh,hb,e⟩

lemma Paid.add_taps (h : Paid κ t fee) (ht : t'.Taps) : Paid κ (t+t') fee := by
  obtain ⟨a,b,hp,hb,rfl⟩ := h
  exact ⟨a,b+t',hp,(Test.all_add ..).mpr ⟨hb,ht⟩,add_assoc ..⟩

lemma Paid.pull [Finite X] {Y : Type} {B : Env Y} {p : Y → X}
    (h : Paid κ t fee) (l : B.Local A p) (hu : Uniform p) : Paid κ (t.pull l) fee := by
  obtain ⟨a,b,hp,hb,rfl⟩ := h
  exact ⟨_,_,hp.pull l hu,Tree.taps_pull l hb,map_add ..⟩

lemma Paid.sum {J : Type} [Fintype J] (a : J → Test K A) (f : J → ℝ)
    (h : ∀ j, Paid κ (a j) (f j)) : Paid κ (∑ j, a j) (∑ j, f j) := by
  choose u v hp ht he using h
  refine ⟨_,∑ j, v j,Parcel.sum u f hp,(Test.all_sum ..).mpr fun j _ => ht j,?_⟩
  simp only [he,sum_add_distrib]

end OrderTriple.Broad
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform one-window allowance independent of the ratio.
-/
noncomputable section
namespace OrderTriple.Broad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Mux Finset Cascade OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Gauss
variable {κ fee : ℝ}
open Newton
open scoped BigOperators
open Pivots Pivots.Side Real
variable {r : Factor} {h d C E : ℝ}
def flatConst := 3 + |eulerMascheroniConstant|
lemma flat_pos : 0 < flatConst := by unfold flatConst; positivity

lemma F_lower {z : ℝ} (hz : 0 < z) : -1 ≤ Energy.F z := by
  have he := Real.log_le_self (inv_nonneg.mpr hz.le)
  rw [log_inv] at he
  have ht := mul_le_mul_of_nonneg_left he hz.le
  rw [mul_inv_cancel₀ hz.ne'] at ht
  unfold Energy.F
  linarith

lemma flat_bound {z U : ℝ} (hz : 0 < z) (ht : z < 1) (hU : 0 ≤ U) :
    flatFee z U 1 1 ≤ U + flatConst := by
  have he : 0 < 1-z := by linarith
  have hh : -eulerMascheroniConstant ≤ 1+|eulerMascheroniConstant| := by
    linarith [neg_le_abs eulerMascheroniConstant]
  have hb := mul_le_mul hh (show 1-z ≤ 1 by linarith) he.le (by positivity)
  unfold flatFee bare flatConst
  rw [show Energy.F 1 = 0 by simp [Energy.F],Nat.cast_one]
  have hl := mul_le_of_le_one_left (by linarith : (0:ℝ) ≤ U+(1+1)/2) (show 1-z ≤ 1 by linarith)
  linarith [F_lower hz,F_lower he,abs_nonneg eulerMascheroniConstant]

omit [NumberField K] in
lemma allowance_point [Fintype X] [Nonempty X] {w : Win K A} {U : ℝ} (hU : 0 ≤ U)
    (hd : w.d = 1) (hs : ∀ a (τ : PlaceC K), ‖τ (w.x a)‖ ≤ exp U) :
    allowance w 0 false U 1 := by
  intro τ
  refine ⟨0,exp U,exp_pos _,?_,?_,?_⟩
  · simp [hd]
  · rw [one_mul]
    refine expect_le univ_nonempty fun a _ => ?_
    rw [sub_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs a τ) _
  simp [hd,hU]

end OrderTriple.Broad
end
