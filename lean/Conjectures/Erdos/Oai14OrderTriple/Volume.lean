import Conjectures.Erdos.Oai14OrderTriple.JetOrder
import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.Erdos.Oai14Beal.JetsPart01
import Conjectures.Erdos.Oai14Beal.JetsPart02
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithGauge2
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Modular
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith

/-
SPDX-License-Identifier: Apache-2.0
Corrections along columns of a matrix over the coefficient ring.
The capacity drops by precisely the capacity of the pull.
-/

noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}

namespace ProbeCalculus.BProbe
variable {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable (f : ∀ i, X i →+ Y i)

def correctBy (P : BProbe L I Y) : BProbe L I Y :=
  ⟨P.raw.transfer f (Probe.tap 0),
    (Probe.le_transfer_iff f P.raw (Probe.tap 0) (a := 0) le_rfl).mpr
      ⟨P.floor, (Probe.pull_tap ..).le⟩,
    bd_of_le (Probe.transfer_le f P.raw (Probe.tap 0))⟩

lemma le_correctBy {P Q : BProbe L I Y} :
    Q ≤ P.correctBy f ↔ Q ≤ P ∧ Q.pull f = ⊥ := by
  rw [← le_bot_iff]
  exact Probe.le_transfer_iff f P.raw Q.raw (a := 0) (P := Probe.tap 0) le_rfl

lemma correctBy_le (P : BProbe L I Y) : P.correctBy f ≤ P :=
  ((le_correctBy f).mp le_rfl).1

@[simp] lemma pull_correctBy (P : BProbe L I Y) : (P.correctBy f).pull f = ⊥ :=
  ((le_correctBy f).mp le_rfl).2

lemma cap_correctBy (P : BProbe L I Y) : (P.correctBy f).cap = P.cap - (P.pull f).cap := by
  rw [← defect_bot (P.pull f)]
  apply scale_inj u I
  rw [map_sub, scale_cap, scale_cap, scale_defect]
  exact Probe.len_transfer f P.raw (a := 0) (P := Probe.tap 0) le_rfl

lemma defect_pull_eq {P Q : BProbe L I Y}
    (hq : Q.pull f = ⊥) (hl : P.correctBy f ≤ Q) :
    P.defect Q = (P.pull f).cap := by
  have h : P ⊓ Q = P.correctBy f := by
    refine le_antisymm ((le_correctBy f).mpr ⟨inf_le_left,?_⟩)
      (le_inf (correctBy_le f _) hl)
    exact le_bot_iff.mp ((pull_mono f inf_le_right).trans hq.le)
  rw [defect_inf,h,cap_correctBy,sub_sub_cancel]

end ProbeCalculus.BProbe

namespace Jets.Coeff

variable {R : Type} [CommRing R] {X : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {κ : Type} [Fintype κ] (C : Coeff u R X)

abbrev Vec (X : ι → Type) (κ : Type) (i : ι) := κ → X i

def col (v : κ → R) (i : ι) : X i →+ (κ → X i) :=
  AddMonoidHom.pi fun k => C.act (v k) i

omit [∀ i, Finite (X i)] [Fintype κ] in
lemma col_apply (v : κ → R) (i : ι) (x : X i) (k : κ) :
    C.col v i x k = C.rep (v k) i * x := rfl

variable (Q : BProbe L I (Vec X κ))

lemma col_smul (v : κ → R) (r : R) :
    Q.pull (C.col (r • v)) = C.star r (Q.pull (C.col v)) := by
  rw [star,pull_pull]
  refine pull_congr Q ?_
  have he : ∀ᶠ i in u, ∀ k, C.rep (r * v k) i = C.rep r i * C.rep (v k) i :=
    eventually_all.mpr fun k => C.mul r (v k)
  filter_upwards [he] with i hi x
  ext k
  rw [col_apply,Pi.smul_apply,smul_eq_mul,hi,AddMonoidHom.coe_comp,Function.comp_apply,
    col_apply,act_apply,mul_assoc,mul_left_comm]

lemma col_add (v w : κ → R) :
    Q.pull (C.col (v+w)) ≤ Q.pull (C.col v) ⊔ Q.pull (C.col w) := by
  refine le_trans ?_ (pull_add_le Q (C.col v) (C.col w))
  refine (pull_congr Q ?_).le
  have he : ∀ᶠ i in u, ∀ k, C.rep (v k + w k) i = C.rep (v k) i + C.rep (w k) i :=
    eventually_all.mpr fun k => C.add (v k) (w k)
  filter_upwards [he] with i hi x
  ext k
  simp only [col_apply,Pi.add_apply,AddMonoidHom.add_apply,hi,add_mul]

lemma col_zero : Q.pull (C.col 0) = ⊥ := by
  refine (pull_congr Q ?_).trans (pull_zero _)
  filter_upwards [C.zero] with i hi x
  ext k
  simp [col_apply,hi]

def nullCols : Submodule R (κ → R) := {
  carrier := {v | Q.pull (C.col v) = ⊥}
  zero_mem' := C.col_zero Q, add_mem' := by
    intro v w hv hw
    change Q.pull (C.col v) = ⊥ at hv
    change Q.pull (C.col w) = ⊥ at hw
    exact le_bot_iff.mp ((C.col_add Q v w).trans (sup_le hv.le hw.le))
  smul_mem' := by
    intro r v hv
    change Q.pull (C.col v) = ⊥ at hv
    change Q.pull (C.col (r • v)) = ⊥
    rw [C.col_smul, hv, star_bot]
}

lemma mem_nullCols {v : κ → R} : v ∈ C.nullCols Q ↔ Q.pull (C.col v) = ⊥ := Iff.rfl

lemma nullCols_anti : Antitone (fun Q : BProbe L I (Vec X κ) => C.nullCols Q) := by
  intro Q Q' h v hv
  exact le_bot_iff.mp ((pull_mono _ h).trans ((C.mem_nullCols _).mp hv).le)

end Jets.Coeff
end OAI.NumberTheory.Beal
end

/-
SPDX-License-Identifier: Apache-2.0
A finite set of columns, and one cyclic step in the image.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α : Type} [Fintype κ] [Fintype α]
namespace Coeff
variable {R : Type} [CommRing R] {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable (C : Coeff u R X) (Q : BProbe L I (Vec X κ))

def pick (X : ι → Type) [∀ i, CommRing (X i)] (k : κ) (i : ι) : Vec X κ i →+ X i :=
  Pi.evalAddMonoidHom _ k

def array (m : α → κ → R) (i : ι) : Vec X α i →+ Vec X κ i :=
  ∑ j, (C.col (m j) i).comp (pick X j i)

omit [Fintype κ] [∀ i, Finite (X i)] in
lemma array_apply (m : α → κ → R) (i : ι) (x : Vec X α i) (k : κ) :
    C.array m i x k = ∑ j, C.rep (m j k) i * x j := by
  exact map_sum ((pick X k i).comp (AddMonoidHom.eval x)) (fun j => (C.col (m j) i).comp (pick X j i)) _

omit [Fintype α] in
lemma pull_zero_of (Q : BProbe L I (Vec X κ)) {Y : ι → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {s : Finset α} (f : α → ∀ i, Y i →+ Vec X κ i)
    (h : ∀ j ∈ s, Q.pull (f j) = ⊥) :
    Q.pull (∑ j ∈ s, f j) = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,pull_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact le_bot_iff.mp ((pull_add_le _ _ _).trans (sup_le
      (h _ (Finset.mem_insert_self ..)).le
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi)).le))

lemma kill_array {m : α → κ → R} (h : ∀ j, m j ∈ C.nullCols Q) :
    Q.pull (C.array m) = ⊥ := by
  let f (j : α) := fun i => (C.col (m j) i).comp (pick X j i)
  have he : C.array m = ∑ j, f j := by
    funext i
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine pull_zero_of _ f fun j _ => ?_
  dsimp only [f]
  rw [← pull_pull,(C.mem_nullCols _).mp (h j),pull_bot]

lemma cap_array_le {m : α → κ → R} {A : BProbe L I (Vec X κ)}
    (hA : A ≤ Q) (h : ∀ j, m j ∈ C.nullCols A) :
    (Q.pull (C.array m)).cap ≤ Q.cap - A.cap := by
  have hc := pull_loss_mono (C.array m) hA
  rw [C.kill_array _ h, cap_bot] at hc
  linarith only [hc]

end Coeff

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}

namespace Prism

/-- A proof that the columns can be added at the indicated total cost.
Each step gives one cyclic generator with two annihilators modulo the
columns already allowed. -/
inductive Steps (P : Prism p K) (m : ℕ) (Z : Submodule P.R (κ → P.R)) :
    Submodule P.R (κ → P.R) → ℝ → Prop where
  | start {U} (h : U ≤ Z) : Steps P m Z U 0
  | step {U V d} (prev : Steps P m Z U d) (v : κ → P.R) (s : Slot p K)
      (hs : s.1 ≤ m) (a : P.R) (ha : P.ev s a ≠ 0)
      (hk : P.eta s • v ∈ U) (hl : a • v ∈ U)
      (hc : V ≤ U ⊔ Submodule.span P.R {v}) :
      Steps P m Z V (d + P.w s a)
  | weaken {U V c d} (prev : Steps P m Z U c) (h : V ≤ U) (ht : c ≤ d) :
      Steps P m Z V d

end Prism

namespace Frame
variable {b : Budget p} (T : Frame L P b) {g : Strip b} {D : Band}

lemma one_drop (s : Slot p K) (hs : s.1 ≤ b.shifts) {a : P.R} (ha : P.ev s a ≠ 0)
    (hg : g.On D) {Q : BProbe L I T.X} (h : Q ≤ T.F I g)
    (h₁ : T.C.star (P.eta s) Q = ⊥) (h₂ : T.C.star a Q = ⊥) :
    Q.cap ≤ D.width * P.w s a := by
  have hq : Q ≤ T.jet I s 1 g := by
    rw [T.one_eq_ker I hs]
    exact T.C.le_ker.mpr ⟨h,h₁⟩
  have hc := pull_loss_mono (T.C.act a) hq
  change Q.cap - (T.C.star a Q).cap ≤
    (T.jet I s 1 g).cap - (T.C.star a (T.jet I s 1 g)).cap at hc
  rw [h₂,cap_bot,sub_zero,T.one_scalar I hs ha,T.cap_one I hs,T.cap_one I hs] at hc
  rw [mul_comm]
  exact hc.trans (Strip.area_sub_tilt_le hg (P.w_nonneg ..))

lemma allow_columns (hg : g.On D) {Z U : Submodule P.R (κ → P.R)} {d : ℝ}
    (chain : P.Steps b.shifts Z U d)
    (Q : BProbe L I (Coeff.Vec T.X κ))
    (hQ : ∀ v, Q.pull (T.C.col v) ≤ T.F I g) (hZ : Z ≤ T.C.nullCols Q) :
    ∃ A ≤ Q, U ≤ T.C.nullCols A ∧ Q.cap - A.cap ≤ D.width * d := by
  induction chain with
  | start h => exact ⟨Q,le_rfl,h.trans hZ,by simp⟩
  | @step U V d prev v s hs a ha hk hl hc ih =>
    obtain ⟨A,hA,hU,hcost⟩ := ih
    have hkill (r : P.R) (hr : r • v ∈ U) : T.C.star r (A.pull (T.C.col v)) = ⊥ := by
      rw [← T.C.col_smul]
      exact hU hr
    have h := T.one_drop s hs ha hg ((pull_mono _ hA).trans (hQ v))
      (hkill _ hk) (hkill _ hl)
    refine ⟨A.correctBy (T.C.col v), (correctBy_le _ _).trans hA, hc.trans (sup_le
      (hU.trans (T.C.nullCols_anti (correctBy_le _ _))) ?_), ?_⟩
    · apply Submodule.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact pull_correctBy .. 
    · rw [cap_correctBy,mul_add]
      linarith only [hcost,h]
  | weaken prev h ht ih =>
    obtain ⟨A,hA,hU,hcost⟩ := ih
    exact ⟨A,hA,h.trans hU,hcost.trans (mul_le_mul_of_nonneg_left ht D.width_pos.le)⟩

lemma cost_array (hg : g.On D) {Z U : Submodule P.R (κ → P.R)} {d : ℝ}
    (chain : P.Steps b.shifts Z U d)
    (Q : BProbe L I (Coeff.Vec T.X κ))
    (hQ : ∀ v, Q.pull (T.C.col v) ≤ T.F I g) (hZ : Z ≤ T.C.nullCols Q)
    (m : α → κ → P.R) (hm : ∀ j, m j ∈ U) :
    (Q.pull (T.C.array m)).cap ≤ D.width * d := by
  obtain ⟨A,hA,hu,h⟩ := T.allow_columns hg chain Q hQ hZ
  exact (T.C.cap_array_le Q hA fun j => hu (hm j)).trans h

end Frame
end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Triangular elimination in a jet target. B is the current target
after the earlier layers have been set to zero. U is the image there.
Every layer has one free generator r modulo the next target. The
image has one generator v there, with coefficient a.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ : Type} {m : ℕ}
abbrev Space (P : Prism p K) (κ : Type) := Submodule P.R (κ → P.R)

structure Pivot (P : Prism p K) (m : ℕ) (B U B' U' : P.Space κ)
    (s : Slot p K) (a : P.R) (r v : κ → P.R) : Prop where
  valid : s.1 ≤ m
  nz : P.ev s a ≠ 0
  domain : B' ≤ B
  image : U ≤ B
  next : U' = U ⊓ B'
  vr : v ∈ U
  rr : r ∈ B
  drop : P.eta s • r ∈ B'
  entry : v - a • r ∈ B'
  gen : ∀ x ∈ B, ∃ c : P.R, x - c • r ∈ B'
  cols : ∀ x ∈ U, ∃ c : P.R, x - c • v ∈ B'

variable {B U B' U' Z : P.Space κ} {s : Slot p K} {a : P.R} {r v : κ → P.R}

namespace Pivot

lemma eqn (h : P.Pivot m B U B' U' s a r v) {b t : P.R}
    (e : P.ev s b * P.ev s a = P.ev s t) : b • v - t • r ∈ B' := by
  have hd : P.eta s ∣ b*a - t := by rw [← P.ker,map_sub,map_mul,e,sub_self]
  obtain ⟨c,hc⟩ := hd
  have hr : (b*a-t) • r ∈ B' := by
    rw [hc,mul_comm,mul_smul]
    exact B'.smul_mem c h.drop
  have h₀ := B'.add_mem (B'.smul_mem b h.entry) hr
  simpa only [smul_sub,← mul_smul,sub_smul,sub_add_sub_cancel] using h₀

lemma eta_mem (h : P.Pivot m B U B' U' s a r v) : P.eta s • v ∈ U' := by
  rw [h.next]
  have hz : P.ev s (P.eta s) * P.ev s a = P.ev s 0 := by simp
  exact ⟨U.smul_mem _ h.vr, by simpa using h.eqn hz⟩

lemma span (h : P.Pivot m B U B' U' s a r v) : U ≤ U' ⊔ Submodule.span P.R {v} := by
  intro x hx
  obtain ⟨c,hc⟩ := h.cols x hx
  apply Submodule.mem_sup.mpr
  exact ⟨x - c • v,by rw [h.next]; exact ⟨U.sub_mem hx (U.smul_mem _ h.vr),hc⟩,
    c • v,Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
    sub_add_cancel ..⟩

lemma back (h : P.Pivot m B U B' U' s a r v) {d t : P.R}
    (hd : ∀ x ∈ B', d • x ∈ U') (ht : P.ev s t = P.ev s a) :
    ∀ x ∈ B, (d*t) • x ∈ U := by
  intro x hx
  obtain ⟨c,hc⟩ := h.gen _ hx
  have hv : v - t • r ∈ B' := by
    simpa using h.eqn (b:=1) (t:=t) (by simp [ht])
  have hy : t • x - c • v ∈ B' := by
    have he := B'.sub_mem (B'.smul_mem t hc) (B'.smul_mem c hv)
    rwa [smul_sub,smul_sub,smul_comm t c,sub_sub_sub_cancel_right] at he
  have hh := hd _ hy
  rw [h.next,Submodule.mem_inf,smul_sub] at hh
  rw [mul_smul]
  exact (U.sub_mem_iff_left (U.smul_mem _ (U.smul_mem _ h.vr))).mp hh.1

lemma divide (h : P.Pivot m B U B' U' s a r v) {t : P.R}
    (ht : P.ev s t ≠ 0) (hd : P.w s a ≤ P.w s t) :
    ∃ b, P.ev s b ≠ 0 ∧ P.w s b = P.w s t - P.w s a ∧ b • v - t • r ∈ B' := by
  have hp : 0 < (p.val : ℝ)^s.1 := pow_pos (by exact_mod_cast p.prop.pos) _
  rw [Prism.w,Prism.w,div_le_div_iff_of_pos_right hp,neg_le_neg_iff] at hd
  have hn := (Real.log_le_log_iff (norm_pos_iff.mpr ht) (norm_pos_iff.mpr h.nz)).mp hd
  let b := P.teich s.1 (P.ev s t / P.ev s a)
  have he : P.ev s b = P.ev s t / P.ev s a :=
    P.ev_teich _ s.2 _ (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr h.nz)).mpr hn)
  have hv : P.ev s b ≠ 0 := he.trans_ne (div_ne_zero ht h.nz)
  have hm : P.ev s b * P.ev s a = P.ev s t := by rw [he,div_mul_cancel₀ _ h.nz]
  refine ⟨b,hv,?_,h.eqn hm⟩
  rw [eq_sub_iff_add_eq,← P.w_mul hv h.nz,Prism.w,map_mul,hm,Prism.w]

end Pivot

/-- An elimination certificate starts at the last kernel Z and extends
backwards to all the layers. The real parameter is the total discounted
pivot valuation. -/
inductive Stair (P : Prism p K) (m : ℕ) (Z : P.Space κ) :
    P.Space κ → P.Space κ → ℕ → ℝ → Prop where
  | base : Stair P m Z Z Z 0 0
  | step {B U B' U' s a r v l d} (h : P.Pivot m B U B' U' s a r v)
      (tail : Stair P m Z B' U' l d) :
      Stair P m Z B U (l+1) (d+P.w s a)

namespace Stair
variable {l : ℕ} {d : ℝ}

lemma sat (h : P.Stair m Z B U l d) :
    ∃ t : P.R, P.isTeich t ∧ (∀ i, P.ev i t ≠ 0) ∧ (∀ i, P.w i t = d) ∧
      ∀ x ∈ B, t • x ∈ U := by
  induction h with
  | base => exact ⟨1,P.teich_one,by simp,by simp,by simp⟩
  | @step B U B' U' s a r v l d h _ ih =>
    obtain ⟨t,ht,hn,hw,hs⟩ := ih
    let z := P.teich s.1 (P.ev s a)
    have he : P.ev s z = P.ev s a := P.ev_teich _ s.2 _ (P.norm_ev_le_one ..)
    have hz : P.isTeich z := P.isTeich_teich ..
    have zn : z ≠ 0 := fun hh => h.nz (by rw [← he,hh,map_zero])
    refine ⟨t*z,P.teich_mul ht hz,fun i => ?_,fun i => ?_,h.back hs he⟩
    · rw [map_mul]; exact mul_ne_zero (hn i) (P.teich_ne hz zn i)
    rw [P.w_mul (hn i) (P.teich_ne hz zn i), hw, P.teich_w hz i s]
    rw [Prism.w,he,Prism.w]

lemma nonneg (h : P.Stair m Z B U l d) : 0 ≤ d := by
  induction h with
  | base => exact le_rfl
  | step _ _ ih => exact add_nonneg ih (P.w_nonneg ..)

lemma toSteps (h : P.Stair m Z B U l d) {E : ℝ} {t : P.R}
    (hn : ∀ i, P.ev i t ≠ 0) (hw : ∀ i, P.w i t = E) (hd : d ≤ E)
    (ht : ∀ x ∈ B, t • x ∈ U) {Z' : P.Space κ}
    (hz : Z ≤ Z') (hk : ∀ x, t • x ∈ Z') :
    P.Steps m Z' (U ⊔ Z') (l*E-d) := by
  induction h with
  | base =>
    rw [Nat.cast_zero,zero_mul,sub_zero]
    exact .start (sup_le hz le_rfl)
  | @step B U B' U' s a r v l d h tail ih =>
    have ha := P.w_nonneg s a
    have hd' := tail.nonneg
    have ht' : ∀ x ∈ B', t • x ∈ U' := by
      intro x hx
      rw [h.next]
      exact ⟨ht x (h.domain hx),B'.smul_mem _ hx⟩
    obtain ⟨b,hb,e,hv⟩ := h.divide (hn s) (by rw [hw]; linarith only [hd,hd'])
    have hmem : b • v - t • r ∈ U' := by
      rw [h.next]
      exact ⟨U.sub_mem (U.smul_mem _ h.vr) (ht r h.rr), hv⟩
    have hh := ih (by linarith only [ha,hd]) ht'
    have hc : b • v ∈ U' ⊔ Z' :=
      Submodule.mem_sup.mpr ⟨_,hmem,_,hk r,sub_add_cancel ..⟩
    rw [show ((l+1:ℕ):ℝ)*E-(d+P.w s a) = l*E-d+P.w s b by
      rw [e,hw,Nat.cast_succ]; ring]
    refine hh.step v s h.valid b hb (Submodule.mem_sup_left h.eta_mem) hc
      (sup_le (h.span.trans (sup_le_sup_right le_sup_left _)) (le_sup_right.trans le_sup_left))

end Stair
end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Capacity of a column map to a product of jet targets. We work on the
subprobe annihilated by the product of the pivot brackets. Monotonicity
of capacity loss then gives the bound for every deeper master.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α : Type} [Fintype κ] [Fintype α]
namespace Coeff
variable {R : Type} [CommRing R] {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]

def product (Q : κ → BProbe L I X) : BProbe L I (Vec X κ) :=
  Finset.univ.sup (fun i => (Q i).pull (pick X i))

lemma cap_product (Q : κ → BProbe L I X) : (product Q).cap = ∑ i, (Q i).cap := by
  unfold product
  apply le_antisymm ((cap_finset_sup_le ..).trans (Finset.sum_le_sum fun _ _ => cap_pull_le ..))
  rw [← scale_le u I, map_sum, scale_cap]
  simp_rw [scale_cap]
  rw [← Probe.len_pi (X := fun (_ : κ) => X)]
  apply Probe.len_mono
  refine Probe.le_iff.mpr fun W x hx => World.has_pi.mpr fun i => ?_
  exact (has_pull.mp (hx.mono (raw_mono (Finset.le_sup
    (f := fun i => (Q i).pull (pick X i)) (Finset.mem_univ i))))).2

lemma product_mono {Q Q' : κ → BProbe L I X} (h : ∀ i, Q i ≤ Q' i) :
    product Q ≤ product Q' :=
  Finset.sup_mono_fun fun i _ => pull_mono _ (h i)

lemma product_col (C : Coeff u R X) (Q : κ → BProbe L I X) (v : κ → R) :
    (product Q).pull (C.col v) = Finset.univ.sup (fun i => C.star (v i) (Q i)) := by
  rw [product,pull_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [pull_pull]
  rfl

lemma nul_product (C : Coeff u R X) (Q : κ → BProbe L I X) {v : κ → R}
    (h : ∀ i, C.star (v i) (Q i) = ⊥) : v ∈ C.nullCols (product Q) := by
  rw [mem_nullCols,product_col]
  exact le_bot_iff.mp (Finset.sup_le fun i _ => (h i).le)

end Coeff

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}

namespace Prism
variable (P)
def relations (s : κ → Slot p K) (q : κ → ℕ) : P.Space κ := {
  carrier := {v | ∀ i, P.eta (s i) ^ q i ∣ v i}
  zero_mem' := fun _ => dvd_zero _, add_mem' h h' := fun i => dvd_add (h i) (h' i)
  smul_mem' c _ h := fun i => dvd_mul_of_dvd_right (h i) (c:P.R)
}

omit [Fintype κ] in
lemma mem_relations (s : κ → Slot p K) (q : κ → ℕ) (v : κ → P.R) :
    v ∈ P.relations s q ↔ ∀ i, P.eta (s i) ^ q i ∣ v i := Iff.rfl
end Prism

namespace Frame
open Coeff
variable {b : Budget p} (T : Frame L P b) (I : Sector)
variable {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

def jets (s : κ → Slot p K) (q : κ → ℕ) (g : Strip b) :=
  Coeff.product fun i => T.jet I (s i) (q i) g

lemma jets_cap (hs : ∀ i, (s i).1 ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n) (g : Strip b) :
    (T.jets I s q g).cap = (∑ i, (q i:ℝ)) * g.area := by
  rw [jets,cap_product,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => T.cap_any I (hs i) (by have := hq i; omega) _

lemma target_bound (hs : ∀ i, (s i).1 ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n)
    {U : P.Space κ} {d : ℝ}
    (cert : P.Stair b.shifts (P.relations s q) ⊤ U (∑ i, q i) d)
    (hg : g.High D d) (m : α → κ → P.R) (hm : ∀ j, m j ∈ U) :
    ((T.jets I s q g).pull (T.C.array m)).cap ≤
      (∑ i, (q i:ℝ))*g.area - D.width*d := by
  obtain ⟨t,ht,hn,hw,hU⟩ := cert.sat
  let A (i : κ) := T.C.ker t (T.jet I (s i) (q i) g)
  let Q := Coeff.product A
  have hA i : A i ≤ T.jet I (s i) (q i) g := T.C.ker_le _ _
  have hj : Q ≤ T.jets I s q g := Coeff.product_mono hA
  have hz : P.relations s q ≤ T.C.nullCols Q := by
    intro v hv
    exact T.C.nul_product A (fun i =>
      T.C.kill_down (hA i) (T.C.kill_dvd (T.kill_any I (hs i) (hq i) g) (hv i)))
  have htk (x : κ → P.R) : t • x ∈ T.C.nullCols Q := by
    exact T.C.nul_product A (fun i => T.C.kill_dvd (T.C.kill_ker t _) (dvd_mul_right ..))
  have hQ (v) : Q.pull (T.C.col v) ≤ T.F I g := by
    rw [show Q = Coeff.product A from rfl, Coeff.product_col]
    exact Finset.sup_le fun i _ =>
      (T.C.star_mono _ (hA i)).trans ((T.C.star_le (T.stable_jet I (s i) (q i) g) _).trans (T.jet_le I _ _ _))
  have hc := cert.toSteps hn hw (le_refl d) hU hz htk
  have bound := T.cost_array hg.1 hc Q hQ le_rfl m (fun j => Submodule.mem_sup_left (hm j))
  have hcap : Q.cap = (∑ i, (q i:ℝ))*(d*D.width) := by
    dsimp only [Q,A]
    rw [cap_product,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ : q i ≤ b.n := by have := hq i; omega
    have hn' : t ≠ 0 := fun e => hn (s i) (by rw [e,map_zero])
    rw [cap_ker,loss,T.jet_teich I (s i) _ ht hn',hw,
      T.cap_any I (hs i) h₁,T.cap_any I (hs i) h₁,← mul_sub,
      Strip.area_sub_tilt_eq hg cert.nonneg]
  have h := pull_loss_mono (T.C.array m) hj
  rw [hcap,T.jets_cap I hs hq] at h
  rw [Nat.cast_sum] at bound
  linarith only [h,bound]

end Frame
end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
A second use of each pivot, now to generate the quotient by the image.
Together the two filtrations attain the measured capacity exactly.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α : Type} {m : ℕ}

namespace Prism
variable {B U Z Z' : P.Space κ} {l : ℕ} {d : ℝ}

lemma Steps.start_mono (h : P.Steps m Z U d) (hz : Z ≤ Z') : P.Steps m Z' U d := by
  induction h with
  | start h => exact .start (h.trans hz)
  | step _ v s hs a ha hk hl hc ih => exact ih.step v s hs a ha hk hl hc
  | weaken _ h ht ih => exact ih.weaken h ht

lemma Steps.enlarge (h : P.Steps m Z U d) : P.Steps m Z (U ⊔ Z) d := by
  induction h with
  | start h => exact .start (sup_le h le_rfl)
  | step _ v s hs a ha hk hl hc ih =>
    exact ih.step v s hs a ha (Submodule.mem_sup_left hk) (Submodule.mem_sup_left hl)
      (sup_le (hc.trans (sup_le_sup_right le_sup_left _)) (le_sup_right.trans le_sup_left))
  | weaken _ h ht ih => exact ih.weaken (sup_le_sup_right h _) ht

lemma Stair.contain (h : P.Stair m Z B U l d) : Z ≤ U ∧ U ≤ B := by
  induction h with
  | base => exact ⟨le_rfl,le_rfl⟩
  | step h _ ih => exact ⟨ih.1.trans (h.next.le.trans inf_le_left),h.image⟩

lemma Stair.quotient (h : P.Stair m Z B U l d) : P.Steps m U B d := by
  induction h with
  | base => exact .start le_rfl
  | @step B U B' U' s a r v l d h _ ih =>
    have hc := (ih.start_mono (h.next.le.trans inf_le_left)).enlarge
    refine hc.step r s h.valid a h.nz (Submodule.mem_sup_left h.drop) ?_ ?_
    · have h₁ : v ∈ B' ⊔ U := Submodule.mem_sup_right h.vr
      have h₂ : v - a • r ∈ B' ⊔ U := Submodule.mem_sup_left h.entry
      simpa using (B' ⊔ U).sub_mem h₁ h₂
    · intro x hx
      obtain ⟨c,hc⟩ := h.gen x hx
      exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup_left hc, _,
        Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton r)), sub_add_cancel ..⟩

end Prism

variable [Fintype κ] [Fintype α]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
namespace Coeff
variable {R : Type} [CommRing R] {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable (C : Coeff u R X) (Q : BProbe L I (Vec X κ))

def insertAt (_C : Coeff u R X) [DecidableEq κ] (k : κ) (i : ι) : X i →+ Vec X κ i :=
  AddMonoidHom.pi (fun j => if j=k then AddMonoidHom.id _ else 0)

lemma insertAt_eq [DecidableEq κ] (k : κ) :
    Q.pull (C.insertAt k) = Q.pull (C.col (Pi.single k 1)) := by
  refine pull_congr _ ?_
  filter_upwards [C.zero,C.one] with i h₀ h₁ x
  ext j
  by_cases he : j=k
  · subst j; simp [insertAt,col_apply,h₁]
  simp [insertAt,col_apply,h₀,he]

lemma nullCols_top (h : ⊤ ≤ C.nullCols Q) : Q = ⊥ := by
  classical
  have hp (k : κ) : Q.pull (C.insertAt k) = ⊥ := by
    rw [insertAt_eq]
    exact h (Submodule.mem_top)
  let f (k : κ) (i : ι) := (C.insertAt k i).comp (pick X k i)
  have hf : (∑ k, f k) = fun i => AddMonoidHom.id (Vec X κ i) := by
    funext i
    rw [Finset.sum_apply]
    apply AddMonoidHom.ext
    intro x
    funext j
    change (∑ k, f k i) x j = x j
    have he : (∑ k, f k i) x j = ∑ k, f k i x j :=
      map_sum ((pick X j i).comp (AddMonoidHom.eval x)) (fun k => f k i) _
    rw [he,Finset.sum_eq_single j]
    · simp [f,insertAt,pick]
    · intro k _ hk
      simp [f,insertAt,hk.symm]
    · simp
  have := pull_zero_of Q (s:=Finset.univ) f (by
    intro k _
    dsimp only [f]
    rw [← pull_pull,hp,pull_bot])
  rwa [hf,pull_id] at this

lemma cols_array [DecidableEq α] (m : α → κ → R) (j : α) :
    (Q.pull (C.array m)).pull (C.insertAt j) = Q.pull (C.col (m j)) := by
  rw [pull_pull]
  refine pull_congr Q (Eventually.of_forall fun i x => ?_)
  ext k
  simp only [AddMonoidHom.comp_apply, array_apply]
  rw [Finset.sum_eq_single j]
  · simp [insertAt, col_apply]
  · intro z _ hz
    simp [insertAt,hz]
  · simp

lemma kill_cols {m : α → κ → R} (h : Q.pull (C.array m) = ⊥) :
    Submodule.span R (Set.range m) ≤ C.nullCols Q := by
  classical
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  rw [SetLike.mem_coe,mem_nullCols,← cols_array,h,pull_bot]

end Coeff

namespace Frame
variable {b : Budget p} (T : Frame L P b)
variable {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band} {d : ℝ}

lemma cap_le_steps {Z : P.Space κ} (hg : g.On D) (chain : P.Steps b.shifts Z ⊤ d)
    (Q : BProbe L I (Coeff.Vec T.X κ))
    (hQ : ∀ v, Q.pull (T.C.col v) ≤ T.F I g) (hZ : Z ≤ T.C.nullCols Q) :
    Q.cap ≤ D.width*d := by
  obtain ⟨A,_,hu,h⟩ := T.allow_columns hg chain Q hQ hZ
  rwa [T.C.nullCols_top A hu,cap_bot,sub_zero] at h

variable (I)
lemma jets_col (s : κ → Slot p K) (q : κ → ℕ) (g : Strip b) (v : κ → P.R) :
    (T.jets I s q g).pull (T.C.col v) ≤ T.F I g := by
  rw [jets,Coeff.product_col]
  exact Finset.sup_le fun i _ =>
    (T.C.star_le (T.stable_jet I (s i) (q i) g) _).trans (T.jet_le I _ _ _)

lemma jets_null (hs : ∀ i, (s i).1 ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n) (g : Strip b) :
    P.relations s q ≤ T.C.nullCols (T.jets I s q g) :=
  fun _ h => T.C.nul_product _ fun i => T.C.kill_dvd (T.kill_any I (hs i) (hq i) g) (h i)

lemma target_lower (hs : ∀ i, (s i).1 ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n)
    (A : α → κ → P.R)
    (cert : P.Steps b.shifts (P.relations s q ⊔ Submodule.span P.R (Set.range A)) ⊤ d)
    (hg : g.On D) :
    (∑ i, (q i:ℝ))*g.area - D.width*d ≤
      ((T.jets I s q g).pull (T.C.array A)).cap := by
  let M := T.C.array A
  let J := T.jets I s q g
  have hc := correctBy_le M J
  have h := T.cap_le_steps hg cert (J.correctBy M)
    (fun v => (pull_mono _ hc).trans (T.jets_col I s q g v))
    (sup_le ((T.jets_null I hs hq g).trans (T.C.nullCols_anti hc))
      (T.C.kill_cols _ (pull_correctBy ..)))
  rw [cap_correctBy,show J = T.jets I s q g from rfl,T.jets_cap I hs hq] at h
  exact sub_le_comm.mp h

lemma target_eq (hs : ∀ i, (s i).1 ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n)
    (A : α → κ → P.R)
    (cert : P.Stair b.shifts (P.relations s q) ⊤
      (P.relations s q ⊔ Submodule.span P.R (Set.range A)) (∑ i,q i) d)
    (hg : g.High D d) :
    ((T.jets I s q g).pull (T.C.array A)).cap = (∑ i, (q i:ℝ))*g.area - D.width*d :=
  le_antisymm (T.target_bound I hs hq cert hg A
      (fun j => Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j))))
    (T.target_lower I hs hq A cert.quotient hg.1)

end Frame
end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
One additional layer in an arbitrary ordered list of jets.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField
open scoped Classical

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ : Type} {m : ℕ} {s : κ → Slot p K} {q : κ → ℕ} {i : κ}
variable {U : P.Space κ} {x v : κ → P.R} {a c : P.R}

def bump (q : κ → ℕ) (i : κ) (k : κ) := if k = i then q i + 1 else q k
@[simp] lemma bump_self (q : κ → ℕ) (i : κ) : bump q i i = q i + 1 := ite_eq_left rfl
lemma bump_other (q : κ → ℕ) {i k : κ} (h : k ≠ i) : bump q i k = q k := ite_eq_right h
lemma le_bump (q : κ → ℕ) (i : κ) : q ≤ bump q i := by
  intro k
  by_cases h : k = i
  · rw [h,bump_self]; exact Nat.le_succ _
  rw [bump_other q h]

lemma bump_le {q' : κ → ℕ} (h : q ≤ q') (hi : q i < q' i) : bump q i ≤ q' := by
  intro k
  by_cases he : k = i
  · rw [he,bump_self]; exact hi
  rw [bump_other q he]
  exact h k

lemma sum_bump [Fintype κ] (q : κ → ℕ) (i : κ) : ∑ k, bump q i k = (∑ k, q k)+1 := by
  have he (k : κ) : bump q i k = q k + if k = i then 1 else 0 := by
    unfold bump; split <;> simp_all
  simp [he,Finset.sum_add_distrib]

lemma eta_cancel {t : Slot p K} {j : ℕ} {x y : P.R}
    (h : P.eta t ^ j * x = P.eta t ^ j * y) : x = y :=
  (mul_cancel_left_mem_nonZeroDivisors (pow_mem (P.eta_regular t) j)).mp h

lemma ev_iff_succ_dvd {t : Slot p K} {j : ℕ} {x : P.R} :
    P.eta t ^ (j+1) ∣ P.eta t ^ j * x ↔ P.ev t x = 0 := by
  rw [P.ker,pow_succ]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,eta_cancel (hy.trans (mul_assoc ..))⟩
  exact mul_dvd_mul_left _

lemma rel_anti (s : κ → Slot p K) {q' : κ → ℕ} (h : q ≤ q') :
    P.relations s q' ≤ P.relations s q :=
  fun _ hx k => (pow_dvd_pow _ (h k)).trans (hx k)

lemma rel_bump (hx : x ∈ P.relations s q) :
    x ∈ P.relations s (bump q i) ↔ P.eta (s i) ^ (q i + 1) ∣ x i := by
  constructor
  · intro h
    simpa using h i
  intro h k
  by_cases hk : k = i
  · simpa [hk]
  rw [bump_other q hk]
  exact hx k

def basisCol (P : Prism p K) (s : κ → Slot p K) (q : κ → ℕ) (i : κ) : κ → P.R :=
  Pi.single i (P.eta (s i)^q i)

@[simp] lemma basisCol_self : P.basisCol s q i i = P.eta (s i)^q i := by
  simp [basisCol]

lemma basisCol_mem : P.basisCol s q i ∈ P.relations s q := by
  intro k
  by_cases hk : k = i
  · rw [hk,basisCol_self]
  simp [basisCol,hk]

lemma basisCol_drop :
    P.eta (s i) • P.basisCol s q i ∈ P.relations s (bump q i) := by
  rw [rel_bump ((P.relations s q).smul_mem _ basisCol_mem),Pi.smul_apply,smul_eq_mul,
    basisCol_self,pow_succ,mul_comm]

lemma residual (hx : x ∈ P.relations s q) (he : x i = P.eta (s i)^q i * a) :
    x - a • P.basisCol s q i ∈ P.relations s (bump q i) := by
  rw [rel_bump ((P.relations s q).sub_mem hx
    ((P.relations s q).smul_mem _ basisCol_mem)),Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    basisCol_self,he,mul_comm a,sub_self]
  exact dvd_zero _

lemma cancel_layer (hx : x ∈ P.relations s q) (hv : v ∈ P.relations s q)
    (he : v i = P.eta (s i)^q i * a) (hn : P.ev (s i) a ≠ 0)
    (hc : x i = P.eta (s i)^q i * c) (hr : ‖P.ev (s i) c‖ ≤ ‖P.ev (s i) a‖) :
    ∃ d : P.R, x - d • v ∈ P.relations s (bump q i) := by
  let d := P.teich (s i).1 (P.ev (s i) c / P.ev (s i) a)
  have hd : P.ev (s i) d = P.ev (s i) c / P.ev (s i) a :=
    P.ev_teich _ (s i).2 _ (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hn)).mpr hr)
  refine ⟨d,?_⟩
  rw [rel_bump ((P.relations s q).sub_mem hx ((P.relations s q).smul_mem _ hv)),
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he,hc,mul_left_comm d,← mul_sub,ev_iff_succ_dvd,
    map_sub,map_mul,hd,div_mul_cancel₀ _ hn,sub_self]

lemma scale_vanish (hv : v ∈ P.relations s q) (he : v i = P.eta (s i)^q i * a)
    (hn : P.ev (s i) a ≠ 0) :
    c • v ∈ P.relations s (bump q i) ↔ P.eta (s i) ∣ c := by
  rw [rel_bump ((P.relations s q).smul_mem _ hv),Pi.smul_apply,smul_eq_mul,he,mul_left_comm,
    ev_iff_succ_dvd,map_mul,mul_eq_zero,or_iff_left hn,P.ker]

lemma pivot_of_cancellation (hs : (s i).1 ≤ m) (hu : U ≤ P.relations s q)
    (hv : v ∈ U) (he : v i = P.eta (s i)^q i * a) (hn : P.ev (s i) a ≠ 0)
    (hc : ∀ x ∈ U, ∃ c : P.R, x - c • v ∈ P.relations s (bump q i)) :
    P.Pivot m (P.relations s q) U (P.relations s (bump q i))
      (U ⊓ P.relations s (bump q i)) (s i) a (P.basisCol s q i) v := by
  refine ⟨hs,hn,rel_anti s (le_bump q i),hu,rfl,hv,basisCol_mem,basisCol_drop,
    residual (hu hv) he,?_,hc⟩
  intro x hx
  obtain ⟨b,hb⟩ := hx i
  exact ⟨b,residual hx hb⟩

lemma rel_fg [Fintype κ] (P : Prism p K) (s : κ → Slot p K) (q : κ → ℕ) :
    (P.relations s q).FG := by
  have he : P.relations s q = Submodule.span P.R (Set.range (P.basisCol s q)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro x hx
      have hd : ∀ i, P.eta (s i)^q i ∣ x i := hx
      choose c hc using hd
      have hr : x = ∑ i, c i • P.basisCol s q i := by
        funext k
        rw [Finset.sum_apply,Finset.sum_eq_single k]
        · rw [Pi.smul_apply,basisCol_self,hc,smul_eq_mul,mul_comm]
        · intro i _ hi
          simp [basisCol,hi.symm]
        · simp
      rw [hr]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_range_self i))
    rintro _ ⟨i,rfl⟩
    exact basisCol_mem
  rw [he]
  exact Submodule.fg_span (Set.finite_range _)

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Selecting a pivot among finitely many generators also gives generators
of the next kernel. Only the evaluated coefficients are divided.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField
open scoped Classical

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ : Type} {m : ℕ} {s : κ → Slot p K} {q : κ → ℕ} {i : κ}
variable {U : P.Space κ} {v : κ → P.R} {a : P.R}

lemma reduce_generators {S : Set (κ → P.R)} (hf : S.Finite)
    (hS : Submodule.span P.R S = U)
    (hu : U ≤ P.relations s q) (hv : v ∈ U)
    (he : v i = P.eta (s i)^q i * a) (hn : P.ev (s i) a ≠ 0)
    (h : ∀ x ∈ S, ∃ c : P.R, x - c • v ∈ P.relations s (bump q i)) :
    (U ⊓ P.relations s (bump q i)).FG ∧
    ∀ x ∈ U, ∃ c : P.R, x - c • v ∈ P.relations s (bump q i) := by
  choose! c hc using h
  let f (x : κ → P.R) := x - c x • v
  let V := Submodule.span P.R (insert (P.eta (s i) • v) (f '' S))
  have hf' (x) (hx : x ∈ S) : f x ∈ V :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_image_of_mem f hx))
  have h₀ : P.eta (s i) • v ∈ V := Submodule.subset_span (Set.mem_insert ..)
  have h₁ : V ≤ U ⊓ P.relations s (bump q i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ (rfl|⟨x,hx,rfl⟩)
    · exact ⟨U.smul_mem _ hv,(scale_vanish (hu hv) he hn).mpr dvd_rfl⟩
    have : x ∈ U := hS ▸ Submodule.subset_span (R:=P.R) hx
    exact ⟨U.sub_mem this (U.smul_mem _ hv),hc x hx⟩
  have h₂ : U ≤ V ⊔ Submodule.span P.R {v} := by
    rw [← hS]
    refine Submodule.span_le.mpr fun x hx => ?_
    exact Submodule.mem_sup.mpr ⟨_,hf' x hx,_,Submodule.mem_span_singleton.mpr
      ⟨c x,rfl⟩,sub_add_cancel ..⟩
  have decomp (x) (hx : x ∈ U) : ∃ b : P.R, x - b • v ∈ V := by
    obtain ⟨y,hy,z,hz,hx'⟩ := Submodule.mem_sup.mp (h₂ hx)
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨b,by rwa [← hx',add_sub_cancel_right]⟩
  refine ⟨?_,fun x hx => ?_⟩
  · have hh : V = U ⊓ P.relations s (bump q i) := by
      refine le_antisymm h₁ ?_
      intro x hx
      obtain ⟨b,hb⟩ := decomp x hx.1
      have hh : b • v ∈ P.relations s (bump q i) := by
        simpa using (P.relations s (bump q i)).sub_mem hx.2 (h₁ hb).2
      obtain ⟨y,hy⟩ := (scale_vanish (hu hv) he hn).mp hh
      have hv' : b • v ∈ V := by rw [hy,mul_comm,mul_smul]; exact V.smul_mem _ h₀
      exact (V.sub_mem_iff_left hv').mp hb
    rw [← hh]
    exact Submodule.fg_span ((hf.image f).insert _)
  · obtain ⟨b,hb⟩ := decomp x hx
    exact ⟨b,(h₁ hb).2⟩

lemma choose_pivot (hs : (s i).1 ≤ m) (hf : U.FG) (hu : U ≤ P.relations s q)
    (hv : v ∈ U) (he : v i = P.eta (s i)^q i * a) (hn : P.ev (s i) a ≠ 0) :
    (U ⊓ P.relations s (bump q i)).FG ∧ ∃ (w : κ → P.R) (b : P.R),
      w i = P.eta (s i)^q i * b ∧
      P.Pivot m (P.relations s q) U (P.relations s (bump q i))
        (U ⊓ P.relations s (bump q i)) (s i) b (P.basisCol s q i) w := by
  obtain ⟨S,hS⟩ := hf
  let s' := insert v S
  have hg : Submodule.span P.R (↑s' : Set (κ → P.R)) = U := by
    rw [show s' = insert v S from rfl,Finset.coe_insert,Submodule.span_insert,hS]
    exact sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  have hsub (x) (hx : x ∈ s') : x ∈ U := by rw [← hg]; exact Submodule.subset_span hx
  have hdx (x) (hx : x ∈ s') : P.eta (s i)^q i ∣ x i := hu (hsub x hx) i
  choose! c hc using fun x hx => show ∃ y, x i = P.eta (s i)^q i * y from hdx x hx
  have hv' : v ∈ s' := Finset.mem_insert_self ..
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image s' (fun x => ‖P.ev (s i) (c x)‖) ⟨v,hv'⟩
  have hc' : c v = a := eta_cancel ((hc v hv').symm.trans he)
  have hn' : P.ev (s i) (c w) ≠ 0 := by
    have hle := hmax v hv'
    rw [hc'] at hle
    exact norm_pos_iff.mp ((norm_pos_iff.mpr hn).trans_le hle)
  have hall x (hx : x ∈ s') := cancel_layer (hu (hsub x hx)) (hu (hsub w hw)) (hc w hw)
    hn' (hc x hx) (hmax x hx)
  obtain ⟨hnext,hcols⟩ :=
    reduce_generators s'.finite_toSet hg hu (hsub w hw) (hc w hw) hn' hall
  exact ⟨hnext,w,c w,hc w hw,pivot_of_cancellation hs hu (hsub w hw) (hc w hw) hn' hcols⟩

/-- A column separates this row from all other requests at the same
slot, to full precision. The remaining slots can be killed by their
own parameters. -/
def Separated (P : Prism p K) (s : κ → Slot p K) (q : κ → ℕ) (U : P.Space κ) : Prop :=
  ∀ i, ∃ v ∈ U, P.ev (s i) (v i) ≠ 0 ∧
    ∀ k, k ≠ i → P.eta (s k)^q k ∣ v k

lemma Separated.witness {t : κ → ℕ} (h : P.Separated s q U) (ht : t ≤ q) (i : κ) :
    ∃ v ∈ U ⊓ P.relations s t, ∃ a, v i = P.eta (s i)^t i * a ∧ P.ev (s i) a ≠ 0 := by
  obtain ⟨x,hx,hn,hz⟩ := h i
  refine ⟨P.eta (s i)^t i • x,⟨U.smul_mem _ hx,?_⟩,x i,rfl,hn⟩
  intro k
  by_cases hk : k=i
  · subst k
    exact dvd_mul_right ..
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (ht k)).trans (hz k hk)) _

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Bounds on successive layers are enough for the column calculation.
The elimination order is free except for precedence within a row.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ : Type} {m : ℕ} {s : κ → Slot p K} {q r t : κ → ℕ}
variable {U : P.Space κ} {i : κ} {d c : ℝ}

/-- A discounted bound holds on the full kernel of the preceding readings. -/
def Claim (P : Prism p K) (s : κ → Slot p K) (U : P.Space κ) (t : κ → ℕ) (i : κ)
    (c : ℝ) : Prop :=
  ∀ v ∈ U, v ∈ P.relations s t → ∀ a, v i = P.eta (s i)^t i * a →
    P.ev (s i) a ≠ 0 → c ≤ P.w (s i) a

inductive Route (P : Prism p K) (s : κ → Slot p K) (U : P.Space κ) (q : κ → ℕ) :
    (κ → ℕ) → ℝ → Prop where
  | finish : Route P s U q q 0
  | add {t : κ → ℕ} {i : κ} {c d : ℝ} (hl : t i < q i) (h : P.Claim s U t i c)
      (tail : Route P s U q (bump t i) d) : Route P s U q t (c+d)
  | lower {t : κ → ℕ} {c d : ℝ} (h : Route P s U q t d) (hc : c ≤ d) : Route P s U q t c

lemma Route.mono (h : P.Route s U q t d) {V : P.Space κ} (hv : V ≤ U) :
    P.Route s V q t d := by
  induction h with
  | finish => exact .finish
  | add hl h _ ih => exact .add hl (fun v hh => h v (hv hh)) ih
  | lower _ hc ih => exact ih.lower hc

lemma Route.join (h : P.Route s U r t d) (hr : r ≤ q) (h' : P.Route s U q r c) :
    P.Route s U q t (d+c) := by
  induction h with
  | finish => rwa [zero_add]
  | add hl h _ ih =>
    rw [add_assoc]
    exact .add (hl.trans_le (hr _)) h ih
  | lower _ hc ih => exact ih.lower (add_le_add_left hc _)

lemma Route.ordered (h : P.Route s U q t d) : t ≤ q := by
  induction h with
  | finish => exact le_rfl
  | add _ _ _ ih => exact (le_bump _ _).trans ih
  | lower _ _ ih => exact ih

lemma Route.empty [Fintype κ] (P : Prism p K) (s : κ → Slot p K)
    (U : P.Space κ) {t : κ → ℕ} (ht : t ≤ q) : P.Route s U q t 0 := by
  by_cases he : t = q
  · rw [he]
    exact .finish
  have hex : ∃ i, t i < q i := by
    by_contra! hn
    exact he (le_antisymm ht hn)
  obtain ⟨i,hi⟩ := hex
  have hn := bump_le ht hi
  simpa only [zero_add] using Route.add hi (c:=0)
    (fun _ _ _ _ _ _ => P.w_nonneg ..) (Route.empty P s U hn)
termination_by (∑ i, q i) - ∑ i, t i
decreasing_by
  have hd := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (bump_le ht hi) k)
  rw [sum_bump] at hd ⊢
  omega

variable [Fintype κ]

lemma Route.stair_from (h : P.Route s U q t d) (hs : ∀ i, (s i).1 ≤ m)
    (hz : P.relations s q ≤ U) (hu : P.Separated s q U) (hf : (U ⊓ P.relations s t).FG) :
    ∃ D ≥ d, P.Stair m (P.relations s q) (P.relations s t)
      (U ⊓ P.relations s t) ((∑ i,q i) - ∑ i,t i) D := by
  induction h with
  | finish =>
    rw [inf_eq_right.mpr hz,Nat.sub_self]
    exact ⟨0,le_rfl,.base⟩
  | @add t i c d hl h tail ih =>
    have hle := (le_bump t i).trans tail.ordered
    obtain ⟨v,hv,a,he,hn⟩ := hu.witness hle i
    obtain ⟨hnxt,w,b,hw,hp⟩ := choose_pivot (hs i) hf inf_le_right hv he hn
    have hsub := rel_anti (P:=P) s (le_bump t i)
    rw [inf_assoc,inf_eq_right.mpr hsub] at hnxt hp
    obtain ⟨D,hD,h'⟩ := ih hnxt
    have hc := h _ hp.vr.1 hp.vr.2 _ hw hp.nz
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => tail.ordered i)
    rw [sum_bump] at h' ht
    rw [show ((∑ i,q i) - ∑ i,t i) = ((∑ i,q i) - ((∑ i,t i)+1))+1 by omega]
    exact ⟨_,by linarith only [hc,hD],.step hp h'⟩
  | lower _ hc ih =>
    obtain ⟨D,hD,h'⟩ := ih hf
    exact ⟨D,hc.trans hD,h'⟩

omit [Fintype κ] in
lemma rel_zero (P : Prism p K) (s : κ → Slot p K) :
    P.relations s 0 = ⊤ := by
  ext v
  simp [mem_relations]

lemma Route.stair (h : P.Route s U q 0 d) (hs : ∀ i, (s i).1 ≤ m)
    (hz : P.relations s q ≤ U) (hu : P.Separated s q U) (hf : U.FG) :
    ∃ D ≥ d, P.Stair m (P.relations s q) ⊤ U (∑ i,q i) D := by
  simpa [rel_zero] using h.stair_from hs hz hu (by simpa [rel_zero])

lemma separated_stair (hs : ∀ i, (s i).1 ≤ m)
    (hz : P.relations s q ≤ U) (hu : P.Separated s q U) (hf : U.FG) :
    ∃ d, P.Stair m (P.relations s q) ⊤ U (∑ i,q i) d := by
  obtain ⟨d,_,hd⟩ := (Route.empty P s U (t:=0) (q:=q) (fun _ => Nat.zero_le _)).stair hs hz hu hf
  exact ⟨d,hd⟩

lemma separated_of_full {α : Type} (A : α → κ → P.R)
    (hA : ∀ i, ∃ v ∈ Submodule.span P.R (Set.range A), P.ev (s i) (v i) ≠ 0 ∧
      ∀ k, s k = s i → k ≠ i → v k = 0) :
    P.Separated s q (P.relations s q ⊔ Submodule.span P.R (Set.range A)) := by
  classical
  intro i
  obtain ⟨v,hv,hn,h⟩ := hA i
  let S := Finset.univ.filter fun k => s k ≠ s i
  let a := ∏ k ∈ S, P.eta (s k) ^ q k
  have ha : P.ev (s i) a ≠ 0 := by
    rw [show a = ∏ k ∈ S, P.eta (s k) ^ q k from rfl,map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    rw [map_pow]
    exact pow_ne_zero _ (P.ev_eta_ne (Finset.mem_filter.mp hk).2.symm)
  refine ⟨a • v,Submodule.mem_sup_right (Submodule.smul_mem _ _ hv),?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,map_mul]
    exact mul_ne_zero ha hn
  · intro k hk
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases he : s k = s i
    · rw [h k he hk,mul_zero]
      exact dvd_zero _
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun k => P.eta (s k)^q k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)) _

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Uniqueness and monotonicity of the pivot sum, even for different orders
of elimination. The comparison uses a common deep test on one band.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ : Type} {m n l : ℕ} {s : κ → Slot p K} {q : κ → ℕ}
variable {U V Z B : P.Space κ} {d c : ℝ}

namespace Prism
def Supply (P : Prism p K) : Prop :=
  ∃ (ι : Type) (u : Ultrafilter ι) (L : Series u), ∀ b, Nonempty (Frame L P b)

lemma Steps.raise (h : P.Steps m Z U d) (hm : m ≤ n) : P.Steps n Z U d := by
  induction h with
  | start h => exact .start h
  | step _ v s hs a ha hk hl hc ih => exact ih.step v s (hs.trans hm) a ha hk hl hc
  | weaken _ h ht ih => exact ih.weaken h ht

lemma Stair.raise (h : P.Stair m Z B U l d) (hm : m ≤ n) : P.Stair n Z B U l d := by
  induction h with
  | base => exact .base
  | step h _ ih => exact .step {h with valid := h.valid.trans hm} ih

lemma Steps.comp {c : ℝ} (h : P.Steps m Z U d) (k : P.Steps m U V c) :
    P.Steps m Z V (d+c) := by
  induction k with
  | start h' => exact h.weaken h' (by simp)
  | step _ v s hs a ha hk hl hc ih =>
    rw [← add_assoc]
    exact ih.step v s hs a ha hk hl hc
  | weaken _ h ht ih => exact ih.weaken h (by gcongr)

end Prism

variable [Fintype κ]
namespace Frame
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {b : Budget p} (T : Frame L P b) (I : Sector)
variable {g : Strip b} {D : Band}

lemma witness_bound (hs : ∀ i, (s i).1 ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n)
    (h : P.Stair b.shifts (P.relations s q) ⊤ U (∑ i, q i) d) (hg : g.High D d) :
    ∃ A ≤ T.jets I s q g, U ≤ T.C.nullCols A ∧ D.width*d ≤ A.cap := by
  obtain ⟨t,ht,hn,hw,hU⟩ := h.sat
  let A (i : κ) := T.C.ker t (T.jet I (s i) (q i) g)
  let Q := Coeff.product A
  have hA i : A i ≤ T.jet I (s i) (q i) g := T.C.ker_le _ _
  have hj : Q ≤ T.jets I s q g := Coeff.product_mono hA
  have hz := (T.jets_null I hs hq g).trans (T.C.nullCols_anti hj)
  have htk (x : κ → P.R) : t • x ∈ T.C.nullCols Q :=
    T.C.nul_product A (fun i => T.C.kill_dvd (T.C.kill_ker t _) (dvd_mul_right ..))
  have hc := h.toSteps hn hw (le_refl d) hU hz htk
  obtain ⟨R,hr,hr',cost⟩ := T.allow_columns hg.1 hc Q
    (fun v => (pull_mono _ hj).trans (T.jets_col I s q g v)) le_rfl
  refine ⟨R,hr.trans hj,le_sup_left.trans hr',?_⟩
  have hcap : Q.cap = (∑ i, (q i:ℝ))*(d*D.width) := by
    dsimp only [Q,A]
    rw [Coeff.cap_product,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ : q i ≤ b.n := by have := hq i; omega
    have hn' : t ≠ 0 := fun e => hn (s i) (by rw [e,map_zero])
    rw [Coeff.cap_ker,Coeff.loss,T.jet_teich I (s i) _ ht hn',hw,
      T.cap_any I (hs i) h₁,T.cap_any I (hs i) h₁,← mul_sub,
      Strip.area_sub_tilt_eq hg h.nonneg]
  rw [Nat.cast_sum,hcap] at cost
  linarith only [cost]

end Frame

namespace Prism

lemma Supply.compare (supply : P.Supply) (hs : ∀ i, (s i).1 ≤ m)
    (h : P.Stair m (P.relations s q) ⊤ U (∑ i, q i) d)
    (k : P.Steps m U ⊤ c) : d ≤ c := by
  obtain ⟨ι,u,L,frames⟩ := supply
  obtain ⟨b,he,hm,hn⟩ := exists_budget p (2*d) m (2 * ∑ i,q i)
  obtain ⟨T⟩ := frames b
  let D : Band := ⟨1,2,zero_lt_one,one_lt_two⟩
  have hd := h.nonneg
  have hq : ∀ i, 2*q i ≤ b.n := fun i =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (f:=q)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans hn
  let g := Strip.rect b D d
  have hf : g.Flat D d := Strip.rect_flat hd he
  have hg : g.High D d := ⟨hf.onBand,fun r hr => by
    rw [hf.of_mem hr]
    exact le_mul_of_one_le_left hd hr.1⟩
  obtain ⟨A,hA,hu,ha⟩ := T.witness_bound default (fun i => (hs i).trans hm) hq (h.raise hm) hg
  have hc := T.cap_le_steps hg.1 (k.raise hm) A
    (fun v => (pull_mono _ hA).trans (T.jets_col _ s q g v)) hu
  exact le_of_mul_le_mul_left (ha.trans hc) D.width_pos

lemma Supply.monotone (supply : P.Supply) (hs : ∀ i, (s i).1 ≤ m)
    (h : P.Stair m (P.relations s q) ⊤ U (∑ i, q i) d)
    (k : P.Stair m (P.relations s q) ⊤ V (∑ i, q i) c) (hv : V ≤ U) :
    d ≤ c := supply.compare hs h (k.quotient.start_mono hv)

lemma Supply.unique (supply : P.Supply) (hs : ∀ i, (s i).1 ≤ m)
    (h : P.Stair m (P.relations s q) ⊤ U (∑ i, q i) d)
    (k : P.Stair m (P.relations s q) ⊤ U (∑ i, q i) c) :
    d = c := le_antisymm (supply.monotone hs h k le_rfl) (supply.monotone hs k h le_rfl)

lemma Supply.bound (supply : P.Supply) (hs : ∀ i, (s i).1 ≤ m)
    (h : P.Route s U q 0 d) (hu : P.Separated s q U) (hf : U.FG)
    (k : P.Stair m (P.relations s q) ⊤ U (∑ i, q i) c) :
    d ≤ c := by
  obtain ⟨D,hD,h'⟩ := h.stair hs k.contain.1 hu hf
  exact hD.trans_eq (supply.unique hs h' k)

end Prism
end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
All bounds remain true on adding columns that vanish in the target.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ : Type} {s : κ → Slot p K} {t q : κ → ℕ} {U : P.Space κ} {i : κ} {d : ℝ}

lemma Claim.modulo (h : P.Claim s U t i d) (ht : t ≤ q) (hi : t i < q i) :
    P.Claim s (P.relations s q ⊔ U) t i d := by
  intro v hv hrel a ha hn
  obtain ⟨z,hz,x,hx,rfl⟩ := Submodule.mem_sup.mp hv
  have hx' : x ∈ P.relations s t :=
    (P.relations s t).add_mem_iff_right (rel_anti s ht hz) |>.mp hrel
  obtain ⟨y,hy⟩ := (pow_dvd_pow (P.eta (s i)) hi).trans (hz i)
  let b := a - P.eta (s i) * y
  have he : x i = P.eta (s i)^t i * b := by
    rw [Pi.add_apply,hy,pow_succ] at ha
    unfold b
    rw [mul_sub,← mul_assoc,← ha,add_sub_cancel_left]
  have hb : P.ev (s i) b = P.ev (s i) a := by
    unfold b; rw [map_sub,map_mul,P.ev_eta_self,zero_mul,sub_zero]
  have hh := h x hx hx' _ he (hb ▸ hn)
  rw [w,hb] at hh
  exact hh

lemma Route.modulo (h : P.Route s U q t d) :
    P.Route s (P.relations s q ⊔ U) q t d := by
  induction h with
  | finish => exact .finish
  | add hl h tail ih =>
    exact .add hl (h.modulo ((le_bump _ _).trans tail.ordered) hl) ih
  | lower _ hc ih => exact ih.lower hc

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Multiplying target rows by scalars nonzero on evaluation.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ : Type} {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ} {i : κ} {d : ℝ}

lemma cancel_scale {i : Slot p K} {a x : P.R} (ha : P.ev i a ≠ 0) {n : ℕ}
    (h : P.eta i ^ n ∣ a * x) : P.eta i ^ n ∣ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,rfl⟩ := ih ((pow_dvd_pow _ n.le_succ).trans h)
    rw [mul_left_comm,ev_iff_succ_dvd,map_mul] at h
    rw [ev_iff_succ_dvd,show P.ev i y = 0 from (mul_eq_zero.mp h).resolve_left ha]

def Scaled (P : Prism p K) (s : κ → Slot p K) (U V : P.Space κ) (t : κ → ℕ)
    (a : κ → P.R) := ∀ v ∈ V, v ∈ P.relations s t → ∃ u ∈ U, ∀ k, v k = a k * u k

variable {a : κ → P.R}

lemma Claim.rescale (h : P.Claim s U t i d) (ha : ∀ k, P.ev (s k) (a k) ≠ 0)
    (hs : P.Scaled s U V t a) : P.Claim s V t i (d + P.w (s i) (a i)) := by
  intro v hv hz y hy hn
  obtain ⟨u,hu,he⟩ := hs v hv hz
  have hu' : u ∈ P.relations s t :=
    fun k => cancel_scale (ha k) (by rw [← he]; exact hz k)
  obtain ⟨x,hx⟩ := hu' i
  rw [he,hx,mul_left_comm] at hy
  rw [← eta_cancel hy] at hn ⊢
  rw [map_mul] at hn
  rw [P.w_mul (ha i) (right_ne_zero_of_mul hn),add_comm]
  exact add_le_add_right (h _ hu hu' _ hx (right_ne_zero_of_mul hn)) _

variable [Fintype κ]

def scaleVal (P : Prism p K) (s : κ → Slot p K) (a : κ → P.R) (t : κ → ℕ) :=
  ∑ i, (t i : ℝ) * P.w (s i) (a i)

lemma scale_bump (s : κ → Slot p K) (a : κ → P.R) (t : κ → ℕ) (i : κ) :
    P.scaleVal s a (bump t i) = P.scaleVal s a t + P.w (s i) (a i) := by
  classical
  have he (k) : (bump t i k : ℝ) * P.w (s k) (a k) =
      t k * P.w (s k) (a k) + if k = i then P.w (s i) (a i) else 0 := by
    by_cases h : k = i
    · subst k; simp [add_mul]
    simp [bump_other _ h,h]
  simp [scaleVal,he,Finset.sum_add_distrib]

lemma Route.rescale (h : P.Route s U q t d) (ha : ∀ k, P.ev (s k) (a k) ≠ 0)
    (hs : P.Scaled s U V t a) :
    P.Route s V q t (d + P.scaleVal s a q - P.scaleVal s a t) := by
  induction h with
  | finish => rw [zero_add,sub_self]; exact .finish
  | @add t i c d hi h _ ih =>
    have he := ih (fun v hv hz => hs v hv (rel_anti _ (le_bump _ _) hz))
    rw [scale_bump] at he
    exact (Route.add hi (h.rescale ha hs) he).lower (le_of_eq (by ring))
  | lower _ hc ih => exact (ih hs).lower (by gcongr)

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
A route for the range of a matrix supplies a certificate on the
actual target and hence an upper bound for the pulled-back probe.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped Classical Matrix

variable {κ α : Type} [Fintype κ] [Fintype α] {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {q : κ → ℕ} {A : Matrix κ α P.R} {c : ℝ}

namespace Prism
lemma relations_fg (s : κ → Slot p K) (q : κ → ℕ) : (P.relations s q).FG := by
  classical
  let D := Matrix.diagonal fun i => P.eta (s i)^q i
  have he : P.relations s q = D.mulVecLin.range := by
    ext v
    constructor
    · intro hv
      choose x hx using (P.mem_relations s q v).mp hv
      exact ⟨x,funext fun i => (Matrix.mulVec_diagonal _ _ i).trans (hx i).symm⟩
    rintro ⟨x,rfl⟩ i
    exact ⟨x i,Matrix.mulVec_diagonal _ _ _⟩
  rw [he,Matrix.range_mulVecLin]
  exact Submodule.fg_span (Set.finite_range _)

def Full (P : Prism p K) (s : κ → Slot p K) (A : Matrix κ α P.R) : Prop :=
  ∀ i, ∃ x : α → P.R, P.ev (s i) ((A *ᵥ x) i) ≠ 0 ∧
    ∀ k, s k = s i → k ≠ i → (A *ᵥ x) k = 0

lemma Full.separated (h : P.Full s A) (q : κ → ℕ) :
    P.Separated s q (P.relations s q ⊔ A.mulVecLin.range) := by
  rw [Matrix.range_mulVecLin]
  apply separated_of_full
  intro i
  obtain ⟨x,hx,he⟩ := h i
  rw [← Matrix.range_mulVecLin]
  exact ⟨A *ᵥ x,⟨x,rfl⟩,hx,he⟩

lemma Route.matrix (h : P.Route s A.mulVecLin.range q 0 c) {m : ℕ}
    (hs : ∀ i, (s i).1 ≤ m) (hf : P.Full s A) :
    ∃ d ≥ c, P.Stair m (P.relations s q) ⊤ (P.relations s q ⊔ A.mulVecLin.range) (∑ i,q i) d := by
  apply h.modulo.stair hs le_sup_left (hf.separated q)
  rw [Matrix.range_mulVecLin]
  exact (relations_fg ..).sup (Submodule.fg_span (Set.finite_range _))
end Prism

namespace Frame
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget p} (T : Frame L P b)
    (I : Sector)

theorem matrix_bound (hs : ∀ i, (s i).1 ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n)
    (hf : P.Full s A) (hc : P.Route s A.mulVecLin.range q 0 c) :
    ∃ d ≥ c, ∀ {g : Strip b} {D : Band}, g.High D d →
      ((T.jets I s q g).pull (T.C.array A.col)).cap ≤
        (∑ i, (q i:ℝ))*g.area - D.width*c := by
  obtain ⟨d,hd,ht⟩ := hc.matrix hs hf
  refine ⟨d,hd,fun {g D} hg => ?_⟩
  have hm (j : α) : A.col j ∈ P.relations s q ⊔ A.mulVecLin.range :=
    Submodule.mem_sup_right ⟨Pi.single j 1,Matrix.mulVec_single_one A j⟩
  exact (T.target_bound I hs hq ht hg A.col hm).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hd D.width_pos.le) _)

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous evaluation in an integral basis. After normalizing the
largest coordinate, vanishing at earlier embeddings gives the product
of their parameters as an actual divisor.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine
open Real NumberField
open scoped Classical Matrix

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

def moment (σ : Branch p K) (x : Branch p K → ℂ_[p]) :=
  ∑ τ, σ (arithBasis p K τ) * x τ

lemma moment_zero {x : Branch p K → ℂ_[p]} (h : ∀ σ, moment σ x = 0) : x = 0 := by
  let M := Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)
  have hd : M.det^2 = (discr K : ℂ_[p]) := branch_det
  have hn : M.det ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide)] at hd
    exact (show (discr K : ℂ_[p]) ≠ 0 by exact_mod_cast discr_ne_zero K) hd.symm
  apply Matrix.mulVec_injective_of_isUnit ((M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hn))
  rw [Matrix.mulVec_zero]
  exact funext h

lemma moment_bound {x : Branch p K → ℂ_[p]} {b : ℝ} (h : ∀ i, VBound p (x i) b)
    (σ : Branch p K) : VBound p (moment σ x) b := by
  have aux (S : Finset (Branch p K)) :
      VBound p (∑ τ ∈ S, σ (arithBasis p K τ) * x τ) b := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact (VBound.of_norm_le (h i) (by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (branch_norm ..))).add ih
  exact aux _

lemma w_bound {P : Prism p K} {s : Slot p K} {u : P.R} {x : ℝ}
    (h : VBound p (P.ev s u) x) (hn : P.ev s u ≠ 0) :
    x * threshold p s.1 ≤ P.w s u := by
  have h₁ := (VExact.of_log (p:=p.val) hn).bound_iff.mp h
  rw [le_div_iff₀ (log_prime_pos p)] at h₁
  rw [threshold,← mul_div_assoc,Prism.w]
  exact div_le_div_of_nonneg_right h₁ (by positivity)

lemma eta_product (P : Prism p K) (m : ℕ) {S : Finset (Branch p K)}
    {z : P.R} (hz : ∀ τ ∈ S, P.ev (m,τ) z = 0) :
    ∏ τ ∈ S, P.eta (m,τ) ∣ z := by
  induction S using Finset.induction_on generalizing z with
  | empty => simp
  | insert i S hi ih =>
    obtain ⟨w,hw⟩ := (P.ker (m,i) z).mp (hz i (Finset.mem_insert_self ..))
    rw [Finset.prod_insert hi,hw]
    refine mul_dvd_mul_left _ (ih ?_)
    intro τ hτ
    have hv := hz τ (Finset.mem_insert_of_mem hτ)
    rw [hw,map_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (P.ev_eta_ne
      (fun e => hi (by have he : τ = i := congrArg Prod.snd e; rwa [← he])))

variable (F : Fontaine p)

lemma normalized {x : Branch p K → ℂ_[p]} (m : ℕ) (hn : x ≠ 0) :
    ∃ (i : Branch p K) (z : F.R K), x i ≠ 0 ∧
      ∀ σ, moment σ x = x i * F.ev m σ z := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  have hx : x i ≠ 0 := by
    intro h
    apply hn
    funext k
    exact norm_le_zero_iff.mp ((hi k (Finset.mem_univ k)).trans_eq (by rw [h,norm_zero]))
  let z : F.R K := ∑ k, F.const K (arithBasis p K k) * F.incl K (F.br m (x k / x i))
  refine ⟨i,z,hx,fun σ => ?_⟩
  unfold z
  rw [moment,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul,F.ev_const,F.ev_incl,F.br_spec m (by
    rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hx)).mpr (hi k (Finset.mem_univ _))),
    mul_left_comm,mul_div_cancel₀ _ hx]

variable [IsGalois ℚ K]

lemma padded {x : Branch p K → ℂ_[p]} (m : ℕ) {b : ℝ} (h : ∀ i, VBound p (x i) b)
    {S : Finset (Branch p K)} (hz : ∀ τ ∈ S, moment τ x = 0) (σ : Branch p K)
    (hn : moment σ x ≠ 0) :
    b * threshold p m + ∑ τ ∈ S, (F.prism K).w (m,σ) (F.eta m τ) ≤
      -log ‖moment σ x‖ / (p.val:ℝ)^m := by
  have hx : x ≠ 0 := fun e => hn (by simp [e,moment])
  obtain ⟨i,z,hx',he⟩ := normalized F m hx
  let P := F.prism K
  have hzero (τ) (hτ : τ ∈ S) : P.ev (m,τ) z = 0 :=
    (mul_eq_zero.mp ((he τ).symm.trans (hz τ hτ))).resolve_left hx'
  obtain ⟨y,hy⟩ := eta_product P m hzero
  let a := ∏ τ ∈ S, P.eta (m,τ)
  have hu : P.ev (m,σ) z ≠ 0 := right_ne_zero_of_mul ((he σ) ▸ hn)
  rw [show z = a*y from hy,map_mul] at hu
  have ha := left_ne_zero_of_mul hu
  have hb := right_ne_zero_of_mul hu
  have hm : P.w (m,σ) a = ∑ τ ∈ S, P.w (m,σ) (P.eta (m,τ)) := by
    unfold a
    apply P.w_prod
    intro τ ht
    exact P.ev_eta_ne (by
      intro e
      have he' : σ = τ := congrArg Prod.snd e
      exact hn (he' ▸ hz τ ht))
  have ht := (VExact.of_log (p:=p.val) hx').bound_iff.mp (h i)
  rw [le_div_iff₀ (log_prime_pos p)] at ht
  have hlow : b * threshold p m ≤ -log ‖x i‖ / (p.val:ℝ)^m := by
    rw [threshold,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ht (by positivity)
  rw [he σ, norm_mul,log_mul (norm_ne_zero_iff.mpr hx')
    (norm_ne_zero_iff.mpr (show F.ev m σ z ≠ 0 from (by
      change P.ev (m,σ) z ≠ 0
      rwa [show z = a*y from hy,map_mul]))),neg_add,add_div]
  refine add_le_add hlow ?_
  change (∑ τ ∈ S, P.w (m,σ) (P.eta (m,τ))) ≤ P.w (m,σ) z
  rw [← hm,show z = a*y from hy,P.w_mul ha hb]
  exact le_add_of_nonneg_right (P.w_nonneg ..)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Symmetric contacts, the within-frequency diagonal term and its
comparison with the discriminant.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real Fontaine
open scoped Classical
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)

def link (i j : Slot p K) := P.w i (P.eta j)

@[simp] lemma link_self (i) : P.link i i = 0 := by simp [link,w]

lemma link_ge (i j : Slot p K) : P.link j i ≤ P.link i j := by
  by_cases he : i = j
  · exact le_of_eq (by rw [he])
  let t := P.teich i.1 (P.ev i (P.eta j))
  have ht : P.ev i t = P.ev i (P.eta j) := P.ev_teich i.1 i.2 _ (P.norm_ev_le_one ..)
  have hn : P.ev j t ≠ 0 := P.teich_ne (P.isTeich_teich ..)
    (fun e => P.ev_eta_ne he (ht.symm.trans (by unfold t; rw [e,map_zero]))) _
  obtain ⟨y,hy⟩ := (P.ker i (t-P.eta j)).mp (by rw [map_sub,ht,sub_self])
  have hv := congrArg (P.ev j) hy
  rw [map_sub,P.ev_eta_self,sub_zero] at hv
  have h₂ := hn
  rw [hv,map_mul] at h₂
  have heq : P.link i j = P.w i t := by rw [link,w,w,ht]
  rw [heq,P.teich_w (P.isTeich_teich ..) i j]
  have h' : P.w j t = P.w j (P.eta i * y) := by rw [w,w,hv]
  rw [h',P.w_mul (left_ne_zero_of_mul h₂) (right_ne_zero_of_mul h₂)]
  exact le_add_of_nonneg_right (P.w_nonneg ..)

lemma link_comm (i j) : P.link i j = P.link j i := (P.link_ge j i).antisymm (P.link_ge i j)

lemma pair_sum {ι : Type*} [LinearOrder ι] (S : Finset ι) (f : ι → ι → ℝ)
    (hc : ∀ a b, f a b = f b a) (hz : ∀ a, f a a = 0) :
    ∑ a ∈ S, ∑ b ∈ S, f a b = 2 * ∑ a ∈ S, ∑ b ∈ S.filter (· < a), f a b := by
  rw [two_mul]
  simp_rw [Finset.sum_filter]
  conv => rhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt,hc j i]
  · subst i; simp [hz]
  simp [h,h.not_gt]

def diag (m : ℕ) := (∑ σ : Branch p K, P.w (m,σ) (P.coeta (m,σ)))/2

lemma coeta_sum (m : ℕ) (σ : Branch p K) :
    P.w (m,σ) (P.coeta (m,σ)) = ∑ τ, P.link (m,σ) (m,τ) := by
  rw [coeta,P.w_prod _ _ _ (fun τ h => P.ev_eta_ne
    (fun e => (Finset.mem_erase.mp h).1 (congrArg Prod.snd e).symm))]
  have h := Finset.sum_erase_add (f:=fun τ => P.link (m,σ) (m,τ)) Finset.univ (Finset.mem_univ σ)
  rw [P.link_self,add_zero] at h
  exact h

lemma diag_eq [LinearOrder (Branch p K)] (m : ℕ) :
    P.diag m = ∑ σ, ∑ τ ∈ Finset.univ.filter (· < σ), P.link (m,σ) (m,τ) := by
  unfold diag
  simp_rw [P.coeta_sum]
  rw [pair_sum _ _ (fun _ _ => P.link_comm ..) (fun _ => P.link_self _),mul_div_cancel_left₀ _ two_ne_zero]

lemma diag_discr [LinearOrder (Branch p K)] (m : ℕ) :
    -log ‖(discr K : ℂ_[p])‖ / (p.val:ℝ)^m ≤ 2 * P.diag m := by
  rw [P.diag_eq]
  unfold link w
  simp only [← Finset.sum_div,Finset.sum_neg_distrib,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [P.contact_discr m]) (by positivity)

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Binary words and the multiplication rule for homogeneous monomials.
Rows indexed by i have i copies of the first factor. For equal
weights, permuting the letters preserves each sum over columns.
-/
noncomputable section
namespace OrderTriple.Sym
open scoped Classical Matrix
variable {n : ℕ} {A : Type} [CommRing A]

abbrev Two (A : Type) := Matrix (Fin 2) (Fin 2) A
abbrev N (n : ℕ) := Fin (n+1)
abbrev Word (n : ℕ) := Fin n → Fin 2

def zeros (w : Word n) := Finset.univ.filter fun k => w k = 0
def wt (w : Word n) : N n := ⟨(zeros w).card, Nat.lt_succ_of_le
  ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩
def headWord (i : N n) : Word n := fun k => if k.val < i.val then 0 else 1

@[simp] lemma wt_head (i : N n) : wt (headWord i) = i := by
  apply Fin.ext
  change (zeros (headWord i)).card = i.val
  by_cases hi : i.val < n
  · rw [show zeros (headWord i) = Finset.Iio (⟨i.val,hi⟩ : Fin n) by
      ext k; simp [zeros,headWord,Fin.lt_def],Fin.card_Iio]
  rw [show zeros (headWord i) = Finset.univ by
    ext k; simp [zeros,headWord,show k.val < i.val by omega],Finset.card_univ,Fintype.card_fin]
  omega

lemma zeros_inj {u v : Word n} (h : zeros u = zeros v) : u = v := by
  funext k
  have he : u k = 0 ↔ v k = 0 := by
    simpa [zeros] using (show k ∈ zeros u ↔ k ∈ zeros v by rw [h])
  omega

lemma permutes {u v : Word n} (h : wt u = wt v) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, u (e i) = v i := by
  let a := fun i => v i = 0
  let b := fun i => u i = 0
  have hh : Fintype.card {i // a i} = Fintype.card {i // b i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact congrArg Fin.val h.symm
  let f := Fintype.equivOfCardEq hh
  let g : {i // ¬a i} ≃ {i // ¬b i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hh])
  let e := (Equiv.sumCompl a).symm.trans ((f.sumCongr g).trans (Equiv.sumCompl b))
  refine ⟨e,fun i => ?_⟩
  obtain ⟨x,rfl⟩ := (Equiv.sumCompl a).surjective i
  unfold e
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.trans_apply]
  cases x with
  | inl x => exact (f x).property.trans x.property.symm
  | inr x =>
    change u (g x).val = v x.val
    have ha : v x.val ≠ 0 := x.property
    have hb : u (g x).val ≠ 0 := (g x).property
    omega

def entry (M : Two A) (u v : Word n) := ∏ k, M (u k) (v k)
def words (j : N n) := Finset.univ.filter fun v : Word n => wt v = j

def rep (n : ℕ) (M : Two A) : Matrix (N n) (N n) A :=
  Matrix.of fun i j => ∑ v ∈ words j, entry M (headWord i) v

lemma rep_any (M : Two A) (u : Word n) (j : N n) :
    rep n M (wt u) j = ∑ v ∈ words j, entry M u v := by
  obtain ⟨e,he⟩ := permutes (wt_head (wt u)).symm
  let f := e.arrowCongr (Equiv.refl (Fin 2))
  have hwt (v : Word n) : wt (f v) = wt v := by
    apply Fin.ext
    change (zeros (f v)).card = (zeros v).card
    exact Finset.card_equiv e.symm (fun i => by simp [zeros,f,Equiv.arrowCongr_apply])
  unfold rep
  rw [Matrix.of_apply,words,Finset.sum_filter,Finset.sum_filter]
  conv => rhs; rw [← Equiv.sum_comp f]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hwt]
  congr 1
  unfold entry
  conv => rhs; rw [← Equiv.prod_comp e]
  simp [f,Equiv.arrowCongr_apply,he]

lemma entry_mul (M H : Two A) (u v : Word n) :
    entry (M * H) u v = ∑ w, entry M u w * entry H w v := by
  simp only [entry,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

lemma rep_mul (n : ℕ) (M H : Two A) :
    rep n (M * H) = rep n M * rep n H := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ v ∈ words j, entry (M*H) (headWord i) v) = _
  simp_rw [entry_mul]
  rw [Finset.sum_comm,← Finset.sum_fiberwise Finset.univ wt]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = (∑ w ∈ words k, entry M (headWord i) w) * rep n H k j
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← Finset.mul_sum,← rep_any,(Finset.mem_filter.mp hw).2]

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Triangularity and row and column scaling in the monomial basis.
-/
noncomputable section
namespace OrderTriple.Sym
open scoped Classical Matrix
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] {M : Two A}

lemma rep_map (f : A →+* B) (n : ℕ) (M : Two A) :
    (rep n M).map f = rep n (M.map f) := by
  ext i j
  simp [rep,entry,map_sum,map_prod]

lemma entry_diag (M : Two A) (u : Word n) :
    entry M u u = M 0 0 ^ (wt u).val * M 1 1 ^ (n-(wt u).val) := by
  have he (k) : M (u k) (u k) = if u k = 0 then M 0 0 else M 1 1 := by
    by_cases h : u k = 0
    · simp [h]
    simp [show u k = 1 by omega]
  simp only [entry,he,Finset.prod_ite,Finset.prod_const]
  have hc : (Finset.univ.filter fun k => ¬ u k = 0).card = n - (wt u).val := by
    rw [← Fintype.card_subtype,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_subtype]
    rfl
  rw [hc]; rfl

lemma link_sub {u v : Word n} (h : M 0 1 = 0) (hn : entry M u v ≠ 0) :
    zeros u ⊆ zeros v := by
  intro k hk
  have hu := (Finset.mem_filter.mp hk).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  by_contra hv
  exact hn (Finset.prod_eq_zero (Finset.mem_univ k)
    (by rw [hu,show v k = 1 by omega,h]))

lemma rep_tri (h : M 0 1 = 0) {i j : N n} (hij : j < i) : rep n M i j = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  by_contra hn
  have he : wt (headWord i) ≤ wt v := Finset.card_le_card (link_sub h hn)
  rw [wt_head,(Finset.mem_filter.mp hv).2] at he
  exact hij.not_ge he

lemma rep_tri_diag (h : M 0 1 = 0) (i : N n) :
    rep n M i i = M 0 0 ^ i.val * M 1 1 ^ (n-i.val) := by
  unfold rep
  rw [Matrix.of_apply,Finset.sum_eq_single_of_mem (headWord i) (by simp [words]),
    entry_diag,wt_head]
  intro v hv hn
  by_contra hg
  have he : wt (headWord i) = wt v := (wt_head _).trans (Finset.mem_filter.mp hv).2.symm
  exact hn (zeros_inj (Finset.eq_of_subset_of_card_le (link_sub h hg)
    (congrArg Fin.val he).ge).symm)

lemma rep_diag (n : ℕ) (f : Fin 2 → A) :
    rep n (Matrix.diagonal f) =
    Matrix.diagonal fun i : N n => f 0 ^ i.val * f 1 ^ (n-i.val) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [rep_tri_diag (by simp),Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ h]
  apply Finset.sum_eq_zero
  intro v hv
  have hn : headWord i ≠ v := fun he => h (by rw [← wt_head i,he,(Finset.mem_filter.mp hv).2])
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ hk)

@[simp] lemma rep_one (n : ℕ) : rep n (1 : Two A) = 1 := by
  simpa [Matrix.diagonal_one] using rep_diag n (fun _ => (1:A))

def stretch (a : A) : Two A := Matrix.diagonal ![a,1]

lemma rep_stretch (n : ℕ) (a : A) :
    rep n (stretch a) = Matrix.diagonal fun i : N n => a ^ i.val := by
  simp [stretch,rep_diag]

lemma rep_left (M : Two A) (a : A) (i j : N n) :
    rep n (stretch a * M) i j = a ^ i.val * rep n M i j := by
  rw [rep_mul,rep_stretch,Matrix.diagonal_mul]

lemma rep_right (M : Two A) (a : A) (i j : N n) :
    rep n (M * stretch a) i j = rep n M i j * a ^ j.val := by
  rw [rep_mul,rep_stretch,Matrix.mul_diagonal]

lemma rep_dvd (n : ℕ) (M : Two A) {a : A} (h : a ∣ M 0 1) (i j : N n) :
    a ^ i.val ∣ rep n M i j * a ^ j.val := by
  obtain ⟨x,hx⟩ := h
  let H : Two A := !![M 0 0,x; a*M 1 0,M 1 1]
  have he : M * stretch a = stretch a * H := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [stretch,Matrix.mul_diagonal,Matrix.diagonal_mul,H,hx,mul_comm]
  rw [← rep_right,he,rep_left]
  exact dvd_mul_right ..

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
At equal attained increments the higher monomial goes first.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField
open scoped Classical Matrix

variable {n : ℕ} {r h : N n → ℕ} {j : N n}

def Ready (r : N n → ℕ) (j : N n) :=
  (∀ l, j < l → r j < r l) ∧ (∀ l, l < j → r j + l.val < r l + j.val)

lemma choose_ready (hh : (∀ j,h j = j.val) ∨ (∀ j,h j = 1)) (hr : r ≤ h) (hne : r ≠ h) :
    ∃ j, r j < h j ∧ Ready r j := by
  let S := Finset.univ.filter fun k => r k < h k
  have hs : S.Nonempty := by
    by_contra hn
    exact hne (le_antisymm hr (fun k => le_of_not_gt (fun hk =>
      hn ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩)))
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S r hs
  let T := S.filter fun k => r k = r i
  have ht : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  let j := T.max' ht
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp (T.max'_mem ht)
  have hj' : r j < h j := (Finset.mem_filter.mp hj).2
  refine ⟨j,hj',?_,?_⟩
  · intro l hl
    have hval : j.val < l.val := hl
    by_cases ha : r l < h l
    · have hm : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
      have hx : r l ≠ r i := fun e => hl.not_ge (Finset.le_max' T l (Finset.mem_filter.mpr ⟨hm,e⟩))
      rw [he]; exact lt_of_le_of_ne (hmin l hm) (Ne.symm hx)
    rcases hh with e|e <;> rw [e] at ha hj' <;> omega
  intro l hl
  have hval : l.val < j.val := hl
  by_cases ha : r l < h l
  · have hx := hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
    rw [he]; omega
  rcases hh with e|e <;> rw [e] at ha hj' <;> omega

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {s : Slot p K} {M : Two P.R} {x : N n → P.R}

lemma off_diag (hM : P.ev s (M 0 1) = 0) (hr : Ready r j)
    (hx : ∀ l, P.eta s ^ r l ∣ x l) (l : N n) (hl : l ≠ j) :
    P.eta s ^ (r j+1) ∣ rep n M j l * x l := by
  rcases lt_or_gt_of_ne hl with h|h
  · obtain ⟨y,hy⟩ := rep_dvd n M ((P.ker ..).mp hM) j l
    obtain ⟨z,hz⟩ := hx l
    have hd : P.eta s ^ (r j+1+l.val) ∣ rep n M j l * x l * P.eta s ^ l.val := by
      rw [mul_right_comm,hy,hz,mul_mul_mul_comm,← pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by have := hr.2 l h; omega)) _
    rw [pow_add,mul_comm, mul_comm _ (P.eta s ^ l.val)] at hd
    obtain ⟨w,hw⟩ := hd
    rw [mul_assoc] at hw
    exact ⟨w,eta_cancel hw⟩
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (hr.1 l h)).trans (hx l)) _

lemma read_diag (hM : P.ev s (M 0 1) = 0) (hr : Ready r j)
    (hx : ∀ l, P.eta s ^ r l ∣ x l) {y a : P.R} (hy : x j = P.eta s ^ r j * y)
    (ha : (rep n M *ᵥ x) j = P.eta s ^ r j * a) :
    P.ev s a = P.ev s (M 0 0)^j.val * P.ev s (M 1 1)^(n-j.val) * P.ev s y := by
  let d := rep n M j j
  have hd : P.ev s d = P.ev s (M 0 0)^j.val * P.ev s (M 1 1)^(n-j.val) := by
    change (rep n M).map (P.ev s) j j = _
    rw [rep_map,rep_tri_diag hM]
    rfl
  rw [← hd,← map_mul,← sub_eq_zero,← map_sub,← ev_iff_succ_dvd (j:=r j)]
  rw [mul_sub,← ha,mul_left_comm (P.eta s ^ r j),← hy]
  change P.eta s ^ (r j+1) ∣ (∑ k,rep n M j k * x k) - rep n M j j * x j
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  exact Finset.dvd_sum fun l hl => off_diag hM hr hx l (Finset.mem_erase.mp hl).1

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
An integral change of the two input columns suffices to clear
the second entry on a single reading.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField
open scoped Classical Matrix
variable {n : ℕ} {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {s : Slot p K} {M : Two P.R} {r : N n → ℕ} {j : N n}

structure Triangle (P : Prism p K) (s : Slot p K) (M : Two P.R) : Prop where
  nd : P.ev s M.det ≠ 0
  off : P.ev s (M 0 1) = 0

lemma triangle (h : P.ev s M.det ≠ 0) :
    ∃ C : Two P.R, C.det = 1 ∧ Triangle P s (M*C) := by
  have ha : P.ev s (M 0 0) ≠ 0 ∨ P.ev s (M 0 1) ≠ 0 := by
    by_contra! hn
    simp [Matrix.det_fin_two,hn.1,hn.2] at h
  rcases le_total ‖P.ev s (M 0 1)‖ ‖P.ev s (M 0 0)‖ with hb|hb
  · have hn : P.ev s (M 0 0) ≠ 0 := by
      intro he
      exact ha.resolve_left (not_ne_iff.mpr he) (norm_le_zero_iff.mp (hb.trans_eq (by rw [he,norm_zero])))
    let z := P.teich s.1 (P.ev s (M 0 1) / P.ev s (M 0 0))
    have hz : P.ev s z = P.ev s (M 0 1) / P.ev s (M 0 0) :=
      P.ev_teich _ s.2 _ (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hn)).mpr hb)
    let C : Two P.R := !![1,-z;0,1]
    have hc : C.det = 1 := by simp [C,Matrix.det_fin_two]
    refine ⟨C,hc,by rw [Matrix.det_mul,hc,mul_one]; exact h,?_⟩
    simp [C,Matrix.mul_apply,Fin.sum_univ_two,hz,mul_div_cancel₀ _ hn]
  have hn : P.ev s (M 0 1) ≠ 0 := by
    intro he
    exact ha.resolve_right (not_ne_iff.mpr he) (norm_le_zero_iff.mp (hb.trans_eq (by rw [he,norm_zero])))
  let z := P.teich s.1 (P.ev s (M 0 0) / P.ev s (M 0 1))
  have hz : P.ev s z = P.ev s (M 0 0) / P.ev s (M 0 1) :=
    P.ev_teich _ s.2 _ (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hn)).mpr hb)
  let C : Two P.R := !![0,-1;1,z]
  have hc : C.det = 1 := by simp [C,Matrix.det_fin_two]
  refine ⟨C,hc,by rw [Matrix.det_mul,hc,mul_one]; exact h,?_⟩
  simp [C,Matrix.mul_apply,Fin.sum_univ_two,hz,mul_div_cancel₀ _ hn]

namespace Triangle
lemma det (h : Triangle P s M) : P.ev s M.det = P.ev s (M 0 0) * P.ev s (M 1 1) := by
  rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,h.off,zero_mul,sub_zero]

lemma nz (h : Triangle P s M) : P.ev s (M 0 0) * P.ev s (M 1 1) ≠ 0 :=
  h.det.symm.trans_ne h.nd

lemma weight (h : Triangle P s M) :
    P.w s M.det = P.w s (M 0 0) + P.w s (M 1 1) := by
  rw [← P.w_mul (left_ne_zero_of_mul h.nz) (right_ne_zero_of_mul h.nz),w,w,h.det,map_mul]

lemma scale (h : Triangle P s M) : ∃ M' : Two P.R,
    M*stretch (P.eta s) = stretch (P.eta s)*M' ∧ M'.det = M.det := by
  obtain ⟨x,hx⟩ := (P.ker ..).mp h.off
  let H : Two P.R := !![M 0 0,x;P.eta s*M 1 0,M 1 1]
  refine ⟨H,?_,?_⟩
  · ext k l
    fin_cases k <;> fin_cases l <;> simp [stretch,Matrix.mul_diagonal,Matrix.diagonal_mul,H,hx,mul_comm]
  simp [H,Matrix.det_fin_two,hx]; ring

end Triangle

def Forces (P : Prism p K) (s : Slot p K) (M : Two P.R) (r : N n → ℕ) :=
  ∀ x : N n → P.R, (∀ l, P.eta s ^ r l ∣ (rep n M *ᵥ x) l) →
    ∀ l, P.eta s ^ r l ∣ x l

lemma Forces.next (h : Forces P s M r) (ht : Triangle P s M) (hr : Ready r j) :
    Forces P s M (bump r j) := by
  intro x hx
  have ha := h x (fun l => (pow_dvd_pow _ (le_bump r j l)).trans (hx l))
  intro l
  by_cases hl : l = j
  · subst l
    obtain ⟨y,hy⟩ := ha j
    obtain ⟨a,he⟩ := hx j
    rw [bump_self,pow_succ,mul_assoc] at he
    have hh := read_diag ht.off hr ha hy he
    rw [map_mul,P.ev_eta_self,zero_mul] at hh
    have h₀ := mul_ne_zero (pow_ne_zero j.val (left_ne_zero_of_mul ht.nz))
      (pow_ne_zero (n-j.val) (right_ne_zero_of_mul ht.nz))
    rw [bump_self,hy,ev_iff_succ_dvd]
    exact (mul_eq_zero.mp hh.symm).resolve_left h₀
  rw [bump_other _ hl]; exact ha l

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Successive pivots for a collection of monomials at a single slot.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {n : ℕ} {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {T : κ → Two P.R} {V : P.Space (κ × N n)}
  {q : κ × N n → ℕ} {i : κ} {r h : N n → ℕ} {j : N n}

def repeatSlot (n : ℕ) (s : κ → Slot p K) (a : κ × N n) := s a.1

def stage (q : κ × N n → ℕ) (i : κ) (r : N n → ℕ) (a : κ × N n) :=
  q a + if a.1 = i then r a.2 else 0

lemma stage_mono (q : κ × N n → ℕ) (i : κ) (hr : r ≤ h) :
    stage q i r ≤ stage q i h := by
  intro a; unfold stage; split
  · exact Nat.add_le_add_left (hr _) _
  exact le_rfl

lemma stage_bump (q : κ × N n → ℕ) (i : κ) (r : N n → ℕ) (j : N n) :
    stage q i (bump r j) = bump (stage q i r) (i,j) := by
  funext ⟨k,l⟩
  by_cases hk : k = i
  · subst k
    by_cases hl : l = j
    · subst l; simp [stage,add_assoc]
    simp [stage,bump,hl]
  simp [stage,bump,hk]

def Fits (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R)
    (V : P.Space (κ × N n)) (q : κ × N n → ℕ) :=
  ∀ v ∈ V, v ∈ P.relations (repeatSlot n s) q →
    ∃ x, ∀ k j, v (k,j) = P.eta (s k)^q (k,j) * (rep n (T k) *ᵥ x) j

lemma Fits.more (hs : Fits P s T V q) {v : κ × N n → P.R} (hv : v ∈ V)
    (hz : v ∈ P.relations (repeatSlot n s) (stage q i r)) (hf : Forces P (s i) (T i) r) :
    ∃ x, (∀ k j, v (k,j) = P.eta (s k)^q (k,j) * (rep n (T k) *ᵥ x) j) ∧
      ∀ j, P.eta (s i)^r j ∣ x j := by
  obtain ⟨x,hx⟩ := hs v hv (rel_anti _ (fun a => Nat.le_add_right (q a) _) hz)
  refine ⟨x,hx,hf x fun j => ?_⟩
  obtain ⟨y,hy⟩ := hz (i,j)
  rw [hx,stage,ite_eq_left rfl,pow_add,mul_assoc] at hy
  exact ⟨y,eta_cancel hy⟩

def rate (P : Prism p K) (s : Slot p K) (M : Two P.R) (j : N n) :=
  j.val * P.w s (M 0 0) + (n-j.val:ℕ) * P.w s (M 1 1)

lemma Fits.claim (hs : Fits P s T V q) (ht : Triangle P (s i) (T i))
    (hf : Forces P (s i) (T i) r) (hr : Ready r j) :
    P.Claim (repeatSlot n s) V (stage q i r) (i,j) (rate P (s i) (T i) j) := by
  intro v hv hz a ha hn
  obtain ⟨x,hx,hd⟩ := hs.more hv hz hf
  obtain ⟨y,hy⟩ := hd j
  rw [hx,stage,ite_eq_left rfl,pow_add,mul_assoc] at ha
  have he := read_diag ht.off hr hd hy (eta_cancel ha)
  let M := T i
  let c := M 0 0 ^ j.val * M 1 1 ^ (n-j.val)
  have hc : P.ev (s i) a = P.ev (s i) (c*y) := by
    rw [he]; simp only [c,M,map_mul,map_pow]
  change P.ev (s i) a ≠ 0 at hn
  rw [hc,map_mul] at hn
  have hw : P.w (s i) a = P.w (s i) (c*y) := by rw [w,w,hc]
  change _ ≤ P.w (s i) a
  rw [hw,P.w_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  refine le_add_of_le_of_nonneg ?_ (P.w_nonneg ..)
  unfold c M
  rw [P.w_mul (by rw [map_pow]; exact pow_ne_zero _ (left_ne_zero_of_mul ht.nz))
    (by rw [map_pow]; exact pow_ne_zero _ (right_ne_zero_of_mul ht.nz)),P.w_pow,P.w_pow]
  exact le_rfl

def cost (P : Prism p K) (s : Slot p K) (M : Two P.R) (r : N n → ℕ) :=
  ∑ j, (r j:ℝ) * rate P s M j

lemma cost_bump (s : Slot p K) (M : Two P.R) (r : N n → ℕ) (j : N n) :
    cost P s M (bump r j) = cost P s M r + rate P s M j := by
  have he (l) : (bump r j l : ℝ) * rate P s M l =
      r l * rate P s M l + if l = j then rate P s M j else 0 := by
    by_cases hl : l = j
    · subst l; simp [add_mul]
    simp [bump_other _ hl,hl]
  simp [cost,he,Finset.sum_add_distrib]

lemma Fits.run_from {r : N n → ℕ} (hs : Fits P s T V q) (ht : Triangle P (s i) (T i))
    (hh : (∀ j,h j = j.val) ∨ (∀ j,h j = 1)) (hr : r ≤ h)
    (hf : Forces P (s i) (T i) r) :
    Forces P (s i) (T i) h ∧
    P.Route (repeatSlot n s) V (stage q i h) (stage q i r)
      (cost P (s i) (T i) h - cost P (s i) (T i) r) := by
  by_cases he : r = h
  · subst r; rw [sub_self]; exact ⟨hf,.finish⟩
  obtain ⟨j,hj,hready⟩ := choose_ready hh hr he
  obtain ⟨hf',hr'⟩ := hs.run_from ht hh (bump_le hr hj) (hf.next ht hready)
  rw [stage_bump,cost_bump] at hr'
  refine ⟨hf', (Route.add (i:=(i,j)) ?_ (hs.claim ht hf hready) hr').lower (le_of_eq (by ring))⟩
  simpa [stage] using hj
termination_by (∑ j,h j) - ∑ j,r j
decreasing_by
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => bump_le hr hj k)
  rw [sum_bump] at ha ⊢
  omega

lemma Fits.run (hs : Fits P s T V q) (ht : Triangle P (s i) (T i))
    (hh : (∀ j,h j = j.val) ∨ (∀ j,h j = 1)) :
    Forces P (s i) (T i) h ∧ P.Route (repeatSlot n s) V (stage q i h) q
      (cost P (s i) (T i) h) := by
  have hz : Forces P (s i) (T i) (0 : N n → ℕ) := by intro x _ l; simp
  simpa [show stage q i 0 = q by ext; simp [stage],cost] using
    hs.run_from (r:=0) ht hh (fun _ => Nat.zero_le _) hz

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
The two coefficients in the total cost for the triangular list.
Reflection of the monomial index gives positivity of the Dynkin index.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {n : ℕ} {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {T T' : κ → Two P.R} {V : P.Space (κ × N n)}
  {U : P.Space κ} {q : κ × N n → ℕ} {t o : κ → ℕ} {i : κ} {c d : ℝ}

def index (n : ℕ) := ∑ i : N n, (i.val:ℝ)*(2*i.val-n)
def mixed (n : ℕ) := ∑ i : N n, (i.val:ℝ)*(n-i.val)
def linear (n : ℕ) := ∑ i : N n, (i.val:ℝ)

lemma refl_sum (n : ℕ) (f : ℝ → ℝ) :
    ∑ i : N n, f (n-(i.val:ℝ)) = ∑ i : N n, f i.val := by
  conv => rhs; rw [← Equiv.sum_comp (Fin.revPerm (n:=n+1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = f ((i.rev.val:ℕ):ℝ)
  rw [Fin.val_rev,Nat.add_sub_add_right,Nat.cast_sub (by omega)]

lemma index_square (n : ℕ) :
    index n = 2 * ∑ i : N n, ((i.val:ℝ)-n/2)^2 := by
  have h := refl_sum n (fun x => x*(2*x-n))
  unfold index
  rw [← mul_left_cancel_iff_of_pos (show (0:ℝ)<2 by norm_num),two_mul]
  conv => lhs; lhs; rw [← h]
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma index_nonneg (n : ℕ) : 0 ≤ index n := by
  rw [index_square]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma linear_eq (n : ℕ) : linear n = ((n:ℝ)+1)*n/2 := by
  have h := refl_sum n id
  simp only [id_eq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    N,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  unfold linear N
  linarith only [h]

lemma mixed_eq (n : ℕ) : mixed n + index n/2 = (n:ℝ)*linear n/2 := by
  unfold mixed index linear
  rw [Finset.sum_div,← Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma rate_eq (s : Slot p K) (M : Two P.R) (j : N n) :
    rate P s M j = (j.val:ℝ)*P.w s (M 0 0) + ((n:ℝ)-j.val)*P.w s (M 1 1) := by
  rw [rate,Nat.cast_sub (by omega)]

lemma cost_orders (n : ℕ) {s : Slot p K} {M : Two P.R} (h : Triangle P s M) :
    cost P s M (fun j : N n => j.val) = index n * P.w s (M 0 0) + mixed n * P.w s M.det := by
  rw [cost,index,mixed,h.weight,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [rate_eq]; ring

lemma cost_common (n : ℕ) {s : Slot p K} {M : Two P.R} (h : Triangle P s M) :
    cost P s M (fun _ : N n => 1) = linear n * P.w s M.det := by
  simp only [cost,rate_eq,Nat.cast_one,one_mul,Finset.sum_add_distrib,← Finset.sum_mul]
  have he : ∑ i : N n, ((n:ℝ)-i.val) = linear n := refl_sum n id
  rw [he,h.weight,mul_add]
  rfl

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
The scalar contact form and its discrete derivatives.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  (P : Prism p K) (s : κ → Slot p K)

variable [Fintype κ]

def interaction (f : κ → ℝ) (i : κ) := ∑ j, f j * P.link (s i) (s j)
def bilinear (f g : κ → ℝ) := ∑ i, f i * P.interaction s g i
def quadratic (f : κ → ℝ) := P.bilinear s f f / 2
def count (a : κ → ℕ) (i : κ) := (a i : ℝ)

lemma bilinear_comm (f g : κ → ℝ) : P.bilinear s f g = P.bilinear s g f := by
  simp only [bilinear,interaction,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [P.link_comm,mul_left_comm]

lemma interaction_bump (t : κ → ℕ) (i k : κ) :
    P.interaction s (count (bump t i)) k = P.interaction s (count t) k + P.link (s k) (s i) := by
  exact scale_bump (P:=P) (fun _ => s k) (fun j => P.eta (s j)) t i

lemma count_bump (t : κ → ℕ) (i : κ) (d : κ → ℝ) :
    (∑ k, count (bump t i) k * d k) = (∑ k,count t k * d k) + d i := by
  have he (k) : count (bump t i) k * d k =
      count t k * d k + if k = i then d i else 0 := by
    by_cases h : k = i
    · subst k; simp [count,add_mul]
    simp [count,bump_other _ h,h]
  simp [he,Finset.sum_add_distrib]

lemma bilinear_bump (t : κ → ℕ) (i : κ) (g : κ → ℝ) :
    P.bilinear s (count (bump t i)) g = P.bilinear s (count t) g + P.interaction s g i :=
  count_bump t i _

lemma quadratic_bump (t : κ → ℕ) (i : κ) :
    P.quadratic s (count (bump t i)) =
      P.quadratic s (count t) + P.interaction s (count t) i := by
  rw [quadratic,quadratic,P.bilinear_bump,P.interaction_bump,P.link_self,add_zero,
    P.bilinear_comm,P.bilinear_bump]
  ring

@[simp] lemma interaction_zero (i : κ) : P.interaction s 0 i = 0 := by simp [interaction]
omit [Fintype κ] in
@[simp] lemma count_zero : count (0 : κ → ℕ) = 0 := by ext; simp [count]
@[simp] lemma bilinear_zero_left (g : κ → ℝ) : P.bilinear s 0 g = 0 := by simp [bilinear]
@[simp] lemma quadratic_zero : P.quadratic s 0 = 0 := by simp [quadratic]

lemma quadratic_add (f g : κ → ℝ) :
    P.quadratic s (f+g) = P.quadratic s f + P.quadratic s g + P.bilinear s f g := by
  have he (a b c : κ → ℝ) : P.bilinear s (a+b) c = P.bilinear s a c + P.bilinear s b c :=
    by simp [bilinear,add_mul,Finset.sum_add_distrib]
  rw [quadratic,he,P.bilinear_comm s f (f+g),P.bilinear_comm s g (f+g),
    he,he,P.bilinear_comm s g f,quadratic,quadratic]
  ring

lemma quadratic_mul (a : ℝ) (f : κ → ℝ) :
    P.quadratic s (a • f) = a^2 * P.quadratic s f := by
  unfold quadratic bilinear interaction
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

end OAI.NumberTheory.Beal.Jets.Prism
end
