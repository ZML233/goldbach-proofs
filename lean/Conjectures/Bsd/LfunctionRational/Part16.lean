import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part13
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part15
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Rat.Floor

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Recital -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto Cross
open Analytic North

open Music Gliss

private theorem drowned {p r : Primes} {t : Primes → ℤ_[p]} {s : SymH p t}
    (h : IsUnit (t r - (r.val+1 : ℤ_[p]))) (hn : nilAt p t r s)
    (e : Hec r s - (r.val+1 : ℕ) • s = 0) : s = 0 := by
  have eig : deviation p t r s = - (t r - (r.val+1 : ℤ_[p])) • s := by
    rw [deviation_apply, sub_eq_zero.mp e, neg_sub, sub_smul,
      ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_add, Nat.cast_one]
  obtain ⟨n,hn⟩ := hn
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, eig, map_smul] at hn
    exact ih (h.neg.smul_eq_zero.mp hn)

theorem voice [Fan] [Lantern] [Width] : Voice := by
  constructor
  · intro p N r t _ hd hN h
    let : NeZero N := ⟨hN⟩
    exact h.detect hd ⟨(fun s _ => Width.torsion_symbol p s),
      Width.finite_symbol p (Level.good_gamma0 N)⟩
  intro p t L hp hd hl
  obtain ⟨M,hM,le⟩ := hl.exists_full
  obtain ⟨J,hJ⟩ := large_iff.mp (large_not_dvd hM)
  let B := max p.val J
  obtain ⟨N,hN,F⟩ := Fan.detect hp M (show p.val ≤ B from le_max_left ..)
  obtain ⟨K,hK,st⟩ := stage p t M B N (fun q hq => hJ q (lt_of_le_of_lt (le_max_right ..) hq))
    (Nat.pos_of_ne_zero hN)
  let : NeZero K := ⟨hK.ne'⟩
  filter_upwards [large_val B, crisp K] with q hq c a x y hx hy tx ty
  apply LinearMap.ext
  intro i
  obtain ⟨r,⟨hm,u⟩,hr,ha,n⟩ := ((hd K hK.ne').and_eventually
    ((large_val B).and ((large_not_dvd hK.ne').and (y i).localized))).exists
  refine drowned u n ?_
  by_contra ne
  obtain ⟨P,np⟩ := F hd _ ne
  exact np (washed P st (fun i => (hx i).mono le) (fun i => (hy i).mono le)
    hq c tx ty hr ha hm i)

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.CofreeAPI -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


def Level.Normalizes (U V : Level) : Prop :=
  ∀ q, U q ≤ Subgroup.normalizer (V q : Set _)


structure TameLevel (p : Primes) (U : Level) : Prop where
  good : U.Good
  central : U.Central
  neat : U ≤ Level.neat p


structure CofreeLaws (p : Primes) (t : Primes → ℤ_[p]) : Prop where
  divisible {U : Level} (hu : TameLevel p U) (m : ℕ)
      {x : SymH p t} (hx : Fixed U x) :
      ∃ y, Fixed U y ∧ (p.val ^ m : ℕ) • y = x
  reynolds {U V : Level} (hu : TameLevel p U) (hv : TameLevel p V)
      (le : V ≤ U) (normal : U.Normalizes V)
      {ι : Type} [Fintype ι] {g : ι → KA} (r : Reps U.ka V.ka g) :
      ∃ e : Module.End ℤ_[p] (SymH p t),
        (∀ x, Fixed V (e x)) ∧
        ∀ x, Fixed V x → ∑ i, ig (g i) • e ((ig (g i))⁻¹ • x) = x

  trace_pair {q : Primes} (ne : q ≠ p)
      {U : Level} (hu : TameLevel p U) (u : U q = ⊤)
      (m : ℕ) {x y : SymH p t} (hx : Fixed U x) (hy : Fixed U y)
      (ex : (p.val ^ m : ℕ) • x = 0) (ey : (p.val ^ m : ℕ) • y = 0) :
      ∃ z : SymH p t, Fixed (U.set q (flag q 1)) z ∧ (p.val ^ m : ℕ) • z = 0 ∧
        Lower q 1 z = x ∧ Lower q 1 (Wq q 1 • z) = y
  divisible_new {q : Primes} (ne : q ≠ p)
      {U : Level} (hu : TameLevel p U) (u : U q = flag q 1)
      (m : ℕ) {x : SymH p t} (hx : Fixed U x) (new : New q 1 x) :
      ∃ y, Fixed U y ∧ New q 1 y ∧ (p.val ^ m : ℕ) • y = x
  trace_new {q : Primes} (ne : q ≠ p)
      {U V : Level} (hu : TameLevel p U) (hv : TameLevel p V)
      (le : V ≤ U) (normal : U.Normalizes V)
      (u : U q = flag q 1) (v : V q = flag q 1)
      {ι : Type} [Fintype ι] {g : ι → KA} (r : Reps U.ka V.ka g)
      (m : ℕ) {x : SymH p t} (hx : Fixed U x) (new : New q 1 x)
      (ex : (p.val ^ m : ℕ) • x = 0) :
      ∃ y, Fixed V y ∧ New q 1 y ∧ (p.val ^ m : ℕ) • y = 0 ∧
        ∑ i, ig (g i) • y = x

class Cofree : Prop where
  laws {p : Primes} (odd : Odd p.val) {t} (d : Diagnostic p t) : CofreeLaws p t

lemma CofreeLaws.trace {p t} (h : CofreeLaws p t)
    {U V : Level} (hu : TameLevel p U) (hv : TameLevel p V)
    (le : V ≤ U) (normal : U.Normalizes V)
    {ι : Type} [Fintype ι] {g : ι → KA} (r : Reps U.ka V.ka g)
    (m : ℕ) {x : SymH p t} (hx : Fixed U x) (ex : (p.val ^ m : ℕ) • x = 0) :
    ∃ y, Fixed V y ∧ (p.val ^ m : ℕ) • y = 0 ∧ ∑ i, ig (g i) • y = x := by
  obtain ⟨e,he,E⟩ := h.reynolds hu hv le normal r
  have c (i) : (ig (g i))⁻¹ • x = x := by
    rw [← map_inv]
    exact hx.eq_ig (U.ka.inv_mem (r.mem i))
  exact ⟨e x, he x, by rw [← map_nsmul, ex, map_zero],
    by simpa only [c] using E x (hx.mono le)⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Arc -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

abbrev o₀ : P := ((0 : ℚ) : P)
abbrev o₁ : P := ((1 : ℚ) : P)
abbrev oNeg : P := ((-1 : ℚ) : P)


def twist : SG := ⟨!![0, -1; 1, -1], by simp⟩

@[simp] theorem twist_one : sgQ twist • o₁ = ∞ := by
  rw [QG.smul_coe, sgQ_m, sg_c, sg_d, ratio_eq_infty]
  norm_num [twist]

@[simp] theorem twist_infty : sgQ twist • (∞ : P) = o₀ := by
  rw [QG.smul_infty, sgQ_m, sg_a, sg_c]
  norm_num [twist]

@[simp] theorem twist_zero : sgQ twist • o₀ = o₁ := by
  rw [QG.smul_zero, sgQ_m, sg_b, sg_d]
  norm_num [twist, ratio]


def Arc (a b c : P) : Prop :=
  ∃ g : QG, g • (∞ : P) = a ∧ g • o₀ = b ∧ g • o₁ = c

variable {a b c d x y z : P}

theorem Arc.rot (h : Arc a b c) : Arc b c a := by
  obtain ⟨g, rfl, rfl, rfl⟩ := h
  exact ⟨g * sgQ twist, by simp [mul_smul]⟩

theorem arc_rot : Arc a b c ↔ Arc b c a := ⟨Arc.rot, fun h => h.rot.rot⟩

theorem Arc.ne (h : Arc a b c) : a ≠ b := by
  obtain ⟨g, rfl, rfl, rfl⟩ := h
  intro e
  have := smul_left_cancel g e
  simp at this

@[simp] theorem not_arc_left : ¬Arc a a b := fun h => h.ne rfl
@[simp] theorem not_arc_right : ¬Arc a b b := fun h => h.rot.ne rfl
@[simp] theorem not_arc_outer : ¬Arc a b a := fun h => h.rot.rot.ne rfl

theorem Arc.map (h : Arc a b c) (g : QG) : Arc (g • a) (g • b) (g • c) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := h
  exact ⟨g * f, by simp [mul_smul]⟩

@[simp] theorem arc_map (g : QG) : Arc (g • a) (g • b) (g • c) ↔ Arc a b c :=
  ⟨fun h => by simpa using h.map g⁻¹, fun h => h.map g⟩

@[simp] theorem arc_infty {u v : ℚ} : Arc ∞ u v ↔ u < v := by
  constructor
  · rintro ⟨g, hc, hu, hv⟩
    rw [QG.smul_infty_eq] at hc
    have h : 0 < g.m.a * g.m.d := by
      simpa [GL2.val_det, hc] using g.pos
    have hd : g.m.d ≠ 0 := right_ne_zero_of_mul h.ne'
    have h' : 0 < g.m.a / g.m.d := div_pos_iff.mpr (mul_pos_iff.mp h)
    rw [QG.smul_zero, ratio_ne_zero _ hd, OnePoint.coe_eq_coe] at hu
    rw [QG.smul_coe, mul_one, mul_one, hc, zero_add, ratio_ne_zero _ hd, OnePoint.coe_eq_coe] at hv
    rw [← hu, ← hv, add_div]
    exact lt_add_of_pos_left _ h'
  · intro h
    exact ⟨QG.of (v-u) u 0 1 (by simpa), by simp, by simp [QG.smul_zero],
      by simp [QG.smul_coe]⟩

theorem exists_anchor (a : P) : ∃ g : QG, g • a = ∞ := by
  obtain ⟨γ, rfl⟩ := exists_sgQ_infty a
  exact ⟨_, inv_smul_smul _ _⟩

theorem Arc.trans (h : Arc a b c) (i : Arc a c d) : Arc a b d := by
  obtain ⟨g, e⟩ := exists_anchor a
  rw [← arc_map g, e] at h i ⊢
  revert i
  revert h
  cases g • b using OnePoint.rec <;> cases g • c using OnePoint.rec <;>
    cases g • d using OnePoint.rec <;> simp
  exact fun h i => h.trans i

theorem Arc.asymm (h : Arc a b c) (i : Arc c b a) : False :=
  not_arc_right (h.trans i.rot.rot)

theorem arc_total (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Arc a b c ∨ Arc c b a := by
  rw [← arc_rot (a := a) (b := c)]
  obtain ⟨g, e⟩ := exists_anchor a
  rw [← arc_map g (b := b), ← arc_map g (b := c)]
  replace hab : g • a ≠ g • b := fun h => hab (smul_left_cancel _ h)
  replace hbc : g • b ≠ g • c := fun h => hbc (smul_left_cancel _ h)
  replace hac : g • a ≠ g • c := fun h => hac (smul_left_cancel _ h)
  rw [e] at hab hac ⊢
  revert hab hac hbc
  cases g • b using OnePoint.rec <;> cases g • c using OnePoint.rec <;> simp

open scoped Classical in

def tick (p : Prop) : ℤ := if p then 1 else 0

theorem tick_of {p : Prop} (h : p) : tick p = 1 := ite_eq_left h

theorem tick_not {p : Prop} (h : ¬p) : tick p = 0 := ite_eq_right h

@[simp] theorem tick_true : tick True = 1 := tick_of trivial

@[simp] theorem tick_false : tick False = 0 := tick_not not_false

@[simp] theorem tick_ne_zero (p : Prop) : tick p ≠ 0 ↔ p := by
  by_cases h : p <;> simp [h]

theorem tick_and (p q : Prop) : tick (p ∧ q) = tick p * tick q := by
  by_cases h : p <;> simp [h]

theorem tick_reverse (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    tick (Arc a b c) = 1 - tick (Arc c b a) := by
  rcases arc_total hab hbc hac with h|h <;> simp [h, tick_not h.asymm]


def link (x y a b : P) : ℤ :=
  tick (Arc b x a) * tick (Arc a y b) -
  tick (Arc b y a) * tick (Arc a x b)

@[simp] theorem link_map (g : QG) (x y a b : P) :
    link (g • x) (g • y) (g • a) (g • b) = link x y a b := by simp [link]

@[simp] theorem link_left_self : link x x a b = 0 := sub_self _

@[simp] theorem link_right_self : link x y a a = 0 := by simp [link]

theorem link_left_swap (x y a b : P) : link y x a b = -link x y a b :=
  (neg_sub _ _).symm

theorem link_right_swap (x y a b : P) : link x y b a = -link x y a b := by
  unfold link
  rw [neg_sub]
  congr 1 <;> exact mul_comm _ _

private theorem four_forward :
    Arc b x a ∧ Arc a y b → Arc x a y ∧ Arc y b x := by
  rintro ⟨h, i⟩
  exact ⟨(i.trans h.rot.rot).rot.rot, (h.trans i.rot.rot).rot.rot⟩

private theorem four : Arc b x a ∧ Arc a y b ↔ Arc x a y ∧ Arc y b x :=
  ⟨four_forward, fun h => (four_forward h).symm⟩

theorem link_swap (x y a b : P) : link x y a b = -link a b x y := by
  unfold link
  simp only [← tick_and, neg_sub]
  rw [four (x := x), four (x := y) (b := b)]
  rw [and_comm]

theorem link_one (h : Arc b x a) (k : Arc a y b) : link x y a b = 1 := by
  simp [link, h, k, tick_not h.asymm]

theorem link_ne_zero :
    link x y a b ≠ 0 ↔
    Arc b x a ∧ Arc a y b ∨ Arc b y a ∧ Arc a x b := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra k
    obtain ⟨i,j⟩ := not_or.mp k
    exact h (by simp [link, ← tick_and, i, j])
  · rintro (⟨i,j⟩|⟨i,j⟩)
    · rw [link_one i j]; decide
    · rw [link_left_swap, link_one i j]; decide


theorem link_disjoint
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    link x y a b = tick (Arc a y b) - tick (Arc a x b) := by
  rcases eq_or_ne b a with rfl|e
  · simp
  rw [link, tick_reverse xb.symm xa e, tick_reverse yb.symm ya e]
  ring

theorem link_chain
    (xa : x ≠ a) (xb : x ≠ b)
    (ya : y ≠ a) (yb : y ≠ b)
    (za : z ≠ a) (zb : z ≠ b) :
    link x y a b + link y z a b = link x z a b := by
  rw [link_disjoint xa xb ya yb, link_disjoint ya yb za zb, link_disjoint xa xb za zb]
  abel

theorem link_chain_right
    (ax : a ≠ x) (ay : a ≠ y)
    (bx : b ≠ x) (by' : b ≠ y)
    (cx : c ≠ x) (cy : c ≠ y) :
    link x y a b + link x y b c = link x y a c := by
  rw [link_swap x y a b, link_swap x y b c, link_swap x y a c,
    ← neg_add, link_chain ax ay bx by' cx cy]

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Color -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
variable (r : Primes)

abbrev Hue := OnePoint (ZMod r.val)

def chip : Kq r →* GL2 (ZMod r.val) :=
  GL2.map PadicInt.toZMod



theorem local_transitive (u : OnePoint ℚ_[r]) :
    ∃ k : Kq r, kin r k • (∞ : OnePoint ℚ_[r]) = u := by
  cases u using OnePoint.rec with
  | infty => exact ⟨1, by simp⟩
  | coe z =>
    rcases le_or_gt ‖z‖ 1 with h|h
    · refine ⟨GL2.upper ⟨z,h⟩ * GL2.turn, ?_⟩
      simp [GL2.smul_infty, GL2.upper]
    · have hz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
      have i : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
      exact ⟨GL2.lower ⟨_,i⟩, by simp [GL2.smul_infty, GL2.lower, ratio, hz]⟩

private theorem compatible (k : Kq r)
    (h : kin r k • (∞ : OnePoint ℚ_[r]) = ∞) :
    chip r k • (∞ : Hue r) = ∞ := by
  have hc : k.c = 0 := by simpa [GL2.smul_infty] using h
  simp [chip, GL2.smul_infty, hc]

def residueLine (u : OnePoint ℚ_[r]) : Hue r :=
  chip r (local_transitive r u).choose • ∞

theorem residueLine_at (k : Kq r) :
    residueLine r (kin r k • (∞ : OnePoint ℚ_[r])) = chip r k • ∞ := by
  unfold residueLine
  generalize h : Exists.choose _ = k'
  have hk : kin r k' • (∞ : OnePoint ℚ_[r]) = kin r k • ∞ := by
    rw [← h]
    exact (local_transitive ..).choose_spec
  rw [← inv_smul_eq_iff, ← mul_smul, ← map_inv, ← map_mul]
  apply compatible
  rw [map_mul, map_inv, mul_smul, hk, inv_smul_smul]

@[simp] theorem residueLine_infty : residueLine r ∞ = ∞ := by
  simpa using residueLine_at r 1

theorem residueLine_smul (k : Kq r) (u : OnePoint ℚ_[r]) :
    residueLine r (kin r k • u) = chip r k • residueLine r u := by
  obtain ⟨l,rfl⟩ := local_transitive r u
  rw [residueLine_at, ← mul_smul, ← map_mul, residueLine_at, map_mul, mul_smul]

theorem residueLine_coe (z : ℤ_[r]) :
    residueLine r ((z : ℚ_[r]) : OnePoint ℚ_[r]) = (PadicInt.toZMod z : Hue r) := by
  simpa [chip, GL2.smul_infty] using residueLine_at r ((GL2.upper z : Kq r) * (GL2.turn : Kq r))



def injectLine : P → OnePoint ℚ_[r] :=
  OnePoint.map (Rat.castHom ℚ_[r])

theorem injectLine_smul (g : QG) (x : P) :
    injectLine r (g • x) = qrat r g • injectLine r x :=
  g.m.map_smul_line _ x


def shade (x : P) : Hue r :=
  residueLine r (injectLine r x)

@[simp] theorem shade_infty : shade r ∞ = ∞ := residueLine_infty _

theorem shade_int (z : ℤ) : shade r ((z : ℚ) : P) = ((z : ZMod r.val) : Hue r) := by
  change residueLine r (↑(((z : ℚ) : ℚ_[r]))) = _
  simpa using residueLine_coe r z

@[simp] theorem shade_zero : shade r o₀ = ((0 : ZMod r.val) : Hue r) := by
  simpa using shade_int r 0
@[simp] theorem shade_one : shade r o₁ = ((1 : ZMod r.val) : Hue r) := by
  simpa using shade_int r 1
@[simp] theorem shade_neg : shade r oNeg = ((-1 : ZMod r.val) : Hue r) := by
  simpa using shade_int r (-1)

theorem shade_surj : Function.Surjective (shade r) := by
  intro h
  cases h using OnePoint.rec with
  | infty => exact ⟨_,shade_infty r⟩
  | coe z => exact ⟨_, (shade_int r z.val).trans (by simp)⟩


def hue (g : GA) (x : P) : Hue r :=
  residueLine r ((evG r g)⁻¹ • injectLine r x)

theorem hue_dep {g g' : GA} (e : evG r g = evG r g') (x : P) :
    hue r g x = hue r g' x := by rw [hue, e, hue]


theorem hue_map (γ : QG) (g : GA) (x : P) :
    hue r (irat γ * g) (γ • x) = hue r g x := by
  simp [hue, injectLine_smul, mul_smul]

theorem hue_compact (k : KA) (x : P) :
    hue r (ig k) x = (chip r (k r))⁻¹ • shade r x := by
  rw [hue, evG_ig, ← map_inv, residueLine_smul, map_inv, shade]

theorem hue_eq (k : KA) (x y : P) :
    hue r (ig k) x = hue r (ig k) y ↔ shade r x = shade r y := by
  rw [hue_compact, hue_compact]
  exact ⟨fun e => smul_left_cancel _ e, fun e => by rw [e]⟩

theorem hue_surj (k : KA) : Function.Surjective (hue r (ig k)) := by
  intro h
  obtain ⟨x,hx⟩ := shade_surj r (chip r (k r) • h)
  exact ⟨x, by rw [hue_compact, hx, inv_smul_smul]⟩

theorem hue_sg (γ : SG) (k : KA) (x : P) :
    hue r (ig (sgK γ * k)) (sgQ γ • x) = hue r (ig k) x := by
  rw [map_mul, ← irat_sgQ, hue_map]




def gray : Subgroup GA where
  carrier := {a | ∀ g x, hue r (g * a) x = hue r g x}
  mul_mem' ha hb g x := by rw [← mul_assoc, hb, ha]
  one_mem' g x := by rw [mul_one]
  inv_mem' {a} h g x := by rw [← h (g * _), inv_mul_cancel_right]

theorem hue_shift {a : GA} (ha : a ∈ gray r) (g : GA) (x : P) :
    hue r (g * a) x = hue r g x := ha g x

theorem mem_gray_one {a : GA} (h : evG r a = 1) : a ∈ gray r := by
  intro g x
  exact hue_dep r (by rw [map_mul, h, mul_one]) x

theorem center_gray : Subgroup.center GA ≤ gray r := by
  intro a ha g x
  obtain ⟨u,eu⟩ := (GL2.mem_center _).mp ((GA.mem_center a).mp ha r)
  rw [hue, map_mul, ← eu, mul_inv_rev, mul_smul,
    ← map_inv GL2.scalar, GL2.scalar_smul, hue]

private theorem chip_tiny {k : Kq r} (h : k ∈ Level.tiny r r) :
    chip r k = 1 := by
  have le : Level.tiny r ≤ Level.full r.val :=
    Level.full_anti (pow_ne_zero _ r.property.ne_zero) (dvd_pow_self _ (by decide))
  have := (Level.mem_full _ _).mp
    ((Level.single_mem_ka _ _ _).mpr (le r h))
  rwa [KA.res_prime, KA.single_self] at this

theorem chip_neat {k : Kq r} (h : k ∈ Level.neat r r) (z : Hue r) :
    chip r k • z = z := by
  change k ∈ Level.tiny r r ⊔ Subgroup.center _ at h
  obtain ⟨a,ha,c,hc,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp h
  obtain ⟨u,rfl⟩ := (GL2.mem_center _).mp hc
  rw [map_mul, chip_tiny _ ha, one_mul, chip, GL2.map_scalar, GL2.scalar_smul]

theorem mem_gray {a : GA} {k : Kq r}
    (e : evG r a = kin r k) (h : k ∈ Level.neat r r) :
    a ∈ gray r := by
  intro g x
  rw [hue, map_mul, e, mul_inv_rev, ← map_inv, mul_smul, residueLine_smul,
    chip_neat _ (Subgroup.inv_mem _ h), hue]

theorem neat_gray : (Level.neat r).ga ≤ gray r := by
  rintro _ ⟨k,hk,rfl⟩
  exact mem_gray _ (evG_ig ..) ((Level.mem_ka ..).mp hk r)

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Box -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto

abbrev Mat := Matrix (Fin 2) (Fin 2)

section

variable (R : Type*) [CommRing R]

def ink : Mat ℤ →+* Mat R :=
  (Int.castRingHom R).mapMatrix

theorem ink_injective [CharZero R] : Function.Injective (ink R) :=
  Matrix.map_injective (Int.cast_injective (α := R))

variable (M : Mat ℤ)

@[simp] theorem ink_apply (i j : Fin 2) : ink R M i j = M i j := rfl

@[simp] theorem det_ink : (ink R M).det = M.det :=
  ((Int.castRingHom R).map_det M).symm

@[simp] theorem map_ink {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (ink R M).map f = ink S M := by ext; simp

def stamp (h : IsUnit (M.det : R)) : GL2 R :=
  ⟨M 0 0, M 0 1, M 1 0, M 1 1, by simpa [Matrix.det_fin_two] using h⟩

@[simp] theorem mat_stamp (h) : (stamp R M h).mat = ink R M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem val_det_stamp (h) : ((stamp R M h).det : R) = M.det := by
  rw [← GL2.det_mat, mat_stamp, det_ink]

end

structure Box where
  mat : Mat ℤ
  pos : 0 < mat.det

theorem Box.ext {x y : Box} (hm : x.mat = y.mat) : x = y := by cases x; cases y; congr
theorem Box.ext_iff {x y : Box} : x = y ↔ x.mat = y.mat := ⟨fun h => h ▸ rfl, Box.ext⟩


namespace Box

variable (A B : Box)

instance : One Box := ⟨⟨1, by simp⟩⟩

def mul : Box :=
  ⟨A.mat * B.mat, by rw [Matrix.det_mul]; exact mul_pos A.pos B.pos⟩

instance : Mul Box := ⟨curtain mul⟩

@[simp] theorem mat_one : (1 : Box).mat = 1 := rfl

@[simp] theorem mat_mul : (A * B).mat = A.mat * B.mat := by
  change (curtain mul A B).mat = _
  rw [curtain_eq]
  rfl

instance : Monoid Box where
  one_mul a := Box.ext (by simp)
  mul_one a := Box.ext (by simp)
  mul_assoc a b c := Box.ext (by simp [mul_assoc])

def det : Box →* ℕ where
  toFun A := A.mat.det.toNat
  map_one' := by simp
  map_mul' a b := by rw [mat_mul, Matrix.det_mul, Int.toNat_mul a.pos.le b.pos.le]

@[simp] theorem det_mat : A.mat.det = A.det :=
  (Int.toNat_of_nonneg A.pos.le).symm

theorem det_pos : 0 < A.det := by
  have h := A.pos
  rw [det_mat] at h
  exact_mod_cast h

theorem det_ne : A.det ≠ 0 := A.det_pos.ne'

def qval : QG :=
  ⟨stamp ℚ A.mat (isUnit_iff_ne_zero.mpr (by exact_mod_cast A.pos.ne')),
   by rw [val_det_stamp]; exact_mod_cast A.pos⟩

def q : Box →* QG where
  toFun := qval
  map_one' := QG.ext (GL2.mat_injective (by simp [qval]))
  map_mul' _ _ := QG.ext (GL2.mat_injective (by simp [qval]))

@[simp] theorem mat_q : A.q.m.mat = ink ℚ A.mat := by simp [q, qval]

@[simp] theorem qa : A.q.m.a = A.mat 0 0 := rfl
@[simp] theorem qb : A.q.m.b = A.mat 0 1 := rfl
@[simp] theorem qc : A.q.m.c = A.mat 1 0 := rfl
@[simp] theorem qd : A.q.m.d = A.mat 1 1 := rfl

theorem q_injective : Function.Injective q := by
  intro A B h
  apply Box.ext
  apply ink_injective ℚ
  rw [← mat_q, ← mat_q, h]

instance : IsCancelMul Box :=
  q_injective.isCancelMul q (map_mul q)

def sd : SG →* Box where
  toFun γ := ⟨γ, by simp⟩
  map_one' := rfl
  map_mul' _ _ := Box.ext (by rw [mat_mul]; rfl)

@[simp] theorem mat_sd (γ : SG) : (sd γ).mat = γ := rfl

@[simp] theorem q_sd (γ : SG) : (sd γ).q = sgQ γ := rfl

theorem sd_injective : Function.Injective sd :=
  fun _ _ h => sgQ_injective (congrArg q h)

@[simp] theorem det_sd (γ : SG) : (sd γ).det = 1 := by
  have h : ((sd γ).det : ℤ) = 1 := by rw [← det_mat, mat_sd]; simp
  exact_mod_cast h

theorem exists_sd (h : A.det = 1) : ∃ γ, sd γ = A :=
  ⟨⟨A.mat, by simp [h]⟩, rfl⟩

def scale (n : ℕ) (h : n ≠ 0) : Box :=
  ⟨n • (1 : Mat ℤ), by
    rw [Matrix.det_smul_of_tower]
    simp
    positivity⟩

@[simp] theorem mat_scale (n : ℕ) (h) : (scale n h).mat = n • 1 := rfl

@[simp] theorem det_scale (n : ℕ) (h) : (scale n h).det = n ^ 2 := by
  apply Int.ofNat_inj.mp
  rw [← det_mat, mat_scale, Matrix.det_smul_of_tower, Matrix.det_one]
  simp

theorem q_scale (n : ℕ) (h) :
    (scale n h).q = QG.scalar (Units.mk0 (n : ℚ) (by exact_mod_cast h)) := by
  apply QG.ext; apply GL2.ext <;> simp [Matrix.smul_apply]

def adj : Box :=
  ⟨A.mat.adjugate, by rw [Matrix.det_adjugate]; exact pow_pos A.pos _⟩

@[simp] theorem mat_adj : A.adj.mat = A.mat.adjugate := rfl

@[simp] theorem det_adj : A.adj.det = A.det := by
  apply Int.ofNat_inj.mp
  rw [← det_mat, mat_adj, Matrix.det_adjugate]
  simp

theorem mul_adj : A * A.adj = scale A.det A.det_ne := by
  apply Box.ext
  rw [mat_mul, mat_adj, Matrix.mul_adjugate, mat_scale, det_mat, natCast_zsmul]

theorem adj_mul : A.adj * A = scale A.det A.det_ne := by
  apply Box.ext
  rw [mat_mul, mat_adj, Matrix.adjugate_mul, mat_scale, det_mat, natCast_zsmul]

end Box

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Strict -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

section

variable (R : Type*) [CommRing R]


def pack : Mat R ≃ₗ[R] (Fin 4 → R) where
  toFun M := ![M 0 0, M 1 1, M 1 0, -M 0 1]
  map_add' M N := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r M := by ext i; fin_cases i <;> simp
  invFun x := !![x 0, -x 3; x 2, x 1]
  left_inv M := by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

variable {R} (M : Mat R)

@[simp] theorem pack0 : pack R M 0 = M 0 0 := rfl
@[simp] theorem pack1 : pack R M 1 = M 1 1 := rfl
@[simp] theorem pack2 : pack R M 2 = M 1 0 := rfl
@[simp] theorem pack3 : pack R M 3 = -M 0 1 := rfl

theorem norm_pack :
    pack R M 0 * pack R M 1 + pack R M 2 * pack R M 3 = M.det := by
  simp [Matrix.det_fin_two]
  ring

end

open Classic

theorem det_of_tile {M : Mat ℤ} {n : ℕ} (h : pack ℤ M ∈ tiles n) :
    M.det = n := (norm_pack M).symm.trans (mem_tiles.mp h).2.2

private theorem arc_ratio_pos (a c : ℤ) :
    Arc o₀ (ratio (a : ℚ) c) ∞ ↔ 0 < a * c := by
  rcases eq_or_ne c 0 with rfl|h
  · simp
  rw [← arc_rot, ratio_ne_zero _ (by exact_mod_cast h), arc_infty,
    div_pos_iff, ← mul_pos_iff]
  norm_cast

private theorem arc_ratio_neg (a c : ℤ) :
    Arc ∞ (ratio (a : ℚ) c) o₀ ↔ a * c < 0 := by
  rcases eq_or_ne c 0 with rfl|h
  · simp
  rw [ratio_ne_zero _ (by exact_mod_cast h), arc_infty, ← neg_pos, ← neg_div,
    div_pos_iff, ← mul_pos_iff, neg_mul, neg_pos]
  norm_cast

private theorem quadrants {a b c d : ℤ} (h : 0 < a*d - b*c) :
    (b*d < 0 ∧ 0 < a*c ∨ a*c < 0 ∧ 0 < b*d) ↔
      0 < a*d ∧ 0 < c*(-b) := by
  rw [and_comm, ← mul_neg_iff, show a*c*(b*d) = a*d*(b*c) by ring,
      mul_neg_iff, mul_neg, mul_comm c b, neg_pos]
  exact or_iff_left (by rintro ⟨i,j⟩; omega)

theorem link_tile (A : Box) :
    link (A.q • o₀) (A.q • (∞ : P)) o₀ ∞ ≠ 0 ↔ pack ℤ A.mat ∈ tiles A.det := by
  rw [mem_tiles, norm_pack, A.det_mat, and_iff_left rfl,
    link_ne_zero, QG.smul_zero, QG.smul_infty]
  simp only [Box.qa, Box.qb, Box.qc, Box.qd, arc_ratio_neg, arc_ratio_pos]
  exact quadrants (by rw [← Matrix.det_fin_two]; exact A.pos)

theorem link_sign {A : Box} (h : pack ℤ A.mat ∈ tiles A.det) :
    link (A.q • o₀) (A.q • (∞ : P)) o₀ ∞ = Classic.sign (pack ℤ A.mat) := by
  rw [Classic.sign, pack0, pack2, ← Int.sign_mul]
  rcases link_ne_zero.mp ((link_tile A).mpr h) with ⟨i,j⟩|⟨i,j⟩
  · rw [link_one i j]
    rw [QG.smul_infty, Box.qa, Box.qc, arc_ratio_pos] at j
    exact (Int.sign_eq_one_of_pos j).symm
  · rw [link_left_swap, link_one i j]
    rw [QG.smul_infty, Box.qa, Box.qc, arc_ratio_neg] at i
    exact (Int.sign_eq_neg_one_of_neg i).symm

@[simp] theorem scale_smul (n : ℕ) (h) (x : P) :
    (Box.scale n h).q • x = x := by simp [Box.q_scale]

@[simp] theorem adj_smul (A : Box) (x : P) :
    A.adj.q • (A.q • x) = x := by
  rw [← mul_smul, ← map_mul, Box.adj_mul, scale_smul]


theorem box_frame {x y : P} (h : x ≠ y) :
    ∃ D : Box, D.q • o₀ = x ∧ D.q • (∞ : P) = y := by
  obtain ⟨γ, rfl⟩ := exists_sgQ_infty y
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp
    (show (sgQ γ)⁻¹ • x ≠ ∞ from fun e => h ((inv_smul_eq_iff ..).mp e))
  let A : Box := ⟨!![1, u.num; 0, u.den], by
    rw [Matrix.det_fin_two_of, mul_zero, one_mul, sub_zero]
    exact_mod_cast u.den_pos⟩
  have hx : A.q • o₀ = (u : P) := by
    rw [QG.smul_zero]
    change ratio (u.num : ℚ) (u.den : ℤ) = _
    rw [Int.cast_natCast, ratio_ne_zero _ (by exact_mod_cast u.den_ne_zero), Rat.num_div_den]
  have hy : A.q • (∞ : P) = ∞ := by simp [A]
  exact ⟨Box.sd γ * A, by rw [map_mul, mul_smul, Box.q_sd, hx, hu, smul_inv_smul],
    by rw [map_mul, mul_smul, Box.q_sd, hy]⟩


theorem finite_box_links (m : ℕ) (x y a b : P) :
    {A : Box | A.det = m ∧ link (A.q • x) (A.q • y) a b ≠ 0}.Finite := by
  rcases eq_or_ne x y with rfl|h
  · simp
  rcases eq_or_ne a b with rfl|i
  · simp
  obtain ⟨D, rfl, rfl⟩ := box_frame h
  obtain ⟨E, rfl, rfl⟩ := box_frame i
  
  
  let f (A : Box) := pack ℤ (E.adj * (A * D)).mat
  have hf : Function.Injective f := by
    intro A B he
    exact mul_right_cancel (mul_left_cancel (Box.ext ((pack ℤ).injective he)))
  apply ((tiles (E.det * (m * D.det))).finite_toSet.preimage hf.injOn).subset
  rintro A ⟨hA, hl⟩
  have e : (E.adj * (A * D)).det = E.det * (m * D.det) := by simp [hA]
  rw [← link_map E.adj.q, adj_smul, adj_smul] at hl
  change pack ℤ _ ∈ tiles _
  rw [← e, ← link_tile]
  simp only [map_mul, mul_smul]
  exact hl

theorem finite_links (x y a b : P) :
    {γ : SG | link (sgQ γ • x) (sgQ γ • y) a b ≠ 0}.Finite := by
  apply ((finite_box_links 1 x y a b).preimage Box.sd_injective.injOn).subset
  intro γ h
  exact ⟨Box.det_sd _, h⟩

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Totals -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Function

variable {I J M N : Type*} [AddCommGroup M] [AddCommGroup N]


structure Totals (f : I → M) (a : M) : Prop where
  finite : HasFiniteSupport f
  eq : ∑ᶠ i, f i = a

namespace Totals

variable {f g : I → M} {a b : M}

theorem of_finite (h : HasFiniteSupport f) : Totals f (∑ᶠ i, f i) := ⟨h, rfl⟩

theorem unique (h : Totals f a) (k : Totals f b) : a = b :=
  h.eq.symm.trans k.eq

theorem congr (h : Totals f a) (e : ∀ i, f i = g i) : Totals g a :=
  funext e ▸ h

theorem via (h : Totals f a) (e : ∀ i, f i = g i) (s : a = b) : Totals g b :=
  s ▸ h.congr e

theorem match_of (h : Totals f a) (k : Totals g b)
    (e : ∀ i, f i = g i) : a = b :=
  (h.congr e).unique k

theorem on_finset (f : I → M) (s : Finset I)
    (hs : ∀ i, f i ≠ 0 → i ∈ s) :
    Totals f (∑ i ∈ s, f i) :=
  ⟨s.finite_toSet.subset hs, finsum_eq_sum_of_support_subset f hs⟩

theorem zero : Totals (fun _ : I => (0 : M)) 0 := by
  simpa using on_finset (fun _ : I => (0 : M)) ∅ (by simp)

theorem add (h : Totals f a) (k : Totals g b) :
    Totals (fun i => f i + g i) (a + b) :=
  ⟨h.finite.add k.finite, (finsum_add_distrib h.finite k.finite).trans (congrArg₂ _ h.eq k.eq)⟩

theorem sub (h : Totals f a) (k : Totals g b) :
    Totals (fun i => f i - g i) (a - b) :=
  ⟨h.finite.sub k.finite, (finsum_sub_distrib h.finite k.finite).trans (congrArg₂ _ h.eq k.eq)⟩

theorem map (h : Totals f a)
    {G : Type*} [FunLike G M N] [AddMonoidHomClass G M N] (u : G) :
    Totals (fun i => u (f i)) (u a) :=
  ⟨h.finite.comp (map_zero u), (map_finsum u h.finite).symm.trans (congrArg u h.eq)⟩

theorem sum [Fintype J] {v : J → I → M} {w : J → M}
    (h : ∀ j, Totals (v j) (w j)) :
    Totals (fun i => ∑ j, v j i) (∑ j, w j) := by
  classical
  induction Finset.univ (α := J) using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

theorem equiv (h : Totals f a) (e : J ≃ I) :
    Totals (fun j => f (e j)) a :=
  ⟨Set.Finite.preimage e.injective.injOn h.finite,
    (finsum_eq_of_bijective e e.bijective (fun _ => rfl)).trans h.eq⟩


theorem push (h : Totals f a) (u : I → J) (hu : Injective u) {v : J → M}
    (e : ∀ i, f i = v (u i))
    (cover : ∀ j, v j ≠ 0 → ∃ i, u i = j) :
    Totals v a := by
  have hc : support v ⊆ Set.range u := cover
  constructor
  · apply (Set.Finite.image u h.finite).subset
    intro j hj
    obtain ⟨i, rfl⟩ := hc hj
    exact ⟨i, show f i ≠ 0 by rw [e]; exact hj, rfl⟩
  · rw [← finsum_mem_support v, ← Set.inter_eq_self_of_subset_right hc,
      finsum_mem_inter_support, finsum_mem_range hu]
    exact (h.congr e).eq

end Totals

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Kernel -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)


structure Chord where
  g : GA
  x : P
  y : P

namespace Chord

def move (δ : QG) (X : Chord) : Chord := ⟨irat δ * X.g, δ • X.x, δ • X.y⟩
def shift (X : Chord) (a : GA) : Chord := ⟨X.g * a, X.x, X.y⟩

theorem reduce (X : Chord) :
    ∃ δ k x y, move δ ⟨ig k, x, y⟩ = X := by
  obtain ⟨δ,k,h⟩ := factor_irat_ig X.g
  exact ⟨δ,k,δ⁻¹ • X.x,δ⁻¹ • X.y,by simp [move,h]⟩


def inside (X : Chord) {p : Primes} (A : Set (Hue p)) : Prop :=
  hue p X.g X.x ∈ A ∧ hue p X.g X.y ∈ A

variable {p : Primes} {A B : Set (Hue p)} {X : Chord}

theorem inside.mono (h : X.inside A) (i : A ⊆ B) : X.inside B :=
  ⟨i h.1, i h.2⟩

@[simp] theorem inside_move (δ : QG) : (X.move δ).inside A ↔ X.inside A := by
  simp [inside, move, hue_map]

theorem inside_shift {a : GA} (ha : a ∈ gray p) : (X.shift a).inside A ↔ X.inside A := by
  simp [inside, shift, hue_shift _ ha]

end Chord

variable (U : Level) (X Y : Chord)

def incidence (γ : QG) : ℤ :=
  tick (Y.g⁻¹ * (irat γ * X.g) ∈ U.ga) * link (γ • X.x) (γ • X.y) Y.x Y.y

def kernel : ℤ := ∑ᶠ γ, incidence U X Y γ

theorem incidence_move_left (δ γ : QG) :
    incidence U (X.move δ) Y γ = incidence U X Y (γ * δ) := by
  simp [incidence, Chord.move, mul_assoc, mul_smul]

theorem incidence_move_right (δ γ : QG) :
    incidence U X (Y.move δ) γ = incidence U X Y (δ⁻¹ * γ) := by
  simp [incidence, Chord.move, mul_assoc, mul_smul]
  rw [← link_map δ⁻¹]
  simp

theorem incidence_sg (k l : KA) (x y a b : P) (γ : SG) :
    incidence U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩ (sgQ γ) =
    tick (l⁻¹ * (sgK γ * k) ∈ U.ka) * link (sgQ γ • x) (sgQ γ • y) a b := by
  simp only [incidence, irat_sgQ, ← map_inv, ← map_mul, Level.ig_mem_ga]

private theorem totals_compact (k l : KA) (x y a b : P) :
    Totals (incidence U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩) (kernel U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩) ∧
    Totals (fun γ =>
      tick (l⁻¹ * (sgK γ * k) ∈ U.ka) * link (sgQ γ • x) (sgQ γ • y) a b)
      (kernel U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩) := by
  have hs := Totals.of_finite (f := fun γ =>
      tick (l⁻¹ * (sgK γ * k) ∈ U.ka) * link (sgQ γ • x) (sgQ γ • y) a b)
    ((finite_links ..).subset (fun _ h => right_ne_zero_of_mul h))
  have ht := hs.push sgQ sgQ_injective (fun γ => (incidence_sg U k l x y a b γ).symm) (by
    intro δ h
    obtain ⟨u,_,e⟩ := (tick_ne_zero _).mp (left_ne_zero_of_mul (show _ * _ ≠ 0 from h))
    apply (irat_mem_range_ig δ).mp
    exact ⟨l * u * k⁻¹, by rw [map_mul, map_mul, map_inv, e]; dsimp; group⟩)
  unfold kernel
  rw [ht.eq]
  exact ⟨ht, hs⟩

theorem totals_sg (k l : KA) (x y a b : P) :
    Totals (fun γ =>
      tick (l⁻¹ * (sgK γ * k) ∈ U.ka) * link (sgQ γ • x) (sgQ γ • y) a b)
      (kernel U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩) :=
  (totals_compact ..).2

theorem totals_kernel : Totals (incidence U X Y) (kernel U X Y) := by
  obtain ⟨δ,k,x,y,rfl⟩ := X.reduce
  obtain ⟨ε,l,a,b,rfl⟩ := Y.reduce
  apply Totals.of_finite
  have h := (totals_compact U k l x y a b).1.equiv ((Equiv.mulRight δ).trans (Equiv.mulLeft ε⁻¹))
  exact (h.congr fun γ => ((incidence_move_left ..).trans (incidence_move_right ..)).symm).finite

theorem kernel_swap : kernel U X Y = -kernel U Y X := by
  rw [← add_eq_zero_iff_eq_neg]
  refine ((totals_kernel U X Y).add ((totals_kernel U Y X).equiv (Equiv.inv _))).match_of
    Totals.zero ?_
  intro γ
  rw [add_eq_zero_iff_eq_neg]
  change incidence U X Y γ = - incidence U Y X γ⁻¹
  simp only [incidence, map_inv]
  rw [← Subgroup.inv_mem_iff, link_swap, ← link_map γ⁻¹]
  simp [mul_assoc]

theorem kernel_move_left (δ : QG) : kernel U (X.move δ) Y = kernel U X Y :=
  (totals_kernel ..).match_of ((totals_kernel ..).equiv (Equiv.mulRight δ))
    (incidence_move_left U X Y δ)

theorem kernel_move_right (δ : QG) : kernel U X (Y.move δ) = kernel U X Y := by
  rw [kernel_swap, kernel_move_left, ← kernel_swap]

theorem kernel_shift_left {a : GA} (ha : a ∈ U.ga) :
    kernel U (X.shift a) Y = kernel U X Y :=
  (totals_kernel ..).match_of (totals_kernel ..) (by
    intro γ
    simp [incidence, Chord.shift, ← mul_assoc, U.ga.mul_mem_cancel_right ha])

theorem kernel_shift_right {a : GA} (ha : a ∈ U.ga) :
    kernel U X (Y.shift a) = kernel U X Y := by
  rw [kernel_swap, kernel_shift_left _ _ _ ha, ← kernel_swap]

theorem kernel_normal {a : GA} (ha : a ∈ Subgroup.normalizer (U.ga : Set GA)) :
    kernel U (X.shift a) Y = kernel U X (Y.shift a⁻¹) :=
  (totals_kernel ..).match_of (totals_kernel ..) (by
    intro γ
    simp only [incidence, Chord.shift, ← mul_assoc, mul_inv_rev, inv_inv]
    rw [Subgroup.mem_normalizer_iff'.mp ha]
    simp only [mul_assoc])

variable {U} {p : Primes} {A : Set (Hue p)}

private theorem not_equal (hu : U.ga ≤ gray p)
    {g h : GA} {γ : QG} (e : h⁻¹ * (irat γ * g) ∈ U.ga)
    {x a : P} (hx : hue p g x ∈ A) (ha : hue p h a ∉ A) :
    γ • x ≠ a := by
  rintro rfl
  apply ha
  rwa [← hue_shift _ (hu e), mul_inv_cancel_left, hue_map]

theorem kernel_chain_left (hu : U.ga ≤ gray p)
    {g : GA} {x y z : P}
    (hx : hue p g x ∈ A) (hy : hue p g y ∈ A) (hz : hue p g z ∈ A)
    (hY : Y.inside Aᶜ) :
    kernel U ⟨g,x,y⟩ Y + kernel U ⟨g,y,z⟩ Y = kernel U ⟨g,x,z⟩ Y := by
  refine ((totals_kernel ..).add (totals_kernel ..)).match_of (totals_kernel ..) ?_
  intro γ
  simp only [incidence, ← mul_add]
  by_cases e : Y.g⁻¹ * (irat γ * g) ∈ U.ga
  · rw [link_chain] <;> exact not_equal hu e (by assumption) (by first | exact hY.1 | exact hY.2)
  · simp [e]

theorem kernel_chain_right (hu : U.ga ≤ gray p)
    {g : GA} {x y z : P}
    (hx : hue p g x ∉ A) (hy : hue p g y ∉ A) (hz : hue p g z ∉ A)
    (hX : X.inside A) :
    kernel U X ⟨g,x,y⟩ + kernel U X ⟨g,y,z⟩ = kernel U X ⟨g,x,z⟩ := by
  rw [kernel_swap, kernel_swap U X, ← neg_add,
    kernel_chain_left X hu (A := Aᶜ) hx hy hz (by simpa using hX), ← kernel_swap]



variable {ι : Type} [Fintype ι]


theorem sum_tick_coset {G : Type} [Group G] {H K : Subgroup G} (le : K ≤ H)
    {a : ι → G} (r : Reps H K a) (x : G) :
    ∑ i, tick ((a i)⁻¹ * x ∈ K) = tick (x ∈ H) := by
  by_cases h : x ∈ H
  · obtain ⟨i,hi⟩ := r.cover x h
    rw [Fintype.sum_eq_single i, tick_of hi, tick_of h]
    intro j ne
    exact tick_not fun hj => ne (r.unique j i
      (QuotientGroup.eq.mp ((QuotientGroup.eq.mpr hj).trans (QuotientGroup.eq.mpr hi).symm)))
  rw [tick_not h]
  exact Finset.sum_eq_zero fun i _ => tick_not fun hi => h
    ((H.mul_mem_cancel_left (H.inv_mem (r.mem i))).mp (le hi))

variable {V : Level} {a : ι → GA}

theorem kernel_trace_right (le : V ≤ U) (r : Reps U.ga V.ga a) :
    ∑ i, kernel V X (Y.shift (a i)) = kernel U X Y :=
  (Totals.sum fun _ => totals_kernel ..).match_of (totals_kernel ..) (by
    intro γ
    simp only [incidence, Chord.shift, mul_inv_rev, mul_assoc, ← Finset.sum_mul,
      sum_tick_coset (Level.ga_mono le) r])

theorem kernel_trace_left (le : V ≤ U) (r : Reps U.ga V.ga a) :
    ∑ i, kernel V (X.shift (a i)) Y = kernel U X Y := by
  simp only [kernel_swap _ _ Y, Finset.sum_neg_distrib, kernel_trace_right _ _ le r]

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Corner -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

variable {x y : P}

theorem arc_std : Arc ∞ o₀ o₁ := arc_infty.mpr zero_lt_one


theorem arc_short :
    Arc o₀ x o₁ ↔ Arc ∞ o₀ x ∧ Arc ∞ x o₁ := by
  constructor
  · intro h
    
    exact ⟨(h.trans arc_std.rot).rot.rot, (arc_std.rot.rot.trans h.rot.rot).rot⟩
  · rintro ⟨l,r⟩
    
    exact (r.rot.trans l.rot.rot).rot.rot


def Apart (x y : P) : Prop :=
  ∀ γ : SG, sgQ γ • y = ∞ → sgQ γ • x ≠ o₀

private def Strip (x y : P) : Prop :=
  Arc o₀ x o₁ ∧ y = ∞

private theorem arrival (h : x ≠ y) (ha : Apart x y) :
    ∃ γ : SG, Strip (sgQ γ • x) (sgQ γ • y) := by
  obtain ⟨b, hb⟩ := exists_sgQ_infty y
  let a := b⁻¹
  have hay : sgQ a • y = ∞ := by rw [← hb, map_inv, inv_smul_smul]
  obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp
    (show sgQ a • x ≠ ∞ from fun e => h (smul_left_cancel _ (e.trans hay.symm)))
  let t : SG := ⟨!![1,-⌊z⌋;0,1], by simp⟩
  have ey : sgQ (t * a) • y = ∞ := by
    rw [map_mul, mul_smul, hay, QG.smul_infty_eq]; exact Int.cast_zero
  have ex : sgQ (t * a) • x = ((Int.fract z : ℚ) : P) := by
    rw [map_mul, mul_smul, ← hz, QG.smul_coe]
    change ratio (↑(1:ℤ) * z + ↑(-⌊z⌋)) (↑(0:ℤ) * z + ↑(1:ℤ)) = _
    simp [Int.fract, sub_eq_add_neg]
  refine ⟨_, ?_, ey⟩
  have hp := ha _ ey
  rw [ex] at hp ⊢
  rw [arc_short, arc_infty, arc_infty]
  exact ⟨(Int.fract_nonneg z).lt_of_ne
    (fun e => hp (OnePoint.coe_eq_coe.mpr e.symm)), Int.fract_lt_one _⟩

private theorem unit_strip (z : ℚ) (h : Arc o₀ z o₁) : ⌊z⌋ = 0 := by
  rw [arc_short, arc_infty, arc_infty] at h
  exact Int.floor_eq_zero_iff.mpr ⟨h.1.le,h.2⟩

private theorem bottom (hs : Strip x y) (γ : SG)
    (h : Strip (sgQ γ • x) (sgQ γ • y)) :
    γ 1 0 = 0 ∧ γ 0 0 * γ 1 1 = 1 := by
  have hc := h.2
  rw [hs.2, QG.smul_infty_eq, sgQ_m, sg_c, Int.cast_eq_zero] at hc
  exact ⟨hc, by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using γ.property⟩

private theorem overlap_one (hs : Strip x y) (γ : SG)
    (h : Strip (sgQ γ • x) (sgQ γ • y)) (ha : γ 0 0 = 1) : γ = 1 := by
  have ⟨hc, had⟩ := bottom hs γ h
  rw [ha, one_mul] at had
  have hx := (arc_short.mp hs.1).2
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx.ne.symm
  have e : sgQ γ • (z : P) = ((z + γ 0 1 : ℚ) : P) := by
    simp [QG.smul_coe, ha, hc, had]
  rw [e] at h
  have hb := unit_strip _ h.1
  rw [Int.floor_add_intCast, unit_strip _ hs.1, zero_add] at hb
  apply sgQ_injective
  rw [map_one]
  apply QG.ext; apply GL2.ext <;> simp [ha,hb,hc,had]

private theorem neg_on_peel (γ : SG) (u : P) :
    sgQ (-γ) • u = sgQ γ • u := by
  have e : sgQ (-γ) = QG.scalar (-1) * sgQ γ := by
    apply QG.ext; apply GL2.ext <;> simp
  rw [e, mul_smul, QG.scalar_smul]

private theorem overlap (hs : Strip x y) (γ : SG)
    (h : Strip (sgQ γ • x) (sgQ γ • y)) : γ = 1 ∨ γ = -1 := by
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (bottom hs γ h).2) with ha|ha
  · exact .inl (overlap_one hs γ h ha)
  · exact .inr (neg_eq_iff_eq_neg.mp (overlap_one hs (-γ)
      (by rw [neg_on_peel, neg_on_peel]; exact h) (by simp [ha])))

private theorem totals_at (hs : Strip x y) :
    Totals (fun γ : SG => tick (Strip (sgQ γ • x) (sgQ γ • y))) 2 := by
  classical
  have hne : (1 : SG) ≠ -1 := by
    intro e
    have := congrArg (fun z : SG => z 0 0) e
    norm_num at this
  have h (γ : SG) (hγ : tick (Strip (sgQ γ • x) (sgQ γ • y)) ≠ 0) :
      γ ∈ ({1, -1} : Finset SG) := by
    simpa using overlap hs γ ((tick_ne_zero _).mp hγ)
  simpa [hne, neg_on_peel, hs] using Totals.on_finset _ _ h

private theorem strip_totals (h : x ≠ y) (ha : Apart x y) :
    Totals (fun γ : SG => tick (Strip (sgQ γ • x) (sgQ γ • y))) 2 := by
  obtain ⟨g,hs⟩ := arrival h ha
  apply ((totals_at hs).equiv (Equiv.mulRight g⁻¹)).congr
  intro γ
  simp [mul_smul]


def Tip (x y : P) : Prop :=
  Arc ∞ x o₀ ∧ y = o₁

private theorem strip_twist :
    Strip (sgQ twist • x) (sgQ twist • y) ↔ Tip x y := by
  unfold Strip Tip
  have e : sgQ twist • y = ∞ ↔ y = o₁ :=
    ⟨fun h => smul_left_cancel _ (h.trans twist_one.symm), fun h => h.symm ▸ twist_one⟩
  rw [e, ← arc_map (a := ∞) (sgQ twist), twist_infty, twist_zero]


theorem tip_totals (h : x ≠ y) (ha : Apart x y) :
    Totals (fun γ : SG => tick (Tip (sgQ γ • x) (sgQ γ • y))) 2 := by
  apply ((strip_totals h ha).equiv (Equiv.mulLeft twist)).congr
  intro γ
  simp [mul_smul, strip_twist]

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Cancel -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

private def wedge (x y : P) : ℤ :=
  tick (Arc ∞ x o₀) * tick (Arc o₀ y o₁) -
  tick (Arc ∞ y o₀) * tick (Arc o₀ x o₁)

private theorem wedge_support {x y : P} (h : wedge x y ≠ 0) :
    link x y o₀ ∞ ≠ 0 := by
  rw [wedge, ← tick_and, ← tick_and] at h
  apply link_ne_zero.mpr
  by_cases hl : Arc ∞ x o₀ ∧ Arc o₀ y o₁
  · exact .inl ⟨hl.1, (arc_short.mp hl.2).1.rot⟩
  by_cases hr : Arc ∞ y o₀ ∧ Arc o₀ x o₁
  · exact .inr ⟨hr.1, (arc_short.mp hr.2).1.rot⟩
  exact (h (by rw [tick_not hl, tick_not hr, sub_self])).elim

private theorem split (x : P) :
    tick (Arc o₀ x ∞) = tick (Arc o₀ x o₁) + tick (Arc o₁ x ∞) + tick (x = o₁) := by
  rw [arc_short, ← arc_rot (a := ∞) (b := o₀), ← arc_rot (a := ∞) (b := o₁)]
  cases x using OnePoint.rec with
  | infty => simp
  | coe t =>
    rcases lt_trichotomy t 1 with h|rfl|h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne', zero_lt_one.trans h]

private theorem cocycle (x y : P) :
    link x y o₀ ∞ =
      wedge x y - wedge (sgQ twist • x) (sgQ twist • y) +
      tick (Tip x y) - tick (Tip y x) := by
  have ht (z : P) : Arc ∞ (sgQ twist • z) o₀ ↔ Arc o₁ z ∞ := by
    simpa only [twist_one, twist_infty] using
      (arc_map (a := o₁) (b := z) (c := ∞) (sgQ twist))
  have hu (z : P) : Arc o₀ (sgQ twist • z) o₁ ↔ Arc ∞ z o₀ := by
    simpa only [twist_infty, twist_zero] using
      (arc_map (a := ∞) (b := z) (c := o₀) (sgQ twist))
  simp only [link, split, wedge, ht, hu, Tip, tick_and]
  ring

variable {x y : P} {M : Type*} [AddCommGroup M]
variable {F : SG → M} {m : M}



private theorem triangle_sum (h : x ≠ y) (ha : Apart x y)
    (tw : ∀ γ, F (twist * γ) = F γ)
    (atx : ∀ γ, sgQ γ • x = o₁ → F γ = 0)
    (aty : ∀ γ, sgQ γ • y = o₁ → F γ = m) :
    Totals (fun γ => link (sgQ γ • x) (sgQ γ • y) o₀ ∞ • F γ) ((2 : ℤ) • m) := by
  have hw := Totals.of_finite
    (f := fun γ => wedge (sgQ γ • x) (sgQ γ • y) • F γ)
    ((finite_links x y o₀ ∞).subset fun γ hg =>
      wedge_support (fun e => hg (by dsimp only; rw [e, zero_smul])))
  have hc := hw.sub (hw.equiv (Equiv.mulLeft twist))
  rw [sub_self] at hc
  have hend :
      Totals (fun γ => tick (Tip (sgQ γ • x) (sgQ γ • y)) • m) ((2 : ℤ) • m) :=
    (tip_totals h ha).map (zmultiplesHom M m)
  have total := hc.add hend
  rw [zero_add] at total
  apply total.congr
  intro γ
  rw [Equiv.coe_mulLeft, tw, map_mul, mul_smul, mul_smul]
  have hx : tick (Tip (sgQ γ • y) (sgQ γ • x)) • F γ = 0 := by
    by_cases e : Tip (sgQ γ • y) (sgQ γ • x)
    · rw [atx γ e.2, smul_zero]
    · rw [tick_not e, zero_smul]
  have hy : tick (Tip (sgQ γ • x) (sgQ γ • y)) • F γ =
      tick (Tip (sgQ γ • x) (sgQ γ • y)) • m := by
    by_cases e : Tip (sgQ γ • x) (sgQ γ • y)
    · rw [aty γ e.2]
    · rw [tick_not e, zero_smul, zero_smul]
  rw [cocycle, sub_smul, hx, sub_zero, add_smul, hy, sub_smul]


def tumble : SG := ⟨!![0,-1;1,0], by simp⟩

@[simp] theorem tumble_infty : sgQ tumble • (∞ : P) = o₀ := by
  rw [QG.smul_infty, sgQ_m, sg_a, sg_c]; simp [tumble]

@[simp] theorem tumble_zero : sgQ tumble • o₀ = ∞ := by
  rw [QG.smul_zero, sgQ_m, sg_b, sg_d]; simp [tumble]

@[simp] theorem tumble_neg : sgQ tumble • oNeg = o₁ := by
  rw [QG.smul_coe, sgQ_m, sg_a, sg_b, sg_c, sg_d]; simp [tumble, ratio]

theorem tumble_link (x y : P) :
    link (sgQ tumble • x) (sgQ tumble • y) o₀ ∞ = -link x y o₀ ∞ := by
  rw [← link_right_swap, ← link_map (sgQ tumble) x, tumble_zero, tumble_infty]






theorem cancel (h : x ≠ y) (ha : Apart x y)
    (tw : ∀ γ, F (twist * γ) = F γ)
    (atx : ∀ γ, sgQ γ • x = o₁ → F γ = 0)
    (aty : ∀ γ, sgQ γ • y = o₁ → F γ = m) :
    Totals (fun γ => link (sgQ γ • x) (sgQ γ • y) o₀ ∞ • (F γ - F (tumble * γ)))
      ((4 : ℤ) • m) := by
  have t := triangle_sum h ha tw atx aty
  apply (t.add (t.equiv (Equiv.mulLeft tumble))).via
  · intro γ
    rw [Equiv.coe_mulLeft, map_mul, mul_smul, mul_smul,
      tumble_link, neg_smul, ← sub_eq_add_neg, smul_sub]
  · rw [← add_smul]
    rfl

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Jump -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable (r : Primes)

abbrev Red (g : GA) (x : P) := hue r g x = ∞
abbrev Blue (g : GA) (x : P) := hue r g x ≠ ∞

variable {x y : P}

theorem red_apart {k : KA} (hx : Red r (ig k) x) (hy : Red r (ig k) y) :
    Apart x y := by
  intro γ ey ex
  have e : shade r ∞ = shade r o₀ := by
    rw [← hue_eq r (sgK γ * k), ← ey, ← ex, hue_sg, hue_sg]
    exact hy.trans hx.symm
  simp at e








namespace Vertex

def index (h : Hue r) : ℕ := OnePoint.elim h 0 (fun z => z.val + 1)

theorem index_injective : Function.Injective (index r) := by
  intro h h'
  cases h using OnePoint.rec <;> cases h' using OnePoint.rec <;> simp [index]
  exact fun e => ZMod.val_injective _ e

def tri : Set P := {∞, o₀, o₁}

theorem mem_tri : x ∈ tri ↔ x = ∞ ∨ x = o₀ ∨ x = o₁ := by simp [tri]

theorem shade_tri : tri.InjOn (shade r) := by
  intro x hx y hy
  rcases mem_tri.mp hx with rfl|rfl|rfl <;>
    rcases mem_tri.mp hy with rfl|rfl|rfl <;> simp

theorem twist_mem (h : x ∈ tri) : sgQ twist • x ∈ tri := by
  rcases mem_tri.mp h with rfl|rfl|rfl <;> simp [mem_tri]

theorem twist_onto (h : x ∈ tri) :
    ∃ y ∈ tri, sgQ twist • y = x := by
  rcases mem_tri.mp h with rfl|rfl|rfl
  · exact ⟨_, by simp [mem_tri], twist_one⟩
  · exact ⟨_, by simp [mem_tri], twist_infty⟩
  · exact ⟨_, by simp [mem_tri], twist_zero⟩

variable (k : KA)

theorem pick : ∃ x ∈ tri, ∀ y ∈ tri,
    index r (hue r (ig k) x) ≤ index r (hue r (ig k) y) :=
  tri.exists_min_image _ (by simp [tri]) ⟨∞, by simp [mem_tri]⟩

def plus : P := (pick r k).choose

theorem plus_mem : plus r k ∈ tri := (pick r k).choose_spec.1

theorem plus_min (hx : x ∈ tri) :
    index r (hue r (ig k) (plus r k)) ≤ index r (hue r (ig k) x) :=
  (pick r k).choose_spec.2 _ hx

theorem plus_eq (hx : x ∈ tri) (h : ∀ y ∈ tri,
    index r (hue r (ig k) x) ≤ index r (hue r (ig k) y)) :
    plus r k = x :=
  shade_tri r (plus_mem ..) hx ((hue_eq r k _ _).mp
    (index_injective r ((plus_min _ _ hx).antisymm (h _ (plus_mem ..)))))

theorem plus_red (hx : x ∈ tri) (h : Red r (ig k) x) : plus r k = x := by
  apply plus_eq _ _ hx
  intro y _
  rw [h]
  exact Nat.zero_le _

theorem plus_twist : plus r (sgK twist * k) = sgQ twist • plus r k := by
  apply plus_eq _ _ (twist_mem (plus_mem ..))
  intro y hy
  obtain ⟨z,hz,rfl⟩ := twist_onto hy
  rw [hue_sg, hue_sg]
  exact plus_min _ _ hz

theorem plus_shift {u : KA} (h : ig u ∈ gray r) : plus r (k * u) = plus r k := by
  apply plus_eq _ _ (plus_mem ..)
  intro y hy
  rw [map_mul, hue_shift _ h, hue_shift _ h]
  exact plus_min _ _ hy

def minus : P := (sgQ tumble)⁻¹ • plus r (sgK tumble * k)

theorem tumble_minus : sgQ tumble • minus r k = plus r (sgK tumble * k) :=
  smul_inv_smul _ _

theorem minus_red (hx : sgQ tumble • x ∈ tri) (h : Red r (ig k) x) :
    minus r k = x := by
  apply smul_left_cancel (sgQ tumble)
  rw [tumble_minus]
  exact plus_red _ _ hx ((hue_sg _ _ _ _).trans h)

theorem minus_shift {u : KA} (h : ig u ∈ gray r) : minus r (k * u) = minus r k := by
  rw [minus, ← mul_assoc, plus_shift _ _ h, minus]

end Vertex

open Vertex



variable (R : Type*) [Semiring R]
variable {W : Type*} [AddCommGroup W] [Module R W]


def jump (k : KA) : Symb W →ₗ[R] W :=
  Symb.value R (ig k) (minus r k) (plus r k)

theorem jump_apply (k : KA) (s : Symb W) :
    jump r R k s = s (ig k) (minus r k) (plus r k) := rfl

theorem jump_shift (k : KA) {u : KA} (h : ig u ∈ gray r) (s : Symb W) :
    jump r R (k * u) s = jump r R k (ig u • s) := by
  rw [jump_apply, plus_shift _ _ h, minus_shift _ _ h, jump_apply, Sect.shift_apply, map_mul]

theorem jump_blue {k : KA} {s : Symb W} (h : jump r R k s ≠ 0) :
    Blue r (ig k) o₀ ∧ Blue r (ig k) ∞ := by
  constructor <;> intro e <;> apply h <;>
    rw [jump_apply, plus_red _ _ _ e, minus_red _ _ _ e, Paths.self] <;>
    simp [mem_tri]

theorem jump_full (k : KA) (hn : Red r (ig k) oNeg) (hp : Red r (ig k) o₁) (s : Symb W) :
    jump r R k s = s (ig k) oNeg o₁ := by
  rw [jump_apply, plus_red _ _ _ hp, minus_red _ _ _ hn] <;> simp [mem_tri]

theorem symbol_sg {W : Type*} [AddCommGroup W]
    (s : Symb W) (γ : SG) (k : KA) (x y : P) :
    s (ig (sgK γ * k)) (sgQ γ • x) (sgQ γ • y) = s (ig k) x y := by
  rw [map_mul, ← irat_sgQ, Symb.eqv]

theorem jump_expansion (s : Symb W) (k : KA)
    (hx : Red r (ig k) x) (hy : Red r (ig k) y) :
    Totals (fun γ : SG => link (sgQ γ • x) (sgQ γ • y) o₀ ∞ •
          jump r R (sgK γ * k) s)
      ((4 : ℤ) • s (ig k) x y) := by
  rcases eq_or_ne x y with rfl|h
  · simp only [link_left_self, zero_smul, Paths.self, smul_zero]
    exact Totals.zero
  
  let F (γ : SG) := s (ig (sgK γ * k)) (sgQ γ • x) (plus r (sgK γ * k))
  have tw (γ) : F (twist * γ) = F γ := by
    dsimp only [F]
    rw [map_mul sgK, mul_assoc, map_mul sgQ, mul_smul, plus_twist, symbol_sg]
  have at_cusp (z : P) (hz : Red r (ig k) z) (γ) (e : sgQ γ • z = o₁) :
      F γ = s (ig k) x z := by
    have er : Red r (ig (sgK γ * k)) (sgQ γ • z) := (hue_sg ..).trans hz
    dsimp only [F]
    rw [plus_red _ _ _ er, symbol_sg]
    simp [mem_tri, e]
  apply (cancel h (red_apart r hx hy) tw
    (fun γ e => (at_cusp x hx γ e).trans (Paths.self ..)) (at_cusp y hy)).congr
  intro γ
  
  have e : F (tumble * γ) =
      s (ig (sgK γ * k)) (sgQ γ • x) (minus r (sgK γ * k)) := by
    dsimp only [F]
    rw [map_mul sgK, mul_assoc, map_mul sgQ, mul_smul, ← tumble_minus, symbol_sg]
  rw [e, jump_apply]
  dsimp only [F]
  rw [Paths.diff]

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Readout -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]}

def readout (k : KA) (x y : P) : SymH p t →ₗ[ℤ_[p]] Divs p :=
  (Symb.value _ (ig k) x y).comp SymH.val

theorem readout_apply (k : KA) (x y : P) (s : SymH p t) :
    readout k x y s = s.val (ig k) x y := rfl

theorem readout_shift (k u : KA) (x y : P) (s : SymH p t) :
    readout (k * u) x y s = readout k x y (ig u • s) := by
  rw [readout_apply, readout_apply, SymH.val_shift, Sect.shift_apply, map_mul]

def quarter : Divs p →ₗ[ℤ_[p]] Divs p :=
  Ring.inverse (4 : ℤ_[p]) • LinearMap.id

theorem quarter_four (hp : 3 ≤ p.val) (b : Divs p) :
    quarter ((4 : ℤ) • b) = b := by
  have hu : IsUnit (2 : ℤ_[p]) := by
    have h : ¬p.val ∣ 2 := fun d => (not_le_of_gt (show 2 < p.val from hp))
      (Nat.le_of_dvd (by decide) d)
    simpa using (padic_isUnit_natCast p 2).mpr h
  have h4 : IsUnit (4 : ℤ_[p]) := by rw [show (4 : ℤ_[p]) = 2^2 by norm_num]; exact hu.pow _
  change Ring.inverse (4 : ℤ_[p]) • ((4 : ℤ) • b) = b
  rw [← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_ofNat, ← mul_smul,
    Ring.inverse_mul_cancel _ h4, one_smul]

variable (r : Primes)


def jumpN (k : KA) : SymH p t →ₗ[ℤ_[p]] Divs p :=
  quarter.comp ((jump r _ k).comp SymH.val)

theorem jumpN_apply (k : KA) (s : SymH p t) :
    jumpN r k s = quarter (jump r ℤ_[p] k s.val) := rfl

theorem jumpN_shift (k : KA) {u : KA} (h : ig u ∈ gray r) (s : SymH p t) :
    jumpN r (k * u) s = jumpN r k (ig u • s) := by
  rw [jumpN_apply, jumpN_apply, jump_shift _ _ _ h, SymH.val_shift]

theorem jumpN_central {u : KA} (h : u ∈ Subgroup.center KA) (k : KA) (s : SymH p t) :
    jumpN r (u * k) s = jumpN r k s := by
  have z := (ig_mem_center u).mpr h
  rw [← Subgroup.mem_center_iff.mp h k, jumpN_shift _ _ (center_gray _ z), s.centered _ z]

theorem jumpN_blue {k : KA} {s : SymH p t} (h : jumpN r k s ≠ 0) :
    Blue r (ig k) o₀ ∧ Blue r (ig k) ∞ := by
  apply jump_blue r ℤ_[p] (s := s.val)
  intro e
  apply h
  rw [jumpN_apply, e, map_zero]

theorem jumpN_expansion (hp : 3 ≤ p.val) (s : SymH p t)
    (k : KA) {x y : P} (hx : Red r (ig k) x) (hy : Red r (ig k) y) :
    Totals (fun γ : SG => link (sgQ γ • x) (sgQ γ • y) o₀ ∞ •
          jumpN r (sgK γ * k) s)
      (readout k x y s) :=
  ((jump_expansion r ℤ_[p] s.val k hx hy).map quarter).via
    (fun _ => map_zsmul ..) (quarter_four hp _)



variable {B : ℕ} {s : SymH p t} {k l : KA}

def TailSph (B : ℕ) (s : SymH p t) : Prop :=
  ∀ q : Primes, B < q.val → Sph q s

theorem TailSph.stable (hs : TailSph B s)
    (u : KA) (hu : ∀ q : Primes, q.val ≤ B → u q = 1) :
    ig u • s = s := by
  let L : Level := fun q => if q.val ≤ B then ⊥ else ⊤
  have h : Fixed L s := by
    intro q
    dsimp only [L]
    split
    · intro a ha
      rw [Subgroup.mem_bot.mp ha, map_one, one_smul]
    · exact hs q (by omega)
  apply h.eq_ig
  rw [Level.mem_ka]
  intro q
  dsimp only [L]
  split
  · exact Subgroup.mem_bot.mpr (hu _ ‹_›)
  · exact Subgroup.mem_top _

private theorem agree_small
    (e : ∀ q : Primes, q.val ≤ B → evG q (ig k) = evG q (ig l)) :
    ∃ u : KA, (∀ q : Primes, q.val ≤ B → u q = 1) ∧ k = l * u := by
  refine ⟨l⁻¹ * k, fun q hq => ?_, by simp⟩
  have h := e q hq
  rw [evG_ig, evG_ig] at h
  rw [Pi.mul_apply, Pi.inv_apply, kin_injective q h, inv_mul_cancel]

theorem readout_congr (hs : TailSph B s)
    (e : ∀ q : Primes, q.val ≤ B → evG q (ig k) = evG q (ig l)) (x y : P) :
    readout k x y s = readout l x y s := by
  obtain ⟨u, hu, rfl⟩ := agree_small e
  rw [readout_shift, hs.stable u hu]

theorem jumpN_congr (hr : r.val ≤ B) (hs : TailSph B s)
    (e : ∀ q : Primes, q.val ≤ B → evG q (ig k) = evG q (ig l)) :
    jumpN r k s = jumpN r l s := by
  obtain ⟨u, hu, rfl⟩ := agree_small e
  rw [jumpN_shift, hs.stable u hu]
  exact mem_gray_one _ (by rw [evG_ig, hu r hr, map_one])

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Columns -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)


def edge (k : KA) : Chord := ⟨ig k, o₀, ∞⟩

theorem edge_shift (k l : KA) :
    (edge k).shift (ig l) = edge (k * l) := by simp [edge, Chord.shift]



structure Columns (p : Primes) (t : Primes → ℤ_[p]) where
  
  put {U : Level} (hu : TameLevel p U) (Y : Chord) : Divs p →ₗ[ℤ_[p]] SymH p t

  chain {U} (hu : TameLevel p U) (b : Divs p) (g : GA) (x y z : P) :
    put hu ⟨g,x,y⟩ b + put hu ⟨g,y,z⟩ b = put hu ⟨g,x,z⟩ b
  move {U} (hu : TameLevel p U) (Y : Chord) (b : Divs p) (γ : QG) :
    put hu (Y.move γ) b = put hu Y b

  fixed {U} (hu : TameLevel p U) (Y : Chord) (b : Divs p) :
    Fixed U (put hu Y b)
  normal {U} (hu : TameLevel p U) (Y : Chord) (b : Divs p) {a : GA} (ha : a ∈ gray p)
      (norm : a ∈ Subgroup.normalizer (U.ga : Set GA)) :
    a • put hu Y b = put hu (Y.shift a⁻¹) b

  trace_left {U V} (hu : TameLevel p U) (hv : TameLevel p V) (le : V ≤ U)
      {ι : Type} [Fintype ι] {a : ι → GA} (r : Reps U.ga V.ga a)
      (Y : Chord) (b : Divs p) :
    ∑ i, a i • put hv Y b = put hu Y b

  trace_right {U V} (hu : TameLevel p U) (hv : TameLevel p V) (le : V ≤ U)
      {ι : Type} [Fintype ι] {a : ι → GA} (r : Reps U.ga V.ga a)
      (Y : Chord) (b : Divs p) :
    ∑ i, put hv (Y.shift (a i)) b = put hu Y b

  
  expansion {U} (hu : TameLevel p U)
      {ι : Type} [Fintype ι] {k : ι → KA} (r : Reps Set.univ U.ka k)
      {s : SymH p t} (hs : Fixed U s) :
    ∑ i, put hu (edge (k i)) (jumpN p (k i) s) = s

variable {p : Primes} {t : Primes → ℤ_[p]} {U : Level}

theorem tame_gray (hu : TameLevel p U) : U.ga ≤ gray p :=
  (Level.ga_mono hu.neat).trans (neat_gray p)

theorem Columns.shift (C : Columns p t) (hu : TameLevel p U)
    (Y : Chord) (b : Divs p) {a : GA} (ha : a ∈ U.ga) :
    C.put hu (Y.shift a) b = C.put hu Y b := by
  have h := U.ga.inv_mem ha
  simpa only [inv_inv, (C.fixed hu Y b).eq h] using
    (C.normal hu Y b (tame_gray hu h) (Subgroup.le_normalizer h)).symm

theorem compact_reps (hu : U.Good) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → KA), Reps Set.univ U.ka k :=
  exists_reps isCompact_univ hu.isOpen_ka



private theorem jump_congr (hu : TameLevel p U) {s : SymH p t} (hs : Fixed U s)
    {k l : KA} (e : k⁻¹ * l ∈ U.ka) :
    jumpN p k s = jumpN p l s := by
  have g : ig (k⁻¹ * l) ∈ U.ga := ⟨_,e,rfl⟩
  simpa only [hs.eq g, mul_inv_cancel_left] using (jumpN_shift p k (tame_gray hu g) s).symm

theorem reconstruct_red (hp : 3 ≤ p.val) (hu : TameLevel p U)
    {ι : Type} [Fintype ι] {k : ι → KA} (r : Reps Set.univ U.ka k)
    {s : SymH p t} (hs : Fixed U s)
    (X : Chord) (hr : X.inside ({∞} : Set (Hue p))) :
    ∑ i, kernel U X (edge (k i)) • jumpN p (k i) s = s.val X.g X.x X.y := by
  obtain ⟨δ,l,x,y,rfl⟩ := X.reduce
  rw [Chord.inside_move] at hr
  simp only [kernel_move_left]
  simp only [Chord.move, Symb.eqv]
  have h := Totals.sum fun i =>
    (totals_sg U l (k i) x y o₀ ∞).map (LinearMap.toSpanSingleton ℤ _ (jumpN p (k i) s))
  simp only [LinearMap.toSpanSingleton_apply] at h
  refine h.match_of (jumpN_expansion p hp s l hr.1 hr.2) ?_
  intro γ
  obtain ⟨i,hi⟩ := r.cover (sgK γ * l) trivial
  rw [Fintype.sum_eq_single i, tick_of hi, one_mul, jump_congr hu hs hi]
  intro j ne
  have hj : (k j)⁻¹ * (sgK γ * l) ∉ U.ka := fun hj => ne (r.unique j i <|
    QuotientGroup.eq.mp ((QuotientGroup.eq.mpr hj).trans (QuotientGroup.eq.mpr hi).symm))
  simp [hj]

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Fork -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)


structure Fork (p q : Primes) (U V : Level) : Prop where
  ne : q ≠ p
  hu : TameLevel p U
  hv : TameLevel p V
  top : U q = ⊤
  bottom : V q = flag q 1
  away {l} : l ≠ q → V l = U l

variable {p q : Primes} {t : Primes → ℤ_[p]} {U V : Level}

theorem Fork.le (r : Fork p q U V) : V ≤ U := by
  intro l
  rcases eq_or_ne l q with rfl|n
  · rw [r.top]; exact le_top
  exact (r.away n).le

theorem fork_at_top (ne : q ≠ p) (hu : TameLevel p U) (u : U q = ⊤) :
    Fork p q U (U.set q (flag q 1)) := by
  refine ⟨ne, hu, ⟨hu.good.set (isOpen_flag q 1), hu.central.set ?_,
    le_trans (Level.set_le (by rw [u]; exact le_top)) hu.neat⟩,
    u, Level.set_self .., fun n => Level.set_ne _ _ _ n⟩
  intro x hx
  obtain ⟨z,rfl⟩ := (GL2.mem_center _).mp hx
  exact scalar_mem_flag ..

theorem fork_at_bottom (ne : q ≠ p) (hv : TameLevel p V) (v : V q = flag q 1) :
    Fork p q (V.set q ⊤) V := by
  have le : V ≤ V.set q ⊤ := Level.le_set le_top
  refine ⟨ne, ⟨hv.good.mono le, hv.central.mono le, ?_⟩,
    hv, Level.set_self .., v, fun n => (Level.set_ne _ _ _ n).symm⟩
  intro l
  rcases eq_or_ne l q with rfl|n
  · rw [Level.neat_ne ne]
    exact le_top
  rw [Level.set_ne _ _ _ n]
  exact hv.neat l

theorem Fork.reps (r : Fork p q U V) :
    Reps U.ga V.ga (fun i => hereK q (Hecke.neighbor q i)) := by
  simp only [← ig_single]
  apply Reps.ig_map
  have s := Hecke.neighbor_reps q
  constructor
  · intro i
    change _ ∈ U.ka
    simp [r.top]
  · intro x hx
    obtain ⟨i,hi⟩ := s.cover (x q) trivial
    use i
    rw [Level.mem_ka]
    intro l
    rcases eq_or_ne l q with rfl|n
    · simpa [r.bottom]
    · simpa [n, r.away n] using (U.mem_ka x).mp hx l
  · intro i j e
    rw [← map_inv, ← map_mul, Level.single_mem_ka, r.bottom] at e
    exact s.unique i j e

theorem W_normalizes {n : ℕ} (h : V q = flag q n) :
    Wq q n ∈ Subgroup.normalizer (V.ga : Set GA) := by
  have m : ∀ x ∈ V.ga, (Wq q n)⁻¹ * x * Wq q n ∈ V.ga := by
    intro x hx
    rw [Level.mem_ga_iff] at hx ⊢
    intro l
    rcases eq_or_ne l q with rfl|ne
    · simp only [map_mul, map_inv, Wq, evG_hereG, h]
      have hl := hx l
      rw [h] at hl
      obtain ⟨k,hk,e⟩ := hl
      obtain ⟨k',hk',e'⟩ := Hecke.conjugate_w_exists _ _ _ hk
      exact ⟨k',hk',by rw [mul_assoc, ← e, e', inv_mul_cancel_left]⟩
    · simpa [Wq, ne] using hx l
  rw [Subgroup.mem_normalizer_iff'']
  refine fun x => ⟨m x, fun e => ?_⟩
  have w := m _ e
  let g := Wq q n
  rw [show (Wq q n)⁻¹ * _ * Wq q n = (g * g)⁻¹ * (x * (g * g)) by dsimp [g]; group,
    Subgroup.mem_center_iff.mp (Wq_sq_center ..) x, inv_mul_cancel_left] at w
  exact w



def slide (g : GA) : Module.End ℤ_[p] (SymH p t) :=
  DistribSMul.toLinearMap _ _ g

def trL (q : Primes) : Module.End ℤ_[p] (SymH p t) := LowerL q 1 ℤ_[p]
def trR (q : Primes) : Module.End ℤ_[p] (SymH p t) :=
  (trL q).comp (slide (Wq q 1))

def both (q : Primes) : SymH p t →ₗ[ℤ_[p]] SymH p t × SymH p t :=
  (trL q).prod (trR q)

def trSum {ι : Type} [Fintype ι] (g : ι → GA) : Module.End ℤ_[p] (SymH p t) :=
  ∑ i, slide (g i)

theorem trSum_apply {ι : Type} [Fintype ι] (g : ι → GA) (x : SymH p t) :
    trSum g x = ∑ i, g i • x := LinearMap.sum_apply ..

theorem trL_apply (x : SymH p t) : trL q x = Lower q 1 x := rfl

theorem trR_apply (x : SymH p t) : trR q x = trL q (Wq q 1 • x) := rfl

theorem both_apply (x : SymH p t) : both q x = (trL q x, trR q x) := rfl

theorem trR_sph {x : SymH p t} (h : Sph q x) : trR q x = Hec q x :=
  h.lower_one_W

namespace Fork

variable {x : SymH p t}

theorem fixed_trL (r : Fork p q U V) (hx : Fixed V x) : Fixed U (trL q x) := by
  rw [trL_apply, Lower_one, fixed_iff]
  exact fun _ ha => r.reps.fixed_trace (fixed_iff.mp hx) ha

theorem fixed_trR (r : Fork p q U V) (hx : Fixed V x) : Fixed U (trR q x) :=
  r.fixed_trL (hx.W r.bottom)

theorem new_iff (r : Fork p q U V) (hx : Fixed V x) : New q 1 x ↔ both q x = 0 := by
  rw [both_apply, Prod.mk_eq_zero]
  exact ⟨fun n => ⟨n.left,n.right⟩, fun e => ⟨(hx q).mono r.bottom.ge,e.1,e.2⟩⟩

end Fork


def layer (U : Level) (m : ℕ) : Submodule ℤ_[p] (SymH p t) :=
  fixedKilled (SymH p t) ℤ_[p] U (p.val ^ m)

theorem mem_layer {m : ℕ} {x : SymH p t} :
    x ∈ layer U m ↔ Fixed U x ∧ (p.val ^ m : ℕ) • x = 0 := Iff.rfl

abbrev Functional (p : Primes) (t : Primes → ℤ_[p]) := SymH p t →ₗ[ℤ_[p]] Divs p

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Mirror -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
open Filter

namespace Columns

variable {p : Primes} {t : Primes → ℤ_[p]} (C : Columns p t)
    {U V : Level}

theorem at_coin (hu : TameLevel p U) (m : ℕ) (Y : Chord) :
    C.put hu Y (Divs.coin p m) ∈ layer U m :=
  mem_layer.mpr ⟨C.fixed _ _ _, by
    rw [← map_nsmul, ← Divs.coins_one, Divs.torsion_coins, map_zero]⟩

def mirror (hu : TameLevel p U) (m : ℕ) :
    Functional p t →ₗ[ℤ_[p]] Symb (Divs p) where
  toFun f := Symb.of
    (fun g x y => f (C.put hu ⟨g,x,y⟩ (Divs.coin p m)))
    (by intros; rw [← map_add, C.chain])
    (fun γ g x y => congrArg _ (C.move hu ⟨g,x,y⟩ _ γ))
    (by
      filter_upwards [hu.good.isOpen_ga.mem_nhds U.ga.one_mem] with a ha
      exact fun g x y => congrArg _ (C.shift hu ⟨g,x,y⟩ _ ha))
  map_add' _ _ := Symb.ext fun _ _ _ => rfl
  map_smul' _ _ := Symb.ext fun _ _ _ => rfl

variable (hu : TameLevel p U) (m : ℕ)

theorem mirror_apply (f : Functional p t) (g : GA) (x y : P) :
    C.mirror hu m f g x y = f (C.put hu ⟨g,x,y⟩ (Divs.coin p m)) := rfl

theorem mirror_eq (f k : Functional p t) :
    C.mirror hu m f = C.mirror hu m k ↔ ∀ x ∈ layer U m, f x = k x := by
  constructor
  · intro e x hx
    obtain ⟨ι,_,a,r⟩ := compact_reps hu.good
    rw [← C.expansion hu r (mem_layer.mp hx).1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b,hb⟩ := Divs.exists_coins p m (jumpN p (a i) x)
      (by rw [← map_nsmul, (mem_layer.mp hx).2, map_zero])
    simp only [← hb, Divs.coins_eq, map_nsmul, edge, ← C.mirror_apply, e]
  · intro e
    exact Symb.ext fun _ _ _ => e _ (C.at_coin hu m _)

theorem mirror_zero (f : Functional p t) :
    C.mirror hu m f = 0 ↔ ∀ x ∈ layer U m, f x = 0 := by
  simpa only [map_zero, LinearMap.zero_apply] using C.mirror_eq hu m f 0

theorem mirror_torsion (f : Functional p t) :
    (p.val ^ m : ℕ) • C.mirror hu m f = 0 := by
  rw [← map_nsmul, mirror_zero]
  intro x hx
  change (p.val ^ m : ℕ) • f x = 0
  rw [← map_nsmul, (mem_layer.mp hx).2, map_zero]

theorem mirror_fixed (f : Functional p t) : Fixed U (C.mirror hu m f) :=
  fixed_iff.mpr fun _ ha => Symb.ext fun g x y =>
    congrArg f (C.shift hu ⟨g,x,y⟩ _ ha)

theorem mirror_shift (f : Functional p t)
    {a : GA} (ha : a ∈ gray p) (norm : a ∈ Subgroup.normalizer (U.ga : Set GA)) :
    a • C.mirror hu m f = C.mirror hu m (f.comp (slide a⁻¹)) := by
  refine Symb.ext fun g x y => ?_
  have e := C.normal hu ⟨g,x,y⟩ (Divs.coin p m)
    ((gray p).inv_mem ha) (Subgroup.inv_mem _ norm)
  rw [inv_inv] at e
  exact congrArg f e.symm

theorem mirror_centered (f : Functional p t) : Centered (C.mirror hu m f) := by
  intro a ha
  rw [C.mirror_shift hu m f (center_gray p ha) (Subgroup.center_le_normalizer _ ha), mirror_eq]
  exact fun x _ => congrArg f (x.centered _ (Subgroup.inv_mem _ ha))

theorem mirror_trSum (hv : TameLevel p V) (le : V ≤ U)
    {ι : Type} [Fintype ι] {g : ι → GA} (r : Reps U.ga V.ga g)
    (f : Functional p t) :
    C.mirror hv m (f.comp (trSum g)) = C.mirror hu m f := by
  refine Symb.ext fun a x y => ?_
  rw [mirror_apply, LinearMap.comp_apply, trSum_apply,
    C.trace_left hu hv le r, mirror_apply]

section

variable {q : Primes} (r : Fork p q U V)

theorem mirror_trL (f : Functional p t) :
    C.mirror r.hv m (f.comp (trL q)) = C.mirror r.hu m f := by
  have e : trL (p := p) (t := t) q = trSum (fun i => hereK q (Hecke.neighbor q i)) :=
    LinearMap.ext fun x => by rw [trL_apply, Lower_one, trSum_apply]
  rw [e, C.mirror_trSum r.hu m r.hv r.le r.reps]

theorem mirror_trR (f : Functional p t) :
    C.mirror r.hv m (f.comp (trR q)) = Wq q 1 • C.mirror r.hu m f := by
  have h : Wq q 1 ∈ gray p := mem_gray_one p (by simp [Wq, r.ne.symm])
  rw [← C.mirror_trL m r f,
    C.mirror_shift _ _ _ h (W_normalizes r.bottom), mirror_eq]
  intro x _
  have e : Wq q 1 • x = (Wq q 1)⁻¹ • x := by
    rw [eq_inv_smul_iff, ← mul_smul, x.centered _ (Wq_sq_center ..)]
  exact congrArg (f.comp (trL q)) e

theorem lower_mirror (f : Functional p t) :
    Lower q 1 (C.mirror r.hv m f) = C.mirror r.hu m f := by
  refine Symb.ext fun g x y => ?_
  rw [Lower_one, mirror_apply, ← C.trace_right r.hu r.hv r.le r.reps,
    map_sum, ← Symb.value_apply (R := ℤ_[p]), map_sum]
  rfl


theorem mirror_hec (f : Functional p t) :
    Hec q (C.mirror r.hu m f) = C.mirror r.hu m (f.comp (HecL q ℤ_[p])) := by
  rw [← ((C.mirror_fixed r.hu m f).sph r.top).lower_one_W,
    ← C.mirror_trR m r, C.lower_mirror m r, mirror_eq]
  intro x hx
  exact congrArg f (trR_sph ((mem_layer.mp hx).1.sph r.top))

theorem mirror_deviation (n : ℕ) (f : Functional p t) :
    (deviation p t q ^ n) (C.mirror r.hu m f) =
    C.mirror r.hu m (f.comp (deviation p t q ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp, ih, deviation_apply,
      C.mirror_hec m r, ← map_smul, ← map_sub]
    rw [mirror_eq, pow_succ]
    intro x _
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      HecL_apply, mul_apply_eq_comp, deviation_apply, map_sub, map_smul]

end

theorem mirror_localized [Width] (f : Functional p t) :
    Localized p t (C.mirror hu m f) := by
  let S := (layer U m : Submodule ℤ_[p] (SymH p t)).carrier
  have fin : S.Finite := SymH.finite p t hu.good m
  have hl : ∀ᶠ q in cofinite, ∀ x ∈ S, nilAt p t q x :=
    fin.eventually_all.mpr fun x _ => x.localized
  filter_upwards [hl, hu.good.eventually_top, eventually_cofinite_ne p] with q hq top ne
  have h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, (deviation p t q ^ n) x = 0 :=
    fin.eventually_all.mpr fun x hx => (hq x hx).eventually
  obtain ⟨n,hn⟩ := h.exists
  use n
  rw [C.mirror_deviation m (fork_at_top ne hu top), mirror_zero]
  intro x hx
  rw [LinearMap.comp_apply, hn x hx, map_zero]

end Columns

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Dual -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]}

private theorem onto {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
    (D : (H →ₗ[ℤ_[p]] Divs p) →ₗ[ℤ_[p]] H)
    {S : Set H} (fin : S.Finite) (mem : ∀ f, D f ∈ S)
    (inj : ∀ f g, D f = D g → ∀ x ∈ S, f x = g x)
    {x} (hx : x ∈ S) : ∃ f, D f = x := by
  

  choose G e using fun y : S => Divs.extend p D (LinearMap.applyₗ y.val)
    (fun f hf => inj f 0 (by rw [map_zero, hf]) _ y.property)
  change ∀ y f, G y (D f) = f y at e
  have h : Function.Injective (fun y => (⟨D (G y), mem _⟩ : S)) := by
    intro y z r
    refine Subtype.ext (sub_eq_zero.mp (Divs.cogenerates p _ ?_))
    intro f
    rw [map_sub, sub_eq_zero, ← e, ← e]
    exact inj _ _ (congrArg Subtype.val r) _ (mem f)
  have := fin.fintype
  obtain ⟨y,r⟩ := Finite.surjective_of_injective h ⟨x,hx⟩
  exact ⟨_, congrArg Subtype.val r⟩

namespace Columns

variable [Width] (C : Columns p t) {U V : Level} (hu : TameLevel p U) (m : ℕ)

def dual : Functional p t →ₗ[ℤ_[p]] SymH p t where
  toFun f := SymH.of _ (C.mirror_centered hu m f) (C.mirror_localized hu m f)
  map_add' _ _ := SymH.ext (by simp)
  map_smul' _ _ := SymH.ext (by simp)

theorem val_dual (f) : SymH.val (C.dual hu m f) = C.mirror hu m f :=
  SymH.val_of _ (C.mirror_centered hu m f) (C.mirror_localized hu m f)

theorem dual_eq (f k) :
    C.dual hu m f = C.dual hu m k ↔ ∀ x ∈ layer U m, f x = k x := by
  rw [← SymH.val_injective.eq_iff, val_dual, val_dual, mirror_eq]

theorem dual_zero (f) :
    C.dual hu m f = 0 ↔ ∀ x ∈ layer U m, f x = 0 := by
  simpa only [map_zero, LinearMap.zero_apply] using C.dual_eq hu m f 0

theorem fixed_dual (f) : Fixed U (C.dual hu m f) := by
  rw [← SymH.fixed_val, val_dual]
  exact C.mirror_fixed hu m f

theorem torsion_dual (f) : (p.val ^ m : ℕ) • C.dual hu m f = 0 := by
  apply SymH.ext
  rw [map_nsmul, val_dual, map_zero, mirror_torsion]

theorem dual_onto {x : SymH p t} (hx : x ∈ layer U m) :
    ∃ f, C.dual hu m f = x :=
  onto (C.dual hu m) (SymH.finite p t hu.good m)
    (fun f => ⟨C.fixed_dual hu m f, C.torsion_dual hu m f⟩)
    (fun _ _ => (C.dual_eq ..).mp) hx

theorem dual_trSum (hv : TameLevel p V) (le : V ≤ U)
    {ι : Type} [Fintype ι] {g : ι → GA} (r : Reps U.ga V.ga g)
    (f) :
    C.dual hv m (f.comp (trSum g)) = C.dual hu m f :=
  SymH.ext (by rw [val_dual, val_dual, C.mirror_trSum hu m hv le r])

variable {q : Primes}

theorem dual_equation (r : Fork p q U V) (f g h) :
    C.dual r.hv m f = C.dual r.hu m g + Wq q 1 • C.dual r.hu m h ↔
    ∀ z ∈ layer V m, f z = g (trL q z) + h (trR q z) := by
  rw [← SymH.val_injective.eq_iff, val_dual, map_add, val_dual, SymH.val_shift, val_dual,
    ← C.mirror_trR m r, ← C.mirror_trL m r, ← map_add, mirror_eq]
  rfl

omit [Width] in
theorem split_test (w : SymH p t × SymH p t →ₗ[ℤ_[p]] Divs p) :
    ∃ g h : Functional p t, ∀ x y, w (x,y) = g x + h y := by
  refine ⟨w.comp (LinearMap.inl ..), w.comp (LinearMap.inr ..), fun x y => ?_⟩
  change _ = w (x,0) + w (0,y)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

include C


theorem pair_onto [Ihara] (d : Diagnostic p t) (r : Fork p q U V)
    {x y : SymH p t} (hx : x ∈ layer U m) (hy : y ∈ layer U m) :
    ∃ z ∈ layer V m, both q z = (x,y) := by
  change (x,y) ∈ (layer V m).map (both q)
  apply Divs.mem p
  intro w hw
  obtain ⟨g,h,e⟩ := split_test w
  have eqn := (C.dual_equation m r 0 g h).mpr (by
    intro z hz
    rw [← e]
    exact (hw _ ⟨z,hz,rfl⟩).symm)
  rw [map_zero] at eqn
  obtain ⟨hg,hh⟩ := SymH.ihara d q
    ((C.fixed_dual r.hu m g).sph r.top)
    ((C.fixed_dual r.hu m h).sph r.top)
    eqn.symm
  rw [e, (C.dual_zero ..).mp hg _ hx, (C.dual_zero ..).mp hh _ hy, zero_add]

end Columns

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Reynolds -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)



section

variable {G : Type} [Group G] {U V : Subgroup G}
    {ι κ : Type} {g : ι → G} {k : κ → G}

theorem compose_reps (le : V ≤ U) (r : Reps U V g) (s : Reps Set.univ U k) :
    Reps Set.univ V (fun ij : ι × κ => k ij.2 * g ij.1) where
  mem _ := trivial
  cover x hx := by
    obtain ⟨j,hj⟩ := s.cover x hx
    obtain ⟨i,hi⟩ := r.cover _ hj
    exact ⟨(i,j), by rwa [mul_inv_rev, mul_assoc]⟩
  unique := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ e
    change (k j * g i)⁻¹ * (k j' * g i') ∈ V at e
    have h := le e
    rw [mul_inv_rev, ← mul_assoc, U.mul_mem_cancel_right (r.mem i'),
      mul_assoc, U.mul_mem_cancel_left (U.inv_mem (r.mem i))] at h
    cases s.unique _ _ h
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at e
    cases r.unique _ _ e
    rfl

theorem inverse_reps (r : Reps U V g) (norm : U ≤ Subgroup.normalizer (V : Set G)) :
    Reps U V (fun i => (g i)⁻¹) where
  mem i := U.inv_mem (r.mem i)
  cover x hx := by
    obtain ⟨i,hi⟩ := r.cover x⁻¹ (U.inv_mem hx)
    use i
    rwa [inv_inv, Subgroup.mem_normalizer_iff'.mp (norm hx), ← V.inv_mem_iff, mul_inv_rev]
  unique i j e := by
    rw [inv_inv, Subgroup.mem_normalizer_iff'.mp (norm (U.inv_mem (r.mem j)))] at e
    exact (r.unique j i e).symm

theorem right_reps (r : Reps U V g) (norm : U ≤ Subgroup.normalizer (V : Set G))
    {a : G} (ha : a ∈ U) : Reps U V (fun i => g i * a) := by
  simpa using inverse_reps ((inverse_reps r norm).left (U.inv_mem ha)) norm

end

variable {U V : Level}

theorem normalizes_ka (n : U.Normalizes V) :
    U.ka ≤ Subgroup.normalizer (V.ka : Set KA) := by
  intro a ha
  rw [Level.mem_ka] at ha
  rw [Subgroup.mem_normalizer_iff]
  intro x
  rw [Level.mem_ka, Level.mem_ka]
  exact forall_congr' fun q => Subgroup.mem_normalizer_iff.mp (n q (ha q)) _

theorem normalizes_ga (n : U.Normalizes V) :
    U.ga ≤ Subgroup.normalizer (V.ga : Set GA) :=
  (Subgroup.map_mono (normalizes_ka n)).trans (Subgroup.le_normalizer_map ig)



namespace Columns

variable {p : Primes} {t : Primes → ℤ_[p]}
  (C : Columns p t)

include C

theorem divisible (hu : TameLevel p U) (m : ℕ)
    {s : SymH p t} (hs : Fixed U s) :
    ∃ y, Fixed U y ∧ (p.val ^ m : ℕ) • y = s := by
  obtain ⟨κ,_,k,r⟩ := compact_reps hu.good
  have ne : ((p.val ^ m : ℕ) : ℤ_[p]) ≠ 0 := by simp [p.property.ne_zero]
  choose b hb using fun j => Divs.divisible p _ ne (jumpN p (k j) s)
  refine ⟨∑ j, C.put hu (edge (k j)) (b j), Fixed.fintype_sum (fun _ => C.fixed _ _ _), ?_⟩
  simp only [← Nat.cast_smul_eq_nsmul ℤ_[p], Finset.smul_sum, ← map_smul, hb]
  exact C.expansion hu r hs

variable {ι : Type} [Fintype ι] {g : ι → KA}



theorem reynolds_inv (hu : TameLevel p U) (hv : TameLevel p V)
    (le : V ≤ U) (norm : U.Normalizes V) (r : Reps U.ka V.ka g) :
    ∃ e : Module.End ℤ_[p] (SymH p t),
      (∀ x, Fixed V (e x)) ∧
      ∀ x, Fixed V x → ∑ i, (ig (g i))⁻¹ • e (ig (g i) • x) = x := by
  obtain ⟨κ,_,k,s⟩ := compact_reps hu.good
  refine ⟨∑ j, (C.put hv (edge (k j))).comp (jumpN p (k j)), fun x => ?_, fun x hx => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact Fixed.fintype_sum (fun _ => C.fixed _ _ _)
  refine Eq.trans ?_ (C.expansion hv (compose_reps (Level.ka_mono le) r s) hx)
  rw [Fintype.sum_prod_type]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : ig (g i) ∈ U.ga := ⟨_, r.mem i, rfl⟩
  have hi' := U.ga.inv_mem hi
  rw [C.normal hv _ _ (tame_gray hu hi') (normalizes_ga norm hi'),
      inv_inv, edge_shift, jumpN_shift _ _ (tame_gray hu hi)]

theorem reynolds (hu : TameLevel p U) (hv : TameLevel p V)
    (le : V ≤ U) (norm : U.Normalizes V) (r : Reps U.ka V.ka g) :
    ∃ e : Module.End ℤ_[p] (SymH p t),
      (∀ x, Fixed V (e x)) ∧
      ∀ x, Fixed V x → ∑ i, ig (g i) • e ((ig (g i))⁻¹ • x) = x := by
  simpa only [map_inv, inv_inv] using
    C.reynolds_inv hu hv le norm (inverse_reps r (normalizes_ka norm))


theorem lift_trace (hu : TameLevel p U) (hv : TameLevel p V)
    (le : V ≤ U) (r : Reps U.ka V.ka g)
    (m : ℕ) {x : SymH p t} (hx : Fixed U x) (ex : (p.val ^ m : ℕ) • x = 0) :
    ∃ y, Fixed V y ∧ (p.val ^ m : ℕ) • y = 0 ∧ ∑ i, ig (g i) • y = x := by
  obtain ⟨κ,_,k,s⟩ := compact_reps hu.good
  refine ⟨∑ j, C.put hv (edge (k j)) (jumpN p (k j) x),
    Fixed.fintype_sum (fun _ => C.fixed _ _ _), ?_, ?_⟩
  · simp only [Finset.smul_sum, ← map_nsmul, ex, map_zero, Finset.sum_const_zero]
  · simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [C.trace_left hu hv le r.ig_map]
    exact C.expansion hu s hx

end Columns

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.CofreeLaws -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {p q : Primes} {t : Primes → ℤ_[p]} {U V : Level}


def old (q : Primes) (s : SymH p t) : Prop :=
  ∃ x y : SymH p t, Sph q x ∧ Sph q y ∧ s = x + Wq q 1 • y

variable [Ihara]

private theorem transfer_fix (d : Diagnostic p t) (r : Fork p q U V)
    {x y : SymH p t} (hx : Sph q x) (hy : Sph q y)
    (e : Fixed V (x + Wq q 1 • y)) (l : Primes) (k : Kq l) (hk : k ∈ U l) :
    hereK l k • x = x ∧ hereK l k • y = y := by
  rcases eq_or_ne l q with rfl|ne
  · exact ⟨hx.eq k,hy.eq k⟩
  have c : Commute (hereK l k) (Wq q 1) := by
    rw [← hereG_kin]
    exact commute_hereG_ne ne ..
  have a : evG q (hereK l k) = 1 := by simp [ne.symm]
  rw [← sub_eq_zero, ← sub_eq_zero (a := _ • y)]
  apply SymH.ihara d q ((hx.shift_of_one a).sub hx) ((hy.shift_of_one a).sub hy)
  rw [smul_sub, sub_add_sub_comm, sub_eq_zero, ← mul_smul, ← c.eq, mul_smul, ← smul_add]
  exact e l k (by rwa [r.away ne])

theorem transfer_layer (d : Diagnostic p t) (r : Fork p q U V)
    {x y : SymH p t} (hx : Sph q x) (hy : Sph q y)
    {m : ℕ} (h : x + Wq q 1 • y ∈ layer V m) :
    x ∈ layer U m ∧ y ∈ layer U m := by
  obtain ⟨e,w⟩ := mem_layer.mp h
  rw [smul_add, smul_comm _ (Wq q 1)] at w
  obtain ⟨a,b⟩ := SymH.ihara d q (hx.smul _) (hy.smul _) w
  exact ⟨mem_layer.mpr ⟨fun l k hk => (transfer_fix d r hx hy e l k hk).1, a⟩,
    mem_layer.mpr ⟨fun l k hk => (transfer_fix d r hx hy e l k hk).2, b⟩⟩

namespace Columns

variable [Width] (C : Columns p t)

theorem dual_old (d : Diagnostic p t) (r : Fork p q U V) (m : ℕ) (f) :
    old q (C.dual r.hv m f) ↔ ∀ z ∈ layer V m, New q 1 z → f z = 0 := by
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    have hh : x + Wq q 1 • y ∈ layer V m := by
      rw [← e, mem_layer]
      exact ⟨C.fixed_dual _ _ _, C.torsion_dual ..⟩
    obtain ⟨hx',hy'⟩ := transfer_layer d r hx hy hh
    obtain ⟨g,rfl⟩ := C.dual_onto r.hu m hx'
    obtain ⟨h,rfl⟩ := C.dual_onto r.hu m hy'
    intro z hz n
    rw [(C.dual_equation m r f g h).mp e z hz, trR_apply, trL_apply, trL_apply,
      n.left, n.right, map_zero, map_zero, zero_add]
  · intro hf
    obtain ⟨w,hw⟩ := Divs.extend p ((both q).domRestrict (layer V m))
      (f.domRestrict _) (fun z e => hf z.val z.property
        ((r.new_iff (mem_layer.mp z.property).1).mpr e))
    obtain ⟨g,h,e⟩ := split_test w
    refine ⟨_,_, (C.fixed_dual r.hu m g).sph r.top, (C.fixed_dual r.hu m h).sph r.top,
      (C.dual_equation m r f g h).mpr ?_⟩
    intro z hz
    rw [← e]
    exact (hw ⟨z,hz⟩).symm

include C

theorem lift_new (d : Diagnostic p t) (ne : q ≠ p)
    (hu : TameLevel p U) (hv : TameLevel p V) (le : V ≤ U)
    (u : U q = flag q 1) (v : V q = flag q 1)
    {ι : Type} [Fintype ι] {g : ι → GA} (r : Reps U.ga V.ga g)
    (m : ℕ) {x : SymH p t} (hx : x ∈ layer U m) (n : New q 1 x) :
    ∃ y ∈ layer V m, New q 1 y ∧ trSum g y = x := by
  have : x ∈ (layer V m ⊓ newSpace ℤ_[p] (SymH p t) q 1).map (trSum g) := by
    apply Divs.mem p
    intro f hf
    have h := (C.dual_old d (fork_at_bottom ne hv v) m (f.comp (trSum g))).mpr
      (fun z hz nz => hf _ ⟨z,⟨hz,nz⟩,rfl⟩)
    rw [C.dual_trSum hu m hv le r] at h
    exact (C.dual_old d (fork_at_bottom ne hu u) m f).mp h x hx n
  obtain ⟨y,⟨hy,ny⟩,e⟩ := this
  exact ⟨y,hy,ny,e⟩

theorem divisible_new (d : Diagnostic p t) (r : Fork p q U V) (m : ℕ)
    {x : SymH p t} (hx : Fixed V x) (n : New q 1 x) :
    ∃ y, Fixed V y ∧ New q 1 y ∧ (p.val ^ m : ℕ) • y = x := by
  obtain ⟨y,hy,e⟩ := C.divisible r.hv m hx
  have hL : trL q y ∈ layer U m := mem_layer.mpr
    ⟨r.fixed_trL hy, by rw [← map_nsmul, e]; exact n.left⟩
  have hR : trR q y ∈ layer U m := mem_layer.mpr
    ⟨r.fixed_trR hy, by rw [← map_nsmul, e]; exact n.right⟩
  obtain ⟨z,hz,ez⟩ := C.pair_onto m d r hL hR
  obtain ⟨fz,bz⟩ := mem_layer.mp hz
  refine ⟨y-z, hy.sub fz, (r.new_iff (hy.sub fz)).mpr ?_,
    by rw [smul_sub, e, bz, sub_zero]⟩
  rw [map_sub, ez, both_apply, sub_self]

theorem cofree_laws (d : Diagnostic p t) : CofreeLaws p t where
  divisible hu m _ := C.divisible hu m
  reynolds hu hv le norm _ _ _ r := C.reynolds hu hv le norm r
  trace_pair ne _ hu u m _ _ hx hy ex ey := by
    obtain ⟨z,hz,e⟩ := C.pair_onto m d (fork_at_top ne hu u)
      (mem_layer.mpr ⟨hx,ex⟩) (mem_layer.mpr ⟨hy,ey⟩)
    rw [mem_layer] at hz
    rw [both_apply, Prod.mk.injEq] at e
    exact ⟨z,hz.1,hz.2,e⟩
  divisible_new ne _ hv v m _ hx n := C.divisible_new d (fork_at_bottom ne hv v) m hx n
  trace_new ne _ _ hu hv le _ u v _ _ _ r m _ hx n ex := by
    obtain ⟨y,hy,ny,e⟩ := C.lift_new d ne hu hv le u v r.ig_map m (mem_layer.mpr ⟨hx,ex⟩) n
    rw [trSum_apply] at e
    rw [mem_layer] at hy
    exact ⟨y,hy.1,ny,hy.2,e⟩

end Columns

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Palette -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


open scoped OnePoint


structure Palette (ok : GA → P → Prop) : Prop where
  exists_ok : ∀ g, ∃ x, ok g x
  rat : ∀ γ g x, ok (irat γ * g) (γ • x) ↔ ok g x
  smooth : ∀ᶠ u in 𝓝 1, ∀ g x, ok (g * u) x ↔ ok g x


structure Visible (ok : GA → P → Prop)
    {W : Type*} [AddCommGroup W] (f : GA → P → P → W) : Prop where
  chain : ∀ g x y z, ok g x → ok g y → ok g z → f g x y + f g y z = f g x z
  rat : ∀ γ g x y, ok g x → ok g y → f (irat γ * g) (γ • x) (γ • y) = f g x y
  smooth : ∀ᶠ u in 𝓝 1, ∀ g x y, ok g x → ok g y → f (g * u) x y = f g x y
  bound : ∃ B : ℕ, B ≠ 0 ∧ ∀ g x y, ok g x → ok g y → B • f g x y = 0

namespace Palette

variable {ok : GA → P → Prop} (c : Palette ok)
include c

lemma germ (g : GA) :
    ∀ᶠ γ in congrFilter, ∀ x, ok g (γ • x) ↔ ok g x := by
  have t : Tendsto (fun γ => g⁻¹ * irat γ * g) congrFilter (𝓝 1) := by
    simpa using (tendsto_irat.const_mul g⁻¹).mul_const g
  filter_upwards [t.eventually c.smooth] with γ h
  intro x
  rw [← h g, ← mul_assoc, mul_inv_cancel_left, c.rat]

lemma proj_zero {p : Primes} {t : Primes → ℤ_[p]}
    (d : Diagnostic p t) (s : Symb (Divs p))
    (h : ∀ g x y, ok g x → ok g y → s g x y = 0) :
    proj p t s = 0 := by
  apply Symb.proj_zero_loop d
  intro k
  obtain ⟨x,hx⟩ := c.exists_ok (ig k)
  filter_upwards [s.germ_stab (ig k), c.germ (ig k)] with γ f e
  exact (Paths.loop_eq f x).trans (h _ _ _ hx ((e x).mpr hx))

lemma proj_unique {p : Primes} {t : Primes → ℤ_[p]}
    (d : Diagnostic p t) (s s' : Symb (Divs p))
    (h : ∀ g x y, ok g x → ok g y → s g x y = s' g x y) :
    proj p t s = proj p t s' := by
  rw [← sub_eq_zero, ← map_sub]
  exact c.proj_zero d _ (fun _ _ _ hx hy => sub_eq_zero.mpr (h _ _ _ hx hy))

variable {W : Type*} [AddCommGroup W] {f : GA → P → P → W}

private lemma paths (h : Visible ok f)
    {N B : ℕ} (big : 2 < B * N) (g : GA)
    (inv : ∀ γ ∈ GammaQ N, ∀ x, ok g (γ • x) ↔ ok g x)
    (act : ∀ γ ∈ GammaQ N, ∀ x y, ok g x → ok g y → f g (γ • x) (γ • y) = f g x y)
    (bound : ∀ x y, ok g x → ok g y → B • f g x y = 0) :
    ∃ F : Paths W, (∀ γ ∈ GammaQ (B * N), γ • F = F) ∧
      ∀ x y, ok g x → ok g y → F x y = f g x y := by
  obtain ⟨a,ha⟩ := c.exists_ok g
  let u := f g a
  let t (γ : QG) := u (γ • a)
  have mv {γ} (m : γ ∈ GammaQ N) {x} (hx : ok g x) :=
    (inv γ m x).mpr hx
  have law (γ) (m : γ ∈ GammaQ N) (x) (hx : ok g x) : u (γ • x) = t γ + u x := by
    simpa only [act γ m a x ha hx] using (h.chain _ _ _ _ ha (mv m ha) (mv m hx)).symm
  have p : Par (B * N) t := by
    refine par_deepen big t ?_ (fun _ m => bound _ _ ha (mv m ha))
    intro γ m δ n
    change u ((γ * δ) • a) = _
    rw [mul_smul]
    exact law γ m _ (mv n ha)
  have i : GammaQ (B * N) ≤ GammaQ N := GammaQ_anti (by omega) (dvd_mul_left ..)
  obtain ⟨F,e,r⟩ := p.extend (ok g) u (fun _ m => inv _ (i m)) (fun _ m => law _ (i m))
  refine ⟨F,e,fun x y hx hy => ?_⟩
  rw [r x y hx hy, sub_eq_iff_eq_add']
  exact (h.chain _ _ _ _ ha hx hy).symm

theorem extend (h : Visible ok f) :
    ∃ s : Symb W, ∀ g x y, ok g x → ok g y → s g x y = f g x y := by
  obtain ⟨N,hN,i⟩ := Level.full_basis_ga.eventually_iff.mp (c.smooth.and h.smooth)
  obtain ⟨b,hb,bound⟩ := h.bound
  let B := 3*b
  let M := B*N
  have big : 2 < B*N := by
    have r : 0 < b*N := Nat.pos_of_ne_zero (mul_ne_zero hb hN)
    unfold B
    rw [mul_assoc]
    omega
  have pos : M ≠ 0 := by unfold M; omega
  have : NeZero M := ⟨pos⟩
  have at_k (k : KA) : ∃ F : Paths W, (∀ γ ∈ GammaQ M, γ • F = F) ∧
      ∀ x y, ok (ig k) x → ok (ig k) y → F x y = f (ig k) x y := by
    have fix (γ) (m : γ ∈ GammaQ N) :=
      i ((mem_GammaQ_iff_conj N k γ).mp m)
    have inv (γ) (m : γ ∈ GammaQ N) (x) : ok (ig k) (γ • x) ↔ ok (ig k) x := by
      rw [← (fix γ m).1, ← mul_assoc, mul_inv_cancel_left, c.rat]
    apply c.paths h big _ inv
    · intro γ m x y hx hy
      rw [← (fix γ m).2 _ _ _ ((inv γ m x).mpr hx) ((inv γ m y).mpr hy),
        ← mul_assoc, mul_inv_cancel_left, h.rat _ _ _ _ hx hy]
    · intro x y hx hy
      rw [show B = 3*b from rfl,mul_smul,bound _ _ _ hx hy,smul_zero]
  choose F fix law using fun j => at_k (compRep M j)
  obtain ⟨s,fs,hs⟩ := exists_sect_comp M F fix
  refine ⟨s,fun g x y hx hy => ?_⟩
  obtain ⟨j,γ,u,m,rfl⟩ := cover_comp M g
  obtain ⟨x,rfl⟩ : ∃ w, γ • w = x := ⟨_,smul_inv_smul γ x⟩
  obtain ⟨y,rfl⟩ : ∃ w, γ • w = y := ⟨_,smul_inv_smul γ y⟩
  have z := i (Level.ga_mono (Level.full_anti pos (dvd_mul_left ..)) m)
  rw [z.1] at hx hy
  rw [fs.sect m,Symb.eqv,z.2 _ _ _ hx hy,hs]
  rw [c.rat] at hx hy
  rw [law j x y hx hy,h.rat _ _ _ _ hx hy]

end Palette

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Detection -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
open Filter

variable {r p : Primes}

theorem palette {A : Set (Hue r)} (h : A.Nonempty) :
    Palette (fun g x => hue r g x ∈ A) where
  exists_ok g := by
    obtain ⟨γ,k,rfl⟩ := factor_irat_ig g
    obtain ⟨z,hz⟩ := h
    obtain ⟨x,rfl⟩ := hue_surj r k z
    exact ⟨γ • x, by rwa [hue_map]⟩
  rat γ g x := by rw [hue_map]
  smooth := by
    filter_upwards [(Level.good_neat r).isOpen_ga.mem_nhds (Level.neat r).ga.one_mem]
      with a ha
    intro g x
    rw [hue_shift r (neat_gray r ha)]

theorem jumps_detect (r : Primes) (hp : 3 ≤ p.val)
    {t} (d : Diagnostic p t) {s : SymH p t} (hs : s ≠ 0) :
    ∃ k, jumpN r k s ≠ 0 := by
  by_contra! bad
  apply hs
  apply SymH.ext
  rw [map_zero, ← s.localized_val.proj_eq]
  have c : Palette (Red r) := palette (Set.singleton_nonempty ∞)
  apply c.proj_zero d
  intro g x y
  obtain ⟨γ,k,rfl⟩ := factor_irat_ig g
  obtain ⟨x,rfl⟩ := MulAction.surjective γ x
  obtain ⟨y,rfl⟩ := MulAction.surjective γ y
  rw [Red, Red, hue_map, hue_map, Symb.eqv]
  intro hx hy
  exact (jumpN_expansion r hp s k hx hy).match_of Totals.zero (fun γ => by rw [bad, smul_zero])

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Seen -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]}
    {A : Set (Hue p)} {U : Level}

theorem card_hue : Nat.card (Hue p) = p.val + 1 := by
  change Nat.card (Option (ZMod p.val)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

theorem spare (hp : 3 ≤ p.val) (x y z : Hue p) :
    ({x,y,z}ᶜ : Set (Hue p)).Nonempty := by
  refine Set.nonempty_compl.mpr (fun e => ?_)
  have h := Set.ncard_insert_le x {y,z}
  rw [e, Set.ncard_univ, card_hue] at h
  have k := Set.ncard_insert_le y {z}
  rw [Set.ncard_singleton] at k
  omega

theorem avoid (hp : 3 ≤ p.val) (Y : Chord) :
    ∃ A : Set (Hue p), A.Nonempty ∧ Y.inside Aᶜ := by
  refine ⟨_, spare hp (hue p Y.g Y.x) (hue p Y.g Y.y) ∞, ?_⟩
  simp [Chord.inside]


def Seen (A : Set (Hue p)) (s : SymH p t) (F : Chord → Divs p) : Prop :=
  ∃ s', proj p t s' = s.val ∧ ∀ X : Chord, X.inside A → s' X.g X.x X.y = F X

namespace Seen

variable {s u : SymH p t} {F G : Chord → Divs p}

theorem match_of (h : Seen A s F) (k : Seen A u G)
    (d : Diagnostic p t) (ne : A.Nonempty) (e : ∀ X, X.inside A → F X = G X) :
    s = u := by
  obtain ⟨s',es,f⟩ := h
  obtain ⟨u',eu,g⟩ := k
  refine SymH.ext (es.symm.trans (((palette ne).proj_unique d s' u' ?_).trans eu))
  intro a x y hx hy
  have i : (Chord.mk a x y).inside A := ⟨hx,hy⟩
  exact (f _ i).trans ((e _ i).trans (g _ i).symm)

theorem actual (A : Set (Hue p)) (s : SymH p t) :
    Seen A s (fun X => s.val X.g X.x X.y) :=
  ⟨_,s.localized_val.proj_eq,fun _ _ => rfl⟩

theorem add (h : Seen A s F) (k : Seen A u G) :
    Seen A (s + u) (fun X => F X + G X) := by
  obtain ⟨s',es,f⟩ := h
  obtain ⟨u',eu,g⟩ := k
  exact ⟨s'+u', by rw [map_add, es, eu, map_add],
    fun X i => congrArg₂ (·+·) (f X i) (g X i)⟩

theorem smul (h : Seen A s F) (z : ℤ_[p]) :
    Seen A (z • s) (fun X => z • F X) := by
  obtain ⟨s',es,f⟩ := h
  exact ⟨z • s', by rw [map_smul, es, map_smul],
    fun X i => congrArg (z • ·) (f X i)⟩

theorem sum {ι : Type} [Fintype ι] {w : ι → SymH p t} {f : ι → Chord → Divs p}
    (h : ∀ i, Seen A (w i) (f i)) :
    Seen A (∑ i, w i) (fun X => ∑ i, f i X) := by
  choose v ev g using h
  refine ⟨∑ i, v i, by simp only [map_sum, ev], fun X i => ?_⟩
  rw [← Symb.value_apply (R := ℤ_[p]), map_sum]
  exact Finset.sum_congr rfl fun _ _ => g _ X i

theorem shift (h : Seen A s F) {a : GA} (ha : a ∈ gray p) :
    Seen A (a • s) (fun X => F (X.shift a)) := by
  obtain ⟨s',es,f⟩ := h
  exact ⟨a • s', by rw [proj_shift, es, SymH.val_shift],
    fun X i => f _ ((Chord.inside_shift ha).mpr i)⟩

end Seen


def Pictures (U : Level) (Y : Chord) (b : Divs p) (s : SymH p t) : Prop :=
  ∀ A : Set (Hue p), Y.inside Aᶜ → Seen A s (fun X => kernel U X Y • b)

theorem kernel_visible (hu : TameLevel p U) {Y : Chord} (hy : Y.inside Aᶜ) (b : Divs p) :
    Visible (fun g x => hue p g x ∈ A) (fun g x y => kernel U ⟨g,x,y⟩ Y • b) where
  chain _ _ _ _ i j k := by rw [← add_smul, kernel_chain_left Y (tame_gray hu) i j k hy]
  rat γ g x y _ _ :=
    congrArg (· • b) (kernel_move_left U ⟨g,x,y⟩ Y γ)
  smooth := by
    filter_upwards [hu.good.isOpen_ga.mem_nhds U.ga.one_mem] with a ha g x y _ _
    exact congrArg (· • b) (kernel_shift_left U ⟨g,x,y⟩ Y ha)
  bound := by
    obtain ⟨m,e⟩ := Divs.torsion p b
    exact ⟨p.val ^ m, pow_ne_zero _ p.property.ne_zero,
      fun _ _ _ _ _ => by rw [smul_comm, e, smul_zero]⟩

theorem exists_pictures (hp : 3 ≤ p.val) (d : Diagnostic p t)
    (hu : TameLevel p U) (Y : Chord) (b : Divs p) :
    ∃ s : SymH p t, Fixed U s ∧ Pictures U Y b s := by
  let a := hue p Y.g Y.x
  let c := hue p Y.g Y.y
  let B : Set (Hue p) := {a,c}ᶜ
  have ne : B.Nonempty := by
    simpa only [Set.insert_eq_of_mem (Set.mem_singleton c)] using spare hp a c c
  have hy : Y.inside Bᶜ := by simp [Chord.inside, B, a, c]
  obtain ⟨s,e⟩ := (palette ne).extend (kernel_visible hu hy b)
  have val (X : Chord) (i : X.inside B) :
      s X.g X.x X.y = kernel U X Y • b :=
    e _ _ _ i.1 i.2
  have fix : Fixed U (proj p t s) := by
    refine fixed_iff.mpr fun g hg =>
      (proj_shift t g s).symm.trans ((palette ne).proj_unique d (g • s) s ?_)
    intro v x y hx hz
    have i : (Chord.mk v x y).inside B := ⟨hx,hz⟩
    exact (val _ ((Chord.inside_shift (tame_gray hu hg)).mpr i)).trans
      ((congrArg (· • b) (kernel_shift_left _ _ _ hg)).trans (val _ i).symm)
  have cen := fix.centered hu.central (Symb.scalar_fix _)
  obtain ⟨w,ew⟩ := (SymH.exists_val _).mpr ⟨cen, proj_local t s⟩
  refine ⟨w, by rwa [← SymH.fixed_val, ew], fun A i =>
    ⟨s, ew.symm, fun X j => val X (j.mono ?_)⟩⟩
  intro z hz h
  rcases h with rfl|h
  · exact i.1 hz
  · cases Set.mem_singleton_iff.mp h
    exact i.2 hz



theorem exists_columns {p : Primes} (hp : 3 ≤ p.val)
    {t} (d : Diagnostic p t) : Nonempty (Columns p t) := by
  choose s fix pic using fun U => exists_pictures hp d (U := U)
  let put {U : Level} (hu : TameLevel p U) (Y : Chord) :
      Divs p →ₗ[ℤ_[p]] SymH p t :=
    { toFun := s U hu Y
      map_add' := by
        intro b c
        obtain ⟨A,n,i⟩ := avoid hp Y
        exact Seen.match_of (pic U hu Y _ A i)
          ((pic U hu Y b A i).add (pic U hu Y c A i))
          d n (fun _ _ => smul_add ..)
      map_smul' := by
        intro z b
        obtain ⟨A,n,i⟩ := avoid hp Y
        exact Seen.match_of (pic U hu Y _ A i) ((pic U hu Y b A i).smul z)
          d n (fun _ _ => smul_comm ..) }
  have view {U} (hu : TameLevel p U) (Y) (b) : Pictures U Y b (put hu Y b) :=
    pic U hu Y b
  refine ⟨⟨put, ?_, ?_, (fun hu Y b => fix _ hu Y b), ?_, ?_, ?_, ?_⟩⟩
  · 
    intro U hu b g x y z
    let A : Set (Hue p) := {hue p g x, hue p g y, hue p g z}ᶜ
    have n : A.Nonempty := spare hp ..
    have hx : hue p g x ∉ A := by simp [A]
    have hy : hue p g y ∉ A := by simp [A]
    have hz : hue p g z ∉ A := by simp [A]
    refine Seen.match_of
      ((view hu ⟨g,x,y⟩ b A ⟨hx,hy⟩).add (view hu ⟨g,y,z⟩ b A ⟨hy,hz⟩))
      (view hu ⟨g,x,z⟩ b A ⟨hx,hz⟩) d n ?_
    intro X i
    rw [← add_smul, kernel_chain_right X (tame_gray hu) hx hy hz i]
  · intro U hu Y b γ
    obtain ⟨A,n,i⟩ := avoid hp Y
    exact Seen.match_of
      (view hu _ b A ((Chord.inside_move γ).mpr i)) (view hu Y b A i)
      d n (by intro X _; rw [kernel_move_right])
  · intro U hu Y b a ha norm
    obtain ⟨A,n,i⟩ := avoid hp Y
    exact Seen.match_of ((view hu Y b A i).shift ha)
      (view hu _ b A ((Chord.inside_shift ((gray p).inv_mem ha)).mpr i))
      d n (by intro X _; rw [kernel_normal _ _ _ norm])
  · intro U V hu hv le ι _ a r Y b
    obtain ⟨A,n,i⟩ := avoid hp Y
    refine Seen.match_of
      (Seen.sum fun j => (view hv Y b A i).shift (tame_gray hu (r.mem j)))
      (view hu Y b A i) d n ?_
    intro X _
    rw [← Finset.sum_smul, kernel_trace_left X Y le r]
  · intro U V hu hv le ι _ a r Y b
    obtain ⟨A,n,i⟩ := avoid hp Y
    refine Seen.match_of
      (Seen.sum fun j => view hv _ b A
        ((Chord.inside_shift (tame_gray hu (r.mem j))).mpr i))
      (view hu Y b A i) d n ?_
    intro X _
    rw [← Finset.sum_smul, kernel_trace_right X Y le r]
  · 
    intro U hu ι _ k r w hw
    let A : Set (Hue p) := {∞}
    have e (l : KA) :
        Seen A (put hu (edge l) (jumpN p l w))
          (fun X => kernel U X (edge l) • jumpN p l w) := by
      by_cases h : jumpN p l w = 0
      · rw [h, map_zero]
        exact ⟨0, by rw [map_zero, map_zero], fun _ _ => (smul_zero _).symm⟩
      exact view hu (edge l) _ A (jumpN_blue p h)
    exact Seen.match_of (Seen.sum fun j => e (k j)) (Seen.actual A w)
      d (Set.singleton_nonempty _) (reconstruct_red hp hu r hw)

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.CofreeProof -/
section
section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto

theorem cofree : Cofree where
  laws := by
    intro p odd t d
    have hp : 3 ≤ p.val := by
      have := p.property.two_le
      obtain ⟨_,_⟩ := odd
      omega
    have := width
    have := ihara
    obtain ⟨C⟩ := exists_columns hp d
    exact C.cofree_laws d

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Beam -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto


class Beam : Prop where
  lift : ∀ {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
    {W : Kq p →* End ℤ_[p] H} {x : H} {d : ℕ},
    3 ≤ p.val → (∃ n, FixedBall W n x) → (∀ u, W (GL2.scalar u) x = x) →
    Cool (kPieces W) d x →
    ∀ ℓ : H →ₗ[ℤ_[p]] Divs p, ∃ P : MvPolynomial (Fin 4) ℚ_[p], P.totalDegree ≤ 10*d ∧
      ∀ g ∈ ball p 2, Divs.reduce p (MvPolynomial.eval (fun i => ((entries g i : ℤ_[p]) : ℚ_[p])) P) =
        ℓ (W g x)

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Clip -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Classic
open Nat (Primes)

variable {B : ℕ} {q : Primes} {M N : Mat ℤ}

def Clean (B : ℕ) (M : Mat ℤ) : Prop :=
  ∀ q : Primes, q.val ≤ B → IsUnit (M.det : ℤ_[q])

theorem Box.clean (A : Box) :
    Clean B A.mat ↔ Rough B A.det := by
  simp only [Clean, Box.det_mat, Int.cast_natCast, padic_isUnit_natCast,
    Rough, ← not_le]
  exact forall_congr' fun _ => ⟨fun h b a => h a b, fun h b a => h a b⟩

theorem Clean.mul (hm : Clean B M) (hn : Clean B N) : Clean B (M * N) := by
  intro q hq
  rw [Matrix.det_mul, Int.cast_mul]
  exact (hm q hq).mul (hn q hq)

theorem clean_scalar {u : ℕ} (hu : Rough B u) :
    Clean B (u • (1 : Mat ℤ)) := by
  intro q hq
  have h := (padic_isUnit_natCast q u).mpr (fun d => not_lt_of_ge hq (hu q d))
  rw [Matrix.det_smul_of_tower, Matrix.det_one]
  simpa using h.pow 2

open scoped Classical in
def clippedRaw (B : ℕ) (M : Mat ℤ) : KA :=
  fun q => if h : Clean B M ∧ q.val ≤ B then stamp _ M (h.1 q h.2) else 1

def clipped (B : ℕ) (M : Mat ℤ) : KA :=
  curtain clippedRaw B M

theorem clipped_small (h : Clean B M) (hq : q.val ≤ B) :
    (clipped B M q).mat = ink ℤ_[q] M := by
  rw [clipped, curtain_eq]
  simp [clippedRaw, h, hq]

theorem clipped_large (M : Mat ℤ) (hq : B < q.val) :
    clipped B M q = 1 := by
  rw [clipped, curtain_eq]
  simp [clippedRaw, not_le_of_gt hq]

theorem clipped_mul (hm : Clean B M) (hn : Clean B N) :
    clipped B (M * N) = clipped B M * clipped B N := by
  funext q
  rw [Pi.mul_apply]
  rcases le_or_gt q.val B with hq|hq
  · apply GL2.mat_injective
    rw [map_mul GL2.mat, clipped_small (hm.mul hn) hq, clipped_small hm hq, clipped_small hn hq, map_mul]
  · rw [clipped_large _ hq, clipped_large _ hq, clipped_large _ hq, one_mul]

theorem clipped_central {u : ℕ} (hu : Rough B u) :
    clipped B (u • (1 : Mat ℤ)) ∈ Subgroup.center KA := by
  rw [KA.mem_center]
  intro q
  rcases le_or_gt q.val B with hq|hq
  · rw [Subgroup.mem_center_iff]
    intro k
    apply GL2.mat_injective
    rw [map_mul GL2.mat, map_mul GL2.mat, clipped_small (clean_scalar hu) hq, map_nsmul, map_one,
        mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · rw [clipped_large _ hq]
    exact Subgroup.one_mem _

theorem evG_clipped (A : Box) (h : Clean B A.mat) (hq : q.val ≤ B) :
    evG q (ig (clipped B A.mat)) = evG q (irat A.q) := by
  apply GL2.mat_injective
  rw [evG_ig, evG_irat]
  simp [kin, qrat, GL2.mat_map, clipped_small h hq]
  exact (map_ink _ (Rat.castHom ℚ_[q])).symm

theorem hue_clipped (A : Box) (h : Clean B A.mat) (hq : q.val ≤ B)
    (k : KA) (x : P) :
    hue q (ig (clipped B A.mat * k)) (A.q • x) = hue q (ig k) x := by
  rw [map_mul, ← hue_map q A.q (ig k) x]
  exact hue_dep q (by rw [map_mul, map_mul, evG_clipped A h hq]) _



variable {L : ℕ}

theorem ink_mono {l : ℕ} (d : l ∣ L)
    (e : ink (ZMod L) M = ink (ZMod L) N) :
    ink (ZMod l) M = ink (ZMod l) N := by
  rw [← map_ink _ (ZMod.castHom d (ZMod l)), e, map_ink]

theorem Clean.congr (hm : Clean B M) (hd : ∀ q : Primes, q.val ≤ B → q.val ∣ L)
    (e : ink (ZMod L) M = ink (ZMod L) N) :
    Clean B N := by
  intro q hq
  have ed := congrArg Matrix.det (ink_mono (hd q hq) e)
  rw [det_ink, det_ink] at ed
  simpa [padic_isUnit, ed] using hm q hq

theorem clipped_congr (hm : Clean B M) (hn : Clean B N)
    (e : ink (ZMod L) M = ink (ZMod L) N) (k : KA) :
    (clipped B M * k)⁻¹ * (clipped B N * k) ∈ (Level.full L).ka := by
  rw [Level.mem_ka]
  intro q
  rw [Level.full_apply, mem_ball, Pi.mul_apply, Pi.inv_apply, Pi.mul_apply, Pi.mul_apply,
    map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, mul_left_inj]
  rcases le_or_gt q.val B with hq|hq
  · apply GL2.mat_injective
    rw [Kq.res, GL2.mat_map, GL2.mat_map, clipped_small hm hq, clipped_small hn hq, map_ink, map_ink]
    exact ink_mono (Nat.ordProj_dvd L q.val) e
  · rw [clipped_large _ hq, clipped_large _ hq]

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Mark -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Classic


def diagonal : Box :=
  ⟨!![1,-1;1,1], by norm_num [Matrix.det_fin_two_of]⟩

@[simp] theorem diagonal_det : diagonal.det = 2 := by
  apply Int.ofNat_inj.mp
  rw [← Box.det_mat]
  norm_num [diagonal, Matrix.det_fin_two_of]

theorem diagonal_zero : diagonal.q • o₀ = oNeg := by
  rw [QG.smul_zero, Box.qb, Box.qd]
  simp [diagonal]

theorem diagonal_infty : diagonal.q • (∞ : P) = o₁ := by
  rw [QG.smul_infty, Box.qa, Box.qc]
  simp [diagonal]

theorem diagonal_adjugate :
    diagonal.mat * diagonal.adj.mat = (2 : ℕ) • (1 : Mat ℤ) := by
  rw [← Box.mat_mul, Box.mul_adj, Box.mat_scale, diagonal_det]

theorem adjugate_diagonal :
    diagonal.adj.mat * diagonal.mat = (2 : ℕ) • (1 : Mat ℤ) := by
  rw [← Box.mat_mul, Box.adj_mul, Box.mat_scale, diagonal_det]

def mark : Mat ℤ →ₗ[ℤ] (Fin 4 → ℤ) where
  toFun M := pack ℤ (M * diagonal.mat)
  map_add' _ _ := by rw [add_mul, map_add]
  map_smul' _ _ := by rw [smul_mul_assoc, map_smul]; rfl

theorem mark_apply (M : Mat ℤ) : mark M = pack ℤ (M * diagonal.mat) := rfl

theorem mark_box (A : Box) : mark A.mat = pack ℤ (A * diagonal).mat := by
  rw [mark_apply, Box.mat_mul]



variable (K : Type*) [Field K]

def unmark : (Fin 4 → K) →ₗ[K] Mat K where
  toFun x := (pack K).symm x * ((2 : K)⁻¹ • ink K diagonal.adj.mat)
  map_add' _ _ := by rw [map_add, add_mul]
  map_smul' _ _ := by rw [map_smul, smul_mul_assoc]; rfl

theorem pack_ink (K : Type*) [CommRing K] (M : Mat ℤ) :
    pack K (ink K M) = fun i => (pack ℤ M i : K) := by
  funext i
  fin_cases i <;> simp

theorem unmark_mark [CharZero K] (M : Mat ℤ) :
    unmark K (fun i => (mark M i : K)) = ink K M := by
  rw [mark_apply, ← pack_ink]
  change (pack K).symm _ * _ = _
  rw [LinearEquiv.symm_apply_apply, map_mul, mul_assoc, mul_smul_comm, ← map_mul,
    diagonal_adjugate, map_nsmul, map_one, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat,
    inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0), mul_one]

theorem mark_injective : Function.Injective mark := by
  intro M N e
  apply ink_injective ℚ
  rw [← unmark_mark, ← unmark_mark, e]



theorem mark_two (x : Fin 4 → ℤ) : ∃ M, mark M = (2 : ℕ) • x := by
  refine ⟨(pack ℤ).symm x * diagonal.adj.mat, ?_⟩
  rw [mark_apply, mul_assoc, adjugate_diagonal, mul_smul_comm, mul_one, map_nsmul,
    LinearEquiv.apply_symm_apply]

theorem lift_res (N : ℕ) {x y : Fin 4 → ℤ} (e : res N x = res N y) :
    ∃ z, y = x + N • z := by
  have d (i) : (N : ℤ) ∣ y i - x i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun e.symm i
  choose z hz using d
  refine ⟨z, ?_⟩
  funext i
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hz, add_sub_cancel]

theorem lift_mark (L : ℕ) (M : Mat ℤ) (y : Fin 4 → ℤ)
    (e : res (2*L) (mark M) = res (2*L) y) :
    ∃ N, mark N = y ∧ ink (ZMod L) M = ink (ZMod L) N := by
  obtain ⟨z, rfl⟩ := lift_res (2*L) e
  obtain ⟨C, hC⟩ := mark_two z
  refine ⟨M + L • C, ?_, ?_⟩
  · rw [map_add, map_nsmul, hC, mul_comm 2, mul_smul]
  · rw [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod L), ZMod.natCast_self, zero_smul, add_zero]



theorem mark_det (A : Box) {n} (h : mark A.mat ∈ tiles n) :
    2 * A.det = n := by
  rw [mark_box] at h
  have e := det_of_tile h
  rw [Box.det_mat, map_mul, diagonal_det, mul_comm A.det] at e
  exact Int.ofNat_inj.mp e

theorem box_of_mark {M : Mat ℤ} {n} (h : mark M ∈ tiles n) :
    ∃ A : Box, A.mat = M := by
  rw [mark_apply] at h
  have e := det_of_tile h
  rw [Matrix.det_mul, Box.det_mat, diagonal_det] at e
  obtain ⟨i,j,k⟩ := mem_tiles.mp h
  exact ⟨⟨M, by omega⟩, rfl⟩

theorem link_mark (A : Box) :
    link (A.q • oNeg) (A.q • o₁) o₀ ∞ =
      if mark A.mat ∈ tiles (2 * A.det) then Classic.sign (mark A.mat) else 0 := by
  rw [mark_box, show 2 * A.det = (A * diagonal).det by simp [mul_comm],
    ← diagonal_zero, ← diagonal_infty, ← mul_smul, ← mul_smul, ← map_mul]
  split
  · exact link_sign ‹_›
  · exact not_ne_iff.mp ((link_tile _).not.mpr ‹_›)

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Three -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Classic
open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t} {k : KA}

def two : Primes := ⟨2, Nat.prime_two⟩


private theorem neg_one : (-1 : (ZMod two.val)) = 1 := by decide

private theorem zero_or_one (z : (ZMod two.val)) : z = 0 ∨ z = 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact h _

private theorem shades (x : Hue two) : x = ∞ ∨ x = ↑(0 : (ZMod two.val)) ∨ x = (((1 : (ZMod two.val)) : Hue two)) := by
  cases x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => simp only [OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe]; exact zero_or_one z

theorem red_chip (k : KA) (x : P) :
    Red two (ig k) x ↔ chip two (k two) • (∞ : Hue two) = shade two x := by
  rw [Red, hue_compact, inv_smul_eq_iff, eq_comm]


def Aimed (k : KA) : Prop :=
  chip two (k two) • (∞ : Hue two) = (((1 : (ZMod two.val)) : Hue two))

theorem Aimed.right (hk : Aimed k) : Red two (ig k) o₁ := by
  rw [red_chip, shade_one]; exact hk

theorem Aimed.left (hk : Aimed k) : Red two (ig k) oNeg := by
  rw [red_chip, shade_neg, neg_one]; exact hk

theorem aimed_of_jumpN (h : jumpN two k s ≠ 0) : Aimed k := by
  obtain ⟨h₀,hi⟩ := jumpN_blue two h
  rcases shades (chip two (k two) • ∞) with e|e|e
  · exact (hi ((red_chip ..).mpr (e.trans (shade_infty _).symm))).elim
  · exact (h₀ ((red_chip ..).mpr (e.trans (shade_zero _).symm))).elim
  · exact e

theorem readout_of_jumpN (h : jumpN two k s ≠ 0) :
    readout k oNeg o₁ s ≠ 0 := by
  have hk := aimed_of_jumpN h
  rw [jumpN_apply, jump_full _ _ _ hk.left hk.right] at h
  rw [readout_apply]
  intro e
  apply h
  rw [e, map_zero]

private theorem diagonal_two :
    ink (ZMod two.val) diagonal.mat = !![1,1;1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal, neg_one]

private theorem fixes_diag (g : GL2 (ZMod two.val)) (h : g • (((1 : (ZMod two.val)) : Hue two)) = (((1 : (ZMod two.val)) : Hue two))) :
    g.mat * ink (ZMod two.val) diagonal.mat = ink (ZMod two.val) diagonal.mat := by
  rw [GL2.smul_coe, mul_one, mul_one] at h
  have hd : g.c + g.d = 1 := (zero_or_one _).resolve_left (by
    intro e; rw [e, ratio_zero] at h; exact OnePoint.coe_ne_infty _ h.symm)
  rw [hd, ratio_one, OnePoint.coe_eq_coe] at h
  rw [diagonal_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h, hd]

theorem mark_odd {B : ℕ} (hB : 2 ≤ B) {M : Mat ℤ} (hm : Clean B M)
    (hk : Aimed k) (h : Aimed (clipped B M * k)) (i : Fin 4) :
    res two.val (mark M) i = 1 := by
  rw [Aimed, Pi.mul_apply, map_mul, mul_smul, hk] at h
  have e := fixes_diag _ h
  rw [chip, GL2.mat_map, clipped_small hm (q := two) hB, map_ink, ← map_mul] at e
  change (mark M i : (ZMod two.val)) = _
  rw [mark_apply, ← congrFun (pack_ink (ZMod two.val) _) i, e, diagonal_two]
  fin_cases i <;> simp [neg_one]

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

