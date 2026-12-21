import Conjectures.Bsd.LfunctionRational.Part05
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part55
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Quad -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries OAI.NumberTheory.Transcendence.Exponential.ME

abbrev ZSer := PowerSeries ℤ

def castS : ZSer →+* PowerSeries ℂ := map (Int.castRingHom ℂ)

lemma coeff_castS (f : ZSer) (n : ℕ) : coeff n (castS f) = ↑(coeff n f) :=
  coeff_map ..

lemma castS_mk (a : ℕ → ℤ) : castS (mk a) = intSeries a := by
  ext; simp [coeff_castS, coeff_intSeries]

lemma castS_injective : Function.Injective castS := by
  intro _ _ h; ext n
  exact Int.cast_injective (α := ℂ) (by rw [← coeff_castS, ← coeff_castS, h])

namespace Frame

def anomaly : ZSer := mk (eisCoeff 1 (-24))
def a4 : ZSer := mk (eisCoeff 3 240)
def a6 : ZSer := mk (eisCoeff 5 (-504))
def tower := a4 ^ 3
def disc := tower - a6 ^ 2

lemma cast_anomaly : castS anomaly = e2 := castS_mk _
lemma cast_a4 : castS a4 = e4 := castS_mk _
lemma cast_a6 : castS a6 = e6 := castS_mk _

lemma tower_hol (n : ℕ) : castS tower ∈ hol n 12 := by
  rw [tower, map_pow, cast_a4]
  exact hol_pow (e4_mem_hol n) 3

lemma disc_hol (n : ℕ) : castS disc ∈ hol n 12 := by
  rw [disc, map_sub, map_pow, cast_a6]
  exact Submodule.sub_mem _ (tower_hol n) (hol_pow (e6_mem_hol n) 2)

lemma order_anomaly : order anomaly = 0 := by
  exact_mod_cast ((order_eq_nat (n := 0) (φ := anomaly)).mpr (by simp [anomaly, eisCoeff]))

lemma anomaly_ne : anomaly ≠ 0 :=
  order_finite_iff_ne_zero.mp (by simp [order_anomaly])

lemma order_tower : order tower = 0 := by
  exact_mod_cast ((order_eq_nat (n := 0) (φ := tower)).mpr (by simp [tower, a4, eisCoeff]))

lemma order_disc : order disc = 1 := by
  rw [← Nat.cast_one (R := ℕ∞), order_eq_nat]
  norm_num [disc,tower,a4,a6,pow_succ,coeff_one_mul,eisCoeff]

end Frame

open OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

structure Quad where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  deriving DecidableEq

theorem Quad.ext {x y : Quad} (hi : x.i = y.i) (hj : x.j = y.j) (hk : x.k = y.k) (hl : x.l = y.l) : x = y := by
  cases x; cases y; congr
theorem Quad.ext_iff {x y : Quad} : x = y ↔ x.i = y.i ∧ x.j = y.j ∧ x.k = y.k ∧ x.l = y.l :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun h => Quad.ext h.1 h.2.1 h.2.2.1 h.2.2.2⟩


def Quad.base (x : Quad) := 2*x.i + 12*x.j + 12*x.k
def Quad.wt (u : ℕ) (x : Quad) := x.base + u*x.l

def Quad.term (f : ZSer) (x : Quad) : ZSer :=
  anomaly^x.i * tower^x.j * disc^x.k * f^x.l

lemma Quad.order_one_term (x : Quad) : order (x.term 1) = ↑x.k := by
  simp [Quad.term, order_mul, order_pow, order_anomaly, order_tower, order_disc]

structure Pack where
  s : Finset Quad
  c : Quad → ℤ
  ne : s.Nonempty
  nz : ∀ x ∈ s, c x ≠ 0

namespace Pack

variable (p : Pack) {u w : ℕ}

def Homog (u w : ℕ) : Prop := ∀ x ∈ p.s, x.wt u = w

def term (f : ZSer) (x : Quad) : ZSer := ↑(p.c x) * x.term f

def eval (f : ZSer) : ZSer := ∑ x ∈ p.s, p.term f x

lemma factor (f : ZSer) (d : ℕ) (hd : ∀ x ∈ p.s, x.l = d) :
    p.eval f = p.eval 1 * f^d := by
  unfold eval
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by simp [term, Quad.term, hd x hx, mul_assoc]

def restrict (t : Finset Quad) (ht : t ⊆ p.s) (ne : t.Nonempty) : Pack :=
  ⟨t, p.c, ne, fun _ h => p.nz _ (ht h)⟩

def marked (wgt : Quad → ℕ) (f : ZSer) : ZSer :=
  ∑ x ∈ p.s, (wgt x : ZSer) * p.term f x

def Irred (f : ZSer) : Prop :=
  p.eval f = 0 ∧ ∀ q : Pack, q.s ⊂ p.s → q.eval f ≠ 0

variable {p} {f : ZSer}

lemma extract (h : p.eval f = 0) : ∃ q : Pack, q.s ⊆ p.s ∧ q.Irred f := by
  induction p using (measure (fun x : Pack => x.s.card)).wf.induction with
  | h p ih =>
    by_cases g : ∀ q : Pack, q.s ⊂ p.s → q.eval f ≠ 0
    · exact ⟨p,le_rfl,h,g⟩
    push Not at g
    obtain ⟨q,t,g⟩ := g
    obtain ⟨r,s,k⟩ := ih q (Finset.card_lt_card t) g
    exact ⟨r,s.trans t.1,k⟩

lemma Irred.fixed (h : p.Irred f) {wgt : Quad → ℕ} (hm : p.marked wgt f = 0) :
    ∃ d, ∀ x ∈ p.s, wgt x = d := by
  obtain ⟨x,hx⟩ := p.ne
  let d := wgt x
  use d
  by_contra! fail
  let t := p.s.filter (fun y => wgt y ≠ d)
  let q : Pack := ⟨t, fun y => (↑(wgt y) - (d:ℤ)) * p.c y,
    let ⟨y,hy,hn⟩ := fail; ⟨y,Finset.mem_filter.mpr ⟨hy,hn⟩⟩, by
      intro y h
      obtain ⟨hy,hn⟩ := Finset.mem_filter.mp h
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn)) (p.nz y hy)⟩
  have sub : q.s ⊂ p.s :=
    ⟨Finset.filter_subset .., fun e => (Finset.mem_filter.mp (e hx)).2 rfl⟩
  apply h.2 q sub
  rw [eval, Finset.sum_subset sub.1]
  · rw [← show p.marked wgt f - d * p.eval f = 0 by rw [hm, h.1]; ring,
      marked, eval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [term, q, sub_mul, mul_assoc]
  · intro y hy hn
    have : wgt y = d := not_not.mp fun h => hn (Finset.mem_filter.mpr ⟨hy,h⟩)
    simp [term, q, this]

variable {δ : Derivation ℤ QField QField}

lemma vertical_identity (h : p.eval f = 0)
    (ι : ZSer →+* QField) (ht : δ (ι tower) = 0) (hd : δ (ι disc) = 0) :
    ι (anomaly * p.marked Quad.l f) * δ (ι f) =
      ι (-(f * p.marked Quad.i f)) * δ (ι anomaly) := by
  let c := ι anomaly * ι f
  let L (u r : QField) := c * δ u = u * r
  have mul {u r v s} (hu : L u r) (hv : L v s) : L (u*v) (r+s) := by
    unfold L at *
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination u * hv + v * hu
  have pow {u r} (n : ℕ) (hu : L u r) : L (u^n) (n * r) := by
    induction n with
    | zero => simp [L]
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact mul ih hu
  have const {u} (hu : δ u = 0) : L u 0 := by unfold L; rw [hu,mul_zero,mul_zero]
  let r := ι f * δ (ι anomaly)
  let s := ι anomaly * δ (ι f)
  have a : L (ι anomaly) r := by unfold L r c; ring
  have b : L (ι f) s := by unfold L s c; ring
  have termL (x : Quad) : L (ι (p.term f x)) (x.i * r + x.l * s) := by
    simpa [term, Quad.term] using mul (const (δ.map_intCast (p.c x)))
      (mul (mul (mul (pow x.i a) (pow x.j (const ht))) (pow x.k (const hd))) (pow x.l b))
  have e : c * δ (ι (p.eval f)) = ι (p.marked Quad.i f) * r + ι (p.marked Quad.l f) * s := by
    simp only [eval, marked, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show _ = _ from termL x, map_mul, map_mul, map_natCast, map_natCast]
    ring
  rw [h, map_zero, map_zero, mul_zero] at e
  unfold r s at e
  rw [map_neg, map_mul, map_mul]
  linear_combination -e

def includeZ : ZSer →+* QField := incl.comp castS

lemma Irred.fixed_i (h : p.Irred f) (hf : f ≠ 0)
    (hv : Vertical δ) (hz : δ (includeZ f) = 0) :
    ∃ d, ∀ x ∈ p.s, x.i = d := by
  have v := vertical_identity h.1 includeZ (hv.vanish one_pos (tower_hol 1))
    (hv.vanish one_pos (disc_hol 1))
  have rise : δ (includeZ anomaly) = 1 := by
    rw [includeZ, RingHom.comp_apply, cast_anomaly, hv.rise]
  have inj : Function.Injective includeZ := incl_injective.comp castS_injective
  apply h.fixed
  rw [hz, mul_zero, rise, mul_one, eq_comm, map_eq_zero_iff _ inj, neg_eq_zero, mul_eq_zero] at v
  exact v.resolve_left hf

lemma order_sum_lowest {α : Type} {s : Finset α} {x : α} (hx : x ∈ s) (g : α → ZSer)
    {n : ℕ} (hn : order (g x) = ↑n)
    (h : ∀ y ∈ s, y ≠ x → ↑n < order (g y)) :
    order (∑ y ∈ s, g y) ≤ ↑n := by
  apply order_le
  rw [map_sum, Finset.sum_eq_single_of_mem x hx]
  · exact (order_eq_nat.mp hn).1
  · exact fun _ hy ne => coeff_of_lt_order _ (h _ hy ne)

lemma order_term_one (x : Quad) (hx : x ∈ p.s) :
    order (p.term 1 x) = ↑x.k := by
  have c : order (↑(p.c x) : ZSer) = ↑(0:ℕ) :=
    order_eq_nat.mpr (by simp [p.nz x hx])
  rw [term, order_mul, c, x.order_one_term, Nat.cast_zero, zero_add]

lemma fixed_eval_one_ne (hw : p.Homog u w) {d : ℕ} (hd : ∀ x ∈ p.s, x.l = d) :
    p.eval 1 ≠ 0 := by
  intro hz
  obtain ⟨q,sub,h⟩ := extract hz
  obtain ⟨δ,hv⟩ := Vertical.exists_vertical
  obtain ⟨i,hi⟩ := h.fixed_i one_ne_zero hv (by simp)
  obtain ⟨x,hx,mn⟩ := Finset.exists_min_image q.s Quad.k q.ne
  refine ((order_sum_lowest hx (q.term 1) (order_term_one _ hx) ?_).trans_lt
    (WithTop.coe_lt_top _)).ne (order_eq_top.mpr h.1)
  intro y hy ne
  rw [order_term_one _ hy, ENat.natCast_lt_natCast]
  refine (mn y hy).lt_of_ne (fun e => ne ?_)
  have e₁ := (hi _ hy).trans (hi _ hx).symm
  have e₂ := (hd _ (sub hy)).trans (hd _ (sub hx)).symm
  have e₃ := (hw _ (sub hy)).trans (hw _ (sub hx)).symm
  unfold Quad.wt Quad.base at e₃
  rw [e₂] at e₃
  cases x; cases y; congr 1 <;> dsimp only at e e₁ e₂ e₃ ⊢ <;> omega

lemma Irred.marked_l_ne (h : p.Irred f) (hw : p.Homog u w) (hf : f ≠ 0) :
    p.marked Quad.l f ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := h.fixed hz
  exact mul_ne_zero (fixed_eval_one_ne hw hd) (pow_ne_zero d hf)
    ((p.factor f d hd).symm.trans h.1)

end Pack
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Affine -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology




lemma Shows.substitute {f : ℍ → ℂ} {s : PowerSeries ℂ} {h : ℝ}
    (hf : Shows h s f) (k : ℝ) (t : ℍ → ℍ) (a : ℂ) (m : ℕ) (hm : m ≠ 0)
    (e : ∀ z, (Function.Periodic.qParam) h (t z) = a * (Function.Periodic.qParam) k z ^ m) :
    Shows k (expand m hm (rescale a s)) (f ∘ t) := by
  intro z
  rw [← (show Function.Injective (fun i => m*i) from
    fun _ _ => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm)).hasSum_iff ?_]
  · refine (hf (t z)).congr_fun (fun i => ?_)
    rw [Function.comp_apply,coeff_expand_mul,coeff_rescale,e,mul_pow,pow_mul]
    ring
  · intro i hi
    rw [coeff_expand,ite_eq_right,zero_mul]
    exact fun ⟨j,e⟩ => hi ⟨j,e.symm⟩

def root (N : ℕ) : ℂ := Complex.exp (2*π*I/N)

structure Aff where
  m : ℕ
  t : ℕ
  a : ℕ
  hm : m ≠ 0
  ht : t ≠ 0

namespace Aff

variable (u : Aff)

def move (z : ℍ) : ℍ :=
  ⟨(u.m:ℂ)*z + u.a/u.t, by simpa using mul_pos (show 0 < (u.m:ℝ) by
    exact_mod_cast Nat.pos_of_ne_zero u.hm) z.im_pos⟩

lemma coe_move (z : ℍ) : (u.move z : ℂ) = u.m*z + u.a/u.t := rfl

lemma move_high (z : ℍ) : z.im ≤ (u.move z).im := by
  have one : (1:ℝ) ≤ u.m := by exact_mod_cast Nat.pos_of_ne_zero u.hm
  change _ ≤ (u.move z : ℂ).im
  simpa [coe_move] using le_mul_of_one_le_left z.im_pos.le one

def sub : PowerSeries ℂ →+* PowerSeries ℂ :=
  (expand u.m u.hm).toRingHom.comp (rescale (root u.t ^ u.a))

lemma shows {f : ℍ → ℂ} {s : PowerSeries ℂ} (hf : Shows 1 s f) :
    Shows 1 (u.sub s) (f ∘ u.move) := by
  refine hf.substitute 1 u.move (root u.t ^ u.a) u.m u.hm (fun z => ?_)
  unfold Function.Periodic.qParam root
  rw [coe_move, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

def level := u.m * u.t^2

lemma pos : 0 < u.level := Nat.pos_of_ne_zero (mul_ne_zero u.hm (pow_ne_zero _ u.ht))

end Aff

lemma sl_action (γ : SL(2,ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / denom γ z := by
  rw [ModularGroup.sl_moeb,coe_smul_of_det_pos (by simp)]
  simp [num]

lemma sl_denom (γ : SL(2,ℤ)) (z : ℍ) :
    denom γ z = (γ 1 0 : ℂ)*z + (γ 1 1 : ℂ) := by simp [ModularGroup.denom_apply]

namespace Aff

variable (u : Aff)

open Matrix in
lemma conjugate {g : SL(2,ℤ)} (hg : g ∈ Γ(u.level)) :
    ∃ x : SL(2,ℤ), (u.m:ℂ)*(x 1 0) = (g 1 0 : ℂ) ∧
      (∀ z, denom x (u.move z) = denom g z) ∧ (∀ z : ℍ, x • u.move z = u.move (g • z)) := by
  obtain ⟨h,-,c,d⟩ := Gamma_mem.mp hg
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp c
  obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 1 - g 0 0) u.level).mp (by simp [d,h])
  unfold level at hk hr
  push_cast at hk hr
  rw [sub_eq_iff_eq_add] at hr
  let x : SL(2,ℤ) := ⟨!![g 0 0 + (u.a:ℤ)*u.t*k,
    (u.m:ℤ)*g 0 1 + (u.a:ℤ)*u.m*u.t*r - (u.a:ℤ)^2*k;
    (u.t:ℤ)^2*k, g 1 1 - (u.a:ℤ)*u.t*k], by
      refine Eq.trans ?_ g.property
      rw [det_fin_two,det_fin_two]
      simp [hk,hr]
      ring⟩
  have tn : (u.t:ℂ) ≠ 0 := by exact_mod_cast u.ht
  have de (z : ℍ) : denom x (u.move z) = denom g z := by
    rw [sl_denom,sl_denom]
    simp [x, hk, coe_move]
    field_simp
    ring
  refine ⟨x, by simp [x,hk,mul_assoc], de, fun z => ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_move,sl_action,sl_action,de,coe_move,
    div_eq_iff (denom_ne_zero g z),add_mul,mul_assoc,div_mul_cancel₀ _ (denom_ne_zero g z)]
  simp [x,sl_denom,hk,hr]
  field_simp
  ring

lemma sub_hol {s : PowerSeries ℂ} {w : ℕ} (hs : s ∈ hol 1 w)
    (hm : ∃ f, Shows 1 s f ∧ Moderate f) : u.sub s ∈ hol u.level w := by
  obtain ⟨f,hf⟩ := hs
  obtain ⟨g,hg,mg⟩ := hm
  obtain rfl := hg.unique hf
  refine (mg.pre _ u.move_high).hol_of_slash (u.shows hf) u.pos (fun g h => ?_)
  obtain ⟨x,-,de,e⟩ := u.conjugate h
  have he : ⇑f ∣[(w:ℤ)] x = ⇑f :=
    SlashInvariantForm.slash_action_eqn f _ ⟨x,Gamma_mem.mpr ⟨Subsingleton.elim ..,
      Subsingleton.elim ..,Subsingleton.elim ..,Subsingleton.elim ..⟩,rfl⟩
  funext z
  simpa only [SL_slash_apply,Function.comp_apply,de,e] using congrFun he (u.move z)

open EisensteinSeries OAI.NumberTheory.Transcendence.Exponential.ME.Modular

lemma defect (hm : Moderate E2) : (u.m:ℂ) • u.sub e2 - e2 ∈ hol u.level 2 := by
  refine (((hm.pre _ u.move_high).smul _).sub hm).hol_of_slash
    (((u.shows shows_e2).smul _).sub shows_e2) u.pos (fun g h => ?_)
  obtain ⟨x,c,de,e⟩ := u.conjugate h
  funext z
  have p := E2_slash g z
  have q := E2_slash x (u.move z)
  rw [SL_slash_apply,← c] at p
  rw [SL_slash_apply,de,e] at q
  simp only [SL_slash_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    Nat.cast_ofNat]
  linear_combination (u.m:ℂ) * q - p

lemma sub_qm (hm : Moderate E2) : u.sub e2 ∈ qm u.level 2 := by
  have mem := Submodule.add_mem _ (hol_le_qm (u.defect hm)) (e2_mem_qm _)
  have ne : (u.m:ℂ) ≠ 0 := by exact_mod_cast u.hm
  simpa [ne] using Submodule.smul_mem _ (u.m:ℂ)⁻¹ mem

def dil (m : ℕ) (hm : m ≠ 0) : Aff := ⟨m,1,0,hm,one_ne_zero⟩

def twist (t : ℕ) (ht : t ≠ 0) (a : ℕ) : Aff := ⟨1,t,a,one_ne_zero,ht⟩

lemma sub_dil (m : ℕ) (hm : m ≠ 0) (s) : (dil m hm).sub s = expand m hm s := by
  change expand _ hm (rescale (_^0) s) = _
  rw [pow_zero,rescale_one,RingHom.id_apply]

lemma sub_twist (t : ℕ) (ht : t ≠ 0) (a : ℕ) (s) :
    (twist t ht a).sub s = rescale (root t ^ a) s := by
  change expand _ one_ne_zero (rescale _ s) = _
  rw [expand_one]; rfl

end Aff
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Trace -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


lemma primitive_root {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp _ hn

lemma root_two : root 2 = -1 := by
  unfold root
  rw [show 2*π*I/(↑(2:ℕ)) = π*I by push_cast; ring, exp_pi_mul_I]

lemma roots_sum {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.range n, (root n ^ j)^k = if n ∣ k then (n:ℂ) else 0 := by
  simp_rw [pow_right_comm (root n) _ k]
  have h := primitive_root hn
  split
  · rename_i d
    rw [(h.pow_eq_one_iff_dvd k).mpr d]
    simp
  · rename_i d
    rw [geom_sum_eq (mt (h.pow_eq_one_iff_dvd k).mp d), pow_right_comm, h.pow_eq_one]
    simp

lemma trace_coeff {n : ℕ} (hn : n ≠ 0) (f : PowerSeries ℂ) (k : ℕ) :
    coeff k (∑ j ∈ Finset.range n, (Aff.twist n hn j).sub f) =
      (if n ∣ k then (n:ℂ) else 0) * coeff k f := by
  simp_rw [map_sum, Aff.sub_twist, coeff_rescale, ← Finset.sum_mul, roots_sum hn]

namespace RoughHecke

variable {B : ℕ} {a : ℕ → ℤ}

lemma series_ne (h : RoughHecke B a) : PowerSeries.mk a ≠ 0 := by
  intro e
  have := congrArg (coeff 1) e
  simp [h.one] at this

lemma series_odd (h : RoughHecke B a) :
    (Aff.twist 2 (by decide) 1).sub (intSeries a) = -intSeries a := by
  ext n
  rw [Aff.sub_twist,root_two,pow_one,coeff_rescale,map_neg,coeff_intSeries]
  rcases Nat.even_or_odd n with e|o
  · have := h.support n ⟨2,Nat.prime_two⟩ e.two_dvd h.two_le
    simp [this]
  · rw [o.neg_one_pow,neg_one_mul]

lemma trace (h : RoughHecke B a) {l : ℕ} (hl : l.Prime) (hb : B < l) :
    a l • (l • (Aff.dil l hl.ne_zero).sub (intSeries a)) =
      l^2 • (Aff.dil (l^2) (pow_ne_zero _ hl.ne_zero)).sub (intSeries a) +
      ∑ j ∈ Finset.range l, (Aff.twist l hl.ne_zero j).sub (intSeries a) := by
  ext n
  rw [map_zsmul,map_nsmul,map_add,map_nsmul,trace_coeff,
    Aff.sub_dil,Aff.sub_dil,nsmul_eq_mul,nsmul_eq_mul,zsmul_eq_mul]
  by_cases d : l ∣ n
  · obtain ⟨m,rfl⟩ := d
    have r := h.hecke ⟨l,hl⟩ hb m
    change a (l*m) = _ at r
    rw [coeff_expand_mul,coeff_expand,coeff_intSeries,ite_eq_left (dvd_mul_right ..),
      coeff_intSeries,coeff_intSeries,r,sq,
      Nat.mul_div_mul_left _ _ hl.pos]
    by_cases dm : l ∣ m <;> simp [mul_dvd_mul_iff_left hl.ne_zero, dm] <;> ring
  · rw [coeff_expand,coeff_expand,ite_eq_right d,ite_eq_right d,
      ite_eq_right (fun e => d (dvd_trans (dvd_pow_self _ (by decide)) e))]
    ring

end RoughHecke

lemma Shows.nsmul {h : ℝ} {f : ℍ → ℂ} {s} (hf : Shows h s f) (n : ℕ) :
    Shows h (n • s) (n • f) := by
  simpa only [Nat.cast_smul_eq_nsmul] using hf.smul (n:ℂ)

lemma Shows.zsmul {h : ℝ} {f : ℍ → ℂ} {s} (hf : Shows h s f) (n : ℤ) :
    Shows h (n • s) (n • f) := by
  simpa only [Int.cast_smul_eq_zsmul] using hf.smul (n:ℂ)

lemma Shows.sum {h : ℝ} {α : Type} (t : Finset α)
    (s : α → PowerSeries ℂ) (f : α → ℍ → ℂ)
    (hf : ∀ i ∈ t, Shows h (s i) (f i)) : Shows h (∑ i ∈ t, s i) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero h
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun _ h => hf _ (Finset.mem_insert_of_mem h))

lemma RoughHecke.trace_fn {B : ℕ} {a : ℕ → ℤ} (h : RoughHecke B a)
    {f : ℍ → ℂ} (hf : Shows 1 (intSeries a) f)
    {l : ℕ} (hl : l.Prime) (hb : B < l) :
    a l • (l • (f ∘ (Aff.dil l hl.ne_zero).move)) =
      l^2 • (f ∘ (Aff.dil (l^2) (pow_ne_zero _ hl.ne_zero)).move) +
      ∑ j ∈ Finset.range l, (f ∘ (Aff.twist l hl.ne_zero j).move) := by
  refine (((Aff.shows _ hf).nsmul l).zsmul (a l)).unique ?_
  rw [h.trace hl hb]
  exact ((Aff.shows _ hf).nsmul _).add (.sum _ _ _ fun _ _ => Aff.shows _ hf)

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Alphabet -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


namespace Alphabet

private abbrev A := ↥(algebraicClosure ℚ ℂ)

private def zeta (n : ℕ) (hn : n ≠ 0) : A :=
  ⟨root n, IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    (by rw [(primitive_root hn).pow_eq_one]; exact isIntegral_one)⟩

private lemma primitive (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (zeta n hn) n :=
  IsPrimitiveRoot.of_map_of_injective (f := (algebraicClosure ℚ ℂ).val)
    (primitive_root hn) Subtype.val_injective

private def Fix (N : ℕ) (σ : A ≃ₐ[ℚ] A) : Prop :=
  ∀ z, z^N = 1 → σ z = z

private lemma action (N l j : ℕ) (hn : N ≠ 0) (hl : l ≠ 0)
    (hc : N.Coprime l) (hj : j.Coprime l) :
    ∃ σ : A ≃ₐ[ℚ] A, Fix N σ ∧ ∀ z, z^l = 1 → σ z = z^j := by
  obtain ⟨k,kn,kl⟩ := Nat.chineseRemainder hc 1 j
  have ck : k.Coprime (N*l) := Nat.Coprime.mul_right
    (kn.gcd_eq.trans (by simp)) (kl.gcd_eq.trans hj)
  let n := N*l
  have : NeZero n := ⟨mul_ne_zero hn hl⟩
  let x := zeta n (NeZero.ne n)
  have p : IsPrimitiveRoot x n := primitive n _
  have conj : IsConjRoot ℚ (x^k) x :=
    (Polynomial.cyclotomic_eq_minpoly_rat (p.pow_of_coprime k ck) (NeZero.pos n)).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos n))
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have := IsAlgClosure.normal ℚ A
  obtain ⟨σ,e⟩ := conj.exists_algEquiv
  have all (m r : ℕ) (h : m ∣ n) (kr : k ≡ r [MOD m]) (z : A) (hz : z^m = 1) :
      σ z = z^r := by
    have zz : z^n = 1 := by obtain ⟨u,e⟩ := h; rw [e,pow_mul,hz,one_pow]
    have zk : σ z = z^k := by
      obtain ⟨a,_,rfl⟩ := p.eq_pow_of_pow_eq_one zz
      rw [map_pow,e,pow_right_comm]
    have mod (a : ℕ) : z^a = z^(a % m) := by
      conv_lhs => rw [← Nat.mod_add_div a m,pow_add,pow_mul,hz,one_pow,mul_one]
    exact zk.trans ((mod k).trans ((congrArg (fun b => z^b) kr).trans (mod r).symm))
  exact ⟨σ,fun z h => (all _ _ (dvd_mul_right ..) kn z h).trans (pow_one _),
    all _ _ (dvd_mul_left ..) kl⟩

variable {α : Type}

private def span (L : (α → A) →ₗ[A] ℂ) (N : ℕ) : Submodule A (α → A) :=
  Submodule.span A {x | L x = 0 ∧ ∀ σ, Fix N σ → σ ∘ x = x}

private lemma span_mono (L : (α → A) →ₗ[A] ℂ) {n m : ℕ} (h : n ∣ m) :
    span L n ≤ span L m :=
  Submodule.span_mono (fun _ ⟨e,k⟩ => ⟨e, fun σ hs => k σ (fun z hz => hs z (by
    obtain ⟨r,rfl⟩ := h
    rw [pow_mul,hz,one_pow]))⟩)

private lemma span_eval {L : (α → A) →ₗ[A] ℂ} {N σ} (hs : Fix N σ) {x} (hx : x ∈ span L N) :
    L (σ ∘ x) = 0 := by
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem x hx => rw [hx.2 _ hs]; exact hx.1
  | zero => rw [show σ ∘ (0 : α → A) = 0 from funext fun _ => map_zero _, map_zero]
  | add x y _ _ hx hy =>
    rw [show σ ∘ (x+y) = σ ∘ x + σ ∘ y from funext fun _ => map_add ..,
      map_add,hx,hy,add_zero]
  | smul a x _ hx =>
    rw [show σ ∘ (a • x) = σ a • (σ ∘ x) from funext fun _ => map_mul ..,
      map_smul,hx,smul_zero]

variable [Fintype α]

private lemma stable (L : (α → A) →ₗ[A] ℂ) :
    ∃ N, N ≠ 0 ∧ ∀ l, l ≠ 0 → span L l ≤ span L N := by
  let s := span L '' {n | n ≠ 0}
  obtain ⟨_,⟨N,hN,rfl⟩,max⟩ := wellFounded_gt.has_min s ⟨_,1,one_ne_zero,rfl⟩
  refine ⟨N,hN,fun l hl => ?_⟩
  have e := (span_mono L (dvd_mul_right N l)).eq_of_not_lt
    (max _ ⟨N*l,mul_ne_zero hN hl,rfl⟩)
  rw [e]
  exact span_mono L (dvd_mul_left ..)

private lemma rotate (c : α → ℂ) :
    ∃ N, ∀ l, l.Prime → N < l →
      ∀ (v : ℕ → α) (z : A), z^l = 1 →
      (∑ i ∈ Finset.range l, (z:ℂ)^i * c (v i)) = 0 →
      ∀ j, j.Coprime l → (∑ i ∈ Finset.range l, ((z:ℂ)^j)^i * c (v i)) = 0 := by
  classical
  let L : (α → A) →ₗ[A] ℂ := ∑ i, (LinearMap.proj i).smulRight (c i)
  obtain ⟨N,hN,stable⟩ := stable L
  refine ⟨N,fun l hl lt v z hz h j hj => ?_⟩
  have hc : l.Coprime N := hl.coprime_iff_not_dvd.mpr
    (fun d => lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) d))
  obtain ⟨σ,hs,k⟩ := action N l j hN hl.ne_zero hc.symm hj
  let x (r : A) := ∑ i ∈ Finset.range l, (Pi.single (v i) (r^i) : α → A)
  have act (τ : A ≃ₐ[ℚ] A) : τ ∘ x z = x (τ z) := by
    funext a
    simp [x, Finset.sum_apply, Pi.single_apply, apply_ite τ]
  have eval (r : A) : L (x r) = ∑ i ∈ Finset.range l, (r:ℂ)^i * c (v i) := by
    unfold x; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [L,LinearMap.sum_apply,Pi.single_apply,ite_smul]
    rfl
  have mem : x z ∈ span L l :=
    Submodule.subset_span ⟨(eval z).trans h,fun τ ht => by rw [act,ht z hz]⟩
  have zero := span_eval hs (stable l hl.ne_zero mem)
  rw [act,k z hz,eval] at zero
  exact zero

private lemma recover (a : ℕ → ℂ) {l : ℕ} (hl : l.Prime) {z : ℂ} (hz : IsPrimitiveRoot z l)
    (h : ∀ j, j.Coprime l → (∑ i ∈ Finset.range l, (z^j)^i * a i) = 0)
    (k : ℕ) (hk : k < l) :
    ∑ i ∈ Finset.range l, a i = l * a k := by
  let s := Finset.range l
  calc
    _ = ∑ j ∈ s, (z^k)⁻¹ ^ j * (∑ i ∈ s, (z^j)^i * a i) := by
      symm
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hl.pos)]
      · simp [s]
      · intro j hj ne
        rw [h, mul_zero]
        exact (hl.coprime_iff_not_dvd.mpr (fun d =>
          (Finset.mem_range.mp hj).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) d))).symm
    _ = ∑ i ∈ s, (∑ j ∈ s, (z^i / z^k)^j) * a i := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [div_eq_inv_mul,mul_pow,mul_assoc,pow_right_comm z j i]
    _ = _ := by
      have nz := pow_ne_zero k (hz.ne_zero hl.ne_zero)
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
      · simp [s, nz]
      · intro i hi ne
        rw [geom_sum_eq,div_pow,pow_right_comm z i l,pow_right_comm z k l,hz.pow_eq_one]
        · simp
        · exact fun e => ne (hz.pow_inj (Finset.mem_range.mp hi) hk ((div_eq_one_iff_eq nz).mp e))

theorem rigid (c : α → ℂ) :
    ∃ N, ∀ l, l.Prime → N < l →
      ∀ z : ℂ, IsPrimitiveRoot z l →
      ∀ v : ℕ → α, (∑ i ∈ Finset.range l, z^i * c (v i)) = 0 →
      ∀ i < l, c (v i) = c (v 0) := by
  obtain ⟨N,p⟩ := rotate c
  refine ⟨N,fun l hl b z hz v h i hi => ?_⟩
  let r : A := ⟨z,IsIntegral.of_pow hl.pos (by rw [hz.pow_eq_one]; exact isIntegral_one)⟩
  have eq := recover (fun j => c (v j)) hl hz (p l hl b v r (Subtype.ext hz.pow_eq_one) h)
  exact mul_left_cancel₀ (show (l:ℂ) ≠ 0 by exact_mod_cast hl.ne_zero)
    ((eq i hi).symm.trans (eq 0 hl.pos))

end Alphabet
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Rank -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open Module

variable {M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {d e : ℕ}

structure Thin (M : Type) [AddCommGroup M] [Module ℂ M] (d : ℕ) : Prop where
  finite : FiniteDimensional ℂ M
  rank_le : finrank ℂ M ≤ d

namespace Thin

lemma mono (h : Thin M d) (hle : d ≤ e) : Thin M e :=
  ⟨h.finite,h.rank_le.trans hle⟩

lemma of_injective (h : Thin N d) (f : M →ₗ[ℂ] N) (hf : Function.Injective f) :
    Thin M d := by
  have := h.finite
  exact ⟨FiniteDimensional.of_injective f hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans h.rank_le⟩

lemma of_le {V W : Submodule ℂ M} (h : Thin W d) (hle : V ≤ W) : Thin V d :=
  h.of_injective _ (Submodule.inclusion_injective hle)

lemma map {V : Submodule ℂ M} (h : Thin V d) (f : M →ₗ[ℂ] N) :
    Thin (V.map f) d := by
  have := h.finite
  exact ⟨inferInstance,(Submodule.finrank_map_le f V).trans h.rank_le⟩

lemma sup {V W : Submodule ℂ M} (h : Thin V d) (h' : Thin W e) :
    Thin (↥(V ⊔ W)) (d+e) := by
  have := h.finite
  have := h'.finite
  refine ⟨inferInstance, le_trans ?_ (add_le_add h.rank_le h'.rank_le)⟩
  rw [← V.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right ..

variable {ι : Type}

lemma finSup (s : Finset ι) (V : ι → Submodule ℂ M)
    (h : ∀ i ∈ s, Thin (V i) d) : Thin (↥(s.sup V)) (d*s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sup_empty]
      exact ⟨inferInstance,by simp⟩
  | insert i s hi ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.mul_succ, add_comm]
      exact (h i (by simp)).sup (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma of_probe (s : Finset ι) (test : ι → M →ₗ[ℂ] ℂ)
    (h : ∀ x, (∀ i ∈ s, test i x = 0) → x = 0) :
    Thin M s.card := by
  have target : Thin (s → ℂ) s.card := ⟨inferInstance, by simp⟩
  refine target.of_injective (LinearMap.pi fun i => test i) ?_
  rw [injective_iff_map_eq_zero]
  exact fun x hx => h x (fun i hi => congrFun hx ⟨i,hi⟩)



lemma sample (h : Thin M d) (test : ι → M →ₗ[ℂ] ℂ) (B : AddSubgroup ℂ)
    (pivot : ∀ x, (∃ i, test i x ≠ 0) →
      ∃ j, test j x ≠ 0 ∧ ∀ i, ∀ c ∈ B, c / test j x * test i x ∈ B) :
    ∃ s : Finset ι, s.card ≤ d ∧
      ∀ x, (∀ i ∈ s, test i x ∈ B) → ∀ i, test i x ∈ B := by
  classical
  induction d using Nat.strong_induction_on generalizing M with
  | ind d ih =>
    by_cases hall : ∀ x i, test i x = 0
    · exact ⟨∅, by simp, fun x _ i => by rw [hall]; exact B.zero_mem⟩
    push Not at hall
    obtain ⟨y,hy⟩ := hall
    obtain ⟨j,hj,hscale⟩ := pivot y hy
    have := h.finite
    let K := LinearMap.ker (test j)
    have lt : finrank ℂ K < d := by
      refine (Submodule.finrank_lt (s := K) ?_).trans_le h.rank_le
      intro e
      have : y ∈ K := e.symm ▸ Submodule.mem_top
      exact hj this
    obtain ⟨s,card,hs⟩ := ih _ lt (M := K) ⟨inferInstance, le_rfl⟩
      (fun i => (test i).comp K.subtype) (fun x => pivot x)
    refine ⟨insert j s, (Finset.card_insert_le ..).trans (by omega), fun x hx i => ?_⟩
    let z := (test j x / test j y) • y
    have hz (i) : test i z ∈ B := by
      unfold z
      rw [map_smul, smul_eq_mul]
      exact hscale i _ (hx j (Finset.mem_insert_self ..))
    have hk : x - z ∈ K := by
      change test j (x - _ • y) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hj, sub_self]
    have he : test i (x-z) ∈ B := hs ⟨x-z,hk⟩ (fun a ha => by
      change test a (x-z) ∈ B
      rw [map_sub]
      exact B.sub_mem (hx a (Finset.mem_insert_of_mem ha)) (hz a)) i
    rw [← sub_add_cancel x z, map_add]
    exact B.add_mem he (hz i)

lemma sample_zero (h : Thin M d) (test : ι → M →ₗ[ℂ] ℂ) :
    ∃ s : Finset ι, s.card ≤ d ∧ ∀ x, (∀ i ∈ s, test i x = 0) → ∀ i, test i x = 0 := by
  simpa using h.sample test ⊥ (fun _ ⟨i,hi⟩ => ⟨i,hi,by simp⟩)

end Thin




open UpperHalfPlane CongruenceSubgroup ModularForm MatrixGroups


lemma thin_one (k : ℕ) : Thin (ModularForm 𝒮ℒ k) (k+1) := by
  refine ⟨inferInstance,?_⟩
  rcases Nat.even_or_odd k with h|h
  · rw [finrank_eq_of_rank_eq (dimension_level_one k h)]
    split <;> omega
  · have e : Module.rank ℂ (ModularForm 𝒮ℒ k) = ↑(0:ℕ) := by
      rw [Nat.cast_zero]
      exact levelOne_odd_weight_rank_zero (by exact_mod_cast h)
    rw [finrank_eq_of_rank_eq e]
    exact Nat.zero_le _

def indexCost (G : Subgroup (GL (Fin 2) ℝ)) : ℕ :=
  Nat.card (𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ)

def mEval (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne] (k : ℤ) (z : ℍ) :
    ModularForm G k →ₗ[ℂ] ℂ where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma thin_modular (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne]
    [G.IsFiniteRelIndex 𝒮ℒ] (k : ℕ) :
    Thin (ModularForm G k) (k * indexCost G + 1) := by
  have t := thin_one (k * indexCost G)
  rw [Nat.cast_mul] at t
  obtain ⟨s,hs,ht⟩ := t.sample_zero (mEval _ _)
  refine (Thin.of_probe s (mEval G k) ?_).mono hs
  intro f hf
  have hn : ModularForm.norm 𝒮ℒ f = 0 := by
    ext z
    refine ht (ModularForm.norm 𝒮ℒ f) ?_ z
    intro x hx
    change ModularForm.norm 𝒮ℒ f x = 0
    rw [ModularForm.coe_norm, Finset.prod_apply, Finset.prod_eq_zero_iff]
    use (⟦(1 : 𝒮ℒ)⟧)
    simp [show f x = 0 from hf x hx]
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff ..).mp hn)

lemma thin_hol (n : ℕ) [NeZero n] (w : ℕ) :
    Thin (hol n w) (w * indexCost Γ(n) + 1) := by
  choose val hv using fun x : hol n w => mem_hol.mp x.property
  let ev : hol n w →ₗ[ℂ] ModularForm Γ(n) w :=
    { toFun := val
      map_add' x y := DFunLike.coe_injective
        ((hv (x+y)).unique ((hv x).add (hv y)))
      map_smul' c x := DFunLike.coe_injective
        ((hv (c • x)).unique ((hv x).smul c)) }
  refine (thin_modular _ w).of_injective ev ?_
  intro x y h
  change val x = val y at h
  exact Subtype.ext (((show Shows 1 x (val y) by rw [← h]; exact hv x)).series_unique
    (hv y) one_pos)

lemma thin_qm (n : ℕ) [NeZero n] (w : ℕ) :
    Thin (qm n w) ((w * indexCost Γ(n) + 1) * (w+1)) := by
  let S (i : ℕ) := (hol n (w-2*i)).map (LinearMap.mulLeft ℂ (e2^i))
  have h i : Thin (S i) (w * indexCost Γ(n) + 1) :=
    ((thin_hol n _).map _).mono (by gcongr; exact Nat.sub_le ..)
  have hs := Thin.finSup (Finset.range (w+1)) S (fun i _ => h i)
  rw [Finset.card_range] at hs
  refine hs.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,k,e,g,hg,rfl⟩
  refine (Finset.le_sup (f := S) (Finset.mem_range.mpr (show i < w+1 by omega))) ?_
  exact ⟨g, by rwa [show w-2*i=k by omega], rfl⟩

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Gauge -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries CongruenceSubgroup

structure Gauge where
  v : AbsoluteValue ℂ ℝ
  p : Nat.Primes
  hv : IsNonarchimedean v
  hp : v p.val = (p.val:ℝ)⁻¹
  N : ℕ
  D : ℕ
  L : ℕ
  C : ℕ
  hN : 0 < N
  hD : 0 < D
  hL : L ≠ 0
  hC : 1 ≤ C

namespace Gauge

variable (g : Gauge)


abbrev Tube := ℕ → PowerSeries ℂ

def u (n : ℕ) := 1 + g.D * n

def scale (w : ℕ) : PowerSeries ℂ →ₗ[ℂ] Tube where
  toFun f i := (g.u i : ℂ)^w • f
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

def piece (w : ℕ) : Submodule ℂ Tube :=
  (qm g.N w).map (g.scale w)

def span (d : ℕ) : Submodule ℂ Tube :=
  (Finset.range (d+1)).sup g.piece

lemma scale_apply (w : ℕ) (f : PowerSeries ℂ) (i : ℕ) :
    g.scale w f i = (g.u i : ℂ)^w • f := rfl

lemma scale_mul (v w : ℕ) (f h : PowerSeries ℂ) :
    g.scale (v+w) (f*h) = g.scale v f * g.scale w h := by
  funext i
  rw [Pi.mul_apply, scale_apply, scale_apply, scale_apply, pow_add, smul_mul_assoc,
    mul_smul_comm, mul_smul]

variable {g} {d e w m n : ℕ} {f : PowerSeries ℂ} {x y : Tube}

lemma scale_mem (hf : f ∈ qm g.N w) (hle : w ≤ d) :
    g.scale w f ∈ g.span d :=
  (Finset.le_sup (f := g.piece) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))) ⟨_,hf,rfl⟩

lemma span_le {S : Submodule ℂ Tube}
    (h : ∀ w ≤ d, ∀ f ∈ qm g.N w, g.scale w f ∈ S) :
    g.span d ≤ S := by
  apply Finset.sup_le
  rintro w hw _ ⟨f,hf,rfl⟩
  exact h w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)) f hf

lemma span_mono (h : d ≤ e) : g.span d ≤ g.span e :=
  span_le fun _ hw _ hf => scale_mem hf (hw.trans h)

lemma span_mul (hx : x ∈ g.span d) (hy : y ∈ g.span e) :
    x*y ∈ g.span (d+e) := by
  refine span_le (S := (g.span (d+e)).comap (LinearMap.mulRight ℂ y)) ?_ hx
  intro v hv f hf
  refine span_le (S := (g.span (d+e)).comap (LinearMap.mulLeft ℂ (g.scale v f))) ?_ hy
  intro w hw h hh
  change g.scale v f * g.scale w h ∈ g.span _
  rw [← scale_mul]
  exact scale_mem (qm_mul hf hh) (Nat.add_le_add hv hw)

lemma span_thin (g : Gauge) (d : ℕ) :
    Thin (g.span d) ((indexCost Γ(g.N) + 1) * (d+1)^3) := by
  have : NeZero g.N := ⟨g.hN.ne'⟩
  rw [pow_succ, sq, ← mul_assoc, ← mul_assoc]
  conv_rhs => rhs; rw [← Finset.card_range (d+1)]
  apply Thin.finSup
  intro i hi
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((thin_qm g.N i).map _).mono (Nat.mul_le_mul ?_ (by omega))
  nlinarith

def radius (g : Gauge) (m : ℕ) := (g.p.val : ℝ)⁻¹^m

lemma radius_nonneg : 0 ≤ g.radius m := by unfold radius; positivity

def ball (g : Gauge) (m : ℕ) : AddSubgroup ℂ where
        carrier := {z | g.v z ≤ g.radius m}
        zero_mem' := by simp [radius_nonneg]
  /- -/ add_mem' ha hb := (g.hv _ _).trans (max_le ha hb)
        neg_mem' ha := (g.v.map_neg _).trans_le ha

lemma mem_ball {z : ℂ} : z ∈ g.ball m ↔ g.v z ≤ g.radius m := Iff.rfl

lemma ball_int (g : Gauge) (z : ℤ) : (z:ℂ) ∈ g.ball 0 := by
  simpa using (g.ball 0).zsmul_mem (show (1:ℂ) ∈ g.ball 0 by simp [mem_ball,radius]) z

lemma ball_mul {a b} (ha : a ∈ g.ball m) (hb : b ∈ g.ball n) :
    a * b ∈ g.ball (m+n) := by
  rw [mem_ball, map_mul, radius, pow_add]
  exact mul_le_mul ha hb (g.v.nonneg _) radius_nonneg

def ideal (g : Gauge) (m : ℕ) : AddSubgroup Tube where
        carrier := {x | ∀ i n, coeff n (x i) ∈ g.ball m}
        zero_mem' := by simp
  /- -/ add_mem' hx hy i n := by
          rw [Pi.add_apply,map_add]
          exact (g.ball m).add_mem (hx i n) (hy i n)
        neg_mem' hx i n := by
          rw [Pi.neg_apply,map_neg]
          exact (g.ball m).neg_mem (hx i n)

lemma ideal_mul (hx : x ∈ g.ideal m) (hy : y ∈ g.ideal n) :
    x*y ∈ g.ideal (m+n) := by
  intro i j
  rw [Pi.mul_apply, coeff_mul]
  exact sum_mem fun _ _ => ball_mul (hx _ _) (hy _ _)

lemma pp (g : Gauge) : (1:ℝ) < g.p.val := by exact_mod_cast g.p.property.one_lt

lemma ideal_anti (h : n ≤ m) : g.ideal m ≤ g.ideal n :=
  fun _ hx i j => mem_ball.mpr ((mem_ball.mp (hx i j)).trans
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ g.pp.le) h))

def budget (g : Gauge) (d : ℕ) : AddSubgroup Tube where
        carrier := {x | x ∈ g.ideal 0 ∧
          ∀ m, ∃ X ∈ g.span (g.C * (d+m)), x - X ∈ g.ideal (m+1)}
        zero_mem' := ⟨zero_mem _, fun _ => ⟨0,zero_mem _,by simp⟩⟩
  /- -/ add_mem' := by
          rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
          refine ⟨add_mem hx hy, fun m => ?_⟩
          obtain ⟨X,hX,kX⟩ := fx m
          obtain ⟨Y,hY,kY⟩ := fy m
          exact ⟨X+Y,add_mem hX hY,by rw [add_sub_add_comm]; exact add_mem kX kY⟩
        neg_mem' := by
          rintro _ ⟨hx,fx⟩
          refine ⟨neg_mem hx, fun m => ?_⟩
          obtain ⟨X,hX,kX⟩ := fx m
          exact ⟨-X,neg_mem hX,by rw [← neg_sub']; exact neg_mem kX⟩

lemma budget_mono (h : d ≤ e) : g.budget d ≤ g.budget e :=
  fun _ hx => ⟨hx.1, fun m =>
    let ⟨X,hX,kX⟩ := hx.2 m; ⟨X,span_mono (by gcongr) hX,kX⟩⟩

lemma budget_mem (h : x ∈ g.ideal 0) (hx : x ∈ g.span d) : x ∈ g.budget d :=
  ⟨h, fun m => ⟨x,span_mono (by nlinarith [g.hC]) hx,by simp⟩⟩

lemma budget_mul (hx : x ∈ g.budget d) (hy : y ∈ g.budget e) :
    x * y ∈ g.budget (d+e) := by
  refine ⟨ideal_mul hx.1 hy.1, fun m => ?_⟩
  let T := g.span (g.C * (d+e+m))
  let R := g.ideal (m+1)
  have piece (i) (hi : i ≤ m) (X) (hX : X ∈ g.span (g.C * (d+i)))
      (kX : X ∈ g.ideal i) :
      ∃ Z ∈ T, X*y - Z ∈ R := by
    obtain ⟨Y,hY,kY⟩ := hy.2 (m-i)
    refine ⟨X*Y,span_mono (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)) (span_mul hX hY),?_⟩
    rw [← mul_sub]
    exact ideal_anti (by omega) (ideal_mul kX kY)
  choose X hX kX using hx.2
  have step (i) (hi : i ≤ m) : ∃ Z ∈ T, X i * y - Z ∈ R := by
    induction i with
    | zero =>
      refine piece 0 hi _ (hX 0) ?_
      simpa using sub_mem hx.1 (ideal_anti (Nat.zero_le _) (kX 0))
    | succ i ih =>
      obtain ⟨A,hA,kA⟩ := ih (by omega)
      obtain ⟨B,hB,kB⟩ := piece _ hi _ (sub_mem (hX _) (span_mono (by gcongr; omega) (hX i)))
        (by simpa using sub_mem (kX i) (ideal_anti (Nat.le_succ _) (kX (i+1))))
      refine ⟨A+B,add_mem hA hB,?_⟩
      rw [sub_mul] at kB
      convert add_mem kA kB using 1
      abel
  obtain ⟨Z,hZ,kZ⟩ := step m le_rfl
  exact ⟨Z,hZ,by simpa [sub_mul] using add_mem (ideal_mul (kX m) hy.1) kZ⟩

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Price -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries

def Growth (f : ZSer) (d : ℕ) : Prop :=
  ∀ n, |coeff n f| ≤ ((n:ℤ)+2)^d

namespace Growth

variable {x y : ZSer} {d e : ℕ}

lemma mono (h : Growth x d) (hle : d ≤ e) : Growth x e :=
  fun n => (h n).trans (pow_le_pow_right₀ (by omega) hle)

lemma one : Growth 1 0 := fun n => by cases n <;> simp [coeff_one]

lemma sub (hx : Growth x d) (hy : Growth y d) : Growth (x-y) (d+1) := by
  intro n
  rw [map_sub, pow_succ]
  refine (abs_sub _ _).trans ((add_le_add (hx n) (hy n)).trans ?_)
  rw [← mul_two]
  gcongr
  omega

lemma mul (hx : Growth x d) (hy : Growth y e) :
    Growth (x*y) (d+e+1) := by
  intro n
  rw [coeff_mul, pow_succ']
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ (((n:ℤ)+2)^(d+e)) ?_).trans ?_)
  · intro z hz
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    rw [abs_mul]
    refine (mul_le_mul (hx _) (hy _) (abs_nonneg _) (by positivity)).trans
      (show _ ≤ ((n:ℤ)+2)^(d+e) from ?_)
    rw [pow_add]
    gcongr <;> omega
  · rw [nsmul_eq_mul, Finset.Nat.card_antidiagonal]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

lemma sum {ι : Type} {s : Finset ι} (hs : s.card ≤ 2^d) (f : ι → ZSer)
    (h : ∀ i ∈ s, Growth (f i) e) :
    Growth (∑ i ∈ s, f i) (e+d) := by
  intro n
  rw [map_sum, add_comm e, pow_add]
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun i hi => h i hi n)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((show (s.card:ℤ) ≤ 2^d by exact_mod_cast hs).trans
    (pow_le_pow_left₀ (by omega) (by omega) d)) (by positivity)

lemma smul {c : ℤ} (h : Growth x e) (hc : |c| ≤ 2^d) :
    Growth (c • x) (e+d) := by
  intro n
  rw [map_zsmul, zsmul_eq_mul, Int.cast_id, abs_mul, add_comm e, pow_add]
  exact mul_le_mul (hc.trans (pow_le_pow_left₀ (by omega) (by omega) d))
    (h _) (abs_nonneg _) (by positivity)

end Growth

namespace Gauge

variable (g : Gauge)

def wrap (w : ℕ) : ZSer →+ Tube :=
  (g.scale w).toAddMonoidHom.comp
    ((expand g.L g.hL).toRingHom.comp castS).toAddMonoidHom

lemma wrap_mul (v w : ℕ) (x y : ZSer) :
    g.wrap (v+w) (x*y) = g.wrap v x * g.wrap w y := by
  change g.scale _ (expand _ g.hL (castS (x*y))) = _
  rw [map_mul,map_mul,scale_mul]; rfl

lemma wrap_integral (w : ℕ) (x : ZSer) : g.wrap w x ∈ g.ideal 0 := by
  intro i n
  change coeff _ (g.scale _ (expand _ g.hL (castS x)) _) ∈ _
  rw [scale_apply,map_smul,coeff_expand]
  split
  · rw [coeff_castS]
    simpa using g.ball_int ((g.u i : ℤ)^w * coeff (n/g.L) x)
  · simp

def probe (i n : ℕ) : Tube →ₗ[ℂ] ℂ :=
  (coeff (g.L*n)).comp (LinearMap.proj i)

lemma probe_wrap (w : ℕ) (x : ZSer) (i n : ℕ) :
    g.probe i n (g.wrap w x) = (g.u i : ℂ)^w * ↑(coeff n x) := by
  change coeff _ (g.scale _ (expand _ g.hL (castS x)) _) = _
  rw [scale_apply,map_smul,coeff_expand_mul,coeff_castS,smul_eq_mul]

structure Price (w : ℕ) (x : ZSer) (d : ℕ) : Prop where
  le : w ≤ d
  growth : Growth x d
  mem : g.wrap w x ∈ g.budget d

namespace Price

variable {g} {v w d e : ℕ} {x y : ZSer}

lemma of_qm (h : w ≤ d) (hx : Growth x d)
    (hm : expand g.L g.hL (castS x) ∈ qm g.N w) :
    g.Price w x d :=
  ⟨h, hx, budget_mem (g.wrap_integral _ _) (scale_mem hm h)⟩

lemma one (g : Gauge) : g.Price 0 1 0 :=
  of_qm le_rfl .one (by rw [map_one, map_one]; exact qm_one _)

lemma mono (h : g.Price w x d) (hle : d ≤ e) : g.Price w x e :=
  ⟨h.le.trans hle, h.growth.mono hle, budget_mono hle h.mem⟩

lemma mul (hx : g.Price v x d) (hy : g.Price w y e) :
    g.Price (v+w) (x*y) (d+e+1) :=
  ⟨Nat.le_succ_of_le (Nat.add_le_add hx.le hy.le), hx.growth.mul hy.growth, by
    rw [wrap_mul]
    exact budget_mono (Nat.le_succ _) (budget_mul hx.mem hy.mem)⟩

lemma pow (h : g.Price w x d) (n : ℕ) :
    g.Price (w*n) (x^n) ((d+1)*n) := by
  induction n with
  | zero => simpa using one g
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ, ← add_assoc]
    exact ih.mul h

lemma smul {c : ℤ} (h : g.Price w x d) (hc : |c| ≤ 2^e) :
    g.Price w ((c:ZSer) * x) (d+e) := by
  rw [← zsmul_eq_mul]
  exact ⟨Nat.le_add_right_of_le h.le, h.growth.smul hc, by
    rw [map_zsmul]
    exact budget_mono (Nat.le_add_right ..) ((g.budget d).zsmul_mem h.mem c)⟩

lemma sum {α : Type} {s : Finset α} (hs : s.card ≤ 2^e) (f : α → ZSer) (hle : w ≤ d)
    (h : ∀ i ∈ s, g.Price w (f i) d) :
    g.Price w (∑ i ∈ s, f i) (d+e) :=
  ⟨Nat.le_add_right_of_le hle, .sum hs f (fun i hi => (h i hi).growth), by
    rw [map_sum]
    exact budget_mono (Nat.le_add_right ..) (sum_mem fun i hi => (h i hi).mem)⟩

end Price

open OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

structure Anchor (d : ℕ) : Prop where
  first : g.Price 2 anomaly d
  second : g.Price 12 tower d
  third : g.Price 12 disc d

variable {g} {d e v k : ℕ} {f : ZSer}

lemma Anchor.mono (h : g.Anchor d) (hle : d ≤ e) : g.Anchor e :=
  ⟨h.first.mono hle,h.second.mono hle,h.third.mono hle⟩

end Gauge

def cube (k : ℕ) : Finset Quad :=
  let s := Finset.range k
  (s ×ˢ s ×ˢ s ×ˢ s).map
    ⟨fun (a,b,c,d) => ⟨a,b,c,d⟩,by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp⟩

lemma card_cube (k : ℕ) : (cube k).card = k^4 := by simp [cube]; ring

lemma cube_lt {k : ℕ} {x : Quad} (h : x ∈ cube k) :
    x.i < k ∧ x.j < k ∧ x.k < k ∧ x.l < k := by
  obtain ⟨⟨a,b,c,d⟩,hh,rfl⟩ := Finset.mem_map.mp h
  simp only [Finset.mem_product, Finset.mem_range] at hh
  exact hh

namespace Gauge

lemma term_price {g : Gauge} {d v k : ℕ} (ha : g.Anchor d) {f : ZSer}
    (hf : g.Price v f d) {x : Quad} (hx : x ∈ cube k) :
    g.Price (x.wt v) (x.term f) (4 * ((d+1)*k + 1)) := by
  refine ((((ha.first.pow x.i).mul (ha.second.pow x.j)).mul (ha.third.pow x.k)).mul
    (hf.pow x.l)).mono ?_
  obtain ⟨a,b,c,e⟩ := cube_lt hx
  have := Nat.mul_le_mul_left (d+1) a.le
  have := Nat.mul_le_mul_left (d+1) b.le
  have := Nat.mul_le_mul_left (d+1) c.le
  have := Nat.mul_le_mul_left (d+1) e.le
  omega

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Slots -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries CongruenceSubgroup

namespace Gauge

variable {g : Gauge} {z : ℤ}

lemma ball_mod (h : (z:ℂ) ∈ g.ball 1) : (g.p.val : ℤ) ∣ z := by
  by_contra hn
  obtain ⟨a,b,e⟩ := (Nat.prime_iff_prime_int.mp g.p.property).coprime_iff_not_dvd.mpr hn
  have p : (g.p.val:ℂ) ∈ g.ball 1 := by simp [mem_ball,radius,g.hp]
  have o := add_mem (ball_mul (g.ball_int a) p) (ball_mul (g.ball_int b) h)
  rw [show (_:ℂ) + _ = 1 by exact_mod_cast e, mem_ball, map_one, radius, zero_add, pow_one] at o
  exact (inv_lt_one_of_one_lt₀ g.pp).not_ge o

lemma rigid {m : ℕ} (h : (z:ℂ) ∈ g.ball m) (hz : |z| < 2^m) : z = 0 := by
  induction m generalizing z with
  | zero => rw [pow_zero, abs_lt] at hz; omega
  | succ m ih =>
    rw [mem_ball,radius] at h
    obtain ⟨w,rfl⟩ := ball_mod (mem_ball.mpr (h.trans
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ g.pp.le) (by omega))))
    rw [Int.cast_mul, Int.cast_natCast, map_mul, g.hp, pow_succ',
      mul_le_mul_iff_right₀ (by have := g.pp; positivity)] at h
    rw [abs_mul, Nat.abs_cast, pow_succ'] at hz
    rw [ih (mem_ball.mpr h) ((mul_lt_mul_iff_right₀ (show (0:ℤ) < 2 by decide)).mp
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast g.p.property.two_le) (abs_nonneg w)).trans_lt
        hz)), mul_zero]

def seats (g : Gauge) (d m : ℕ) :=
  (indexCost Γ(g.N) + 1) * (g.C * (d+m) + 1)^3

abbrev Page (b n : ℕ) := Fin (b+1) × Fin n

def read (g : Gauge) {b n : ℕ} (i : Page b n) : Tube →ₗ[ℂ] ℂ :=
  g.probe i.1 i.2

lemma slots_ball (g : Gauge) (d m b n : ℕ) :
    ∃ s : Finset (Page b n), s.card ≤ g.seats d m ∧
      ∀ x ∈ g.budget d, (∀ i ∈ s, g.read i x ∈ g.ball (m+1)) →
        ∀ i : Page b n, g.read i x ∈ g.ball (m+1) := by
  let V := g.span (g.C * (d+m))
  let L (i : Page b n) := (g.read i).comp V.subtype
  obtain ⟨s,hs,k⟩ := (g.span_thin _).sample L (g.ball (m+1)) (by
    rintro x ⟨i,hi⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun a => g.v (L a x))
      ⟨i,Finset.mem_univ i⟩
    have pos : 0 < g.v (L j x) := (g.v.pos hi).trans_le (hj i (Finset.mem_univ i))
    refine ⟨j, fun h => pos.ne' (by rw [h,map_zero]), fun a c hc => ?_⟩
    rw [mem_ball,map_mul,map_div₀,div_mul_eq_mul_div,div_le_iff₀ pos]
    exact mul_le_mul (mem_ball.mp hc) (hj a (Finset.mem_univ a)) (g.v.nonneg _) radius_nonneg)
  refine ⟨s,hs,fun x hx h i => ?_⟩
  obtain ⟨y,hy,e⟩ := hx.2 m
  have err (a : Page b n) : g.read a (x-y) ∈ g.ball (m+1) := e _ _
  have u : g.read i y ∈ g.ball (m+1) := by
    refine k ⟨y,hy⟩ (fun a ha => ?_) i
    simpa only [map_sub, sub_sub_cancel] using! sub_mem (h a ha) (err a)
  simpa using add_mem (err i) u

variable {d m b n : ℕ} {α : Type}

lemma collide [Fintype α] (obj : α → Tube) (val : α → Page b n → ℤ)
    (budgeted : ∀ a, obj a ∈ g.budget d)
    (reads : ∀ a i, g.read i (obj a) = ↑(val a i))
    (small : ∀ a i, |val a i| < 2^m)
    (many : 2^((m+1)*g.seats d m) < Fintype.card α) :
    ∃ a₁ a₂, a₁ ≠ a₂ ∧ ∀ i, val a₁ i = val a₂ i := by
  obtain ⟨s,hs,k⟩ := g.slots_ball d m b n
  have inject (z : ℤ) (hz : |z| < 2^m) : ∃ i : Fin (2^(m+1)), (i.val:ℤ) = z + 2^m := by
    rw [abs_lt] at hz
    exact ⟨⟨(z+2^m).toNat, by
      rw [Int.toNat_lt (by omega), Nat.cast_pow, Nat.cast_ofNat, pow_succ]; omega⟩, by simp; omega⟩
  choose encode enc using inject
  let f (a : α) (i : s) := encode _ (small a i)
  have ni : ¬Function.Injective f := by
    intro h
    have := Fintype.card_le_of_injective _ h
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul] at this
    exact many.not_ge (this.trans (by gcongr))
  obtain ⟨a,c,e,ne⟩ := Function.not_injective_iff.mp ni
  refine ⟨a,c,ne,fun i => ?_⟩
  have h := k _ (sub_mem (budgeted a) (budgeted c)) (fun j hj => by
    have eq : val a j = val c j := by
      have ec := congrArg (fun t => (Fin.val t : ℤ)) (congrFun e ⟨j,hj⟩)
      simpa [f,enc] using ec
    rw [map_sub,reads,reads,eq,sub_self]
    exact zero_mem _) i
  rw [map_sub, reads, reads, ← Int.cast_sub] at h
  exact sub_eq_zero.mp (rigid h ((abs_sub ..).trans_lt ((add_lt_add (small a i) (small c i)).trans_eq
    (by rw [pow_succ,mul_two]))))

open Polynomial in
lemma isolate (g : Gauge) (s : Finset α) (wt : α → ℕ) (hwt : ∀ x ∈ s, wt x ≤ d) (a : α → ℤ)
    (h : ∀ i : Fin (d+1), ∑ x ∈ s, a x * (g.u i : ℤ)^(wt x) = 0) (w : ℕ) :
    ∑ x ∈ s with wt x = w, a x = 0 := by
  let P : ℤ[X] := ∑ x ∈ s, Polynomial.monomial (wt x) (a x)
  have deg : P.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun x hx => (natDegree_monomial_le ..).trans (hwt x hx)
  have inj : Function.Injective (fun i : Fin (d+1) => (g.u i : ℤ)) :=
    fun _ _ e => Fin.ext (Nat.eq_of_mul_eq_mul_left g.hD
      (Nat.add_left_cancel (Nat.cast_injective e : g.u _ = g.u _)))
  have eq := P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj
    (fun i => by simpa [P,eval_finsetSum] using h i)
    (by simpa using deg)
  rw [Finset.sum_filter]
  simpa [P,finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply] using
    congrArg (fun Q : ℤ[X] => Q.coeff w) eq

lemma sparse_relation (g : Gauge) (s : Finset α) (wt : α → ℕ) (f : α → ZSer)
    (price : ∀ x ∈ s, g.Price (wt x) (f x) d) (k : ℕ)
    (small : s.card * (2^k * (n+2)^d * g.u d ^ d) < 2^m)
    (many : (m+1)*g.seats d m < k*s.card) :
    ∃ (a : α → ℤ), (∀ x ∈ s, |a x| ≤ 2^k) ∧ (∃ x ∈ s, a x ≠ 0) ∧
      ∀ w j, j < n → ∑ x ∈ s with wt x = w, a x * coeff j (f x) = 0 := by
  classical
  let A := s → Fin (2^k)
  let z (a : A) (x : α) : ℤ := if hx : x ∈ s then ↑(a ⟨x,hx⟩).val else 0
  have bounds (a : A) (x : α) (hx : x ∈ s) : 0 ≤ z a x ∧ z a x ≤ 2^k := by
    unfold z; rw [dite_eq_left hx]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (a ⟨x,hx⟩).isLt.le⟩
  let obj a := ∑ x ∈ s, (z a x) • g.wrap (wt x) (f x)
  let val a (i : Page d n) :=
    ∑ x ∈ s, z a x * coeff i.2 (f x) * (g.u i.1 : ℤ) ^ wt x
  have bud a : obj a ∈ g.budget d :=
    sum_mem fun x hx => (g.budget d).zsmul_mem (price x hx).mem _
  have reads a i : g.read i (obj a) = ↑(val a i) := by
    unfold val read obj
    rw [map_sum,Int.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_zsmul,zsmul_eq_mul,probe_wrap]
    push_cast
    ring
  have little a i : |val a i| < 2^m := by
    let U : ℤ := 2^k * ((n:ℤ)+2)^d * (g.u d : ℤ)^d
    refine (Finset.abs_sum_le_sum_abs ..).trans_lt
      ((Finset.sum_le_card_nsmul _ _ U ?_).trans_lt ?_)
    · intro x hx
      unfold U
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      refine mul_le_mul (mul_le_mul ?_ ((price x hx).growth i.2 |>.trans ?_) (abs_nonneg _) (by positivity))
        ?_ (by positivity) (by positivity)
      · rw [abs_of_nonneg (bounds a x hx).1]; exact (bounds a x hx).2
      · gcongr; exact i.2.isLt.le
      · unfold u
        have one : (1:ℤ) ≤ ↑(g.u d) := by unfold u; omega
        exact (pow_le_pow_left₀ (by positivity) (show _ ≤ (g.u d : ℤ) by unfold u; gcongr; omega)
          _).trans (pow_le_pow_right₀ one (price x hx).le)
    · rw [nsmul_eq_mul]
      unfold U
      exact_mod_cast small
  obtain ⟨a,c,ne,e⟩ := collide obj val bud reads little (by
    unfold A
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
    exact pow_lt_pow_right₀ (by decide) many)
  refine ⟨fun x => z a x - z c x, ?_, ?_, fun w j hj => ?_⟩
  · intro x hx; dsimp only; rw [abs_le]; have := bounds a x hx; have := bounds c x hx; omega
  · by_contra! h
    apply ne
    funext x
    apply Fin.ext
    simpa [z] using sub_eq_zero.mp (h x x.property)
  · refine isolate g s wt (fun x hx => (price x hx).le)
      (fun x => (z a x - z c x)* coeff j (f x)) (fun i => ?_) w
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (e (i,⟨j,hj⟩))

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Schedule -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


namespace Gauge

open Filter

private def Deg (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ n in atTop, f n ≤ C * n^d

namespace Deg

variable {d e : ℕ} {f g : ℕ → ℕ}

private lemma mono (h : Deg f d) (hle : d ≤ e) : Deg f e := by
  obtain ⟨C,k⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [k,eventually_ge_atTop 1] with n a b using a.trans (by gcongr)

private lemma add (h : Deg f d) (k : Deg g e) : Deg (fun n => f n + g n) (max d e) := by
  obtain ⟨C,s⟩ := h.mono (le_max_left d e)
  obtain ⟨D,t⟩ := k.mono (le_max_right d e)
  exact ⟨C+D, (s.and t).mono fun n hn => (Nat.add_le_add hn.1 hn.2).trans_eq (add_mul ..).symm⟩

private lemma mul (h : Deg f d) (k : Deg g e) : Deg (fun n => f n * g n) (d+e) := by
  obtain ⟨C,s⟩ := h
  obtain ⟨D,t⟩ := k
  exact ⟨C*D, (s.and t).mono fun n hn => (Nat.mul_le_mul hn.1 hn.2).trans_eq
    (by rw [mul_mul_mul_comm, pow_add])⟩

private lemma pow (h : Deg f d) (e : ℕ) : Deg (fun n => f n ^ e) (d*e) := by
  obtain ⟨C,s⟩ := h
  exact ⟨C^e, s.mono fun n hn => (Nat.pow_le_pow_left hn e).trans_eq (by rw [mul_pow,pow_mul])⟩

private lemma c (a : ℕ) : Deg (fun _ => a) 0 := ⟨a, by simp⟩

private lemma x : Deg (fun n => n) 1 := ⟨1, by simp⟩

private lemma lt (h : Deg f d) (r : ℕ) (hr : d < r) : ∀ᶠ n in atTop, f n < n^r := by
  obtain ⟨C,s⟩ := h
  filter_upwards [s,eventually_gt_atTop C] with n hn hn'
  have p : 0 < n := by omega
  refine hn.trans_lt ((Nat.mul_lt_mul_of_pos_right hn' (pow_pos p _)).trans_le ?_)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right p hr

private lemma exp (h : Deg f d) : ∀ᶠ n in atTop, f n ≤ 2^n := by
  filter_upwards [h.lt (d+1) (by omega),
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (d+1) (show (1:ℝ) < 2 by norm_num)).bound
      (show (0:ℝ) < 1 by norm_num)] with n a b
  apply a.le.trans
  rw [Real.norm_of_nonneg (by positivity),one_mul,Real.norm_of_nonneg (by positivity)] at b
  exact_mod_cast b

end Deg

def side (h : ℕ) := h^20

def tab (h : ℕ) := 4 * ((h+1)*side h + 1)

def cutoff (h : ℕ) := h^100

def boost (h : ℕ) := h^24

def testTo (h : ℕ) := cutoff (boost h)

structure Fits (g : Gauge) (h : ℕ) : Prop where
  small : (side h)^4 * (2^(side h) * (testTo h+2)^(tab h) * g.u (tab h) ^ (tab h)) < 2^(h^23)
  many : (h^23+1) * g.seats (tab h) (h^23) < side h * (side h)^4
  bits : (side h)^4 ≤ 2^h
  cost : tab h + side h + h < boost h
  mult : (tab h + 1)^2 < cutoff h
  room : (tab h + 1)^2 + side h * cutoff (h+1) < testTo h

open Deg CongruenceSubgroup

lemma fits (g : Gauge) : ∀ᶠ h in atTop, g.Fits h := by
  have s : Deg side 20 := x.pow 20
  have t : Deg tab 21 := (c 4).mul (((x.add (c 1)).mul s).add (c 1))
  have test : Deg testTo 2400 := (x.pow 24).pow 100
  have seats : Deg (fun h => g.seats (tab h) (h^23)) 69 :=
    (c _).mul ((((c g.C).mul (t.add (x.pow 23))).add (c 1)).pow 3)
  have u : Deg (fun h => g.u (tab h)) 21 := (c 1).add ((c g.D).mul t)
  have m := (t.add (c 1)).pow 2
  filter_upwards [(s.pow 4).exp, (test.add (c 2)).exp, u.exp,
    (x.add ((s.add (x.mul t)).add (x.mul t))).lt 23 (by decide),
    (((x.pow 23).add (c 1)).mul seats).lt 100 (by decide),
    ((t.add s).add x).lt 24 (by decide),
    m.lt 100 (by decide),
    (m.add (s.mul ((x.add (c 1)).pow 100))).lt (24*100) (by decide)]
    with h hb he hu hl hn hc hm hr
  refine ⟨?_, ?_, hb, hc, hm, ?_⟩
  · refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) hl)
    rw [pow_add,pow_add,pow_add,pow_mul]
    gcongr
  · rw [side, ← pow_mul, ← pow_add]
    exact hn
  · rw [pow_mul] at hr
    exact hr

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Wronskian -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Module

namespace Wr


def weight (i : ℕ) : ℤ := 2 * i


def jet : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | i+1, f => serreDerivative (weight i) (jet i f)

variable {f : ℍ → ℂ} {N : ℕ}

lemma jet_log (hf : LogQ N f) (i : ℕ) : LogQ N (jet i f) := by
  induction i with
  | zero => exact hf
  | succ i ih => exact ih.serre _

lemma jet_slash (hf : LogQ N f) (i : ℕ) (γ : SL(2,ℤ)) :
    (jet i f) ∣[weight i] γ = jet i (f ∣[(0:ℤ)] γ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [jet, show weight (i+1) = weight i + 2 by unfold weight; push_cast; ring,
        serreDerivative_slash_equivariant (jet_log hf i).holo, ih, jet]

lemma jet_fall (hf : LogQ N f) (hne : f ≠ 0) (z : ℍ) (n : ℕ)
    (hz : ∀ i < n, jet i f z = 0) :
    ord z (jet n f) ≠ ⊤ ∧ ∀ i < n, ord z (jet n f) < ord z (jet i f) := by
  induction n with
  | zero => exact ⟨mt (ord_eq_top hf.holo).mp hne, by simp⟩
  | succ n ih =>
      obtain ⟨ht, hlt⟩ := ih (fun i hi => hz i (by omega))
      have e : ord z (jet (n+1) f) + 1 = ord z (jet n f) :=
        ord_serre _ (jet_log hf n).holo (hz n (by omega))
      have nt : ord z (jet (n+1) f) ≠ ⊤ := by
        intro he; exact ht (by rw [← e, he, top_add])
      have lt : ord z (jet (n+1) f) < ord z (jet n f) := by
        rw [← e]; exact (ENat.lt_add_one_iff nt).mpr le_rfl
      refine ⟨nt, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact lt.trans (hlt i h)
      · exact lt

lemma ord_sum_gt {α : Type} (f : α → ℍ → ℂ) (z : ℍ) {m : ℕ∞} (hm : m ≠ ⊤)
    (h : ∀ i, m < ord z (f i)) (s : Finset α) :
    m < ord z (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [ord_zero] using (lt_top_iff_ne_top.mpr hm)
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (lt_min (h i) ih).trans_le le_ord_add

variable {V : Submodule ℂ (ℍ → ℂ)}


def Space (V : Submodule ℂ (ℍ → ℂ)) : Prop := ∀ f : V, LogQ 0 f

lemma Space.jet_diff (hV : Space V) (f : V) (i : ℕ) : MDiff (jet i f) :=
  (jet_log (hV f) i).holo

def Space.jetLin (hV : Space V) (i : ℕ) : V →ₗ[ℂ] ℍ → ℂ where
  toFun f := jet i f
  map_add' f g := by
    induction i with
    | zero => rfl
    | succ i ih =>
        simp only [jet, ih, serreDerivative_add _ (hV.jet_diff f i) (hV.jet_diff g i)]
  map_smul' c f := by
    rw [RingHom.id_apply]
    induction i with
    | zero => rfl
    | succ i ih => simp only [jet, ih, serreDerivative_smul _ _ (hV.jet_diff f i)]

def Space.evalJets (hV : Space V) (z : ℍ) (n : ℕ) : V →ₗ[ℂ] Fin n → ℂ :=
  LinearMap.pi fun i => (LinearMap.proj z).comp (hV.jetLin i)

variable {n : ℕ}


def rows (f : Fin n → V) : Matrix (Fin n) (Fin n) (ℍ → ℂ) :=
  Matrix.of fun i j => jet i (f j)

lemma rows_apply (f : Fin n → V) (i j) : rows f i j = jet i (f j) := rfl

lemma log_det (M : Matrix (Fin n) (Fin n) (ℍ → ℂ))
    (h : ∀ i j, LogQ 0 (M i j)) : LogQ 0 M.det := by
  have h' := Vanish.det (v := none) M (fun _ => 0) h
  rw [Finset.sum_const_zero] at h'
  exact h'

lemma Space.extend (hV : Space V) (f : Fin n → V) (z : ℍ)
    (hz : (rows f).det z ≠ 0) (g : V) (hg : g ≠ 0)
    (he : hV.evalJets z n g = 0) :
    (rows (Fin.snoc f g)).det ≠ 0 := by
  have hjet (i : ℕ) (hi : i < n) : jet i g z = 0 := congrFun he ⟨i,hi⟩
  obtain ⟨nt,hlt⟩ := jet_fall (hV g) (fun e => hg (Subtype.ext e)) z n hjet
  let M := rows (Fin.snoc f g)
  let cof (i : Fin (n+1)) :=
    (-1)^(i.val+n) * (M.submatrix i.succAbove Fin.castSucc).det
  have hcof (i) : MDiff (cof i) := by
    have hin : MDiff ((-1 : ℍ → ℂ)^(i.val+n)) :=
      mdifferentiable_const (c := ((-1 : ℂ)^(i.val+n)))
    exact hin.mul (log_det _ (fun _ _ => jet_log (hV _) _)).holo
  have ecof : cof (Fin.last n) = (rows f).det := by
    have mat : M.submatrix Fin.castSucc Fin.castSucc = rows f := by
      ext i j z
      simp only [M,Matrix.submatrix_apply, rows_apply, Fin.snoc_castSucc,
        Fin.val_castSucc]
    unfold cof
    rw [Fin.succAbove_last, Fin.val_last, (show Even (n+n) from ⟨_,rfl⟩).neg_one_pow,
      mat, one_mul]
  let term (i : Fin (n+1)) := jet i g * cof i
  have et : M.det = ∑ i, term i := by
    rw [Matrix.det_succ_column M (Fin.last n), Fin.succAbove_last]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show M i (Fin.last n) = jet i g by unfold M; rw [rows_apply, Fin.snoc_last],
      Fin.val_last, mul_comm _ (jet i g), mul_assoc]
  have last : ord z (term (Fin.last n)) = ord z (jet n g) := by
    have hc : cof (Fin.last n) z ≠ 0 := ecof.symm ▸ hz
    unfold term
    rw [ord_mul (hV.jet_diff _ _) (hcof _), (ord_eq_zero (hcof _)).mpr hc, add_zero, Fin.val_last]
  have lead : ord z M.det = ord z (jet n g) := by
    rw [et, Fin.sum_univ_castSucc, add_comm, ord_add_of_lt, last]
    rw [last]
    refine ord_sum_gt _ z nt (fun i => ?_) _
    dsimp only [term]
    rw [ord_mul (hV.jet_diff _ _) (hcof _)]
    exact (hlt i i.isLt).trans_le le_self_add
  exact fun e => nt (lead.symm.trans (by change M.det = 0 at e; rw [e, ord_zero]))

lemma Space.exists_prescribed (hV : Space V)
    (g : V) (hg : g ≠ 0) (hn : 0 < n) (hd : n ≤ finrank ℂ V) :
    ∃ f : Fin n → V, (∃ i, f i = g) ∧ (rows f).det ≠ 0 := by
  induction n with
  | zero => cases hn
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h|h
      · subst n
        refine ⟨fun _ => g, ⟨0,rfl⟩, ?_⟩
        rw [Matrix.det_fin_one, rows_apply, Fin.val_zero, jet]
        exact fun e => hg (Subtype.ext e)
      obtain ⟨f,⟨i,hi⟩,hne⟩ := ih h (by omega)
      obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
      have nt : ¬Function.Injective (hV.evalJets z n) := by
        intro inj
        have := LinearMap.finrank_le_finrank_of_injective inj
        simp at this
        omega
      rw [injective_iff_map_eq_zero] at nt
      push Not at nt
      obtain ⟨x,hx,hx'⟩ := nt
      exact ⟨Fin.snoc f x, ⟨i.castSucc, by rw [Fin.snoc_castSucc, hi]⟩,
        hV.extend f z hz x hx' hx⟩

lemma Space.independent (hV : Space V)
    (f : Fin n → V) (h : (rows f).det ≠ 0) :
    LinearIndependent ℂ f := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  let e := Pi.evalRingHom (fun _ : ℍ => ℂ) z
  change e (rows f).det ≠ 0 at hz
  rw [RingHom.map_det] at hz
  exact LinearIndependent.of_comp (hV.evalJets z n)
    (Matrix.linearIndependent_cols_of_det_ne_zero hz)

end Wr
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.WrOrbit -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Module

namespace Wr
open ModularGroup

variable {V : Submodule ℂ (ℍ → ℂ)} {n : ℕ}

def Stable (V : Submodule ℂ (ℍ → ℂ)) : Prop :=
  ∀ γ : SL(2, ℤ), ∀ f ∈ V, f ∣[(0:ℤ)] γ ∈ V


def total (n : ℕ) : ℤ := ∑ i : Fin n, weight i

private lemma scale_prod (n : ℕ) (a : ℂ) (ha : a ≠ 0) :
    ∏ i : Fin n, a ^ (-weight i) = a ^ (-total n) := by
  unfold total
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, ih, Finset.sum_insert hi,
      neg_add, zpow_add₀ ha]

lemma slash_scalar (hV : Space V) (hs : Stable V) (f : Fin n → V)
    (hf : Submodule.span ℂ (Set.range f) = ⊤)
    (γ : SL(2,ℤ)) :
    ∃ c : ℂ, (rows f).det ∣[total n] γ = c • (rows f).det := by
  let g (j) : V := ⟨_, hs γ _ (f j).property⟩
  choose a ha using (fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (show g j ∈ Submodule.span ℂ (Set.range f) by rw [hf]; trivial))
  let A := Matrix.of fun i j => a j i
  refine ⟨A.det, ?_⟩
  funext z
  let B (z) := (rows f).map (fun r => r z)
  have hdet (z) : (rows f).det z = (B z).det :=
    (Pi.evalRingHom (fun _ : ℍ => ℂ) z).map_det _
  have entry (i j) : (B z * A) i j = jet i.val (g j) z := by
    have h := congrFun (congrArg (hV.jetLin i.val) (ha j)) z
    rw [map_sum, Finset.sum_apply] at h
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, mul_comm]
    rfl
  let v (i : Fin n) := (denom γ z)^(-weight i)
  have mat : Matrix.of (fun i j => v i * B (γ • z) i j) = B z * A := by
    ext i j
    rw [entry]
    change v i * _ = jet i (↑(f j) ∣[(0:ℤ)] γ) z
    rw [← jet_slash (hV (f j)), SL_slash_apply, mul_comm]
    rfl
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, hdet, hdet z,
    mul_comm A.det, ← Matrix.det_mul, ← mat, Matrix.det_mul_column, mul_comm]
  unfold v
  rw [scale_prod n _ (denom_ne_zero _ _)]

private lemma twelfth (k : ℤ) (f : ℍ → ℂ) (hne : f ≠ 0)
    (h : ∀ γ : SL(2,ℤ), ∃ c : ℂ, f ∣[k] γ = c • f) (γ : SL(2,ℤ)) :
    (f^12) ∣[k*12] γ = f^12 := by
  have fin (g : SL(2,ℤ)) (hg : g^12 = 1) : (f^12) ∣[k*12] g = f^12 := by
    obtain ⟨c,hc⟩ := h g
    have pow (n : ℕ) : f ∣[k] (g^n) = c^n • f := by
      induction n with
      | zero => rw [pow_zero, SlashAction.slash_one, pow_zero, one_smul]
      | succ n ih =>
          rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hc, pow_succ, mul_smul]
    have c12 : c^12 = 1 := smul_left_injective ℂ hne (by
      dsimp; rw [← pow, hg, SlashAction.slash_one, one_smul])
    have slash : (f^12) ∣[k*12] g = (f ∣[k] g)^12 := by
      ext z
      rw [SL_slash_apply, Pi.pow_apply, ← neg_mul, zpow_mul, Pi.pow_apply,
        SL_slash_apply, mul_pow]
      rw [show (12:ℤ) = (12:ℕ) from rfl, zpow_natCast]
    rw [slash, hc, smul_pow, c12, one_smul]
  have hS := fin S (by rw [show 12=4*3 from rfl, pow_mul,
    show S^4=1 by decide +kernel, one_pow])
  have hST := fin (S*T) (by rw [show 12=6*2 from rfl, pow_mul,
    show (S*T)^6=1 by decide +kernel, one_pow])
  rw [SlashAction.slash_mul, hS] at hST
  have hγ : γ ∈ Subgroup.closure {S,T} := by rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hγ using Subgroup.closure_induction with
  | mem x hx => rcases Set.mem_insert_iff.mp hx with rfl|(_ : x = T); exact hS; subst x; exact hST
  | one => rw [SlashAction.slash_one]
  | mul x y _ _ hx hy => rw [SlashAction.slash_mul, hx, hy]
  | inv x _ hx =>
      calc
        _ = ((f^12) ∣[k*12] x) ∣[k*12] x⁻¹ := by rw [hx]
        _ = _ := by rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

lemma total_bound (n : ℕ) : total n ≤ (2*n^2 : ℤ) := by
  calc
    _ ≤ ∑ _ : Fin n, (2*n : ℤ) := by
      exact Finset.sum_le_sum fun i _ => by unfold weight; omega
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring



lemma orbit_order (hV : Space V) (hs : Stable V) [FiniteDimensional ℂ V]
    (g : ℍ → ℂ) (hg : g ∈ V) (hne : g ≠ 0)
    {N : ℕ} (hl : LogQ N g) :
    12*N ≤ 2*(finrank ℂ V)^2 := by
  let n := finrank ℂ V
  have hn : 0 < n := by
    have : Nontrivial V := ⟨⟨⟨g,hg⟩,0, fun e => hne (congrArg Subtype.val e)⟩⟩
    exact finrank_pos
  obtain ⟨f,⟨i,hi⟩,nw⟩ := hV.exists_prescribed ⟨g,hg⟩
    (fun e => hne (congrArg Subtype.val e)) hn le_rfl
  let W := (rows f).det
  have lw : LogQ N W := by
    let van (j : Fin n) := if j=i then N else 0
    have hlog (j) : LogQ (van j) (f j) := by
      unfold van
      split
      · subst j; rw [hi]; exact hl
      · exact hV (f j)
    have h := Vanish.det (v := none) (rows f) van (fun i j => jet_log (hlog j) i)
    rw [show ∑ j, van j = N by simp [van]] at h
    exact h
  have lw12 : LogQ (N*12) (W^12) := Vanish.pow (v := none) lw _
  have : Nonempty (Fin n) := ⟨i⟩
  have span := (hV.independent f nw).span_eq_top_of_card_eq_finrank (Fintype.card_fin n)
  let F := ofLogQ (W^12) (lw12.of_le (Nat.zero_le _))
    (twelfth (total n) W nw (slash_scalar hV hs f span))
  have hF : F ≠ 0 := by
    obtain ⟨z,hz⟩ := Function.ne_iff.mp nw
    exact fun e => (pow_ne_zero 12 hz) (DFunLike.congr_fun e z)
  have := order_le F hF lw12
  have h : total n ≤ (↑(2*n^2 : ℕ) : ℤ) := by push_cast; exact total_bound n
  change 12*N ≤ 2*n^2
  omega

end Wr
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Orbit -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Module

namespace Wr



inductive Poly (w : ℕ) : ((SL(2,ℤ)) → (ℍ → ℂ)) → Prop
  | term (i j : ℕ) (h : i+j=w) (g : (ℍ → ℂ)) (hg : LogQ 0 g) :
      Poly w (fun γ => ((γ 1 0:ℂ)^i * (γ 1 1:ℂ)^j) • g)
  | add {p q} (hp : Poly w p) (hq : Poly w q) : Poly w (p+q)

variable {w w' : ℕ} {p q : (SL(2,ℤ)) → (ℍ → ℂ)}

lemma Poly.mul (hp : Poly w p) (hq : Poly w' q) : Poly (w+w') (p*q) := by
  induction hp with
  | add _ _ a b => rw [add_mul]; exact a.add b
  | term i j h g hg =>
    induction hq with
    | add _ _ a b => rw [mul_add]; exact a.add b
    | term i' j' h' g' hg' =>
      convert Poly.term (w := w+w') (i+i') (j+j') (by omega) _ (hg.mul' hg') using 1
      funext γ z
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pow_add]
      ring

lemma Poly.log (hp : Poly w p) (γ : (SL(2,ℤ))) : LogQ 0 (p γ) := by
  induction hp with
  | term _ _ _ _ h => exact Vanish.smul (v := none) _ h
  | add _ _ a b => exact a.add b

lemma Poly.const (g : (ℍ → ℂ)) (hg : LogQ 0 g) : Poly 0 (fun _ => g) := by
  simpa using Poly.term 0 0 rfl g hg

lemma Poly.zero : Poly w 0 := by
  simpa only [smul_zero] using! Poly.term w 0 (Nat.add_zero w) _ LogQ.zero

lemma Poly.smul (c : ℂ) (hp : Poly w p) : Poly w (c • p) := by
  simpa only [zero_add] using! (Poly.const _ (.const c)).mul hp

lemma Poly.pow (hp : Poly w p) (n : ℕ) : Poly (w*n) (p^n) := by
  induction n with
  | zero => rw [mul_zero, pow_zero]; exact Poly.const _ (.const 1)
  | succ n ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul hp

lemma Poly.expansion (hp : Poly w p) :
    ∃ c : Fin (w+1) → (ℍ → ℂ), ∀ γ, p γ =
      ∑ i, ((γ 1 0:ℂ)^i.val * (γ 1 1:ℂ)^(w-i.val)) • c i := by
  induction hp with
  | add _ _ a b =>
      obtain ⟨c,hc⟩ := a; obtain ⟨d,hd⟩ := b
      exact ⟨c+d, fun γ => by simp only [Pi.add_apply, hc, hd, smul_add,
        Finset.sum_add_distrib]⟩
  | term i j h g _ =>
      let k : Fin (w+1) := ⟨i, by omega⟩
      refine ⟨fun l => if l=k then g else 0, fun γ => ?_⟩
      rw [Finset.sum_eq_single k (by intros; simp [*]) (by simp)]
      simp [k, show w-i=j by omega]

lemma Poly.denom : Poly 1 (fun γ z => UpperHalfPlane.denom γ z) := by
  convert (Poly.term 1 0 rfl _ LogQ.coe).add
    (Poly.term 0 1 rfl _ (LogQ.const 1)) using 1
  funext γ z
  simp only [denom_SL, Pi.add_apply, Pi.smul_apply, pow_one, pow_zero, smul_eq_mul,
    one_mul, mul_one]

def orbit : (ℍ → ℂ) →ₐ[ℂ] (SL(2,ℤ)) → ℍ → ℂ where
  toFun f γ z := f (γ • z)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma orbit_slash (f : (ℍ → ℂ)) (γ : (SL(2,ℤ))) : orbit f γ = f ∣[(0:ℤ)] γ := by
  ext z; rw [SL_slash_apply, neg_zero, zpow_zero, mul_one]; rfl

open EisensteinSeries

lemma e2_poly : Poly 2 (orbit E2) := by
  convert ((Poly.denom.pow 2).mul (Poly.const _ (LogQ.of_inQ inQ_E2))).add
    (Poly.denom.mul (Poly.term 1 0 rfl _ (LogQ.const (12 * (2 * π * I)⁻¹))))
    using 1
  funext γ z
  have h := E2_slash γ z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat] at h
  have hn := denom_ne_zero γ z
  change E2 (γ • z) = _
  rw [← inv_mul_cancel_right₀ (pow_ne_zero 2 hn) (E2 (γ • z)), h]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, pow_one, pow_zero,
    smul_eq_mul, mul_one]
  field_simp

lemma modular_poly (f : ModularForm Γ(1) w) (hf : LogQ 0 f) :
    Poly w (orbit f) := by
  have hp := (Poly.denom.pow w).mul (Poly.const _ hf)
  rw [one_mul, Nat.add_zero] at hp
  convert hp using 1
  funext γ z
  have hm : γ ∈ Γ(1) := by
    rw [Gamma_mem]
    repeat' first | constructor | exact Subsingleton.elim _ _
  have hs : (⇑f ∣[(w:ℤ)] γ) z = f z :=
    congrFun (SlashInvariantForm.slash_action_eqn f _ ⟨γ,hm,rfl⟩) z
  rw [SL_slash_apply, zpow_neg, zpow_natCast] at hs
  change f (γ • z) = (denom γ z)^w * f z
  rw [mul_comm, ← hs, inv_mul_cancel_right₀ (pow_ne_zero _ (denom_ne_zero γ z))]

lemma expansion_poly {s : PowerSeries ℂ} (hs : s ∈ qm 1 w) :
    ∃ f, Shows 1 s f ∧ Poly w (orbit f) := by
  unfold qm at hs
  induction hs using Submodule.span_induction with
  | zero => exact ⟨0, Shows.zero _, by rw [map_zero]; exact Poly.zero⟩
  | add _ _ _ _ a b =>
      obtain ⟨f,hf,of'⟩ := a; obtain ⟨g,hg,og⟩ := b
      exact ⟨_, hf.add hg, by rw [map_add]; exact of'.add og⟩
  | smul _ _ _ a =>
      obtain ⟨f,hf,of'⟩ := a
      exact ⟨_, hf.smul _, by rw [map_smul]; exact of'.smul _⟩
  | mem _ h =>
      obtain ⟨i,k,rfl,t,⟨f,hf⟩,rfl⟩ := h
      refine ⟨_, (shows_e2.pow _).mul hf, ?_⟩
      rw [map_mul, map_pow]
      refine (e2_poly.pow _).mul (modular_poly f ?_)
      exact LogQ.of_inQ (inQ_ofHasSum (a := fun n => PowerSeries.coeff n t) hf)

variable (f : (ℍ → ℂ))

def orbitSpan := Submodule.span ℂ (Set.range (orbit f))

lemma mem_orbitSpan : f ∈ orbitSpan f :=
  Submodule.subset_span ⟨1, by rw [orbit_slash, SlashAction.slash_one]⟩

lemma stable_orbitSpan : Stable (orbitSpan f) := by
  intro γ g hg
  rw [← orbit_slash]
  unfold orbitSpan at hg
  induction hg using Submodule.span_induction with
  | zero => rw [map_zero, Pi.zero_apply]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add, Pi.add_apply]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul, Pi.smul_apply]; exact Submodule.smul_mem _ _ a
  | mem _ h =>
      obtain ⟨δ,rfl⟩ := h
      exact Submodule.subset_span ⟨δ*γ, by
        rw [orbit_slash, SlashAction.slash_mul, orbit_slash _ γ, orbit_slash _ δ]⟩

lemma space_orbitSpan (hf : Poly w (orbit f)) : Space (orbitSpan f) := by
  rintro ⟨g,hg⟩
  change LogQ 0 g
  unfold orbitSpan at hg
  induction hg using Submodule.span_induction with
  | zero => exact LogQ.zero
  | add _ _ _ _ a b => exact a.add b
  | smul _ _ _ a => exact Vanish.smul (v := none) _ a
  | mem _ h => obtain ⟨γ,rfl⟩ := h; exact hf.log γ

lemma poly_order (hf : Poly w (orbit f)) (hne : f ≠ 0) {n : ℕ} (hn : LogQ n f) :
    12*n ≤ 2*(w+1)^2 := by
  obtain ⟨c,hc⟩ := hf.expansion
  have hle : orbitSpan f ≤ Submodule.span ℂ (Set.range c) := by
    rw [orbitSpan, Submodule.span_le]
    rintro _ ⟨γ,rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨_,(hc γ).symm⟩
  have := Module.Finite.span_of_finite ℂ (Set.finite_range c)
  have : FiniteDimensional ℂ (orbitSpan f) :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective hle)
  refine (orbit_order (space_orbitSpan f hf) (stable_orbitSpan f)
    f (mem_orbitSpan f) hne hn).trans ?_
  gcongr
  exact (Submodule.finrank_mono hle).trans
    ((finrank_range_le_card c).trans (Fintype.card_fin _).le)

end Wr

open PowerSeries

lemma Shows.log {s : PowerSeries ℂ} {f : ℍ → ℂ} (hf : Shows 1 s f)
    (N : ℕ) (hs : ∀ i < N, coeff i s = 0) : LogQ N f := by
  let Q (z : ℍ) := qmap z
  have hn (z) : Q z ^ N ≠ 0 := pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)
  have hq : InQ Q id := ⟨fun _ => analyticAt_id, fun _ => rfl⟩
  have hp : LogQ N (Q ^ N) := .base (hq.pow _) (by
    rw [analyticOrderAt_pow analyticAt_id, analyticOrderAt_id, nsmul_eq_mul, mul_one])
  have ht : LogQ 0 (f / Q^N) := by
    apply LogQ.of_inQ
    apply inQ_ofHasSum (a := fun i => coeff (i+N) s)
    intro z
    let b (i) := coeff i s * Q z ^ i
    have tail : HasSum (fun i => b (i+N)) (f z) := by
      rw [hasSum_nat_add_iff, Finset.sum_eq_zero, add_zero]
      · exact hf z
      · intro i hi; unfold b; rw [hs i (Finset.mem_range.mp hi), zero_mul]
    refine (tail.div_const (Q z ^ N)).congr_fun fun i => ?_
    unfold b
    rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (hn z)]
  rw [show f = (f/Q^N) * Q^N by funext z; exact (div_mul_cancel₀ _ (hn z)).symm]
  exact ht.mul' hp


theorem qm_one_multiplicity {w : ℕ} {s : PowerSeries ℂ} (hs : s ∈ qm 1 w)
    (h : ∀ i < (w+1)^2, coeff i s = 0) : s = 0 := by
  obtain ⟨f,hf,ho⟩ := Wr.expansion_poly hs
  have hz : f = 0 := by
    by_contra hne
    have := Wr.poly_order f ho hne (hf.log _ h)
    have : 0 < (w+1)^2 := by positivity
    omega
  subst f
  exact hf.series_unique (.zero 1) one_pos

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Promote -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

namespace Pack

variable {p : Pack} {v w d : ℕ}

lemma fixed_order_bound (hw : p.Homog v w) (hd : ∀ x ∈ p.s, x.l = d) :
    order (p.eval 1) < ↑((w+1)^2 : ℕ) := by
  let k := w - v*d
  have mem : castS (p.eval 1) ∈ qm 1 k := by
    rw [eval, map_sum]
    refine Submodule.sum_mem _ (fun x hx => ?_)
    have e := hw x hx
    rw [Quad.wt, hd x hx] at e
    rw [term, Quad.term, one_pow, mul_one, map_mul, map_mul, map_mul, map_intCast,
      map_pow, map_pow, map_pow, cast_anomaly, ← zsmul_eq_mul,
      show k = x.base by unfold k; omega]
    exact (qm 1 x.base).toAddSubgroup.zsmul_mem (qm_mul
      (qm_mul (qm_pow (e2_mem_qm _) _) (qm_pow (hol_le_qm (tower_hol 1)) _))
      (qm_pow (hol_le_qm (disc_hol 1)) _)) _
  by_contra! h
  apply fixed_eval_one_ne hw hd
  refine castS_injective ((qm_one_multiplicity mem (fun i hi => ?_)).trans (map_zero castS).symm)
  have hlt : i < (w+1)^2 := hi.trans_le (by gcongr; exact Nat.sub_le ..)
  rw [coeff_castS, coeff_of_lt_order _ ((ENat.natCast_lt_natCast.mpr hlt).trans_le h), Int.cast_zero]

lemma low_order {f : ZSer} {n k : ℕ} (hf : order f = ↑n)
    (hw : p.Homog v w) (hm : (w+1)^2 ≤ n) (hk : ∀ x ∈ p.s, x.l ≤ k) :
    order (p.eval f) < ↑((w+1)^2 + k*n : ℕ) := by
  obtain ⟨x,hx,mn⟩ := Finset.exists_min_image p.s Quad.l p.ne
  let d := x.l
  let q := p.restrict (p.s.filter (fun y => y.l = d)) (Finset.filter_subset ..)
    ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have sub : q.s ⊆ p.s := Finset.filter_subset ..
  have hd : ∀ y ∈ q.s, y.l = d := fun _ hy => (Finset.mem_filter.mp hy).2
  have qhom : q.Homog v w := fun y hy => hw y (sub hy)
  have lt := fixed_order_bound qhom hd
  let m := (order (q.eval 1)).toNat
  have om : order (q.eval 1) = ↑m :=
    (coe_toNat_order (fixed_eval_one_ne qhom hd)).symm
  rw [om,ENat.natCast_lt_natCast] at lt
  have oq : order (q.eval f) = ↑(m+d*n) := by
    rw [q.factor f d hd, order_mul, om, order_pow, hf, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
  refine lt_of_le_of_lt (order_le (m+d*n) ?_) (ENat.natCast_lt_natCast.mpr
    (Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right n (hk x hx))))
  have lead := (order_eq_nat.mp oq).1
  rw [eval,map_sum] at lead ⊢
  rw [← Finset.sum_subset sub]
  · exact lead
  intro y hy hn
  have hd' : d < y.l := (mn y hy).lt_of_ne
    (fun e => hn (Finset.mem_filter.mpr ⟨hy,e.symm⟩))
  apply coeff_of_lt_order
  rw [term,Quad.term,← mul_assoc,order_mul,order_pow,hf,nsmul_eq_mul,← Nat.cast_mul]
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by
    have := Nat.mul_le_mul_right n hd'
    rw [Nat.succ_mul] at this
    omega)) le_add_self

end Pack

namespace Gauge

variable {g : Gauge} {h v : ℕ} {f : ZSer}

lemma tentative (fit : g.Fits h) (ha : g.Anchor h) (hf : g.Price v f h) :
    ∃ (w : ℕ) (p : Pack), p.Homog v w ∧ w ≤ tab h ∧ p.s ⊆ cube (side h) ∧
      g.Price w (p.eval f) (boost h) ∧ ↑(testTo h) ≤ order (p.eval f) := by
  let s := cube (side h)
  have term (x : Quad) (hx : x ∈ s) : g.Price (x.wt v) (x.term f) (tab h) :=
    term_price ha hf hx
  obtain ⟨c,hc,⟨x,hx,nx⟩,low⟩ :=
    g.sparse_relation s (Quad.wt v) (Quad.term f) term (side h)
      (n := testTo h) (m := h^23)
      (by simpa [s,card_cube] using fit.small)
      (by simpa [s,card_cube] using fit.many)
  let w := x.wt v
  let t := s.filter (fun y => y.wt v = w)
  let p : Pack := ⟨t.filter (fun y => c y ≠ 0), c,
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,rfl⟩, nx⟩⟩,
    fun _ hy => (Finset.mem_filter.mp hy).2⟩
  have st : p.s ⊆ t := Finset.filter_subset ..
  have sub : p.s ⊆ s := st.trans (Finset.filter_subset ..)
  have hw : p.Homog v w := fun y hy => (Finset.mem_filter.mp (st hy)).2
  have le : w ≤ tab h := (term x hx).le
  refine ⟨w,p,hw,le,sub,?_,?_⟩
  · have card := (Finset.card_le_card sub).trans (show s.card ≤ 2^h by
      simpa [s,card_cube] using fit.bits)
    refine (Price.sum card (p.term f) (by omega) (fun y hy => ?_)).mono fit.cost.le
    rw [← hw y hy]
    exact (term y (sub hy)).smul (hc y (sub hy))
  · apply nat_le_order
    intro j hj
    rw [Pack.eval,map_sum,Finset.sum_subset st]
    · simpa [Pack.term, ← zsmul_eq_mul, p] using low w j hj
    · intro y hy hn
      have z : p.c y = 0 := not_not.mp fun e => hn (Finset.mem_filter.mpr ⟨hy,e⟩)
      simp [Pack.term,z]

lemma push_cutoff (fit : g.Fits h) (ha : g.Anchor h) (hf : g.Price v f h)
    (hi : ↑(cutoff h) ≤ order f) :
    ↑(cutoff (h+1)) ≤ order f := by
  by_contra! hn
  let n := (order f).toNat
  have e : order f = ↑n := (ENat.natCast_toNat (ne_top_of_lt hn)).symm
  rw [e,ENat.natCast_le_natCast] at hi
  rw [e,ENat.natCast_lt_natCast] at hn
  obtain ⟨w,p,hw,le,sub,-,low⟩ := tentative fit ha hf
  have b : (w+1)^2 ≤ (tab h+1)^2 := by gcongr
  have lt := Pack.low_order e hw (b.trans (fit.mult.le.trans hi))
    (fun _ hx => (cube_lt (sub hx)).2.2.2.le)
  exact low.not_gt (lt.trans (ENat.natCast_lt_natCast.mpr
    ((Nat.add_le_add b (Nat.mul_le_mul_left _ hn.le)).trans_lt fit.room)))

lemma cutoff_zero (fit : ∀ d ≥ h, g.Fits d) (ha : g.Anchor h) (hf : g.Price v f h)
    (hi : ↑(cutoff h) ≤ order f) : f = 0 := by
  have all d (hd : h ≤ d) : ↑(cutoff d) ≤ order f := by
    induction d, hd using Nat.le_induction with
    | base => exact hi
    | succ d hd ih => exact push_cutoff (fit d hd) (ha.mono hd) (hf.mono hd) ih
  ext n
  rw [map_zero]
  exact coeff_of_lt_order _ (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr
    ((show n < h+n+1 by omega).trans_le (Nat.le_self_pow (by decide) _)))
    (all (h+n+1) (by omega)))

open Filter

theorem capacity (ha : g.Anchor h) {d : ℕ} (hf : g.Price v f d) :
    ∃ (w : ℕ) (p : Pack), p.Homog v w ∧ p.Irred f := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp g.fits
  let n := r + h + d
  have nr : r ≤ n := by unfold n; omega
  have a : g.Anchor n := ha.mono (by unfold n; omega)
  obtain ⟨w,p,hw,-,-,price,low⟩ :=
    tentative (hr n nr) a (hf.mono (by unfold n; omega))
  have nb : n ≤ boost n := Nat.le_self_pow (by decide) _
  have z := cutoff_zero (fun _ h => hr _ (nr.trans (nb.trans h))) (a.mono nb) price low
  obtain ⟨q,sub,irr⟩ := Pack.extract z
  exact ⟨w,q,fun x hx => hw x (sub hx),irr⟩

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Access -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries OAI.NumberTheory.Transcendence.Exponential.ME CongruenceSubgroup OAI.NumberTheory.RankCircuits.XL.Quasi.Frame EisensteinSeries

lemma Growth.moderate {x : ZSer} {d : ℕ} (hx : Growth x d) :
    ∃ f, Shows 1 (castS x) f ∧ Moderate f := by
  refine Moderate.expansion _ d (fun n => ?_)
  rw [coeff_castS,Complex.norm_intCast]
  exact_mod_cast hx n

lemma RoughHecke.grows {B : ℕ} {a : ℕ → ℤ} (h : RoughHecke B a) : ∃ d, Growth (PowerSeries.mk a) d := by
  obtain ⟨d,k⟩ := h.growth
  exact ⟨d,fun n => by rw [coeff_mk]; exact (k n).trans (by gcongr; omega)⟩

private lemma eis_grows (w : ℕ) (c : ℤ) (hc : |c| ≤ 2^9) :
    Growth (mk (eisCoeff w c)) (9 + (w+1)) := by
  intro n
  rw [coeff_mk,eisCoeff]
  split
  · rw [abs_one]; exact one_le_pow₀ (by omega)
  · rw [abs_mul,Nat.abs_cast,pow_add]
    have b : (ArithmeticFunction.sigma w n : ℤ) ≤ (n:ℤ)^(w+1) := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ w n
    exact mul_le_mul (hc.trans (by gcongr; omega)) (b.trans (by gcongr; omega))
      (by positivity) (by positivity)

lemma anomaly_grows : Growth anomaly 11 := eis_grows 1 _ (by norm_num)

lemma tower_grows : Growth tower 41 := by
  have h : Growth a4 13 := eis_grows 3 _ (by norm_num)
  rw [tower,pow_succ,sq]
  exact ((h.mul h).mul h).mono (by decide)

lemma disc_grows : Growth disc 42 := by
  have h : Growth a6 15 := eis_grows 5 _ (by norm_num)
  rw [disc,sq]
  exact tower_grows.sub ((h.mul h).mono (by decide))

lemma e2_moderate : Moderate E2 := by
  obtain ⟨f,hf,m⟩ := anomaly_grows.moderate
  rw [cast_anomaly] at hf
  exact (hf.unique shows_e2) ▸ m

lemma Aff.tower_sub (u : Aff) : u.sub (castS tower) ∈ hol u.level 12 :=
  u.sub_hol (tower_hol 1) tower_grows.moderate

lemma Aff.disc_sub (u : Aff) : u.sub (castS disc) ∈ hol u.level 12 :=
  u.sub_hol (disc_hol 1) disc_grows.moderate

lemma hol_mono {N M w : ℕ} (h : N ∣ M) : hol N w ≤ hol M w := by
  rintro _ ⟨f,hf⟩
  have le : Γ(M) ≤ Γ(N) := by
    intro x hx
    rw [Gamma_mem] at hx ⊢
    obtain ⟨a,b,c,d⟩ := hx
    let r := ZMod.castHom h (ZMod N)
    exact ⟨by simpa using congrArg r a, by simpa using congrArg r b,
      by simpa using congrArg r c, by simpa using congrArg r d⟩
  exact ⟨weaken f (Subgroup.map_mono le),hf⟩

lemma qm_mono {N M w : ℕ} (h : N ∣ M) : qm N w ≤ qm M w := by
  apply Submodule.span_mono
  rintro _ ⟨n,k,rfl,f,hf,rfl⟩
  exact ⟨n,k,rfl,f,hol_mono h hf,rfl⟩

lemma Gauge.anchor (g : Gauge) (h : g.L ∣ g.N) : g.Anchor 42 := by
  let u := Aff.dil g.L g.hL
  have level : u.level ∣ g.N := by simpa [u,Aff.level,Aff.dil] using h
  constructor
  · apply Price.of_qm (by decide) (anomaly_grows.mono (by decide))
    rw [cast_anomaly, ← Aff.sub_dil]
    exact qm_mono level (u.sub_qm e2_moderate)
  · apply Price.of_qm (by decide) (tower_grows.mono (by decide))
    rw [← Aff.sub_dil]
    exact hol_le_qm (hol_mono level u.tower_sub)
  · apply Price.of_qm (by decide) disc_grows
    rw [← Aff.sub_dil]
    exact hol_le_qm (hol_mono level u.disc_sub)

lemma Gauge.consume (g : Gauge) (x : ZSer) (d N C : ℕ) (h : 2 ≤ d)
    (hx : Growth x d) (hn : N ∣ g.N) (hc : C ≤ g.C)
    (ha : ∀ r, 0 < r → ApproxAt g.p g.v N g.D r (C*r)
      (expand g.L g.hL (castS x))) :
    g.Price 2 x d := by
  refine ⟨h,hx,g.wrap_integral _ _,fun m => ?_⟩
  obtain ⟨Q,hQ,e⟩ := ha (m+1) (Nat.succ_pos _)
  let s := Finset.range (C*(m+1)+1)
  refine ⟨∑ w ∈ s, g.scale w (Q w), Submodule.sum_mem _ (fun w hw => ?_), fun i n => ?_⟩
  · exact scale_mem (qm_mono hn (hQ w))
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)).trans (Nat.mul_le_mul hc (by omega)))
  · rw [mem_ball,Pi.sub_apply,Finset.sum_apply]
    exact e (g.u i) (by unfold u; omega) (by simp [u, Nat.ModEq]) n

theorem relation {p : Nat.Primes} {v : AbsoluteValue ℂ ℝ} {B : ℕ} {a : ℕ → ℤ}
    (hv : IsNonarchimedean v)
    (hp : v p.val = (p.val:ℝ)⁻¹)
    (h : RoughHecke B a) (ha : Approx p v a) :
    ∃ (w : ℕ) (t : Pack), t.Homog 2 w ∧ t.Irred (mk a) := by
  obtain ⟨d,hd⟩ := h.grows
  obtain ⟨L,hL,N,D,C,hN,hD,approx⟩ := ha
  let g : Gauge := ⟨v,p,hv,hp,N*L,D,L,C+1,mul_pos hN (Nat.pos_of_ne_zero hL),hD,hL,by omega⟩
  refine Gauge.capacity (g.anchor (dvd_mul_left L N))
    (g.consume (mk a) (d+2) N C (by omega) (hd.mono (by omega))
      (dvd_mul_right N L) (Nat.le_succ C) ?_)
  rw [castS_mk]
  exact approx

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Reduction -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.Quasi


namespace Reduction

variable {R F K : Type} [CommRing R] [CommRing F] [CommRing K] [IsDomain K]
    (emb : R →+* F) (red : R →+* K)

private lemma shadow {α : Type} (n d : α → R) (x : α → F)
    (hx : ∀ i, emb (d i) * x i = emb (n i))
    (N D : K) (hD : D ≠ 0) (hn : ∀ i, red (n i) = N) (hd : ∀ i, red (d i) = D)
    (s : Finset α) :
    ∃ u v : R, red v ≠ 0 ∧
      emb v * ∑ i ∈ s, x i = emb u ∧ D * red u = red v * (s.card*N) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,v,nz,e,h⟩ := ih
    refine ⟨v*n i + d i*u,d i*v,by rw [map_mul,hd]; exact mul_ne_zero hD nz,?_,?_⟩
    · rw [map_mul,map_add,map_mul,map_mul, Finset.sum_insert hi, ← hx, ← e]
      ring
    · rw [map_add,map_mul,map_mul,map_mul,hd,hn,Finset.card_insert_of_notMem hi,Nat.cast_add,
        Nat.cast_one]
      linear_combination D * h

private lemma compare {α : Type} (inj : Function.Injective emb)
    (n d : α → R) (x : α → F)
    (hx : ∀ i, emb (d i) * x i = emb (n i))
    (N D : K) (hD : D ≠ 0) (hn : ∀ i, red (n i) = N) (hd : ∀ i, red (d i) = D)
    (s : Finset α) (hs : (s.card : K) = 0)
    {a : ℤ} {b c : F} {m p l q : R}
    (hb : emb p * b = emb m) (hc : emb q * c = emb l)
    (sum : a*b = c + ∑ i ∈ s, x i) :
    a*red m*red q = red l*red p := by
  obtain ⟨u,v,nz,e,h⟩ := shadow emb red n d x hx N D hD hn hd s
  have zero : red u = 0 := by simpa [hs,hD] using h
  have eq : v*(a*m*q) = v*(l*p) + u*p*q := by
    apply inj
    simp only [map_add,map_mul,map_intCast, ← hb, ← hc, ← e]
    linear_combination emb v * emb p * emb q * sum
  apply mul_left_cancel₀ nz
  simpa [zero] using congrArg red eq

open PowerSeries

private lemma residue (l : ℕ) [Fact l.Prime] :
    ∃ (K : Type) (_ : CommRing K), IsDomain K ∧ CharP K l ∧
      Nonempty (integralClosure ℤ ℂ →+* K) := by
  let p := RingHom.ker (Int.castRingHom (ZMod l))
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨q,hq,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := integralClosure ℤ ℂ) p (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (integralClosure ℤ ℂ))]
      exact bot_le)
  refine ⟨(integralClosure ℤ ℂ ⧸ q), inferInstance,inferInstance,⟨fun n => ?_⟩,
    ⟨Ideal.Quotient.mk _⟩⟩
  rw [← map_natCast (Ideal.Quotient.mk q), Ideal.Quotient.eq_zero_iff_mem,
    ← map_natCast (algebraMap ℤ (integralClosure ℤ ℂ)),
    ← Ideal.mem_comap]
  change (n : ℤ) ∈ q.under ℤ ↔ l ∣ n
  rw [e]
  change (Int.castRingHom (ZMod l)) _ = 0 ↔ _
  simp [CharP.cast_eq_zero_iff _ l]

private def plunge (R : Type) [CommRing R] : ZSer →+* PowerSeries R :=
  map (Int.castRingHom R)

omit [IsDomain K] in
private lemma map_plunge (r : R →+* K) (x : ZSer) :
    map r (plunge R x) = plunge K x := by
  ext; simp [plunge,coeff_map]

omit [IsDomain K] in
private lemma map_twist (r : R →+* K) (x : ZSer) (z : R) (j : ℕ) :
    map r (rescale (z^j) (plunge R x)) = rescale (r z ^ j) (plunge K x) := by
  rw [← map_plunge r x]
  ext; simp [coeff_map,coeff_rescale]

omit [IsDomain K] in
private lemma order_plunge (l : ℕ) [CharP K l] (x : ZSer) {n : ℕ} (hx : order x = ↑n)
    (hl : (coeff n x).natAbs < l) :
    order (plunge K x) = ↑n := by
  obtain ⟨nz,h⟩ := order_eq_nat.mp hx
  refine order_eq_nat.mpr ⟨?_,fun i hi => by simp [plunge,coeff_map,h i hi]⟩
  rw [plunge, coeff_map, Int.coe_castRingHom]
  intro e
  have dvd := (CharP.intCast_eq_zero_iff K l _).mp e
  exact hl.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz)
    (by simpa using Int.natAbs_dvd_natAbs.mpr dvd))

private lemma cross_orders {l r s : ℕ} (hl : 1 < l)
    (n d : PowerSeries K) (hn : order n = ↑r) (hd : order d = ↑s)
    (hl0 : l ≠ 0) (hll : l^2 ≠ 0) (a : ℤ)
    (eq : a * expand l hl0 n * expand (l^2) hll d =
      expand (l^2) hll n * expand l hl0 d) :
    r = s := by
  have e := congrArg order eq
  simp only [order_mul,order_expand,hn,hd,nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add] at e
  have ha : (a:K) ≠ 0 := by
    intro hz
    rw [← map_intCast (PowerSeries.C (R := K)),hz,map_zero,order_zero,top_add,top_add] at e
    exact (WithTop.coe_lt_top _).ne e.symm
  have oa : order (a:PowerSeries K) = ↑(0:ℕ) :=
    order_eq_nat.mpr (by simp [ha])
  rw [oa,Nat.cast_zero,zero_add, ← Nat.cast_add] at e
  have b := (ENat.natCast_inj.mp e)
  have pos : (l:ℤ) < l^2 := by exact_mod_cast (show l < l^2 by nlinarith)
  have t : (r:ℤ) = s := by
    have b' := congrArg (Nat.cast (R := ℤ)) b
    push_cast at b'
    apply mul_left_cancel₀ (sub_pos.mpr pos).ne'
    linear_combination -b'
  exact_mod_cast t



theorem orders (B : ℕ) (n d : ZSer) (g : Aff → QField)
    (nn : n ≠ 0) (dn : d ≠ 0)
    (eq : ∀ u : Aff, incl (u.sub (castS d)) * g u = incl (u.sub (castS n)))
    (tr : ∀ (l : ℕ) (hl : l.Prime), B < l → ∃ a : ℤ,
      a * g (Aff.dil l hl.ne_zero) =
        g (Aff.dil (l^2) (pow_ne_zero _ hl.ne_zero)) +
          ∑ j ∈ Finset.range l, g (Aff.twist l hl.ne_zero j)) :
    order n = order d := by
  let r := (order n).toNat
  let s := (order d).toNat
  have hn : order n = ↑r := (coe_toNat_order nn).symm
  have hd : order d = ↑s := (coe_toNat_order dn).symm
  rw [hn,hd,ENat.natCast_inj]
  obtain ⟨l,large,hl⟩ := Nat.exists_infinite_primes
    (B + (coeff r n).natAbs + (coeff s d).natAbs + 1)
  obtain ⟨a,h⟩ := tr l hl (by omega)
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨K,_,_,_,⟨red⟩⟩ := residue l
  have on := order_plunge (K := K) l n hn (by omega)
  have od := order_plunge (K := K) l d hd (by omega)
  have dne : plunge K d ≠ 0 :=
    order_finite_iff_ne_zero.mp (od.trans_lt (WithTop.coe_lt_top _))
  let T := integralClosure ℤ ℂ
  let i : T →+* ℂ := T.val.toRingHom
  let put := incl.comp (map i)
  have inj : Function.Injective put :=
    fun a b h => map_injective i Subtype.val_injective (incl_injective h)
  let z : T := ⟨root l,IsIntegral.of_pow hl.pos
    (by rw [(primitive_root hl.ne_zero).pow_eq_one]; exact isIntegral_one)⟩
  have rz : red z = 1 := by
    apply frobenius_inj K l
    have zz : z^l = 1 := Subtype.ext (primitive_root hl.ne_zero).pow_eq_one
    rw [frobenius_def,map_one,← map_pow,zz,map_one]
  let tw x (j : ℕ) := rescale (z^j) (plunge T x)
  have twred x j : map red (tw x j) = plunge K x := by
    unfold tw
    rw [map_twist,rz,one_pow,rescale_one,RingHom.id_apply]
  have twput j : put (tw d j) * g (Aff.twist l hl.ne_zero j) = put (tw n j) := by
    have p := eq (Aff.twist l hl.ne_zero j)
    rw [Aff.sub_twist,Aff.sub_twist] at p
    unfold put tw
    rw [RingHom.comp_apply,RingHom.comp_apply,map_twist,map_twist]
    exact p
  have dil (m) (hm : m ≠ 0) :
      put (expand m hm (plunge T d)) * g (Aff.dil m hm) =
        put (expand m hm (plunge T n)) := by
    have p := eq (Aff.dil m hm)
    rw [Aff.sub_dil,Aff.sub_dil] at p
    unfold put
    rw [RingHom.comp_apply,RingHom.comp_apply,map_expand,map_expand,map_plunge,map_plunge]
    exact p
  have c := compare put (map red) inj (tw n) (tw d)
    (fun j => g (Aff.twist l hl.ne_zero j)) twput _ _ dne (twred n) (twred d)
    (Finset.range l) (by
      rw [Finset.card_range,← map_natCast (PowerSeries.C (R := K)),
        CharP.cast_eq_zero K l,map_zero])
    (dil l hl.ne_zero) (dil (l^2) (pow_ne_zero _ hl.ne_zero)) h
  rw [map_expand,map_expand,map_expand,map_expand,map_plunge,map_plunge] at c
  exact cross_orders hl.one_lt _ _ on od _ _ a c

end Reduction
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Removal -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

namespace Vertical

variable {δ : Derivation ℤ QField QField} {p : Pack} {f : ZSer}

def across (δ : Derivation ℤ QField QField) (s : PowerSeries ℂ) (u : Aff) : QField :=
  (u.m:QField) * δ (incl (u.sub s))

lemma across_e2 (hv : Vertical δ) (u : Aff) : across δ e2 u = 1 := by
  have z := hv.vanish u.pos (u.defect e2_moderate)
  rw [Nat.cast_smul_eq_nsmul,map_sub,map_sub,hv.rise,map_nsmul,map_nsmul,nsmul_eq_mul] at z
  exact sub_eq_zero.mp z

lemma across_eq (hv : Vertical δ) (hp : p.eval f = 0) (u : Aff) :
    incl (u.sub (castS (anomaly * p.marked Quad.l f))) * across δ (castS f) u =
      incl (u.sub (castS (-(f * p.marked Quad.i f)))) := by
  let j := incl.comp (u.sub.comp castS)
  have e := Pack.vertical_identity hp j (hv.vanish u.pos u.tower_sub)
    (hv.vanish u.pos u.disc_sub)
  have a : ↑u.m * δ (j anomaly) = 1 := by
    unfold j; rw [RingHom.comp_apply,RingHom.comp_apply,cast_anomaly]
    exact hv.across_e2 u
  change j _ * (_ * δ (j f)) = j _
  rw [mul_left_comm, e, mul_left_comm, a, mul_one]

variable {B : ℕ} {a : ℕ → ℤ}

lemma across_trace (δ : Derivation ℤ QField QField) (h : RoughHecke B a)
    {l : ℕ} (hl : l.Prime) (hb : B < l) :
    a l * across δ (intSeries a) (Aff.dil l hl.ne_zero) =
      across δ (intSeries a) (Aff.dil (l^2) (pow_ne_zero _ hl.ne_zero)) +
        ∑ j ∈ Finset.range l, across δ (intSeries a) (Aff.twist l hl.ne_zero j) := by
  have e := congrArg (fun s => δ (incl s)) (h.trace hl hb)
  simp only [map_zsmul,map_nsmul,map_add,map_sum] at e
  simp only [zsmul_eq_mul,nsmul_eq_mul] at e
  simpa only [across,Aff.dil,Aff.twist,Nat.cast_one,one_mul] using e

private lemma unit_odd (n d : PowerSeries ℂ)
    (nn : constantCoeff n ≠ 0) (dn : constantCoeff d ≠ 0)
    (z : QField) (h : incl d * z = incl n)
    (hm : incl (rescale (-1) d) * -z = incl (rescale (-1) n)) : False := by
  have e : d * rescale (-1) n + rescale (-1) d * n = 0 := by
    apply incl_injective
    rw [map_add,map_mul,map_mul,← h,← hm,map_zero]
    ring
  have c := congrArg constantCoeff e
  rw [map_add,map_mul,map_mul,map_zero] at c
  have cr (x : PowerSeries ℂ) : constantCoeff (rescale (-1) x) = constantCoeff x := by
    simpa only [coeff_zero_eq_constantCoeff,pow_zero,one_mul] using coeff_rescale x (-1) 0
  rw [cr,cr,← two_mul] at c
  exact mul_ne_zero two_ne_zero (mul_ne_zero dn nn) c

private lemma no_odd (n d : ZSer) (nn : n ≠ 0) (dn : d ≠ 0)
    (ord : order n = order d)
    (z : QField) (h : incl (castS d) * z = incl (castS n))
    (hm : incl (rescale (-1) (castS d)) * -z = incl (rescale (-1) (castS n))) : False := by
  let e : ZSer := X^(order n).toNat
  have ne : castS e ≠ 0 := (map_ne_zero_iff castS castS_injective).mpr (pow_ne_zero _ X_ne_zero)
  have en : e * divXPowOrder n = n := X_pow_order_mul_divXPowOrder
  have ed : e * divXPowOrder d = d := by
    unfold e; rw [ord]; exact X_pow_order_mul_divXPowOrder
  have nz {s : ZSer} (ns : s ≠ 0) : constantCoeff (castS (divXPowOrder s)) ≠ 0 := by
    have e := coeff_castS (divXPowOrder s) 0
    simp only [coeff_zero_eq_constantCoeff] at e
    rw [e]
    simpa [constantCoeff_divXPowOrder_eq_zero_iff]
  refine unit_odd _ _ (nz nn) (nz dn) z ?_ ?_
  · apply mul_left_cancel₀ ((map_ne_zero_iff incl incl_injective).mpr ne)
    rw [← mul_assoc,← map_mul,← map_mul,ed,h,← map_mul,← map_mul,en]
  · have ne' := (map_ne_zero_iff _ (rescale_injective (neg_ne_zero.mpr one_ne_zero))).mpr ne
    apply mul_left_cancel₀ ((map_ne_zero_iff incl incl_injective).mpr ne')
    rw [← mul_assoc,← map_mul,← map_mul,← map_mul,ed,hm,
      ← map_mul,← map_mul,← map_mul,en]

theorem removal (h : RoughHecke B a) {w : ℕ} (hp : p.Homog 2 w)
    (hi : p.Irred (PowerSeries.mk a)) :
    ∃ k, ∀ x ∈ p.s, x.i = k := by
  obtain ⟨δ,hv⟩ := exists_vertical
  apply hi.fixed
  by_contra hn
  let f := PowerSeries.mk a
  let n := -(f * p.marked Quad.i f)
  let d := anomaly * p.marked Quad.l f
  have nn : n ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h.series_ne hn)
  have dn : d ≠ 0 := mul_ne_zero anomaly_ne (hi.marked_l_ne hp h.series_ne)
  have eq (u : Aff) :
      incl (u.sub (castS d)) * across δ (intSeries a) u = incl (u.sub (castS n)) := by
    rw [← castS_mk]
    exact hv.across_eq hi.1 u
  have ord := Reduction.orders B n d _ nn dn eq
    (fun l hl hb => ⟨a l,across_trace δ h hl hb⟩)
  refine no_odd n d nn dn ord (δ (incl (intSeries a))) ?_ ?_
  · have e := eq (Aff.dil 1 one_ne_zero)
    rw [across,Aff.sub_dil,Aff.sub_dil,Aff.sub_dil] at e
    simpa [Aff.dil] using e
  · have e := eq (Aff.twist 2 (by decide) 1)
    rw [across,h.series_odd,map_neg,map_neg,Aff.sub_twist,Aff.sub_twist] at e
    simpa [Aff.twist,root_two] using e

end Vertical
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Finite -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


def FiniteOrbit (f : ℍ → ℂ) : Prop :=
  (Set.range fun γ : SL(2,ℤ) => f ∣[(2:ℤ)] γ).Finite

namespace Roots

open OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

private def H : Subring (ℍ → ℂ) where
        carrier := {f | MDiff f}
        zero_mem' := mdifferentiable_const
        one_mem' := mdifferentiable_const
  /- -/ add_mem' := MDifferentiable.add
        neg_mem' := MDifferentiable.neg
        mul_mem' := MDifferentiable.mul

private lemma domain : IsDomain H := by
  let U := {z : ℂ | 0 < z.im}
  have an (x : H) : AnalyticOnNhd ℂ (x.val ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp x.property).analyticOnNhd isOpen_upperHalfPlaneSet
  have zero (x : H) (hx : ∀ z ∈ U, (x.val ∘ ofComplex) z = 0) : x = 0 :=
    Subtype.ext (funext fun z => by simpa using hx z z.im_pos)
  have : NoZeroDivisors H :=
    ⟨fun {x y} h => ((an x).eq_zero_or_eq_zero_of_mul_eq_zero (an y)
      (fun z _ => congrFun (congrArg Subtype.val h) (ofComplex z))
      (convex_halfSpace_im_gt 0).isPreconnected).imp (zero x) (zero y)⟩
  exact NoZeroDivisors.to_isDomain H

variable {α : Type}


lemma finite (s : Finset α) (l k : α → ℕ) (a : α → PowerSeries ℂ)
    (ha : ∀ i, a i ∈ hol 1 (k i)) (m : ℕ)
    (hne : ∑ i ∈ s with l i = m, a i ≠ 0)
    (w : ℕ) (hom : ∀ i ∈ s, k i + 2*l i = w)
    {x : PowerSeries ℂ} {f : ℍ → ℂ} (hf : Shows 1 x f)
    (eq : ∑ i ∈ s, a i * x^(l i) = 0) : FiniteOrbit f := by
  choose g hg using fun i => mem_hol.mp (ha i)
  let A i : H := ⟨g i,ModularFormClass.holo (g i)⟩
  have zfn : ∑ i ∈ s, (g i : ℍ → ℂ) * f^(l i) = 0 :=
    (Shows.sum _ _ _ (fun i _ => (hg i).mul (hf.pow (l i)))).unique
      (eq.symm ▸ Shows.zero 1)
  let P : Polynomial H := ∑ i ∈ s, Polynomial.monomial (l i) (A i)
  have nz : P ≠ 0 := by
    intro h
    have c : ∑ i ∈ s with l i = m, A i = 0 := by
      rw [Finset.sum_filter]
      simpa [P,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply] using
        congrArg (fun p : Polynomial H => p.coeff m) h
    have e : ∑ i ∈ s with l i = m, (g i : ℍ → ℂ) = 0 := by
      have h := congrArg H.subtype c
      rw [map_sum,map_zero] at h
      exact h
    exact hne ((Shows.sum _ _ _ (fun i _ => hg i)).series_unique
      (by rw [e]; exact Shows.zero 1) one_pos)
  have := domain
  refine ((Polynomial.finite_setOfPred_isRoot nz).image H.subtype).subset ?_
  rintro _ ⟨γ,rfl⟩
  refine ⟨⟨_,(hf.holomorphic one_pos).slash 2 γ⟩,?_,rfl⟩
  change P.eval _ = 0
  apply Subtype.ext
  change H.subtype _ = 0
  unfold P
  rw [Polynomial.eval_finsetSum,map_sum]
  funext z
  rw [Finset.sum_apply,Pi.zero_apply]
  have c := congrFun zfn (γ • z)
  rw [Finset.sum_apply,Pi.zero_apply] at c
  refine Eq.trans ?_ ((congrArg (· * ((denom γ z)⁻¹)^w) c).trans (zero_mul _))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.eval_monomial,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,
    Pi.mul_apply,Pi.pow_apply]
  change g i z * (f ∣[(2:ℤ)] γ) z ^ (l i) = _
  have he : ⇑(g i) ∣[(k i:ℤ)] γ = ⇑(g i) :=
    SlashInvariantForm.slash_action_eqn (g i) _
      ⟨γ,Gamma_mem.mpr ⟨Subsingleton.elim ..,Subsingleton.elim ..,
        Subsingleton.elim ..,Subsingleton.elim ..⟩,rfl⟩
  have e := congrFun he z
  rw [SL_slash_apply,zpow_neg,zpow_natCast, ← inv_pow] at e
  rw [← e,SL_slash_apply,zpow_neg,zpow_ofNat, ← inv_pow,mul_pow,
    ← hom i hi,pow_add,pow_mul]
  ring

lemma strip (p : Pack) {w : ℕ} (hp : p.Homog 2 w)
    {x : ZSer} {f : ℍ → ℂ} (hf : Shows 1 (castS x) f)
    (eq : p.eval x = 0) {r : ℕ} (fixI : ∀ q ∈ p.s, q.i = r) :
    FiniteOrbit f := by
  let a (q : Quad) := castS ((p.c q:ZSer) * (tower^q.j * disc^q.k))
  have split (q : Quad) (hq : q ∈ p.s) (y : ZSer) :
      castS anomaly ^ r * (a q * castS y ^ q.l) = castS (p.term y q) := by
    simp [a,Pack.term,Quad.term,fixI q hq]
    ring
  obtain ⟨z,hz⟩ := p.ne
  refine finite p.s Quad.l (fun q => 12*q.j + 12*q.k) a ?_ z.l ?_ (w - 2*r) ?_ hf ?_
  · intro q
    unfold a
    rw [map_mul,map_mul,map_pow,map_pow,map_intCast, ← zsmul_eq_mul]
    exact (hol 1 _).toAddSubgroup.zsmul_mem
      (hol_mul (hol_pow (tower_hol 1) _) (hol_pow (disc_hol 1) _)) _
  · intro e
    let t := p.restrict (p.s.filter (fun q => q.l = z.l)) (Finset.filter_subset ..)
      ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
    have sub : t.s ⊆ p.s := Finset.filter_subset ..
    have tw : t.Homog 2 w := fun q h => hp q (sub h)
    apply Pack.fixed_eval_one_ne tw (d := z.l) (fun q h => (Finset.mem_filter.mp h).2)
    apply castS_injective
    change ∑ q ∈ t.s, a q = 0 at e
    refine Eq.trans ?_ (show castS anomaly ^ r * ∑ q ∈ t.s, a q = castS 0 by rw [e]; simp)
    rw [Pack.eval,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q h => by simpa using! (split q (sub h) 1).symm)
  · intro q h
    have := hp q h
    rw [Quad.wt,Quad.base,fixI q h] at this
    omega
  · apply mul_left_cancel₀ (pow_ne_zero r ((map_ne_zero_iff _ castS_injective).mpr anomaly_ne))
    rw [Finset.mul_sum,mul_zero, ← map_zero castS, ← eq, Pack.eval, map_sum]
    exact Finset.sum_congr rfl fun q h => split q h x

end Roots

theorem finite_orbit {p : Nat.Primes} {v : AbsoluteValue ℂ ℝ} {B : ℕ} {a : ℕ → ℤ}
    (hv : IsNonarchimedean v) (hp : v p.val = (p.val:ℝ)⁻¹)
    (h : RoughHecke B a) (ha : Approx p v a) :
    ∃ f, Shows 1 (intSeries a) f ∧ Moderate f ∧ FiniteOrbit f := by
  obtain ⟨_,g⟩ := h.grows
  obtain ⟨f,hf,m⟩ := g.moderate
  obtain ⟨_,t,w,i⟩ := relation hv hp h ha
  obtain ⟨_,e⟩ := Vertical.removal h w i
  exact ⟨f,by rwa [← castS_mk],m,Roots.strip t w hf i.1 e⟩

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Width -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi



namespace Flow
open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


open ModularGroup

abbrev Fn := ℍ → ℂ

def act (f : Fn) (γ : SL(2,ℤ)) := f ∣[(2:ℤ)] γ

def orbit (f : Fn) : Set Fn := Set.range (act f)

lemma act_mem (f : Fn) (γ : SL(2,ℤ)) : act f γ ∈ orbit f := ⟨_,rfl⟩

lemma act_mul (f : Fn) (γ x : SL(2,ℤ)) : act f (γ*x) = act (act f γ) x :=
  SlashAction.slash_mul ..

lemma act_one (f : Fn) : act f 1 = f := by simp [act]

lemma act_inj (γ : SL(2,ℤ)) {f g} (h : act f γ = act g γ) : f = g := by
  have e := congrArg (fun a => act a γ⁻¹) h
  simpa [← act_mul,act_one] using e

lemma act_apply (f : Fn) (γ : SL(2,ℤ)) (z : ℍ) :
    act f γ z = f (γ • z) / denom γ z ^ 2 := by
  rw [act,SL_slash_apply,zpow_neg,zpow_ofNat,div_eq_mul_inv]

lemma act_T (f : Fn) (n : ℤ) (z : ℍ) :
    act f (T^n) z = f ((n:ℝ) +ᵥ z) := by
  rw [act_apply,modular_T_zpow_smul]
  rw [sl_denom]
  simp [coe_T_zpow]

lemma S_arg (z : ℍ) : ↑(S • z : ℍ) = (-1:ℂ) / z := by
  rw [sl_action,denom_S]; simp [S]

lemma act_S (f : Fn) (z : ℍ) : act f S z = f (S • z) / (z:ℂ)^2 := by
  rw [act_apply,denom_S]

variable {f g h : Fn}

lemma orbit_act (hg : g ∈ orbit f) (γ : SL(2,ℤ)) : act g γ ∈ orbit f := by
  obtain ⟨x,rfl⟩ := hg
  rw [← act_mul]
  exact act_mem ..

lemma exists_T (ho : (orbit f).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ g ∈ orbit f, act g (T^n) = g := by
  have := ho.fintype
  let P (a : ℕ) (g : orbit f) : orbit f := ⟨_,orbit_act g.property (T^a)⟩
  obtain ⟨a,b,h,e⟩ : ∃ a b, a < b ∧ P a = P b := by
    obtain ⟨a,b,n,e⟩ := Finite.exists_ne_map_eq_of_infinite P
    exact n.lt_or_gt.elim (fun l => ⟨_,_,l,e⟩) (fun l => ⟨_,_,l,e.symm⟩)
  refine ⟨b-a,by omega,fun g hg => act_inj (T^a) ?_⟩
  rw [← act_mul, ← pow_add,Nat.sub_add_cancel h.le]
  exact congrArg Subtype.val (congrFun e.symm ⟨g,hg⟩)

structure Family (f : Fn) (n : ℕ) : Prop where
  fin : (orbit f).Finite
  pos : 0 < n
  width : ∀ g ∈ orbit f, act g (T^n) = g
  shows : ∀ g ∈ orbit f, Shows n (qExpansion n g) g

lemma T_apply (n : ℕ) (hg : act g (T^n) = g) (z : ℍ) :
    g ((n:ℝ) +ᵥ z) = g z := by
  rw [← zpow_natCast] at hg
  simpa only [act_T,Int.cast_natCast] using congrFun hg z

lemma family (ho : FiniteOrbit f) (hm : Moderate f) (hd : MDiff f) : ∃ n, Family f n := by
  obtain ⟨n,p,e⟩ := exists_T ho
  refine ⟨n, ho,p,e,?_⟩
  rintro _ ⟨γ,rfl⟩
  have hp := Moderate.periodic_of_shift (act f γ) (n:ℝ) (fun z w hw => by
    have : z = (n:ℝ) +ᵥ w := UpperHalfPlane.ext (by rw [coe_vadd,hw,add_comm])
    rw [this,T_apply n (e _ (act_mem ..))])
  have np := Nat.cast_pos (α := ℝ) |>.mpr p
  exact hasSum_qExpansion np hp (hd.slash 2 γ) (hm.slash_bounded hd 2 γ np hp)

namespace Family

variable {n : ℕ}

lemma no_constant (F : Family f n) (hg : g ∈ orbit f) (hh : h ∈ orbit f)
    (c : ℂ) (hc : ∀ z, g z - h z = c) : g = h := by
  have diff z : act g S z - act h S z = c / (z:ℂ)^2 := by
    rw [act_S,act_S,← sub_div,hc]
  have e := diff ((n:ℝ) +ᵥ UpperHalfPlane.I)
  rw [T_apply n (F.width _ (orbit_act hg S)),T_apply n (F.width _ (orbit_act hh S)),
    diff,coe_vadd] at e
  have zero : c = 0 := by
    by_contra nz
    rw [div_eq_mul_inv,div_eq_mul_inv] at e
    have i := congrArg Complex.im (inv_inj.mp (mul_left_cancel₀ nz e))
    simp [sq] at i
    have : (0:ℝ) < n := Nat.cast_pos.mpr F.pos
    linarith
  exact funext fun z => sub_eq_zero.mp ((hc z).trans zero)

lemma separate (F : Family f n) (hg : g ∈ orbit f) (hh : h ∈ orbit f)
    (e : ∀ m : ℕ, m ≠ 0 → coeff m (qExpansion n g) = coeff m (qExpansion n h)) :
    g = h := by
  let s := qExpansion n g - qExpansion n h
  refine F.no_constant hg hh (coeff 0 s) (fun z => ?_)
  refine (((F.shows _ hg).sub (F.shows _ hh)) z).unique ?_
  have term (m : ℕ) (hm : m ≠ 0) : coeff m s = 0 := by
    unfold s; rw [map_sub,e m hm,sub_self]
  refine (hasSum_ite_eq 0 (coeff 0 s)).congr_fun (fun i => ?_)
  change coeff i s * _ = _
  by_cases hi : i = 0
  · simp [hi]
  · simp [term i hi,hi]

end Family
end Flow
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

