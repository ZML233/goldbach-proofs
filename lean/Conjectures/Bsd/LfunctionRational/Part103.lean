import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part101
import Conjectures.Bsd.LfunctionRational.Part102
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part13
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part48
import Conjectures.Bsd.LfunctionRational.Part63
import Conjectures.Bsd.LfunctionRational.Part67
import Conjectures.Bsd.LfunctionRational.Part68
import Conjectures.Bsd.LfunctionRational.Part79
import Conjectures.Bsd.LfunctionRational.Part80
import Conjectures.Bsd.LfunctionRational.Part89
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part97
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Oct -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

structure Oct where
  r : GRes trio
  R : GQ →* Mat ℂ
  law : Tiara r R

namespace Oct

variable (o : Oct) {g h : GQ}

def ρ : GQ →* Cube := o.r.rho.toHomUnits

lemma local_rho : IsLocallyConstant o.ρ :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun g => by
    have ev : ∀ᶠ h in nhds g, o.r.rho h ∈ ({o.r.rho g} : Set _) :=
      o.r.continuous.continuousAt.eventually ((isOpen_discrete _).mem_nhds rfl)
    exact ev.mono fun _ e => Units.ext e

lemma det_rho (g) : det3 (o.ρ g) = (cycl₁ trio g : ZMod trio) := o.r.det_rho _

lemma det_in (hg : g ∈ inside) : det3 (o.ρ g) = 1 :=
  (o.det_rho _).trans (mem_inside.mp hg)
lemma det_out (hg : g ∉ inside) : det3 (o.ρ g) = -1 :=
  (o.det_rho _).trans (cycl_out hg)


def quats : Subgroup GQ := palm.comap o.ρ

instance : o.quats.Normal := by unfold quats; infer_instance

lemma quats_open : IsOpen (o.quats : Set GQ) := o.local_rho palm

lemma quats_inside : o.quats ≤ inside :=
  fun _ hg => mem_inside.mpr ((o.det_rho _).symm.trans (palm_det hg))

lemma quats_cases (hg : g ∈ o.quats) :
    Scalar (o.ρ g) ∨ Quarter (o.ρ g) := hg

lemma scalar_mem (hg : Scalar (o.ρ g)) : g ∈ o.quats := Or.inl hg
lemma quarter_mem (hg : Quarter (o.ρ g)) : g ∈ o.quats := Or.inr hg

lemma square_cases (hg : g ∉ inside) :
    o.ρ (g^2) = 1 ∨ Quarter (o.ρ (g^2)) := by
  rw [map_pow]; exact outside_square (o.det_out hg)

lemma square_out (hg : g ∉ inside) : g^2 ∈ o.quats :=
  (o.square_cases hg).elim (fun e => o.scalar_mem (Or.inl e)) o.quarter_mem

lemma cube_scalar (hg : g ∈ inside) (ng : g ∉ o.quats) :
    Scalar (o.ρ (g^3)) := by rw [map_pow]; exact inside_cube (o.det_in hg) ng

lemma cube_in (hg : g ∈ inside) : g^3 ∈ o.quats := by
  by_cases ng : g ∈ o.quats
  · exact o.quats.pow_mem ng _
  exact o.scalar_mem (o.cube_scalar hg ng)

lemma thirds (hg : g ∈ inside) (ng : g ∉ o.quats)
    (hh : h ∈ inside) (nh : h ∉ o.quats) :
    g*h ∈ o.quats ∨ g*h⁻¹ ∈ o.quats := by
  change o.ρ _ ∈ palm ∨ o.ρ _ ∈ palm
  simp only [map_mul,map_inv]
  exact palm_three (o.det_in hg) (o.det_in hh) ng nh

lemma mat_ind {P : Mat F3 → Prop} (z)
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : F3) x, P x → P (a • x))
    (rep : ∀ g ∈ inside, P (o.ρ g).val) : P z := by
  have sz : z ∈ Submodule.span F3 ((fun g => (o.ρ g).val) '' (inside : Set GQ)) := by
    have ade : Submodule.span F3 ((fun g => (o.ρ g).val) '' (inside : Set GQ)) = ⊤ :=
      o.law.adequate
    rw [ade]; exact Submodule.mem_top
  induction sz using Submodule.span_induction with
  | mem _ h => obtain ⟨_,hg,rfl⟩ := h; exact rep _ hg
  | zero => exact zero
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | smul _ _ _ hx => exact smul _ _ hx

private lemma central {z : Mat F3}
    (hz : ∀ g ∈ inside, z * (o.ρ g).val = (o.ρ g).val * z)
    (x : Mat F3) :
    z*x = x*z := by
  induction x using o.mat_ind with
  | zero => simp
  | add x y hx hy => rw [mul_add,add_mul,hx,hy]
  | smul _ _ hx => rw [smul_mul_assoc,mul_smul_comm,hx]
  | rep _ hg => exact hz _ hg

private lemma noncentral (x : Cube) (nx : ¬Scalar x) :
    ∃ g ∈ inside, x * o.ρ g ≠ o.ρ g * x := by
  by_contra! all
  have hz g (hg : g ∈ inside) : x.val * (o.ρ g).val = (o.ρ g).val * x.val :=
    congrArg Units.val (all g hg)
  have : x.val ∈ Set.range (Matrix.scalar _) :=
    Matrix.mem_range_scalar_of_commute_single (fun _ _ _ => (o.central hz _).symm)
  obtain ⟨r,e⟩ := this
  apply nx
  rcases signs r with rfl|rfl|rfl
  · exact (x.ne_zero (e.symm.trans (map_zero _))).elim
  · exact Or.inl (Units.ext (e.symm.trans (map_one _)))
  · rw [map_neg,map_one] at e; exact Or.inr (Units.ext e.symm)

private lemma nonscalar : ∃ g ∈ inside, ¬ Scalar (o.ρ g) := by
  by_contra! all
  have z (x : Mat F3) : x 0 1 = 0 := by
    induction x using o.mat_ind with
    | zero => simp
    | add _ _ hx hy => simp [hx,hy]
    | smul _ _ hx => simp [hx]
    | rep _ hg => rcases all _ hg with e|e <;> simp [e]
  exact one_ne_zero (z (Matrix.of fun _ _ => 1))

private lemma scalar_comm {x : Cube} (h : Scalar x) (y : Cube) :
    x*y=y*x := by rcases h with rfl|rfl <;> simp

lemma quarter_exists : ∃ g, Quarter (o.ρ g) := by
  by_contra! n
  have com a (ha : a ∈ o.quats) (y : Cube) :=
    scalar_comm ((o.quats_cases ha).resolve_right (n _)) y
  obtain ⟨g,hg,ng⟩ := o.nonscalar
  obtain ⟨h,hh,d⟩ := o.noncentral _ ng
  apply d
  by_cases gq : g ∈ o.quats
  · exact com _ gq _
  by_cases hq : h ∈ o.quats
  · exact (com _ hq _).symm
  rcases o.thirds hg gq hh hq with gh|gh
  · have e := com _ gh (o.ρ h)
    rw [map_mul, ← mul_assoc (o.ρ h)] at e
    exact mul_right_cancel e
  · have e := com _ gh (o.ρ h)
    rw [map_mul,map_inv, inv_mul_cancel_right, ← mul_assoc,
      eq_mul_inv_iff_mul_eq] at e
    exact e


lemma partner {a : GQ} (qa : Quarter (o.ρ a)) :
    ∃ b, Quarter (o.ρ b) ∧ o.ρ b * o.ρ a = -(o.ρ a * o.ρ b) := by
  obtain ⟨g,hg,d⟩ := o.noncentral _ qa.not_scalar
  have q : Quarter (o.ρ (g*a*g⁻¹)) := by
    rw [map_mul,map_mul,map_inv,Quarter,det3_conj,tr3_conj]
    exact qa
  rcases qa.prod q with e|e|p
  · rw [map_mul,map_mul,map_inv] at e
    exact (d (eq_mul_inv_iff_mul_eq.mp e)).elim
  · have z : o.ρ g * o.ρ a = -(o.ρ a * o.ρ g) := by
      rw [map_mul,map_mul,map_inv, ← neg_eq_iff_eq_neg] at e
      rw [← neg_mul]; exact (eq_mul_inv_iff_mul_eq.mp e).symm
    refine ⟨g, ⟨o.det_in hg, ?_⟩, z⟩
    have t := tr3_conj (o.ρ a) (o.ρ g)
    rw [← neg_eq_iff_eq_neg] at z
    rw [← z,neg_mul,mul_inv_cancel_right,tr3_neg] at t
    exact (by decide : ∀ x : F3, -x=x → x=0) _ t
  · exact ⟨_,q,qa.anti q p⟩

lemma outside_exists : ∃ g : GQ, g ∉ inside ∧ Quarter (o.ρ (g^2)) := by
  have : ∃ g : GQ, g ∉ inside ∧ tr3 (o.ρ g) ≠ 0 := by
    by_contra! all
    let x := o.ρ conjInf
    have z (y : Mat F3) : (x.val * y).trace = 0 := by
      induction y using o.mat_ind with
      | zero => simp
      | add _ _ hx hy => rw [mul_add, Matrix.trace_add, hx, hy, add_zero]
      | smul _ _ hy => rw [mul_smul_comm, Matrix.trace_smul, hy, smul_zero]
      | rep g hg =>
        change tr3 (o.ρ conjInf * _) = 0
        rw [← map_mul]
        exact all _ (mt (inside.mul_mem_cancel_right hg).mp conj_out)
    have e := z (x⁻¹).val
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.trace_fin_two] at e
    exact (by decide : (1:F3)+1 ≠ 0) e
  obtain ⟨g,hg,t⟩ := this
  refine ⟨g,hg,?_⟩
  rw [map_pow]
  refine ⟨by simp [o.det_out hg], ?_⟩
  rw [tr3,Units.val_pow_eq_pow_val,trace_square, ← det3_eq,o.det_out hg]
  rcases (signs _).resolve_left (show (o.ρ g).val.trace ≠ 0 from t) with h|h <;>
    rw [h] <;> decide

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Skein -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

structure Spell (t : GQ → ℂ) : Prop where
  one : t 1 = 2
  product (x y : GQ) : t x * t y = t (x*y) + sign y * t (x*y⁻¹)

namespace Spell

variable {t : GQ → ℂ} (h : Spell t)
include h

lemma back (x) : t x = sign x * t x⁻¹ := by
  have e := h.product 1 x
  rw [one_mul,one_mul,h.one] at e
  linear_combination e

lemma comm (x y) : t (x*y) = t (y*x) := by
  have e := h.back (x*y⁻¹)
  rw [map_mul,sign_inv,mul_inv_rev,inv_inv] at e
  linear_combination h.product y x - h.product x y - sign y * e -
    sign x * t (y*x⁻¹) * (sign_sq y)

lemma conj (x y) : t (x*y*x⁻¹) = t y := by rw [h.comm, inv_mul_cancel_left]

lemma square (x) : t x ^ 2 = t (x^2) + 2 * sign x := by
  rw [pow_two,h.product,mul_inv_cancel,h.one,mul_comm (sign x),pow_two]

lemma twist : Spell (fun x => sign x * t x) where
  one := by simp [h.one]
  product x y := by
    rw [map_mul,map_mul,sign_inv]
    linear_combination sign x * sign y * h.product x y

end Spell

namespace Oct

variable (o : Oct) {g h : GQ}

def tr (g) := (o.R g).trace

lemma spell : Spell o.tr where
  one := by simp [tr]
  product x y := by
    simp only [tr,map_mul,sign_eq]
    rw [← o.law.det]
    exact skein _ _ _ (by rw [← map_mul,mul_inv_cancel,map_one])

lemma one_iff (g) : o.R g = 1 ↔ o.ρ g = 1 :=
  by rw [o.law.ker,Units.ext_iff]; rfl

lemma tr_eq (e : o.ρ g = o.ρ h) : o.tr g = o.tr h := by
  have k : o.R (g*h⁻¹) = 1 := (o.one_iff _).mpr (by rw [map_mul,e,map_inv,mul_inv_cancel])
  have : o.R g = o.R h := by
    calc o.R g
        _ = o.R (g*h⁻¹) * o.R h := by rw [← map_mul,inv_mul_cancel_right]
        _ = _ := by rw [k, one_mul]
  rw [tr,tr,this]

lemma tr_scalar_one (e : o.ρ g = 1) : o.tr g = 2 :=
  (o.tr_eq (e.trans (map_one o.ρ).symm)).trans o.spell.one

lemma tr_scalar_neg (e : o.ρ g = -1) : o.tr g = -2 := by
  have d := sign_in (o.quats_inside (o.scalar_mem (Or.inr e)))
  have j : o.ρ (g^2) = 1 := by rw [map_pow,e]; simp
  have s := o.spell.square g
  rw [o.tr_scalar_one j,d] at s
  have q : o.tr g ^ 2 = 2 ^ 2 := by rw [s]; norm_num
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp q).resolve_left fun t => ?_
  have k := (o.one_iff _).mpr j
  rw [map_pow,ch,o.law.det, ←sign_eq,d,one_smul, ←tr, t, sub_eq_iff_eq_add] at k
  rw [← two_smul ℂ] at k
  have eq := (o.one_iff g).mp (smul_right_injective _ (two_ne_zero' ℂ) k)
  exact neg_cube_ne _ (e.symm.trans eq)

lemma tr_quarter (q : Quarter (o.ρ g)) : o.tr g = 0 := by
  have s := o.spell.square g
  have e : o.ρ (g^2) = -1 := by rw [map_pow,pow_two,q.mul_self]
  rw [o.tr_scalar_neg e, sign_in (o.quats_inside (o.quarter_mem q))] at s
  simpa using s

lemma tr_out_sq (hg : g ∉ inside) (q : Quarter (o.ρ (g^2))) :
    o.tr g ^ 2 = -2 := by rw [o.spell.square,sign_out hg,o.tr_quarter q]; norm_num

private lemma twins (hg : g ∉ inside) (hh : h ∉ inside) :
    ∃ z, let h' := z*h*z⁻¹; g*h' ∈ o.quats ∧ g*h'⁻¹ ∈ o.quats := by
  let x := g*h⁻¹
  have hx : x ∈ inside := inside_pair hg (mt inside.inv_mem_iff.mp hh)
  refine ⟨x⁻¹, ?_⟩
  rw [inv_inv]; let y := x⁻¹ * h * x
  change g*y ∈ o.quats ∧ g*y⁻¹ ∈ o.quats
  have a := o.square_out hh
  have b := o.square_out (g := h*x⁻¹)
    (mt (inside.mul_mem_cancel_right (inside.inv_mem hx)).mp hh)
  let conj {q} (hq : q ∈ o.quats) (u) :=
    (inferInstance : o.quats.Normal).conj_mem q hq u
  have sy : y^2 ∈ o.quats := by
    simpa [y,pow_two,mul_assoc] using conj a x⁻¹

  have gy : g*y ∈ o.quats := by
    have : g = x*h := (inv_mul_cancel_right ..).symm
    rw [this]
    simpa [y, pow_succ,mul_assoc] using o.quats.mul_mem (conj b x) (o.cube_in hx)
  exact ⟨gy, by simpa [pow_two,mul_assoc] using o.quats.mul_mem gy (o.quats.inv_mem sy)⟩

private lemma unique {t : GQ → ℂ} (ht : Spell t)
    (agr : ∀ g ∈ o.quats, t g = o.tr g)
    {u : GQ} (hu : u ∉ inside) (qu : Quarter (o.ρ (u^2))) (au : t u = o.tr u) :
    ∀ g, t g = o.tr g := by
  have nz : o.tr u ≠ 0 := fun e => by
    have := o.tr_out_sq hu qu
    rw [e] at this; norm_num at this
  have out {x} (hx : x ∉ inside) : t x = o.tr x := by
    obtain ⟨z,hz,hz'⟩ := o.twins hx hu
    have p := ht.product x (z*u*z⁻¹)
    rw [agr _ hz, agr _ hz', ← o.spell.product, o.spell.conj, ht.conj, au] at p
    exact mul_right_cancel₀ nz p
  let d x := t x - o.tr x
  have same {x} (hx : x ∈ inside) : d (x*u^2) = d x := by
    have p := ht.product (x*u) u
    rw [out (mt (inside.mul_mem_cancel_left hx).mp hu), au, o.spell.product,
      mul_inv_cancel_right, mul_assoc, ←pow_two, sign_out hu] at p
    dsimp [d]; linear_combination -p

  intro x
  by_cases hx : x ∈ inside; swap
  · exact out hx
  have s := same hx
  have i := same (inside.mul_mem hx (inside.inv_mem (inside_square u)))
  rw [inv_mul_cancel_right] at i
  have p := ht.product x (u^2)
  rw [agr _ (o.quarter_mem qu)] at p
  have q := o.spell.product x (u^2)
  rw [o.tr_quarter qu,sign_in (inside_square u)] at p q
  dsimp [d] at s i
  linear_combination (-p+q-s+i)/2

theorem rigid {t : GQ → ℂ} (ht : Spell t)
    (agr : ∀ g ∈ o.quats, t g = o.tr g) :
    (∀ g, t g = o.tr g) ∨ (∀ g, t g = sign g * o.tr g) := by
  obtain ⟨u,hu,qu⟩ := o.outside_exists
  have s := ht.square u
  rw [agr _ (o.quarter_mem qu), ← o.spell.square] at s
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with e|e
  · exact Or.inl (o.unique ht agr hu qu e)
  have k : ∀ g, sign g * t g = o.tr g := by
    refine o.unique ht.twist ?_ hu qu ?_
    · intro g hg; rw [agr _ hg,sign_in (o.quats_inside hg),one_mul]
    · rw [e,sign_out hu,neg_mul_neg,one_mul]
  right; intro g
  rw [← k,← mul_assoc, ← pow_two,sign_sq,one_mul]

end Oct
end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Axle -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

namespace Oct

variable (o : Oct) {g h : GQ}

def spike : GQ := o.quarter_exists.choose
def ax : Cube := o.ρ o.spike
lemma quarter_ax : Quarter o.ax := o.quarter_exists.choose_spec

def spoke := Subgroup.zpowers o.ax
def axle : Subgroup GQ := o.spoke.comap o.ρ

lemma axle_open : IsOpen (o.axle : Set GQ) := o.local_rho o.spoke

lemma spoke_palm : o.spoke ≤ palm :=
  Subgroup.zpowers_le.mpr (Or.inr o.quarter_ax)

lemma axle_quats : o.axle ≤ o.quats := fun _ hg => o.spoke_palm hg

lemma ax_spoke : o.ax ∈ o.spoke := Subgroup.mem_zpowers _
lemma spike_axle : o.spike ∈ o.axle := o.ax_spoke

lemma commute_ax (hg : g ∈ o.axle) : Commute o.ax (o.ρ g) := by
  obtain ⟨n, hn⟩ := hg
  rw [← hn]
  exact (Commute.refl _).zpow_right _

lemma neg_spoke : (-1) ∈ o.spoke := by
  rw [← o.quarter_ax.mul_self]; exact o.spoke.mul_mem o.ax_spoke o.ax_spoke

lemma scalar_axle (hg : Scalar (o.ρ g)) : g ∈ o.axle := by
  change o.ρ g ∈ o.spoke
  rcases hg with e|e
  · rw [e]; exact o.spoke.one_mem
  rw [e]; exact o.neg_spoke

lemma off_quarter (hg : g ∈ o.quats) (ng : g ∉ o.axle) : Quarter (o.ρ g) :=
  (o.quats_cases hg).resolve_left (mt o.scalar_axle ng)

lemma off_square (hg : g ∈ o.quats) (ng : g ∉ o.axle) :
    o.ρ (g^2) = -1 := by rw [map_pow,pow_two,(o.off_quarter hg ng).mul_self]

lemma off_anti (hg : g ∈ o.quats) (ng : g ∉ o.axle) :
    o.ax * o.ρ g = -(o.ρ g * o.ax) := by
  have q := o.off_quarter hg ng
  change o.ρ g ∉ o.spoke at ng
  rcases q.prod o.quarter_ax with e|e|p
  · rw [e] at ng; exact (ng o.ax_spoke).elim
  · rw [e,← o.quarter_ax.inv] at ng; exact (ng (o.spoke.inv_mem o.ax_spoke)).elim
  · exact q.anti o.quarter_ax p

lemma axle_pair (hg : g ∈ o.quats) (ng : g ∉ o.axle)
    (hh : h ∈ o.quats) (nh : h ∉ o.axle) : g*h ∈ o.axle := by
  by_contra n
  have e := o.off_anti (o.quats.mul_mem hg hh) n
  rw [map_mul, ← mul_assoc,o.off_anti hg ng, neg_mul, mul_assoc, o.off_anti hh nh,
    mul_neg, neg_neg, ← mul_assoc] at e
  exact neg_cube_ne _ e.symm

lemma off_exists : ∃ g ∈ o.quats, g ∉ o.axle := by
  obtain ⟨g,q,e⟩ := o.partner o.quarter_ax
  exact ⟨g,o.quarter_mem q,fun hg => neg_cube_ne _ (e.symm.trans (o.commute_ax hg).symm)⟩

lemma off_conj (hg : g ∈ o.quats) (ng : g ∉ o.axle) (hh : h ∈ o.axle) :
    o.ρ (g⁻¹*h*g) = (o.ρ h)⁻¹ := by
  have n := mt (o.axle.mul_mem_cancel_left hh).mp ng
  have e := (o.off_square (o.quats.mul_mem (o.axle_quats hh) hg) n).trans
    (o.off_square hg ng).symm
  rw [map_pow,map_pow,map_mul,pow_two,pow_two,←mul_assoc] at e
  have := mul_right_cancel e
  rw [map_mul,map_mul,map_inv, mul_assoc,inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
  exact this

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Climb -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

lemma allComplex {a : Emb K} (h : a.den ≤ inside) : AllComplex K :=
  allComplex_iff.mpr fun b e => by
    obtain ⟨g,rfl⟩ := a.trans b
    exact conj_out ((normal_conj _ _ _).mp (h ((a.den_smul ..).mp e)))

private lemma ζ_fix (g : GQ) : g (zeta trio) = zeta trio ↔ g ∈ inside := by
  have hz := primitive_zeta trio.prop.ne_zero
  rw [cycl₁_pow trio g hz.pow_eq_one,mem_inside]
  exact (root_injective hz).eq_iff' (root_one hz.pow_eq_one)

private lemma guide {t : Flight K L} {g : GQ} {a : Emb L} (h : a.den ≤ inside)
    (e : a.comp t.job = g • a)
    (d : t.d = 2 ∧ g ∉ inside ∨ t.d = 3 ∧ g ∈ inside) : t.Guided := by
  obtain ⟨z,z'⟩ := (a.foreign (zeta trio)).mp fun _ hu => (ζ_fix _).mpr (h hu)
  refine ⟨z,a.injective ?_,?_⟩
  · rw [map_zero,map_add,map_one,map_add,map_pow,z']
    have s : ∑ i ∈ Finset.range 3, zeta trio ^ i = 0 :=
      (primitive_zeta trio.prop.ne_zero).geom_sum_eq_zero trio.prop.one_lt
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,
      pow_one,pow_zero] at s
    linear_combination s
  · have ez : a (t.job z) = g (a z) := DFunLike.congr_fun e z
    rwa [Ne,← a.injective.eq_iff (a := t.job z),ez,z',ζ_fix]

namespace Land

lemma quadratic (k : Land K inside) : ∃ t : Flight ℚ K, t.d = 2 ∧ t.Guided := by
  have j : Jump ⊤ inside conjInf 2 :=
    .two le_top (fun _ _ n _ _ => inside_pair n) trivial conj_out
  let a := Classical.arbitrary (Emb K)
  obtain ⟨t,two,e⟩ := j.flight rational (k a)
  exact ⟨t,two, guide (k a).le e (.inl ⟨two,conj_out⟩)⟩

lemma cubic (k : Land K inside) {o : Oct}
    (l : Land L o.quats) (ne : ¬ inside ≤ o.quats) :
    ∃ t : Flight K L, t.d = 3 ∧ t.Guided := by
  obtain ⟨g,m,n⟩ := Set.not_subset.mp ne
  have j : Jump inside o.quats g 3 := by
    refine ⟨by decide,o.quats_inside,m,n,fun z => (normal_conj _ z g).mpr,
      o.cube_in m, fun h hh => ?_⟩
    by_cases hq : h ∈ o.quats
    · exact ⟨0, by simpa⟩
    rcases o.thirds hh hq m n with e|e
    · exact ⟨1, by simpa⟩
    · exact ⟨-1, by simpa⟩
  let a := Classical.arbitrary (Emb L)
  obtain ⟨t,d,e⟩ := j.flight k (l a)
  exact ⟨t,d, guide ((l a).le.trans o.quats_inside) e (.inr ⟨d,m⟩)⟩

lemma last {o : Oct} (l : Land K o.quats) {a : Emb L} (top : a.den = o.axle) :
    ∃ (t : Flight K L), t.d = 2 ∧
      ∃ g ∈ o.quats, g ∉ o.axle ∧ a.comp t.job = g • a := by
  obtain ⟨g,m,n⟩ := o.off_exists
  have j := Jump.two o.axle_quats (fun _ h n _ => o.axle_pair h n) m n
  obtain ⟨t,d,e⟩ := j.flight l top
  exact ⟨t,d,g,m,n,e⟩

end Land

variable {p : Primes}

lemma Land.degree_out (k : Land K inside) (good : Good K p)
    (v : Spot K (some p)) (h : fr p ∉ inside) : v.deg = 2 :=
  ((Nat.dvd_prime Nat.prime_two).mp
    ((k.deg good v _).mp (inside_square _))).resolve_left
      (mt (k.degree_one good v).mp h)

lemma Land.split_rat (k : Land K inside) (good : Good K p) (t : Flight ℚ K)
    (v : Spot ℚ (some p)) : t.Split v ↔ fr p ∈ inside := by
  rw [k.split good,Spot.deg_rat,pow_one]

lemma fr_inside {p : Primes} (ne : p ≠ trio) :
    fr p ∈ inside ↔ p.val % 3 = 1 := by
  rw [mem_inside]
  show (cycl₁ trio (loc p (frob p)) : ZMod trio) = 1 ↔ _
  rw [cycl₁_frob ne.symm, ← (ZMod.val_injective _).eq_iff, ZMod.val_natCast,ZMod.val_one]
  rfl

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Stages -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

def Stable (S : Set Primes) (a : Tones L) : Prop :=
  ∀ p ∈ S, ∀ w (σ : L →+* L), a p (w.under σ) = a p w


structure Tune (S : Set Primes) (a : Tones L) : Prop where
  ac : AllComplex L
  cofin : S ∈ cofinite
  good : ∀ p ∈ S, Good L p
  occurs : Occurs S 1 a
  stable : Stable S a
  fan : Fan 1 (fun p w => a p w = -2)

namespace Tune

variable {S : Set Primes} {a : Tones L} {t : Flight K L}

lemma summit [CFT.Global] (ta : Tune S a) (guide : t.Guided) :
    t.Summit S a where
  guided := guide
  ac := ta.ac
  cofin := ta.cofin
  good := ta.good
  escape := escape t ta.cofin
  occurs := ta.occurs
  stable p hp w := ta.stable p hp w _
  aux := ta.fan.aux t ta.cofin

lemma down (ta : Tune S a) {b} (d : t.Down S a 1 b)
    (ac : AllComplex K) (st : Stable S b) : Tune S b where
  ac := ac
  cofin := ta.cofin
  good p hp := (ta.good p hp).under t.i
  occurs := d.occurs
  stable := st
  fan := ta.fan.down t (map_one _) (by
    filter_upwards [ta.cofin] with p hp w hw s
    rw [d.tone p hp,s,adams_one] at hw
    exact hw)

end Tune


def High (o : Oct) (S : Set Primes) (a : Tones L) : Prop :=
  ∀ p ∈ S, ∀ w, a p w = o.tr (fr p ^ w.deg)


structure Oct.Guest (o : Oct) (g : GQ) (x : ℂ) : Prop where
  raw : g ∈ o.quats → x = o.tr g
  cube : g ∈ inside → g ∉ o.quats → x ^ 3 - 3*x = o.tr (g^3)
  out : g ∉ inside → x = o.tr (g^2)

def Mid (o : Oct) (S : Set Primes) (a : Tones K) : Prop :=
  ∀ p ∈ S, ∀ v, o.Guest (fr p) (a p v)


def Peak : Prop :=
  ∀ (o : Oct) (L : Type) [Field L] [NumberField L],
    Land L o.quats → ∃ (S : Set Primes) (a : Tones L), Tune S a ∧ High o S a


def Plateau : Prop :=
  ∀ (o : Oct) (K : Type) [Field K] [NumberField K],
    Land K inside → ∃ (S : Set Primes) (a : Tones K), Tune S a ∧ Mid o S a

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Quartic -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

namespace Oct

variable (o : Oct)

lemma cantor_exists : ∃ c : Cant o.spoke, Set.InjOn c.val (o.spoke : Set Cube) := by
  obtain ⟨c,i,_⟩ := Cant.spin o.ax _ (twine_order (orderOf_pos _))
  exact ⟨c,i⟩

def cantor := o.cantor_exists.choose


def note (g : GQ) := o.cantor.val (o.ρ g)
def tone (g : GQ) := glow (o.note g)

variable {g h : GQ}

lemma note_mul (hg : g ∈ o.axle) (hh : h ∈ o.axle) :
    o.note (g*h) = o.note g + o.note h := by
  rw [note,map_mul]
  exact o.cantor.mul hg hh

lemma tone_mul (hg : g ∈ o.axle) (hh : h ∈ o.axle) :
    o.tone (g*h) = o.tone g * o.tone h := by rw [tone,o.note_mul hg hh,glow_add]; rfl

lemma tone_conj (hg : g ∈ o.quats) (ng : g ∉ o.axle) (hh : h ∈ o.axle) :
    o.tone (g⁻¹*h*g) = (o.tone h)⁻¹ := by
  simp only [tone,note,o.off_conj hg ng hh,o.cantor.inv hh]
  rfl

lemma tone_one (e : o.ρ g = 1) : o.tone g = 1 := by
  simp [tone,note,e,glow_zero]

lemma tone_neg (e : o.ρ g = -1) : o.tone g = -1 := by
  have hg := o.scalar_axle (Or.inr e)
  have s : o.tone g ^ 2 = 1 ^ 2 := by
    rw [sq,← o.tone_mul hg hg,one_pow]
    exact o.tone_one (by rw [map_mul,e,neg_mul_neg,one_mul])
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp s).resolve_left fun h => ?_
  have q : o.cantor.val (o.ρ g) = o.cantor.val 1 :=
    (glow_eq_one.mp h).trans o.cantor.one.symm
  exact neg_cube_ne _ (e.symm.trans (o.cantor_exists.choose_spec hg o.spoke.one_mem q))

lemma tone_sq (hg : g ∈ o.axle) (q : Quarter (o.ρ g)) : o.tone g ^ 2 = -1 := by
  rw [sq,← o.tone_mul hg hg]; exact o.tone_neg (by rw [map_mul,q.mul_self])

lemma tone_trace (hg : g ∈ o.axle) : o.tone g + (o.tone g)⁻¹ = o.tr g := by
  rcases o.quats_cases (o.axle_quats hg) with (e|e) | q
  · rw [o.tone_one e,o.tr_scalar_one e]; norm_num
  · rw [o.tone_neg e,o.tr_scalar_neg e]; norm_num
  · rw [o.tr_quarter q]
    have : (o.tone g)⁻¹ = -o.tone g :=
      inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, o.tone_sq hg q, neg_neg])
    rw [this,add_neg_cancel]

lemma humming {J : Type} [Field J] [NumberField J] (a : Emb J) (e : a.den = o.axle) :
    ∃ χ : Hum J, ∀ g ∈ a.den, glow (χ.val a g) = o.tone g := by
  have m : ∀ g ∈ a.den, ∀ h ∈ a.den, o.note (g*h) = o.note g + o.note h := by
    rw [e]; exact fun _ hg _ hh => o.note_mul hg hh
  have v := (IsLocallyConstant.iff_eventually_eq _).mp o.local_rho 1
  obtain ⟨χ,h⟩ := Hum.extend a o.note m (v.mono fun g hg _ => by
    rw [note,hg,map_one,o.cantor.one])
  exact ⟨χ,fun _ hg => congrArg glow (h _ hg)⟩

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Rider -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
namespace Flight

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (t : Flight K L) {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)}

lemma map_P_nonsplit (h : w.under t.i = v) (ns : ¬ t.Split v) :
    Ade.mapU t.i v.P = w.P := by
  refine Units.ext (Ade.ext fun r => ?_)
  change Ade.map t.i (Ade.post _ (v.post v.pi)) r = Ade.post _ (w.post w.pi) r
  simp only [Spot.coe_pi]
  rw [Ade.map_apply]
  by_cases e : r = some p
  · subst r; simpa using t.nonsplit_map_post h ns p.val
  simp [Ade.post_apply_of_ne e]

lemma pair_under {r : Row} (two : t.d = 2) {w w' : Spot L r}
    (e : w.under t.i = w'.under t.i) :
    w' = w ∨ w' = w.under t.job := by
  obtain ⟨j,hj,rfl⟩ := t.under_trans e
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> simp

lemma map_P_split (two : t.d = 2) (h : w.under t.i = v) (s : t.Split v) :
    Ade.mapU t.i v.P = w.P * (w.under t.job).P := by
  refine Units.ext (Ade.ext fun r => ?_)
  change Ade.map t.i (Ade.post _ (v.post v.pi)) r =
    (Ade.post _ (w.post w.pi) * Ade.post _ ((w.under t.job).post (w.under t.job).pi)) r
  simp only [Spot.coe_pi]
  rw [Ade.map_apply, Ade.mul_apply]
  by_cases e : r = some p
  swap; · simp [Ade.post_apply_of_ne e]
  subst r; simp only [Ade.post_apply]
  refine B.ext_spot fun w' => ?_
  rw [map_mul]
  have ne := (t.split_iff h).mp s
  by_cases h' : w'.under t.i = v
  · rw [← Spot.map_read _ h', Spot.read_post,map_natCast]
    rcases t.pair_under two (h.trans h'.symm) with eq|eq
    · rw [eq,Spot.read_post, Spot.read_post_of_ne ne.symm,mul_one]
    · rw [eq,Spot.read_post, Spot.read_post_of_ne ne,one_mul]
  rw [← Spot.map_read _ rfl,Spot.read_post_of_ne h',map_one]
  rw [Spot.read_post_of_ne (show w' ≠ w from by rintro rfl; contradiction)]
  rw [Spot.read_post_of_ne (show w' ≠ w.under t.job by
    rintro rfl; exact h' ((t.under_job_i _).trans h)),one_mul]

end Flight
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Harness -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {L : Type} [Field L] [NumberField L]
variable {J : Type} [Field J] [NumberField J]


structure Fed (o : Oct) (t : Flight L J) (χ : (Ade J)ˣ →* ℂ) (p : Primes) : Prop where
  res (v : Spot L (some p)) :
    χ (Ade.mapU t.i v.P) = if t.Split v then 1 else -1
  sat (v : Spot L (some p)) (w : Spot J (some p)) (h : w.under t.i = v) :
    o.tr (fr p ^ v.deg) = if t.Split v then χ w.P + (χ w.P)⁻¹ else 0



structure Harness (o : Oct) (t : Flight L J) (χ : (Ade J)ˣ →* ℂ) : Prop where
  cont : Continuous χ
  fin : (Set.range χ).Finite
  prin : ∀ a, χ (Ade.diagU a) = 1
  witness : ∃ x, t.NAU x = 1 ∧ χ x = -1
  fed : ∀ᶠ p in cofinite, Fed o t χ p

namespace Harness

private structure Heard (o : Oct) (a : Emb J) (χ : (Ade J)ˣ →* ℂ) (p : Primes) : Prop where
  good : Good J p
  hear (g : GQ) {w : Spot J (some p)} (e : Spot.of (some p) (g • a) = w) :
    χ w.P = o.tone (g⁻¹ * fr p ^ w.deg * g)

variable {o : Oct} {a : Emb J}

private lemma artin [CFT.Global] (top : a.den = o.axle) (ac : AllComplex J) :
    ∃ χ : (Ade J)ˣ →* ℂ, Continuous χ ∧ (Set.range χ).Finite ∧
      (∀ x, χ (Ade.diagU x) = 1) ∧ ∀ᶠ p in cofinite, Heard o a χ p := by
  let ψ : a.den →* ℂ :=
    { toFun := fun g => o.tone g
      map_one' := o.tone_one (map_one _)
      map_mul' := fun g h => o.tone_mul (top.le g.prop) (top.le h.prop) }
  have c : Continuous ψ :=
    ((o.local_rho.comp (fun c : Cube => glow (o.cantor.val c))).continuous).comp
      continuous_subtype_val
  have frange : (Set.range ψ).Finite :=
    (Set.finite_range (fun c : Cube => glow (o.cantor.val c))).subset (by
      rintro _ ⟨g,rfl⟩; exact ⟨o.ρ g,rfl⟩)
  obtain ⟨χ,cont,fin,prin,ev⟩ := CFT.Global.artin ac a ψ c frange
  refine ⟨χ,cont,fin,prin,?_⟩
  filter_upwards [ev, good_late J] with p e good
  refine ⟨good, ?_⟩
  rintro g _ rfl
  exact (e g).choose_spec

variable {χ : (Ade J)ˣ →* ℂ} {p : Primes} {t : Flight L J}

private lemma label (a : Emb J) (w : Spot J (some p)) :
    ∃ g : GQ, Spot.of (some p) (g • a) = w := by
  obtain ⟨b,rfl⟩ := Spot.of_surjective w
  obtain ⟨g,rfl⟩ := a.trans b
  exact ⟨g,rfl⟩

private def Reverse (t : Flight L J) (χ : (Ade J)ˣ →* ℂ) (p : Primes) : Prop :=
  ∀ w : Spot J (some p), χ (w.under t.job).P = (χ w.P)⁻¹

private lemma reverse (top : a.den = o.axle)
    (sent : ∃ h ∈ o.quats, h ∉ o.axle ∧ a.comp t.job = h • a)
    (f : Heard o a χ p) :
    Reverse t χ p := by
  obtain ⟨h,m,n,s⟩ := sent
  intro w
  obtain ⟨g,e⟩ := label a w
  have e' : Spot.of (some p) ((g*h) • a) = w.under t.job := by
    rw [← e,Spot.under_of,Emb.smul_comp,s,mul_smul]
  have d : (w.under t.job).deg = w.deg :=
    (t.deg (t.under_job_i w)).trans (t.deg rfl).symm
  have hg : g⁻¹ * fr p ^ w.deg * g ∈ o.axle := by
    rw [← top, ← a.den_smul,← e]
    exact f.good.fix_deg _
  rw [f.hear _ e,f.hear _ e',d, ← o.tone_conj m n hg]
  simp only [mul_inv_rev,mul_assoc]

private lemma table (l : Land L o.quats) (top : a.den = o.axle) (two : t.d = 2)
    (f : Heard o a χ p) {v : Spot L (some p)} {w : Spot J (some p)}
    (h : w.under t.i = v) :
    if t.Split v then χ w.P + (χ w.P)⁻¹ = o.tr (fr p ^ v.deg)
    else χ w.P = -1 ∧ o.tr (fr p ^ v.deg) = 0 := by
  obtain ⟨g,e⟩ := label a w
  let s := g⁻¹ * fr p ^ v.deg * g
  have m : s ∈ o.quats :=
    (normal_conj _ _ _).mpr ((l.deg (f.good.under t.i) v _).mpr dvd_rfl)
  have sp : t.Split v ↔ s ∈ o.axle := by
    have j := t.split_iff_fix f.good (g • a) (v := v) (by rw [← Spot.under_of,e,h])
    unfold s; rw [← top,← a.den_smul]; exact j
  have trace : o.tr (fr p ^ v.deg) = o.tr s := by
    unfold s; rw [o.spell.comm (_ * _), mul_inv_cancel_left]
  rw [f.hear _ e,t.deg h,trace]
  split
  · next yes =>
      rw [Flight.stretch,ite_eq_left yes,mul_one]
      exact o.tone_trace (sp.mp yes)
  · next no =>
      have n := mt sp.mpr no
      refine ⟨?_,o.tr_quarter (o.off_quarter m n)⟩
      rw [Flight.stretch,ite_eq_right no,two,pow_mul,
        show g⁻¹ * (fr p ^ v.deg)^2 * g = s^2 by unfold s; simp [sq,mul_assoc]]
      exact o.tone_neg (o.off_square m n)

private lemma fed_at (l : Land L o.quats) (top : a.den = o.axle) (two : t.d = 2)
    (f : Heard o a χ p) (rev : Reverse t χ p) :
    Fed o t χ p where
  res v := by
    obtain ⟨w,h⟩ := Spot.under_surjective t.i v
    split
    · next yes =>
        rw [t.map_P_split two h yes,map_mul,rev w]
        exact mul_inv_cancel₀ (Group.isUnit w.P |>.map χ |>.ne_zero)
    · next no =>
        rw [t.map_P_nonsplit h no]
        exact (ite_eq_right no ▸ table l top two f h).1
  sat v w h := by
    have := table l top two f h
    split at this
    · rw [ite_eq_left ‹_›]; exact this.symm
    · rw [ite_eq_right ‹_›]; exact this.2

private lemma find_witness [Chebot] (top : a.den = o.axle)
    (ev : ∀ᶠ p in cofinite, Heard o a χ p ∧ Reverse t χ p) :
    ∃ x, t.NAU x = 1 ∧ χ x = -1 := by
  have near : ∀ᶠ h in 𝓝 o.spike, o.ρ h = o.ax :=
    (IsLocallyConstant.iff_eventually_eq _).mp o.local_rho o.spike
  obtain ⟨p,u,ax,f,rev⟩ := Sys.choose_conjFr o.spike near ev
  have eq : o.ρ ((u⁻¹)⁻¹ * fr p * u⁻¹) = o.ax := by rw [inv_inv]; exact ax
  have hg : (u⁻¹)⁻¹ * fr p * u⁻¹ ∈ o.axle := by
    change o.ρ _ ∈ o.spoke; rw [eq]; exact o.ax_spoke
  let w := Spot.of (some p) (u⁻¹ • a)
  have d : w.deg = 1 := by
    rw [← top, ← a.den_smul] at hg
    apply Nat.eq_one_of_dvd_one
    rw [← f.good.fix_iff, pow_one]
    exact hg
  refine ⟨w.P / (w.under t.job).P, ?_, ?_⟩
  · rw [map_div,t.NAU_P (t.under_job_i w),t.NAU_P rfl,div_self']
  · rw [map_div,rev w,div_inv_eq_mul,
      f.hear (w := w) _ rfl,d,pow_one,← sq]
    exact o.tone_sq hg (eq.symm ▸ o.quarter_ax)

end Harness

open Harness in
theorem Land.harness [Chebot] [CFT.Global] {o : Oct} (l : Land L o.quats) :
    ∃ (J : Type) (_ : Field J) (_ : NumberField J) (t : Flight L J),
      t.d = 2 ∧ AllComplex J ∧ ∃ χ, Harness o t χ := by
  obtain ⟨J,f,n,a,top⟩ := Emb.nest o.axle o.axle_open
  have ac := allComplex ((top.le.trans o.axle_quats).trans o.quats_inside)
  obtain ⟨t,two,sent⟩ := l.last top
  obtain ⟨χ,cont,fin,prin,ev⟩ := artin top ac
  refine ⟨J,f,n,t,two,ac,χ,cont,fin,prin,find_witness top ?_,?_⟩
  · exact ev.mono fun _ h => ⟨h,reverse top sent h⟩
  · exact ev.mono fun _ h => fed_at l top two h (reverse top sent h)

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Dihedral -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT


open Filter
open scoped Classical

class Dihedral : Prop where
  occurs {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) (two : t.d = 2) (tc : AllComplex K)
    (χ : (Ade L)ˣ →* ℂ) (cont : Continuous χ) (fin : (Set.range χ).Finite)
    (prin : ∀ a, χ (Ade.diagU a) = 1)
    (nt : ∃ u, t.NAU u = 1 ∧ χ u ≠ 1)
    (res : ∀ᶠ p in cofinite, ∀ v : Spot K (some p),
      χ (Ade.mapU t.i v.P) = if t.Split v then 1 else -1) :
    ∃ S ∈ (cofinite : Filter Nat.Primes), ∃ z : Tones K,
      Occurs S 1 z ∧
      ∀ p ∈ S, ∀ (v : Spot K (some p)) (w : Spot L (some p)), w.under t.i = v →
        z p v = if t.Split v then χ w.P + (χ w.P)⁻¹ else 0

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Peak -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

theorem peak [Chebot] [CFT.Global] [Dihedral] : Peak := by
  intro o L _ _ l
  have ac := allComplex ((l (Classical.arbitrary _)).le.trans o.quats_inside)
  obtain ⟨J,f,n,t,two,aj,χ,h⟩ := l.harness
  obtain ⟨x,kills,bad⟩ := h.witness
  obtain ⟨S,cof,a,occ,tone⟩ :=
    Dihedral.occurs t two ac χ h.cont h.fin h.prin
      ⟨x,kills, by rw [bad]; norm_num⟩ (h.fed.mono fun _ fed => fed.res)
  let S' := {p | p ∈ S ∧ Good L p ∧ Fed o t χ p}
  have high : High o S' a := by
    intro p hp v
    obtain ⟨w,e⟩ := Spot.under_surjective t.i v
    rw [tone p hp.1 v w e, hp.2.2.sat v w e]
  refine ⟨S',a,⟨ac,inter_mem cof (inter_mem (good_late _) h.fed),fun _ hp => hp.2.1,
    occ.recut (fun _ hp => hp.1) (by intros; rfl),?_,?_⟩,high⟩
  · intro p hp v σ
    rw [high p hp,high p hp,l.degree_equal hp.2.1 (v.under σ) v]
  · apply (supply aj χ h.cont h.fin h.prin bad).down t kills
    filter_upwards [cof] with p hp w e s
    have sp : t.Split (w.under t.i) := by
      by_contra ns; rw [Flight.stretch,ite_eq_right ns,two] at s; contradiction
    rw [tone p hp _ w rfl,ite_eq_left sp,e]
    norm_num

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Cubic -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

variable {o : Oct} {p : Primes} {t : Flight K L}



lemma cubic_guest (k : Land K inside) (l : Land L o.quats)
    (cubic : t.d = 3) (good : Good L p) (v : Spot K (some p)) (x : ℂ) :
    adams (t.stretch v) x 1 = o.tr (fr p ^ (v.deg * t.stretch v)) ↔
      o.Guest (fr p) x := by
  have gk := good.under t.i
  rw [Flight.stretch,l.split good]
  by_cases h : fr p ∈ inside
  · rw [(k.degree_one gk v).mpr h,pow_one,one_mul]
    split
    · next q =>
        rw [adams_one,pow_one]
        exact ⟨fun e => ⟨fun _ => e,fun _ n => (n q).elim,fun n => (n h).elim⟩,
          fun guest => guest.raw q⟩
    · next n =>
        rw [cubic, show adams 3 x 1 = x^3-3*x by rw [adams_add_two,adams_one,adams_two]; ring]
        exact ⟨fun e => ⟨fun q => (n q).elim,fun _ _ => e,fun m => (m h).elim⟩,
          fun guest => guest.cube h n⟩
  · rw [k.degree_out gk v h,ite_eq_left (o.square_out h),adams_one,mul_one]
    exact ⟨fun e => ⟨fun q => (h (o.quats_inside q)).elim,fun a => (h a).elim,
      fun _ => e⟩, fun guest => guest.out h⟩

variable {S : Set Primes} {a : Tones L}

lemma guest_system (k : Land K inside) (l : Land L o.quats)
    (cubic : t.d = 3) (ta : Tune S a) (high : High o S a) (b : Tones K) :
    t.Down S a 1 b ↔ Occurs S 1 b ∧ Mid o S b := by
  constructor
  · intro d
    refine ⟨d.occurs, fun p hp v => ?_⟩
    obtain ⟨w,rfl⟩ := Spot.under_surjective t.i v
    rw [← cubic_guest k l cubic (ta.good p hp), ← t.deg rfl, ← high p hp]
    exact (d.tone p hp w).symm
  · rintro ⟨occ,mid⟩
    refine ⟨occ, fun _ => rfl, fun p hp w => ?_⟩
    rw [high p hp,t.deg rfl]
    exact ((cubic_guest k l cubic (ta.good p hp) _ _).mpr (mid p hp _)).symm

lemma flat (k : Land K inside) (sub : inside ≤ o.quats)
    {b : Tones K} (tb : Tune S b) (high : High o S b) : Mid o S b := by
  intro p hp v
  rw [high p hp v]
  constructor
  · intro q; rw [(k.degree_one (tb.good p hp) v).mpr (o.quats_inside q),pow_one]
  · exact fun h n => (n (sub h)).elim
  · intro h; rw [k.degree_out (tb.good p hp) v h]

theorem Peak.plateau [CFT.Global] [Descent] [Lyric] (pk : Peak) : Plateau := by
  intro o K _ _ k
  by_cases sub : inside ≤ o.quats
  · have l : Land K o.quats := by rwa [o.quats_inside.antisymm sub]
    obtain ⟨_,_,tb,high⟩ := pk o K l
    exact ⟨_,_,tb,flat k sub tb high⟩
  obtain ⟨L,f,n,l⟩ := land o.quats o.quats_open
  obtain ⟨t,cubic,guide⟩ := k.cubic l sub
  obtain ⟨S,a,ta,high⟩ := pk o L l
  obtain ⟨b,d,unique⟩ := Descent.cubic (ta.summit guide) cubic
  have iff := guest_system k l cubic ta high
  have mid := ((iff b).mp d).2
  refine ⟨S,b,ta.down d (allComplex (k (Classical.arbitrary _)).le) ?_,mid⟩
  intro p hp v σ
  have occ := Lyric.conjugate d.occurs σ
  exact unique _ ((iff _).mpr ⟨occ,fun q hq _ => mid q hq _⟩) p hp v

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Whistle -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

class Whistle : Prop where
  band {S : Set Primes}
    {ω : (Ade ℚ)ˣ →* ℂ} {t : Primes → ℂ} {W}
    (hs : S ∈ cofinite)
    (occ : Occurs S ω (fun p _ => t p)) (pads : Pads (K := ℚ) S W) :
    Outer.Band t S
  goodOne {S : Set Primes}
    {ω : (Ade ℚ)ˣ →* ℂ} {t : Primes → ℂ} {W}
    (hs : S ∈ cofinite)
    (occ : Occurs S ω (fun p _ => t p)) (pads : Pads (K := ℚ) S W)
    (square : ω ^ 2 = 1)
    (odd : ∀ v : Spot ℚ none, ω (v.place.postU (-1)) = -1)
    (values : ∀ p ∈ S, ∀ v : Spot ℚ (some p), ω v.P = Outer.tri p) :
    Outer.GoodOne t S
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Reply -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter


def alphabet : Set ℂ :=
  {2, -2, 0, 1, -1} ∪ {y | y^2 = -2}

namespace Oct

variable (o : Oct)



structure Reply (g : GQ) (d y : ℂ) : Prop where
  raw : g ∈ o.quats → y = o.tr g
  cube : g ∈ inside → g ∉ o.quats → y ^ 3 - 3*y = o.tr (g^3)
  square : g ∉ inside → y ^ 2 - 2*d = o.tr (g^2)

variable {o} {g : GQ} {y : ℂ}


lemma Reply.large (r : o.Reply g 1 y) (h : g ∉ inside) : 2 ≤ ‖y‖^2 := by
  have s := sub_eq_iff_eq_add.mp (r.square h)
  rw [← norm_pow,s]
  rcases o.square_cases h with e|q
  · rw [o.tr_scalar_one e]; norm_num
  · rw [o.tr_quarter q]; norm_num

private lemma cube_pos (y : ℂ) (e : y^3 - 3*y = 2) : y = 2 ∨ y = -1 := by
  rw [← add_eq_zero_iff_eq_neg, ← sub_eq_zero, ← pow_eq_zero_iff (n := 2) (by decide)
    (a := y+1), ← mul_eq_zero]
  linear_combination e

lemma Reply.mem (r : o.Reply g (sign g) y) : y ∈ alphabet := by
  simp only [alphabet,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  by_cases h : g ∈ inside
  · left
    by_cases q : g ∈ o.quats
    · rw [r.raw q]
      rcases o.quats_cases q with (e|e)|p
      · simp [o.tr_scalar_one e]
      · simp [o.tr_scalar_neg e]
      · simp [o.tr_quarter p]
    have t := r.cube h q
    rcases o.cube_scalar h q with e|e
    · rw [o.tr_scalar_one e] at t
      rcases cube_pos y t with rfl|rfl <;> simp
    · rw [o.tr_scalar_neg e] at t
      rcases cube_pos (-y) (by linear_combination -t) with y'|y'
      · simp [neg_eq_iff_eq_neg.mp y']
      · simp [neg_inj.mp y']
  have t := r.square h
  rw [sign_out h] at t
  rcases o.square_cases h with e|p
  · rw [o.tr_scalar_one e] at t
    have : y^2 = 0 := by linear_combination t
    simp [sq_eq_zero_iff.mp this]
  · rw [o.tr_quarter p] at t
    right; linear_combination t

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Score -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Filter

open Real Finset Topology Seed

private lemma geo {α : Type} (f X : α → ℝ) (V : Finset α)
    (fp : ∀ a, 0 ≤ f a) (Xp : ∀ a, 0 < X a) {c C : ℝ} (hc : 1 < c)
    (b : ∀ x, 0 < x → ∀ W : Finset α, W ⊆ V →
      (∀ a ∈ W, X a ∈ Set.Ico x (c*x)) → ∑ a ∈ W, f a ≤ C)
    {s : ℝ} (hs : s < 0) (x : ℝ) (hx : 0 < x) (lo : ∀ a ∈ V, x ≤ X a) :
    (∑ a ∈ V, f a * X a ^ s) * (1 - c^s) ≤ C * x^s := by
  classical
  induction V using Finset.strongInductionOn generalizing x with
  | _ V ih =>
  have cp : 0 ≤ C := by simpa using b x hx ∅ (by simp) (by simp)
  obtain rfl | ne := V.eq_empty_or_nonempty
  · simp; positivity
  obtain ⟨a,ha,m⟩ := V.exists_min_image X ne
  have hsub : 0 ≤ 1-c^s := sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos hc.le hs.le)
  have c' : 0 < c := by linarith
  rw [← sum_filter_add_sum_filter_not V (fun a' => X a' < c*X a), add_mul]
  calc
    _ ≤ C*X a^s*(1-c^s) + C*(c*X a)^s := by
      apply add_le_add
      · refine mul_le_mul_of_nonneg_right ?_ hsub
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (b _ (Xp a) _ (filter_subset (fun r => X r < c*X a) V) ?_) (rpow_nonneg (Xp a).le s))

        · rw [sum_mul]
          exact sum_le_sum fun a' ha' => mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos (Xp a) (m _ (mem_filter.mp ha').1) hs.le) (fp _)
        · exact fun a' ha' => ⟨m _ (mem_filter.mp ha').1,(mem_filter.mp ha').2⟩
      · apply ih
        · exact ⟨filter_subset ..,fun h =>
            (mem_filter.mp (h ha)).2 (lt_mul_of_one_lt_left (Xp a) hc)⟩
        · exact fun y yp W h => b y yp W (h.trans (filter_subset ..))
        · exact mul_pos c' (Xp _)
        · exact fun _ ha' => le_of_not_gt (mem_filter.mp ha').2
    _ = C*X a^s := by rw [mul_rpow c'.le (Xp a).le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx (lo a ha) hs.le) cp

variable {t : Primes → ℂ} {S : Set Primes}

private lemma Band.euler (h : Band t S) :
    ∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 1 < x → ∀ V : Finset Primes,
      (∀ q ∈ V, q ∈ S) →
      (∏ q ∈ V, (1 + ‖t q‖^2 * (q:ℝ)^(-x))) * (1-c^(1-x)) ≤ C := by
  obtain ⟨c,hc,C,b⟩ := h
  refine ⟨c,hc,C,fun x hx V hV => ?_⟩
  have Q (q : Primes) : (0:ℝ) < q := by exact_mod_cast q.prop.pos
  have a := geo (fun s => ∏ q ∈ s, ‖t q‖^2 / (q:ℝ)) (fun s => ∏ q ∈ s, (q:ℝ)) V.powerset
    (fun _ => prod_nonneg fun q _ => div_nonneg (sq_nonneg _) (Q q).le)
    (fun _ => prod_pos fun q _ => Q q)
    hc (fun y yp W w r => b y yp W fun s hs =>
      ⟨fun q hq => hV q (mem_powerset.mp (w hs) hq),r s hs⟩)
    (sub_neg.mpr hx) 1 one_pos (fun _ _ => one_le_prod₀ (by
      intro q _; exact_mod_cast q.prop.one_lt.le))
  rw [prod_one_add]
  rw [one_rpow,mul_one] at a
  convert a using 2
  apply sum_congr rfl
  intro s _
  rw [← Real.finsetProd_rpow _ _ (fun q _ => (Q q).le), ← prod_mul_distrib]
  exact prod_congr rfl fun q _ => by
    rw [sub_eq_add_neg,Real.rpow_add (Q q),Real.rpow_one]; field_simp [(Q q).ne']

open OAI.NumberTheory.RankCircuits.DirSeries

private lemma growth {E : Echo} {z : ℂ} (h : E.Load z) (hz : 1 < z.re) :
    Tendsto (fun x : ℝ => Real.exp (total E.logWt x).re * (x-1)) (𝓝[>] 1) atTop := by
  obtain ⟨d,d1,dz⟩ := exists_between hz
  have ev : ∀ᶠ x : ℝ in 𝓝[>] 1, d < (x-1)*(E.slope x).re := by
    unfold Echo.Load at h
    simpa using ((Complex.continuous_re.tendsto z).comp h).eventually (lt_mem_nhds dz)
  obtain ⟨b,b1,bh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  let g (x : ℝ) := (total E.logWt x).re + d * log (x-1)
  have der (x : ℝ) (hx : x ∈ Set.Ioc 1 b) :
      HasDerivAt g (-(E.slope x).re + d/(x-1)) x := by
    obtain ⟨_,l,r⟩ := exists_between hx.1
    have D : HasDerivAt (total E.logWt) (-E.slope x) x := (E.log_abs l).hasDerivAt r
    apply HasDerivAt.add
    · simpa using D.real_of_complex
    · have hd : HasDerivAt (fun y : ℝ => d * log (y - 1)) (d * (1 / (x - 1))) x :=
        (((hasDerivAt_id' x).sub_const 1).log (sub_ne_zero.mpr hx.1.ne')).const_mul d
      rw [mul_one_div] at hd
      exact hd
  have anti : AntitoneOn g (Set.Ioc 1 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc ..)
      (fun x m => (der x m).continuousAt.continuousWithinAt)
      (fun x m => (der x (interior_subset m)).hasDerivWithinAt) ?_
    intro x m
    replace m := interior_subset m
    rw [neg_add_nonpos_iff, div_le_iff₀ (sub_pos.mpr m.1), mul_comm]
    exact (bh m).le

  have u : Tendsto (fun x : ℝ => g b - (d-1)*log (x-1)) (𝓝[>] 1) atTop := by
    have t : Tendsto (fun x : ℝ => x-1) (𝓝[>] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        rw [← sub_self (1:ℝ)]; exact tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.sub_const _)
        , eventually_mem_nhdsWithin.mono (fun x (hx : (1:ℝ) < x) => sub_pos.mpr hx)⟩
    simp_rw [sub_eq_add_neg (g b)]
    apply tendsto_const_nhds.add_atTop
    exact tendsto_neg_atTop_iff.mpr ((tendsto_log_nhdsGT_zero.comp t).const_mul_atBot (by linarith))
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.comp u)
  filter_upwards [Ioc_mem_nhdsGT b1] with x hx
  rw [Function.comp_apply, ← Real.exp_log (sub_pos.mpr hx.1), ← Real.exp_add,
    Real.exp_le_exp, Real.log_exp]
  have a := anti hx ⟨b1,le_rfl⟩ hx.2
  unfold g at *
  linarith

private lemma Band.product (band : Band t S) {E : Echo} {z : ℂ} (h : E.Load z)
    (sup : ∀ q : PP, E q ≠ 0 → q.1 ∈ S ∧ q.2 = 1)
    (step : ∀ p : Primes, ∀ x : ℝ, 1 < x →
      Real.exp ((E (p,1)).re * (p:ℝ)^(-x)) ≤ 1 + ‖t p‖^2 * (p:ℝ)^(-x)) :
    z.re ≤ 1 := by
  classical
  by_contra! hz
  obtain ⟨c,hc,C,b⟩ := band.euler
  have cp := zero_lt_one.trans hc
  have clog := log_pos hc
  have u (x : ℝ) (hx : 1 < x) :
      Real.exp (total E.logWt x).re * (1-c^(1-x)) ≤ C := by
    have d : HasSum (term E.logWt x) (total E.logWt x) :=
      Abs.hasSum (s := x) (E.log_abs hx)
    refine le_of_tendsto' (((Complex.continuous_re.tendsto _).comp d).rexp.mul_const _)
      (fun Q => ?_)
    let V := Q.filter (fun q => E q ≠ 0)
    rw [Function.comp_apply, ← sum_subset (s₁ := V) (filter_subset ..),
      Complex.re_sum, Real.exp_sum]
    · refine le_trans ?_ (b x hx (V.image Prod.fst) ?_)
      · refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr
          (rpow_le_one_of_one_le_of_nonpos hc.le (by linarith)))
        rw [prod_image]
        · refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
          rintro ⟨p,k⟩ hq
          obtain rfl : k = 1 := (sup _ (mem_filter.mp hq).2).2

          have pp : (0:ℝ) < p := by exact_mod_cast p.prop.pos
          have e : Complex.exp (-(x:ℂ) * ((PP.y (p,1)):ℂ)) = ((p:ℝ)^(-x):ℝ) := by
            rw [rpow_def_of_pos pp, mul_comm (log _), ← ppn_log]
            simp [ppn,PP.p,PP.k]
          rw [term,e]
          simpa [Echo.logWt,PP.k] using step p x hx
        · exact fun q hq r hr e => Prod.ext e ((sup _ (mem_filter.mp hq).2).2.trans
            (sup _ (mem_filter.mp hr).2).2.symm)
      · exact fun _ hp => by
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
          exact (sup _ (mem_filter.mp hq).2).1
    · intro q hq nq
      have : E q = 0 := not_not.mp (fun n => nq (mem_filter.mpr ⟨hq,n⟩))
      simp [term,Echo.logWt,this]
  have d : HasDerivAt (fun x : ℝ => 1 - c^(1-x)) (log c) 1 := by
    simp_rw [rpow_def_of_pos cp]
    simpa using ((((hasDerivAt_id' (1:ℝ)).const_sub 1).const_mul (log c)).exp).const_sub 1
  have v := (growth h hz).atTop_mul_pos clog
    (d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))

  obtain ⟨x,hx,e⟩ := ((eventually_mem_nhdsWithin.and (v.eventually (eventually_gt_atTop C)))).exists
  change 1 < x at hx
  rw [slope_def_field] at e
  simp only [sub_self, rpow_zero, sub_zero] at e
  rw [mul_assoc,mul_div_cancel₀ _ (sub_ne_zero.mpr hx.ne')] at e
  exact (u x hx).not_gt e

set_option maxHeartbeats 600000 in
theorem Band.score (band : Band t S) (good : S ∈ cofinite) {f : Primes → ℂ} {z : ℂ}
    (score : Score f z) (le : ∀ᶠ p in cofinite, (f p).re ≤ ‖t p‖ ^ 2) :
    z.re ≤ 1 := by
  classical
  by_contra! h
  obtain ⟨d,dz,d1⟩ := exists_between ((div_lt_one (zero_lt_one.trans h)).mpr h)
  have d0 : 0 < d := lt_trans (one_div_pos.mpr (by linarith)) dz
  rw [div_lt_iff₀ (by linarith)] at dz
  obtain ⟨E,w,e⟩ := score
  obtain ⟨C,C0,b⟩ := E.bound
  let R (q : PP) : Prop := q.2 = 1 ∧ q.1 ∈ S ∧
    (E q).re ≤ ‖t q.1‖^2 ∧ C / (q.1 : ℝ) ≤ 1-d
  let D : Echo := ⟨fun q => if R q then E q else 0,
    ⟨C,C0,fun q => by dsimp; split; exact b _; simpa⟩⟩
  have de (q) : D q = if R q then E q else 0 := rfl
  have dw : D.Load z := by
    have top : Tendsto (fun q : Primes => (q : ℝ)) cofinite atTop :=
      tendsto_natCast_atTop_atTop.comp
        (show Tendsto (fun q : Primes => q.val) cofinite atTop by
          rw [← Nat.cofinite_eq_atTop]; exact Subtype.val_injective.tendsto_cofinite)
    have hdiv : ∀ᶠ p : Primes in cofinite, C / (p : ℝ) ≤ 1 - d :=
      (top.const_div_atTop C).eventually (ge_mem_nhds (sub_pos.mpr d1))
    have wd : (D-E).Load 0 := Echo.load_small (by
      filter_upwards [good, e, le, hdiv] with p g i l c
      have hR : R ⟨p, 1⟩ := ⟨rfl, g, i ▸ l, c⟩
      rw [Echo.sub_apply, de, if_pos hR, sub_self])

    simpa using wd.add w
  refine not_le.mpr (show 1 < ((d : ℂ)*z).re by simpa) (band.product (dw.mul d) ?_ ?_)
  · intro q nq
    rw [Echo.smul_apply,de] at nq
    split at nq
    · next h => exact ⟨h.2.1,h.1⟩
    · simp at nq
  · intro p x hx
    rw [Echo.smul_apply,de]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_assoc]
    have p1 : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
    have pp := zero_lt_one.trans_le p1
    have px : 0 < (p:ℝ)^(-x) := by positivity
    split_ifs with hp
    · set v := (E (p,1)).re * (p:ℝ)^(-x)
      by_cases vp : 0 ≤ v
      · have vb : v ≤ 1-d := calc
          v ≤ C * (p:ℝ)^(-(1:ℝ)) := mul_le_mul
            ((Complex.re_le_norm _).trans (b _))
            (rpow_le_rpow_of_exponent_le p1 (neg_le_neg hx.le)) px.le C0
          _ ≤ _ := by simpa [div_eq_mul_inv, rpow_neg pp.le] using hp.2.2.2
        have small : d * v ≤ 1-d := by nlinarith
        refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
        refine le_trans ?_ (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hp.2.2.1 px.le))
        change _ ≤ 1 + v
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      · exact (exp_le_one_iff.mpr (by nlinarith)).trans (le_add_of_nonneg_right (by positivity))
    · simp; positivity
end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Residue -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Filter

open ArithmeticFunction vonMangoldt Seed DirSeries Topology

private lemma reindex (f : ℕ → ℂ) (h : ∀ n, f n ≠ 0 → IsPrimePow n) :
    ∑' q, f (ppn q) = ∑' n, f n := by
  let e : PP ≃ {n : ℕ // IsPrimePow n} :=
    (Equiv.prodCongr (Equiv.refl _) Equiv.pnatEquivNat).trans Nat.Primes.prodNatEquiv
  have eq : ppn = Subtype.val ∘ e := by
    funext q
    rcases q with ⟨q,k⟩
    simp [ppn,e,PP.p,PP.k]
  rw [eq]
  exact (Subtype.val_injective.comp e.injective).tsum_eq (fun n hn =>
    ⟨e.symm ⟨n,h n hn⟩, by simp⟩)

lemma score_residue {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a) :
    Score (fun p => if (p : ZMod m) = a then 1 else 0) (m.totient : ℂ)⁻¹ := by
  let E : Echo := ⟨fun q => if (ppn q : ZMod m) = a then 1 else 0,
    ⟨1, zero_le_one, fun q => by dsimp; split <;> simp⟩⟩
  have X : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi _))
  have aux := (continuousOn_LFunctionResidueClassAux a _ (show 1 ≤ (1:ℂ).re from le_rfl)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨X,
      eventually_mem_nhdsWithin.mono (fun _ (h : (_:ℝ) < _) => h.le)⟩)
  have dx := ((X.sub_const 1).mul aux).add_const (m.totient : ℂ)⁻¹
  rw [sub_self,zero_mul,zero_add] at dx
  have ee (q) : E q = if (ppn q : ZMod m) = a then 1 else 0 := rfl
  refine ⟨E, dx.congr' ?_, Eventually.of_forall fun p => by simp [ee,ppn,PP.p,PP.k]⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 1 < (x:ℂ).re at hx
  simp only [Function.comp_apply, eqOn_LFunctionResidueClassAux ha (Set.mem_ofPred.mpr hx), mul_sub,
    mul_div_cancel₀ _ (show (x:ℂ)-1 ≠ 0 from sub_ne_zero.mpr (ne_of_apply_ne _ hx.ne')), sub_add_cancel]

  rw [LSeries, ← reindex, ← (E.slope_hasSum hx).tsum_eq]
  · refine congrArg _ (tsum_congr fun q => ?_)
    rw [LSeries.term, ite_eq_right (ppn_pos q).ne', Complex.cpow_def_of_ne_zero (by
      exact_mod_cast (ppn_pos q).ne'),ee]
    by_cases h : (ppn q : ZMod m) = a
    · simp [residueClass,h]
      have lm : ArithmeticFunction.vonMangoldt (ppn q) = _ := (vonMangoldt_apply_pow q.k_pos.ne').trans
        (vonMangoldt_apply_prime q.p.prop)
      rw [wt, Complex.ofReal_log (by positivity), Complex.ofReal_natCast, neg_mul,
        Complex.exp_neg, mul_comm (x:ℂ), div_eq_mul_inv, lm]
      rfl
    · simp [residueClass,h]
  · intro n hn
    apply vonMangoldt_ne_zero_iff.mp
    intro h
    exact hn (by simp [LSeries.term,residueClass,h])
end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Center -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open scoped Classical

private lemma score_out : Score (fun p => if fr p ∉ inside then 2 else 0) 1 := by
  have s := (score_residue (m := trio) (a := -1) isUnit_one.neg).mul 2
  have : (2 : ℂ) * (trio.val.totient : ℂ)⁻¹ = 1 := by
    rw [Nat.totient_prime trio.prop, show trio.val-1=2 by decide]
    norm_num
  rw [this] at s
  refine s.congr ?_
  filter_upwards [eventually_cofinite_ne trio] with q h
  have e : (cycl₁ trio (fr q) : ZMod trio) = q := cycl₁_frob h.symm
  by_cases m : fr q ∈ inside
  · rw [← e,mem_inside.mp m,ite_eq_right (by decide),ite_eq_right (not_not.mpr m),mul_zero]
  · rw [← e,cycl_out m,ite_eq_left rfl,ite_eq_left m,mul_one]

namespace Oct

variable (o : Oct) [Scout]

private lemma score_id : ∃ d : ℝ, 0 < d ∧
    Score (fun p => if o.ρ (fr p) = 1 then 1 else 0) d := by
  let := Fintype.ofFinite o.ρ.range
  let r := o.ρ.rangeRestrict
  have lc : IsLocallyConstant r :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
      ((IsLocallyConstant.iff_eventually_eq _).mp o.local_rho g).mono fun _ e => Subtype.ext e
  have test (g : GQ) (x : o.ρ.range) :
      x⁻¹ * r g * x = 1 ↔ o.ρ g = 1 := by
    rw [mul_assoc, inv_mul_eq_one, eq_comm (a := x), mul_eq_right]
    exact Subtype.ext_iff
  have s := Scout.score r lc o.ρ.rangeRestrict_surjective 1 (fun x => by
    rintro ⟨n,e⟩
    dsimp only at e
    rw [one_zpow,eq_comm,test] at e
    exact conj_out (o.quats_inside (o.scalar_mem (Or.inl e))))
  let n : ℝ := Fintype.card o.ρ.range
  refine ⟨n⁻¹,by unfold n; positivity,?_⟩
  rw [← mul_one ((n⁻¹:ℝ):ℂ)]
  refine (s.mul _).congr (Eventually.of_forall ?_)
  intro p; simp only [test, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp [n]; push_cast; apply inv_mul_cancel_left₀; exact_mod_cast Fintype.card_ne_zero




theorem center {t : Primes → ℂ} {S : Set Primes}
    (cof : S ∈ cofinite) (band : Band t S)
    (ev : ∀ᶠ q in cofinite, o.Reply (fr q) 1 (t q)) : False := by
  obtain ⟨d,hd,s⟩ := o.score_id
  refine (show 1 < (1+(d:ℂ)).re by simpa).not_ge (band.score cof (score_out.add s) ?_)
  filter_upwards [ev] with q r
  by_cases e : o.ρ (fr q) = 1
  · have m := o.scalar_mem (Or.inl e)
    rw [ite_eq_right (not_not.mpr (o.quats_inside m)),ite_eq_left e,r.raw m,o.tr_scalar_one e]
    norm_num
  rw [ite_eq_right e,add_zero]
  split
  · next h => simpa using r.large h
  · simp

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Satellite -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter


structure Menu (o : Oct) (t : Primes → ℂ) (S : Set Primes) : Prop where
  cofin : S ∈ cofinite
  away : trio ∉ S
  reply (p : Primes) : p ∈ S →
    o.Reply (loc p (frob p)) (sign (loc p (frob p))) (t p)


def Satellite : Prop :=
  ∀ o : Oct, ∃ t S, Menu o t S ∧ GoodOne t S


def Tepee : Prop :=
  ∀ o : Oct, ∃ t S, Menu o t S ∧ GoodOne t S ∧
    ((∀ᶠ p in cofinite, t p = o.tr (loc p (frob p))) ∨
     (∀ᶠ p in cofinite, t p = ω p * o.tr (loc p (frob p))))

lemma Menu.mem {o : Oct} {t : Primes → ℂ} {S : Set Primes} (m : Menu o t S)
    (p : Primes) (hp : p ∈ S) : t p ∈ alphabet :=
  (m.reply p hp).mem

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Quadratic -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {o : Oct} {S : Set Primes} {a : Tones K}
variable {t : Flight ℚ K}
variable {η : (Ade ℚ)ˣ →* ℂ} {b : Tones ℚ}

lemma reply_low (k : Land K inside) (two : t.d = 2) (ta : Tune S a)
    (mid : Mid o S a) (d : t.Down S a η b)
    (p : Primes) (hp : p ∈ S) (v : Spot ℚ (some p)) :
    o.Reply (fr p) (η v.P) (b p v) := by
  obtain ⟨w,rfl⟩ := Spot.under_surjective t.i v
  have guest := mid p hp w
  rw [d.tone p hp,Flight.stretch,k.split_rat (ta.good _ hp)] at guest
  constructor
  · intro q; rw [ite_eq_left (o.quats_inside q),adams_one] at guest
    exact guest.raw q
  · intro h; rw [ite_eq_left h,adams_one] at guest; exact guest.cube h
  · intro h; rw [ite_eq_right h,two,adams_two,mul_comm _ 2] at guest
    rw [sq]; exact guest.out h

private lemma square (two : t.d = 2) (norm : ∀ y, η (t.NAU y) = 1) : η ^ 2 = 1 := by
  ext x
  rw [MonoidHom.pow_apply, ← map_pow,← two]
  have : t.NAU (Ade.mapU t.i x) = x ^ t.d := Units.ext (t.NA_i _)
  rw [← this,norm]
  rfl

private lemma arch_minus (v : Spot ℚ none) : v.place.postU (-1) = Ade.postU none (-1) := by
  have e : v.post (-1) = -1 := by
    apply B.ext_spot
    intro w
    rw [Subsingleton.elim w v,Spot.read_post,map_neg,map_one]
  exact Units.ext (congrArg (Ade.post none) e)

lemma identify [CFT.Global] (k : Land K inside) (two : t.d = 2)
    (d : t.Down S a η b) (ne : ∃ x, η x ≠ 1) :
    (∀ v : Spot ℚ none, η (v.place.postU (-1)) = -1) ∧
    ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p), η v.P = sign (fr p) := by
  have sp : ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p), t.Split v ↔ p.val % 3 = 1 := by
    filter_upwards [good_late K,eventually_cofinite_ne trio] with p good n v
    rw [k.split_rat good,fr_inside n]
  obtain ⟨a,z⟩ := CFT.Global.tri t two sp η d.occurs.continuous d.occurs.principal d.norm ne
  refine ⟨fun v => by rw [arch_minus,a],?_⟩
  filter_upwards [good_late K,z] with p good e v
  rw [e,k.split_rat good]
  split
  · exact (sign_in ‹_›).symm
  · exact (sign_out ‹_›).symm

theorem Plateau.satellite [Scout] [CFT.Global] [Descent] [Whistle] [PadLaw]
    (pl : Plateau) : Satellite := by
  intro o
  obtain ⟨K,f,n,k⟩ := land inside inside_open
  obtain ⟨t,two,guide⟩ := k.quadratic
  obtain ⟨S,a,ta,mid⟩ := pl o K k
  obtain ⟨η,b,d⟩ := Descent.descend (ta.summit guide)
  have r := reply_low k two ta mid d
  let y (p : Primes) := b p default
  have occ : Occurs S η (fun p _ => y p) := d.occurs.recut Set.Subset.rfl
    (fun p _ _ => congrArg (b p) (Subsingleton.elim _ _))
  have nontriv : ∃ x, η x ≠ 1 := by
    by_contra! triv
    obtain ⟨_,_,_,pads,_⟩ := PadLaw.paired t guide S ta.cofin
    apply o.center ta.cofin (Whistle.band ta.cofin occ pads)
    filter_upwards [ta.cofin] with p hp
    simpa only [triv] using r p hp default
  obtain ⟨odd,ez⟩ := identify k two d nontriv
  let S' := {p | p ∈ S ∧ p ≠ trio ∧ ∀ v : Spot ℚ (some p), η v.P = sign (fr p)}
  have cof : S' ∈ cofinite := inter_mem ta.cofin (inter_mem (eventually_cofinite_ne _) ez)
  obtain ⟨_,_,_,pads,_⟩ := PadLaw.paired t guide S' cof
  refine ⟨y,S',⟨cof,fun h => h.2.1 rfl, fun p h => ?_⟩,
    Whistle.goodOne cof (occ.recut (fun _ h => h.1) (by intros; rfl)) pads
      (square two d.norm) odd ?_⟩
  · simpa only [h.2.2] using! r p h.1 default
  · intro p h v
    exact (h.2.2 v).trans ((sign_frob h.2.1).trans (tri_eq _).symm)

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Stereo -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Classic Auto Filter

def Stereo (p : Primes) (t : Primes → ℤ_[p]) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → SymH p t)
      (d : ι → SymH p t →ₗ[ℤ_[p]] Divs p),
    ∀ᶠ q in cofinite,
      (∑ i, d i (Hec q (x i))) = t q • Divs.coin p r ∧
      ∀ᶠ l in cofinite,
        (∑ i, d i (Hec l (Hec q (x i)))) = (t l * t q) • Divs.coin p r

open Music

variable {p : Primes} {t : Primes → ℤ_[p]} {N r : ℕ}

lemma stereo_verse [NeZero N] [Width] (s : Verse p N r t)
    (hd : Diagnostic p t) : Stereo p t r := by
  have hs : Purify.Small p (Level.gamma0 N) :=
    ⟨fun _ _ => Width.torsion_symbol _ _, Width.finite_symbol _ (Level.good_gamma0 _)⟩
  obtain ⟨ι,fin,ls,d,h⟩ := microphone N s.l
  have he (f a) (hf : s.plays f a) (hc : Cusp f) :
      ∑ i, d i (echo (ls i) f) = a • Divs.coin p r :=
    (h _ (s.flag hf).sheet hc).trans (s.value hf)
  let good := fun x => ∃ f, s.plays f 1 ∧ Cusp f ∧ x = fun i => echo (ls i) f
  have hg : ∃ x, good x := by
    obtain ⟨f,hf,hc⟩ := s.cusp hd
    exact ⟨_, f,hf,hc,rfl⟩
  have hl : ∀ x, good x → ∀ i, Fixed (Level.gamma0 N) (x i) := by
    rintro _ ⟨f,hf,hc,rfl⟩ i
    exact hc.echo_fixed _ (s.flag hf)
  have el : ∃ x, good x ∧ ∀ i, Localized p t (x i) := by
    refine Purify.localize t hs _ hg hl ?_
    filter_upwards [s.cut] with q hq
    rintro _ ⟨f,hf,hc,rfl⟩ n hn
    obtain ⟨g,hg,cg,eg⟩ := hq f hf hc n hn
    exact ⟨g,hg,cg,funext fun i => (eg _).symm⟩
  obtain ⟨_,⟨f,hf,hc,rfl⟩,hlocal⟩ := el
  let x (i) : SymH p t :=
    SymH.of _ (hc.echo_center _ (Flagged.center (s.flag hf))) (hlocal i)
  have val (i) : SymH.val (x i) = echo (ls i) f := SymH.val_of ..
  refine ⟨ι,fin,x, fun i => d i ∘ₗ SymH.val, ?_⟩
  filter_upwards [s.hecke] with q hq
  constructor
  · simp only [LinearMap.comp_apply, SymH.val_Hec, val, ← hc.echo_hec,
      he _ _ (hq _ _ hf) (hc.hec q), mul_one]
  filter_upwards [s.hecke] with l hl
  simp only [LinearMap.comp_apply, SymH.val_Hec, val, ← hc.echo_hec,
    ← (hc.hec q).echo_hec, he _ _ (hl _ _ (hq _ _ hf)) ((hc.hec q).hec l), mul_one]

lemma stereo_bud [NeZero N] [Width] (h : Bud p N t)
    (hd : Diagnostic p t) (r : ℕ) : Stereo p t r :=
  let ⟨_,step⟩ := h r
  stereo_verse step.verse.some hd

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Tympanum -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL North Gal Auto Filter Module
open scoped Topology

namespace Tympanum

open Sys Analytic

variable {p : Primes} {t : Primes → ℤ_[p]}

abbrev move (t : Primes → ℤ_[p]) : GQ →* End ℤ_[p] (SymH p t) :=
  SymH.transport p t Loop GQ

abbrev bridge (t : Primes → ℤ_[p]) : SymH p t →ₗ[ℤ_[p]] Sect (V p) :=
  SymH.bridge p t Loop

lemma shift (g : GQ) (k : GA) (x : SymH p t) :
    move t g (k • x) = k • move t g x := SymH.transport_shift ..

def drum (t : Primes → ℤ_[p]) : GQ → End ℤ_[p] (SymH p t) :=
  pulse (move t) (chi p)

lemma sound (g) (x : SymH p t) :
    drum t g x = move t g x + chi p g • move t g⁻¹ x := pulse_apply ..

structure Ready (t : Primes → ℤ_[p]) : Prop where
  odd : Odd p.val
  diag : Diagnostic p t

namespace Ready

variable (r : Ready t)
include r

lemma divide [Cofree] {q} (h : q ≠ p) {x : SymH p t} (hx : Sph q x)
    {n : ℕ} (hn : n ≠ 0) : ∃ y : SymH p t, Sph q y ∧ n • y = x := by
  obtain ⟨L,c,f⟩ := some_calm p x.centered
  have c' : Calm p (L.set q ⊤) := c.set h isOpen_univ le_top
  have spill : Spills (fixedSpace ℤ_[p] (SymH p t) (L.set q ⊤)) :=
    fun _ hz => by simpa only [pow_one] using!
      (Cofree.laws r.odd r.diag).divisible c'.tame 1 hz
  obtain ⟨y,fy,e⟩ := spill.by_nat hn (f.set hx)
  exact ⟨y,Fixed.sph fy (by simp),e⟩

variable [Germs] [Sparks]

lemma bridged : SymH.IsBridge p t Loop (bridge t) :=
  Germs.bridge r.diag (Sparks.law p)

lemma moves (g) (x : SymH p t) :
    bridge t (move t g x) = g • bridge t x :=
  SymH.bridge_transport r.bridged g x

lemma move_local (x : SymH p t) (g : GQ) :
    ∀ᶠ f in 𝓝 g, move t f x = move t g x := by
  have lim : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_id.tendsto g).const_mul g⁻¹
  filter_upwards [lim.eventually (sect_smooth (bridge t x))] with h hh
  exact r.bridged.injective (by
    rw [r.moves,r.moves, ← inv_smul_eq_iff, ← mul_smul]; exact hh)

lemma smooth [Width] (x : SymH p t) (g : GQ) :
    ∀ᶠ f in 𝓝 g, drum t f x = drum t g x := by
  have hx : Floats p (move t g⁻¹ x) := SymH.torsion _
  filter_upwards [r.move_local x g,
      (continuous_inv.tendsto g).eventually (r.move_local x g⁻¹),
      ((chi_continuous p).tendsto g).eventually (hx.smooth _)] with f h k e
  rw [sound,sound,h,k,e]

variable [Cofree] [Fiber.Spec]

lemma es {q} (h : q ≠ p) {x : SymH p t} (hx : Sph q x) :
    drum t (Fr q) x = Hec q x := by
  obtain ⟨n,c⟩ := Fiber.Spec.holds p q h.symm
  obtain ⟨y,hy,rfl⟩ := r.divide h hx c.pos.ne'
  rw [map_nsmul, Hec_smul, sound, chi_Fr h, Nat.cast_smul_eq_nsmul]
  have e := c.es _ (hy.map (bridge t) r.bridged.shift)
  change _ • (_ - (Fr q • _ + _ • _ • (Fr q)⁻¹ • _)) = _ at e
  rw [← r.moves, ← r.moves, ← r.bridged.shift,
      SymH.centered _ _ (Zq_mem_center q), smul_sub] at e
  refine r.bridged.injective ?_
  rw [map_nsmul,map_add,map_nsmul,map_nsmul,map_Hec _ _ r.bridged.shift]
  exact (sub_eq_zero.mp e).symm

lemma conj {q} (h : q ≠ p) (s : GQ) {x : SymH p t} (hx : Sph q x) :
    drum t (conjFr q s) x = Hec q x := by
  have eq := congrArg (move t s) (r.es h (hx.map _ (shift s⁻¹)))
  rw [map_Hec _ _ (shift s),← End.mul_apply (move t s) (move t s⁻¹),
    ← map_mul,mul_inv_cancel,map_one,End.one_apply] at eq
  rw [← eq,sound,sound,conj_kill,conjFr]
  simp only [mul_inv_rev, inv_inv, map_mul, End.mul_apply, map_add, map_smul]

variable [Chebot] [Width]

lemma ringing : Ringing (move t) (chi p) := by
  intro g f
  refine LinearMap.ext fun x => ?_
  change drum t g (move t f x) = move t f (drum t g x)
  obtain ⟨q,s,⟨e,d⟩,hx,ne⟩ := choose_conjFr g
    ((r.smooth x g).and (r.smooth (move t f x) g))
    ((eventually_sph x).and (eventually_cofinite_ne p))
  rw [← e, ← d,r.conj ne s hx,r.conj ne s (hx.map _ (shift f)),map_Hec _ _ (shift f)]

lemma law (g h : GQ) (x : SymH p t) :
    drum t g (drum t h x) = drum t (g*h) x + chi p h • drum t (g*h⁻¹) x :=
  DFunLike.congr_fun (r.ringing.mul g h) x

end Ready
end Tympanum

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Monthly -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL North Gal Auto Filter Module
open scoped Topology

open Sys Tympanum

structure Monthly (p : Primes) (t : Primes → ℤ_[p]) (n : ℕ)
    (d : GQ → Divs p) : Prop where
  smooth (g) : ∀ᶠ f in 𝓝 g, d f = d g
  agrees : ∀ᶠ q in cofinite, ∀ s, d (conjFr q s) = t q • Divs.coin p n
  product (g h) (a b : ℤ_[p]) (da : d g = a • Divs.coin p n)
      (db : d h = b • Divs.coin p n) :
    (a*b) • Divs.coin p n = d (g*h) + chi p h • d (g*h⁻¹)

variable {p : Primes} {t : Primes → ℤ_[p]} {n : ℕ}

open Analytic

lemma Stereo.month [Chebot] [Germs] [Sparks] [Cofree] [Width] [Fiber.Spec]
    (audio : Stereo p t n) (r : Ready t) :
    ∃ d, Monthly p t n d := by
  obtain ⟨ι,_,x,d,recQ⟩ := audio
  let D (g) := ∑ i : ι, d i (drum t g (x i))
  have large : ∀ᶠ q in cofinite, q ≠ p ∧ ∀ i, Sph q (x i) :=
    (eventually_cofinite_ne p).and (eventually_all.mpr fun i => eventually_sph (x i))

  have sm (g) : ∀ᶠ f in 𝓝 g, ∀ i, drum t f (x i) = drum t g (x i) :=
    eventually_all.mpr fun i => r.smooth (x i) g
  refine ⟨D, fun g => (sm g).mono (fun f e => by simp [D,e]), ?_, ?_⟩
  · filter_upwards [recQ,large] with q eq hq s
    unfold D
    simp_rw [fun i => r.conj hq.1 s (hq.2 i)]
    exact eq.1
  intro g h a b da db
  obtain ⟨q,s,replace,eh,ne,sph⟩ := choose_conjFr h (sm h) (recQ.and large)
  have rh i := (replace i).symm.trans (r.conj ne s (sph i))
  have sb : b • Divs.coin p n = t q • Divs.coin p n := by
    rw [← db]; simpa [D,rh] using eh.1
  let y i := Hec q (x i)
  obtain ⟨l,u,⟨rx,ry⟩,⟨el,elq⟩,⟨nl,sx⟩,sy⟩ :=
    choose_conjFr g ((sm g).and (eventually_all.mpr fun i => r.smooth (y i) g))
      ((recQ.and eh.2).and (large.and (eventually_all.mpr fun i => eventually_sph (y i))))
  have rg i := (rx i).symm.trans (r.conj nl u (sx i))
  have sa : a • Divs.coin p n = t l • Divs.coin p n := by
    rw [← da]; simpa [D,rg] using el.1

  rw [mul_smul,sb,smul_comm,sa,smul_comm,← mul_smul,← elq]
  unfold D
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul,← map_add, ← r.law,rh]
  exact congrArg (d i) ((ry i).symm.trans (r.conj nl u (sy i))).symm

lemma coin_sep (a b : ℤ_[p]) :
    ∀ᶠ n in atTop, a • Divs.coin p n = b • Divs.coin p n → a = b := by
  by_cases h : a = b
  · exact Eventually.of_forall fun _ _ => h
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have lim : Tendsto (fun n : ℕ => (p.val : ℝ) ^ (-(n:ℤ))) atTop (𝓝 0) := by
    simp only [zpow_neg,zpow_natCast]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.prop.one_lt)).inv_tendsto_atTop
  filter_upwards [lim.eventually (gt_mem_nhds pos)] with n small e
  rw [Divs.smul_coin_eq,residue_eq_iff_norm] at e
  exact (small.not_ge e).elim

structure Glean (p : Primes) (y : Primes → ℤ_[p]) (β : GQ → ℤ_[p]) : Prop where
  smooth (g) : ∀ᶠ f in 𝓝 g, β f = β g
  agrees : ∀ᶠ q in cofinite, ∀ s, β (conjFr q s) = y q




lemma harvest [Chebot] (months : ∀ n, ∃ d, Monthly p t n d)
    (w : GQ →* ℤ_[p]) (cont : Continuous w)
    (y : Primes → ℤ_[p]) (fin : (Set.range y).Finite)
    (twist : ∀ᶠ q in cofinite, t q = w (Fr q) * y q)
    (δ : GQ → ℤ_[p]) (det : ∀ g, chi p g = w g ^ 2 * δ g) :
    ∃ β : GQ → ℤ_[p], Glean p y β ∧
      ∀ g h, β g * β h = β (g*h) + δ h * β (g*h⁻¹) := by
  choose d m using months
  let e (n : ℕ) (g : GQ) := w g⁻¹ • d n g
  have es n g : ∀ᶠ f in 𝓝 g, e n f = e n g := by
    filter_upwards [(m n).smooth g, ((cont.comp continuous_inv).tendsto g).eventually
      (Floats.smooth (p := p) (Divs.torsion _ (d n g)) _)] with f ef wi
    unfold e; rw [ef]; exact wi

  have ey n : ∀ᶠ q in cofinite, ∀ s, e n (conjFr q s) = y q • Divs.coin p n := by
    filter_upwards [(m n).agrees,twist] with q a h s
    rw [← conj_kill w q s] at h
    unfold e
    rw [a,h,mul_smul,← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
  have : Finite (Set.range y) := fin
  obtain ⟨k,sep⟩ : ∃ k, Set.InjOn (fun a : ℤ_[p] => a • Divs.coin p k) (Set.range y) :=
    ((eventually_all.mpr fun a : Set.range y =>
      eventually_all.mpr fun b : Set.range y => coin_sep a.val b.val).mono
        (fun _ h _ ha _ hb => h ⟨_,ha⟩ ⟨_,hb⟩)).exists
  have get g : ∃ a ∈ Set.range y, a • Divs.coin p k = e k g :=
    let ⟨q,s,h,u⟩ := choose_conjFr g (es k g) (ey k)
    ⟨y q,⟨_,rfl⟩,(u s).symm.trans h⟩
  choose β ok read using get
  have glean : Glean p y β := by
    constructor
    · intro g
      filter_upwards [es k g] with f eq
      exact sep (ok f) (ok g) ((read f).trans (eq.trans (read g).symm))
    filter_upwards [ey k] with q eq s
    exact sep (ok _) ⟨_,rfl⟩ ((read _).trans (eq s))

  let B (g) := w g * β g
  have D n g : d n g = B g • Divs.coin p n := by
    obtain ⟨q,s,⟨f,h⟩,a,b⟩ := choose_conjFr g ((es n g).and (glean.smooth g))
      ((ey n).and glean.agrees)
    unfold B
    rw [mul_smul,← h,b,← a s,f]
    unfold e
    rw [← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul]
  refine ⟨β,glean,fun g h => ?_⟩
  have eq : B g * B h = B (g*h) + chi p h * B (g*h⁻¹) := by
    obtain ⟨n,s⟩ := (coin_sep (B g * B h) (B (g*h) + chi p h * B (g*h⁻¹))).exists
    apply s
    rw [(m n).product _ _ _ _ (D n g) (D n h), D,D,add_smul,
      mul_smul (chi p h)]
  apply ((Group.isUnit (g*h)).map w).mul_right_cancel
  have c : w h * w h⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  unfold B at eq
  rw [map_mul,map_mul,det] at eq
  rw [map_mul]
  linear_combination eq + w g * w h * δ h * β (g*h⁻¹) * c

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Pin -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open Sys Auto Classic

namespace GPin

abbrev tune := tuning trio

lemma injective : Function.Injective tune := by
  refine (injective_iff_map_eq_zero tune).mpr (fun x e => ?_)
  rw [← norm_eq_zero,← norm_algebra,← beam_tuning]
  change ‖beam trio (tune x)‖ = 0
  simp [e]

lemma letters : ∃ A : Set ℤ_[trio], A.Finite ∧ alphabet ⊆ tune '' A := by
  obtain ⟨r,_,hr⟩ := trio_sqrt (x := -2) (by rw [map_neg,map_ofNat]; decide)
  refine ⟨{2,-2,0,1,-1,r,-r},by simp, ?_⟩
  intro y hy
  simp only [alphabet,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_ofPred_eq] at hy
  have : tune r ^ 2 = -2 := by rw [← map_pow,hr,map_neg,map_ofNat]
  simp only [Set.image_insert_eq,Set.image_singleton,Set.mem_insert_iff,Set.mem_singleton_iff,
    map_neg,map_ofNat,map_zero,map_one]
  rcases hy with (rfl|rfl|rfl|rfl|rfl)|e
  all_goals try tauto
  exact .inr (.inr (.inr (.inr (.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans this.symm))))))

def half : GQ →* ℤ_[trio] := uh.comp (chi trio)
def delta (g : GQ) : ℤ_[trio] := (tee ↑(cycl₁ trio g) : ℤ)

lemma tune_delta (g) : tune (delta g) = sign g := by
  rw [delta,map_intCast,sign_eq,ω_apply]

lemma det (g) : chi trio g = half g ^ 2 * delta g := by
  have sq : delta g ^ 2 = 1 := injective (by rw [map_pow,tune_delta,map_one,sign_sq])
  change _ = uh _ ^ 2 * _
  have red : PadicInt.toZMod (chi trio g) = (cycl₁ trio g : ZMod trio) := rfl
  rw [uh_sq,red,← delta,mul_comm (delta _),mul_assoc,← pow_two,sq,mul_one]

def lift (y : Primes → ℤ_[trio]) (q : Primes) : ℤ_[trio] :=
  half (Fr q) * y q

variable {o : Oct} {t : Primes → ℂ} {S : Set Primes} {y : Primes → ℤ_[trio]}

structure Letters (t : Primes → ℂ) (S : Set Primes) (y : Primes → ℤ_[trio]) : Prop where
  fin : (Set.range y).Finite
  agrees (q) : q ∈ S → tune (y q) = t q

lemma letters_available (m : Menu o t S) : ∃ y, Letters t S y := by
  obtain ⟨A,f,h⟩ := letters
  have pick q : ∃ z ∈ insert 0 A, q ∈ S → tune z = t q := by
    by_cases b : q ∈ S
    · obtain ⟨z,hz,e⟩ := h (m.mem q b)
      exact ⟨z,Or.inr hz,fun _ => e⟩
    exact ⟨0,Or.inl rfl,fun h => (b h).elim⟩
  choose y hy e using pick
  exact ⟨y,(f.insert _).subset (by rintro _ ⟨q,rfl⟩; exact hy q),e⟩

lemma Letters.integral (l : Letters t S y) {a}
    (d : Depleted t S a) {n : ℕ} (pos : 0 < n) : a n ∈ tune.range := by
  refine rough_rec (P := fun i => a i ∈ tune.range) ?_ ?_ pos (rough_all _)
  · rw [d.one]; exact one_mem _
  intro p _ k hk _ mem down
  by_cases hp : p ∈ S
  · rw [eq_sub_of_add_eq (d.good p hp k hk)]
    refine sub_mem (mul_mem (show t p ∈ tune.range from ⟨_,l.agrees p hp⟩) mem) ?_
    split
    next dv =>
      refine mul_mem ?_ (down dv)
      rw [tri_eq]
      exact (show ω (p.val : F3) = (tee (p.val : ZMod trio) : ℂ) from rfl) ▸ intCast_mem _ _
    exact zero_mem _
  rw [d.bad p hp k hk]
  exact zero_mem _

lemma budding [Cottage] (m : Menu o t S) (l : Letters t S y) (good : GoodOne t S) :
    ∃ N, 0 < N ∧ Bud trio N (lift y) := by
  obtain ⟨N,f,hn,dvd,ch,d⟩ := good
  refine ⟨N,hn,Cottage.raise hn dvd ⟨0,dvd_mul_right ..⟩ f
    (fun g hg => (ch g hg).trans (by rw [tri_eq]; rfl)) (t := y) ⟨d.one,?_,?_⟩ ?_⟩

  · intro n
    change ‖beam trio ((UpperHalfPlane.qExpansion 1 f).coeff n)‖ ≤ 1
    rcases n.eq_zero_or_pos with rfl|p
    · rw [CuspFormClass.qExpansion_coeff_zero f one_pos
        (OAI.NumberTheory.Transcendence.MixedTate.Modular.one_period N)]
      simp
    obtain ⟨z,e⟩ := l.integral d p
    rw [← e, tune, beam_tuning,norm_algebra]
    exact PadicInt.norm_le_one _
  · filter_upwards [m.cofin] with q h n p
    have eq := d.good q h n p
    rw [tri_eq,← l.agrees q h] at eq
    exact eq
  · filter_upwards [eventually_cofinite_ne trio] with q h
    rw [lift,half,MonoidHom.comp_apply,chi_Fr h]

lemma matchq (m : Menu o t S) (l : Letters t S y)
    {g : GQ} (hg : g ∈ o.quats)
    {q : Primes} (hq : q ∈ S) (s) (eq : o.ρ (conjFr q s) = o.ρ g) :
    tune (y q) = o.tr g := by
  have c : conjFr q s ∈ o.quats := by
    change o.ρ _ ∈ palm
    rw [eq]; exact hg
  have a := (inferInstance : o.quats.Normal).conj_mem _ c s⁻¹
  simp [conjFr,mul_assoc] at a
  rw [l.agrees q hq,(m.reply q hq).raw a, ← o.tr_eq eq,conjFr,o.spell.conj]

open scoped Topology

lemma rho_local (o : Oct) (g : GQ) : ∀ᶠ f in 𝓝 g, o.ρ f = o.ρ g :=
  (IsLocallyConstant.iff_eventually_eq _).mp o.local_rho g


lemma ready [Chebot] (m : Menu o t S) (l : Letters t S y) :
    Tympanum.Ready (lift y) := by
  refine ⟨by decide, fun N hN => ?_⟩
  have : NeZero N := ⟨hN⟩
  obtain ⟨a,qa⟩ := o.quarter_exists
  obtain ⟨b,_,anti⟩ := o.partner qa
  let g := b*a*(a*b)⁻¹
  have e : o.ρ g = -1 := by
    unfold g; rw [map_mul,map_mul,anti,map_inv,map_mul,neg_mul,mul_inv_cancel]
  have hg := o.scalar_mem (Or.inr e)
  have kill : cyclHat g = 1 := by
    unfold g
    rw [map_mul,map_mul,mul_comm (cyclHat b),map_inv,map_mul,mul_inv_cancel]
  have u : ∀ᶠ f in 𝓝 g, UnitHat.res N (cyclHat f) = 1 := by
    apply ((UnitHat.continuous_res N).comp continuous_cyclHat).continuousAt.eventually
      (p := (· = 1))
    simp [kill]

  refine ((frequently_conjFr g ((rho_local o g).and u)).and_eventually
    ((large_not_dvd hN).and (show ∀ᶠ q in cofinite, q ∈ S from m.cofin))).mono ?_
  rintro q ⟨⟨s,eq,hu⟩,nd,hq⟩
  refine ⟨?_,?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one, ← knows.res N nd s,hu]
    rfl
  have ne : q ≠ trio := by rintro rfl; exact m.away hq
  have tr : y q = -2 := injective (by rw [matchq m l hg hq s eq,o.tr_scalar_neg e,map_neg,map_ofNat])
  have c : (q.val : ZMod trio) = 1 := by
    rw [← knows.mod ne s, ← o.det_rho, eq]
    exact palm_det hg
  have h : PadicInt.toZMod (half (Fr q)) = 1 :=
    uh_red ((Group.isUnit _).map _)
  rw [← residue_ne_iff, lift,tr,map_sub,map_mul,h,map_neg,map_ofNat,
    map_add,map_natCast,c,map_one]
  decide

end GPin

open GPin Analytic

theorem Satellite.tepee [Chebot] [Cottage] [Germs] [Sparks] [Cofree] [Width] [Fiber.Spec]
    (satellite : Satellite) : Tepee := by
  intro o
  obtain ⟨t,S,m,good⟩ := satellite o
  obtain ⟨y,l⟩ := letters_available m
  obtain ⟨N,pos,bud⟩ := budding m l good
  have : NeZero N := ⟨pos.ne'⟩
  have r := ready m l
  obtain ⟨β,glean,prod⟩ := harvest (fun n => (stereo_bud bud r.diag n).month r)
    half (continuous_uh.comp (chi_continuous _)) y l.fin (Eventually.of_forall fun _ => rfl)
    delta det
  let b (g) := tune (β g)
  have eq g (hg : g ∈ o.quats) : b g = o.tr g := by
    obtain ⟨q,s,⟨e,rho⟩,ag,hq⟩ := choose_conjFr g
      ((glean.smooth g).and (rho_local o g))
      (glean.agrees.and (show ∀ᶠ q in cofinite, q ∈ S from m.cofin))
    rw [show b g = tune (β g) from rfl, ← e, ag]
    exact matchq m l hg hq s rho
  have spell : Spell b := by
    refine ⟨(eq _ (one_mem _)).trans o.spell.one, ?_⟩
    intro g h
    unfold b
    rw [← map_mul,prod,map_add,map_mul,tune_delta]

  have late : ∀ᶠ q in cofinite, t q = b (Fr q) := by
    filter_upwards [m.cofin,glean.agrees] with q hq e
    have := e 1
    rw [conjFr, one_mul, inv_one,mul_one] at this
    unfold b
    rw [this,l.agrees q hq]
  refine ⟨t,S,m,good,?_⟩
  rcases o.rigid spell eq with h|h
  · exact .inl (late.mono fun q e => e.trans (h _))
  right
  filter_upwards [late,eventually_cofinite_ne trio] with q e ne
  rw [e,h,Fr,sign_frob ne]

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Embers -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open UpperHalfPlane CongruenceSubgroup ModularForm MeasureTheory
open Classic Classic.Cadence
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Real Asymptotics

def embers : Submodule ℂ (ℕ → ℂ) where
        carrier := {a | ∃ f, Global 1 f ∧ Classic.Score f a}
        zero_mem' := ⟨_,.zero,.zero⟩
  /- -/ add_mem' := by rintro _ _ ⟨_,h,s⟩ ⟨_,j,u⟩; exact ⟨_,h.add j,s.add u⟩
        smul_mem' := by rintro _ _ ⟨_,h,s⟩; exact ⟨_,h.smul _,s.smul _⟩

namespace Embers

variable {M : ℕ} [NeZero M] {a : ℕ → ℂ}

lemma ripple (ha : a ∈ embers) (j : ZMod M) :
    (fun n : ℕ => a n * ZMod.stdAddChar (j * (n : ZMod M))) ∈ embers := by
  obtain ⟨f,h,s⟩ := ha
  refine ⟨_,h.slash (Umat (j.val/M)),?_⟩
  convert s.shift (j.val/M) using 1
  · funext z
    rw [slash_U,slash_U]
  funext n
  have hj := ZMod.stdAddChar_coe (N := M) ((j.val : ℤ) * n)
  push_cast at hj ⊢
  rw [ZMod.natCast_zmod_val] at hj
  rw [hj, ← Complex.exp_nat_mul]
  ring_nf

lemma color (ha : a ∈ embers) (c : ZMod M → ℂ) :
    (fun n : ℕ => c n * a n) ∈ embers := by
  obtain ⟨d,rfl⟩ := ZMod.dft.surjective c
  convert embers.sum_mem (t := Finset.univ)
    (fun j _ => embers.smul_mem (d j) (ripple ha (-j))) using 1
  funext n
  rw [ZMod.dft_apply, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul, Pi.smul_apply, neg_mul]
  ring

lemma initial (f : CuspForm (Gamma1 M) 1) :
    (fun n : ℕ => (qExpansion 1 f).coeff n) ∈ embers :=
  ⟨_,of_gamma1 f,hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_period M))
    f.holo' (ModularFormClass.bdd_at_infty f)⟩

variable {f : ℍ → ℂ}

lemma rapid (hf : Global 1 f) (r : ℝ) :
    (fun x => f (ray 1 x) - 0) =O[atTop] (· ^ r) := by
  obtain ⟨_,_,h⟩ := hf.inv
  obtain ⟨c,hc,ho⟩ := CuspFormClass.exp_decay_atImInfty' (hf.bundle h)
  simp only [sub_zero]
  apply (ho.comp_tendsto (ray_top one_pos)).trans
  apply Asymptotics.IsBigO.trans _ (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  apply EventuallyEq.isBigO
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Function.comp_apply, ray_im one_pos hx,div_one]

lemma integrableRay (hf : Global 1 f) :
    LocallyIntegrableOn (f ∘ ray 1) (Set.Ioi 0) :=
  (hf.holo.continuous.comp_continuousOn (ray_cont one_pos)).locallyIntegrableOn measurableSet_Ioi

lemma diff (hf : Global 1 f) : Differentiable ℂ (mellin (f ∘ ray 1)) := by
  let g := f ∣[(1:ℤ)] ModularGroup.S
  have hg : Global 1 g := hf.slash_SL _
  have fe (x : ℝ) (hx : 0 < x) :
      f (ray 1 (1/x)) = (Complex.I * (x ^ (1:ℝ) : ℝ)) • g (ray 1 x) := by
    have h : ModularGroup.S • ray 1 x = ray 1 (1/x) := by
      rw [UpperHalfPlane.ext_iff,modular_S_smul,coe_mk,
        ray_val one_pos hx,ray_val one_pos (one_div_pos.mpr hx)]
      simp [mul_comm]
    unfold g
    rw [Real.rpow_one,SL_slash_apply,h,ModularGroup.denom_S,ray_val one_pos hx,
      div_one,zpow_neg,zpow_one,smul_eq_mul]
    have : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
  let P : WeakFEPair ℂ := ⟨_,_,1,_,0,0,integrableRay hf,integrableRay hg,
    one_pos,Complex.I_ne_zero,fe,rapid hf,rapid hg⟩
  have hP : IsStrongFEPair P := ⟨rfl,rfl⟩
  change Differentiable ℂ (mellin P.f)
  rw [← hP.Λ_eq]
  exact hP.differentiable_Λ

lemma continueL (E : Seed.Echo) (h : E.coeff ∈ embers) :
    ∃ A, Differentiable ℂ A ∧ ∀ s : ℂ, 1 < s.re → A s = diskGamma s * E.L s := by
  obtain ⟨f,hf,ha⟩ := h
  refine ⟨_,diff hf,fun s hs => ?_⟩
  have hm := hasSum_mellin (a := E.coeff) (p := fun n => (n : ℝ)) (s := s)
    ?_ (by linarith) (fun _ hx => score_ray ha hx) ?_
  · have hp : 0 < (2 * π : ℝ) := by positivity
    rw [diskGamma,wave,mul_assoc,mul_comm s,Complex.ofReal_neg,neg_mul,← mul_neg,
      Complex.ofReal_log hp.le,
      ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')]
    have e : f ∘ ray 1 = fun t => f (ray (2*π) (2*π*t)) := by
      funext t
      rw [Function.comp_apply,ray,ray,div_one,mul_div_cancel_left₀ _ hp.ne']
    rw [e,mellin_comp_mul_left (fun t => f (ray (2*π) t)) _ hp,smul_eq_mul]
    congr 1
    apply hm.unique
    refine ((E.lSeries hs).mul_left _).congr_fun fun n => ?_
    rw [LSeries.term_def₀ E.coeff_zero, Complex.cpow_neg, div_eq_mul_inv,
      Complex.ofReal_natCast, mul_assoc]
  · rintro (_|n)
    · exact Or.inl E.coeff_zero
    right; positivity
  · refine (E.lSeries hs).summable.norm.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split
    · next h => simp [h]
    · rfl

end Embers

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Extension -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open Classic Topology
namespace Extension

def clip (B : ℕ) : MultWt where
  hom :=
    { toFun := fun n => if Rough B n then 1 else 0
      map_one' := ite_eq_left (rough_one _)
      map_mul' := by intro n m; by_cases h : Rough B n <;> simp [rough_mul,h] }
  bound n := by change ‖if Rough B n then (1:ℂ) else 0‖ ≤ 1; split <;> simp

lemma clip_eq (B n : ℕ) : clip B n = if Rough B n then 1 else 0 := rfl

lemma finite (B : ℕ) (E : Echo) (h : E ∈ Echo.organic) :
    E - Echo.twist (clip B) E ∈ Echo.finitePart := by
  have fin : {p : Primes | ¬ B < p.val}.Finite :=
    large_val B
  rw [show E - Echo.twist (clip B) E = ∑ p ∈ fin.toFinset, Echo.part p E by
    apply Echo.ext; intro q
    rw [Echo.sum_apply,Echo.sub_apply,Echo.twist_apply]
    simp only [Echo.part_apply,Finset.sum_ite_eq,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    rw [ppn,map_pow,clip_eq]
    by_cases hb : B < q.p.val <;> simp [rough_prime q.p,hb,q.k_pos.ne']]
  exact sum_mem fun p _ => h p

lemma clipped {J : ℕ} {a} {E : Echo}
    (ha : a ∈ embers)
    (agree : ∀ n, 0 < n → Rough J n → E.coeff n = a n) :
    (Echo.twist (clip (max J trio)) E).coeff ∈ embers := by
  classical
  let B := max J trio.val
  let : NeZero B.factorial := ⟨Nat.factorial_ne_zero _⟩
  convert Embers.color ha (fun j : ZMod B.factorial => if IsUnit j then 1 else 0) using 1
  funext n
  rw [Echo.twist_coeff,clip_eq]
  change (if Rough B n then _ else _) * _ = _
  simp only [ZMod.isUnit_iff_coprime,← rough_factorial]
  split
  next h =>
    have pos : 0 < n := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (h trio (dvd_zero _)).not_ge (le_max_right ..))
    rw [agree n pos (h.mono (le_max_left ..))]
  simp

def Ratio (s : ℂ) (E : Echo) :=
  ∃ x y : ℂ → ℂ, Differentiable ℂ x ∧ Differentiable ℂ y ∧ x s ≠ 0 ∧ y s ≠ 0 ∧
    ∀ z : ℂ, 1 < z.re → E.L z * y z = x z

lemma ratio {s : ℂ} (hs : 0 < s.re) (E : Echo) (h : E ∈ Echo.finitePart) : Ratio s E := by
  have one : Differentiable ℂ (fun _ : ℂ => (1:ℂ)) := differentiable_const _
  refine Echo.finite_ind (P := Ratio s) h ?_ ?_ ?_ ?_
  · intro a _
    exact ⟨_,_,one,a.diff_pol,one_ne_zero,a.pol_ne hs,fun z h => by
      have pos := lt_trans zero_lt_one h
      rw [a.L_eq pos, inv_mul_cancel₀ (a.pol_ne pos)]⟩
  · exact ⟨_,_,one,one,one_ne_zero,one_ne_zero,by simp⟩
  · intro _ _ _ _ h j
    obtain ⟨_,_,dx,dy,x,y,e⟩ := h
    obtain ⟨_,_,du,dv,u,v,d⟩ := j
    exact ⟨_,_,dx.mul du,dy.mul dv,mul_ne_zero x u,mul_ne_zero y v,fun z h => by
      rw [Pi.mul_apply,Pi.mul_apply,Echo.L_add _ _ h,mul_mul_mul_comm,e z h,d z h]⟩
  · intro E _ h
    obtain ⟨_,_,dx,dy,x,y,e⟩ := h
    exact ⟨_,_,dy,dx,y,x,fun z h => by
      rw [Echo.L_neg _ h,← e z h,inv_mul_cancel_left₀ (E.L_ne z)]⟩


lemma regular {J : ℕ} {a} {E : Echo}
    (ha : a ∈ embers)
    (agree : ∀ n, 0 < n → Rough J n → E.coeff n = a n)
    (nice : E ∈ Echo.organic)
    {N μ A B} (r : Reflect E 1 N μ A B) {s : ℂ} (pos : 0 < s.re) :
    Regular A B s := by
  let F := Echo.twist (clip (max J trio)) E
  obtain ⟨C,dc,hc⟩ := Embers.continueL F (clipped ha agree)
  obtain ⟨x,y,dx,dy,_,hy,e⟩ := ratio pos (E-F) (finite _ _ nice)
  let g := scale N * C * x
  have dg : Differentiable ℂ g := ((diff_scale _).mul dc).mul dx
  have eq (z : ℂ) : A z * y z = g z * B z := by
    refine entire_right (r.da.mul dy) (dg.mul r.db) (fun z h => ?_) z
    have split : E.L z = F.L z * (E-F).L z := by
      rw [← Echo.L_add _ _ h, add_sub_cancel]
    simp only [g,Pi.mul_apply,r.eq z h,completed,zpow_one,hc z h]
    rw [split,← e z h]
    ring
  refine ⟨g / y,(dg.analyticAt s).div (dy.analyticAt s) hy,?_⟩
  filter_upwards [dy.continuous.continuousAt.eventually_ne hy] with z hz
  rw [Pi.div_apply,div_mul_eq_mul_div, eq_div_iff hz,eq]

end Extension

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Power -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open Classic

lemma rough_cp {t S a} (ha : Depleted t S a)
    (E : Echo) (u : ℕ →* ℂ)
    (good : ∀ᶠ q : Primes in cofinite, q ∈ S ∧
      ∀ n, E.coeff (q.val * n) =
        (u q * t q) * E.coeff n - (u q ^ 2 * tri q) * pushCoeff q E.coeff n) :
    ∃ B, ∀ n, 0 < n → Rough B n → E.coeff n = u n * a n := by
  obtain ⟨B,h⟩ := large_iff.mp good
  refine ⟨B,fun n hn hr => rough_rec (P := fun n => E.coeff n = u n * a n)
    (by simp [ha.one]) ?_ hn hr⟩
  intro q hq n hn _ eq eq'
  obtain ⟨qs,recE⟩ := h q hq
  rw [recE,eq,map_mul,eq_sub_of_add_eq (ha.good q qs n hn),pushCoeff]
  split
  next d =>
    have e : u n = u q * u (n / q.val) := by rw [← map_mul,Nat.mul_div_cancel' d]
    rw [eq' d,e]
    ring
  ring

lemma Oct.plays_rec (o : Oct) {E : Echo} {m : ℕ} [NeZero m] {ν : DirichletCharacter ℂ m}
    (plays : Plays E o.R ν) :
    ∀ᶠ q : Primes in cofinite, q ≠ trio → ∀ n, E.coeff (q.val * n) =
      (ν q * o.tr (loc q (frob q))) * E.coeff n -
        (ν q ^ 2 * tri q) * pushCoeff q E.coeff n := by
  filter_upwards [plays] with q h ne n
  let g := loc q (frob q)
  obtain ⟨α,β,ha,hb,s,p,tr⟩ := roundPair (o.R g)
    ⟨orderOf (o.ρ g),orderOf_pos _,by rw [← map_pow,o.one_iff,map_pow,pow_orderOf_eq_one]⟩
  have prod : α * β = tri q :=
    p.trans ((o.law.det _).trans ((sign_frob ne).trans (tri_eq _).symm))
  have bd (z : ℂ) (hz : ‖z‖ = 1) : ‖ν q * z‖ ≤ 1 := by
    rw [norm_mul,hz,mul_one]; exact ν.norm_le_one _
  rw [E.pair_rec q (bd _ ha.norm) (bd _ hb.norm) (fun k => by
    rw [h,tr,mul_pow,mul_pow,mul_add]), ← mul_add,s,
    mul_mul_mul_comm (ν q) α, prod, ← sq]
  rfl

lemma Tepee.might (tepee : Tepee) : Might where
  extend {r R} law {m} hm {ν E} nice plays {_ _ _ _} refe s right := by
    have : NeZero m := ⟨hm.ne'⟩
    let o : Oct := ⟨r,R,law⟩
    obtain ⟨t,S,h,⟨M,f,hM,_,_,dep⟩,alt⟩ := tepee o
    obtain ⟨j,matchQ⟩ :
        ∃ j : ℕ, ∀ᶠ q : Primes in cofinite, t q = ω q ^ j * o.tr (loc q (frob q)) :=
      alt.elim (fun a => ⟨0,by simpa⟩) (fun b => ⟨1,by simpa⟩)
    let u : ℕ →* ℂ :=
      { toFun := fun n => ν n * ω n ^ j
        map_one' := by simp
        map_mul' := by intros; simp [mul_pow]; ring }
    obtain ⟨B,agree⟩ := rough_cp dep E u (by
      filter_upwards [h.cofin,matchQ,o.plays_rec plays] with q hq eq recQ
      have ne : q ≠ trio := by rintro rfl; exact h.away hq
      have par : (ω q ^ j)^2 = 1 := by rw [pow_right_comm,← sign_frob ne,sign_sq,one_pow]
      refine ⟨hq,fun n => ?_⟩
      rw [recQ ne,eq,show u q = ν q * ω q ^ j from rfl,mul_pow,par,
        mul_assoc (ν q) (ω q ^ j), ← mul_assoc (ω q ^ j),← sq,par,one_mul,mul_one])

    refine Extension.regular ?_ agree nice refe (by linarith)
    have : NeZero M := ⟨hM.ne'⟩
    convert Embers.color (Embers.color (Embers.initial f) (fun x => ω x ^ j)) ν using 1
    funext n
    rw [← mul_assoc]; rfl

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Done -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open XL Gal North Seed
open Sys Auto Classic Analytic


theorem doneMight [Chebot] [Scout] [CFT.Global]
    [Dihedral] [Lyric] [PadLaw] [Whistle] [Descent]
    [Cottage] [Germs] [Sparks] [Cofree] [Width] [Fiber.Spec] :
    Might := peak.plateau.satellite.tepee.might

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Print -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

open Auto GL2 MeasureTheory
open scoped ComplexOrder

variable {I X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]


structure Score (u : I → X → ℂ) : Prop where
  cont (i : I) : Continuous (u i)
  dom : ∀ s, IsCompact s → ∃ b, Summable b ∧ ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i

namespace Score
variable {u v : I → X → ℂ}

lemma comp (h : Score u) {f : Y → X} (hf : Continuous f) :
    Score (fun i y => u i (f y)) where
  cont i := (h.cont i).comp hf
  dom s hs := by
    obtain ⟨b,hb,e⟩ := h.dom _ (hs.image hf)
    exact ⟨b,hb,fun i y hy => e i _ ⟨y,hy,rfl⟩⟩

lemma mono (h : Score u) (c : ∀ i, Continuous (v i)) (m : ∀ i x, ‖v i x‖ ≤ ‖u i x‖) :
    Score v where
  cont := c
  dom s hs := by
    obtain ⟨b,hb,e⟩ := h.dom s hs
    exact ⟨b,hb,fun i x hx => (m i x).trans (e i x hx)⟩

lemma sub (h : Score u) (k : Score v) : Score (fun i x => u i x - v i x) where
  cont i := (h.cont i).sub (k.cont i)
  dom s hs := by
    obtain ⟨_,a,m⟩ := h.dom s hs
    obtain ⟨_,b,n⟩ := k.dom s hs
    exact ⟨_,a.add b,fun i x hx => (norm_sub_le ..).trans (add_le_add (m i x hx) (n i x hx))⟩

lemma mul (h : Score u) {f : X → ℂ} (c : Continuous f) :
    Score (fun i x => f x * u i x) where
  cont i := c.mul (h.cont i)
  dom s hs := by
    obtain ⟨_,b,m⟩ := h.dom s hs
    obtain ⟨C,n⟩ := hs.exists_bound_of_continuousOn c.continuousOn
    exact ⟨_,b.mul_left C,fun i x hx => by
      rw [norm_mul]
      exact mul_le_mul (n x hx) (m i x hx) (norm_nonneg _) ((norm_nonneg _).trans (n x hx))⟩

lemma summable (h : Score u) (x : X) : Summable (fun i => u i x) := by
  obtain ⟨_,b,m⟩ := h.dom {x} isCompact_singleton
  exact b.of_norm_bounded fun i => m i x rfl

variable [WeaklyLocallyCompactSpace X]

lemma continuous (h : Score u) : Continuous (fun x => ∑' i, u i x) :=
  Amp.continuous_tsum_of_compact_dom h.cont h.dom

lemma eval (h : Score u) (A : Amp X) :
    A (fun x => ∑' i, u i x) = ∑' i, A (u i) :=
  A.eval_tsum h.cont h.dom
end Score


def Print (f : Ade L → ℂ) := Score (fun a x => f (x + Ade.diag a))

def leaf {M : Type} [AddCommMonoid M] [TopologicalSpace M] (f : Ade L → M) (x : Ade L) :=
  ∑' a : L, f (x + Ade.diag a)

lemma leaf_shift {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (f : Ade L → M) (x : Ade L) (a : L) :
    leaf f (x + Ade.diag a) = leaf f x := by
  simpa [leaf,add_assoc] using (Equiv.addLeft a).tsum_eq (fun b => f (x + Ade.diag b))

lemma leaf_periodic (f : Ade L → ℂ) : HoloPeriodic (leaf f) :=
  fun a x => by rw [add_comm,leaf_shift]

namespace Print
variable {f g : Ade L → ℂ}

lemma summable (h : Print f) (x) : Summable (fun a : L => f (x + Ade.diag a)) :=
  Score.summable h x

lemma continuous (h : Print f) : Continuous (leaf f) := Score.continuous h

lemma cont (h : Print f) : Continuous f := by simpa using Score.cont h 0

lemma mono (h : Print f) (c : Continuous g) (m : ∀ x, ‖g x‖ ≤ ‖f x‖) : Print g :=
  Score.mono h (fun _ => c.comp (continuous_id'.add continuous_const)) (fun _ _ => m _)

lemma sub (h : Print f) (k : Print g) : Print (fun x => f x - g x) := Score.sub h k

lemma const_mul (h : Print f) (c : ℂ) : Print (fun x => c * f x) := Score.mul h continuous_const

lemma abs_bound (h : Print f) :
    ∃ C, ∀ x, leaf (fun y => ‖f y‖) x ≤ C := by
  obtain ⟨s,k,e⟩ := Ade.cocompact L
  obtain ⟨b,hb,m⟩ := Score.dom h s k
  refine ⟨∑' i, b i, fun x => ?_⟩
  obtain ⟨a,ha⟩ := e x
  rw [← leaf_shift _ x a]
  exact (h.summable _).norm.tsum_le_tsum (fun i => m i _ ha) hb

lemma bound (h : Print f) : ∃ C, ∀ x, ‖leaf f x‖ ≤ C := by
  obtain ⟨C,e⟩ := h.abs_bound
  exact ⟨C,fun x => (norm_tsum_le_tsum_norm (h.summable x).norm).trans (e x)⟩
end Print

end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Swap -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

open Auto GL2 MeasureTheory
open scoped ComplexOrder

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} {j : Y → ℂ} {f : Ade L → ℂ}

lemma Print.integral (hf : Print f) {η : Y → Ade L} (c : Continuous η)
    (i : Integrable j μ) :
    (∫ y, j y * leaf f (η y) ∂μ) = ∑' a : L, ∫ y, j y * f (η y + Ade.diag a) ∂μ := by
  have : Countable L := (Module.finBasis ℚ L).equivFun.injective.countable
  let F (a : L) (y : Y) := j y * f (η y + Ade.diag a)
  have m a : AEStronglyMeasurable (F a) μ :=
    i.aestronglyMeasurable.mul (hf.cont.comp (c.add continuous_const)).aestronglyMeasurable
  have s y : HasSum (fun a => F a y) (j y * leaf f (η y)) :=
    ((hf.summable (η y)).hasSum).mul_left _
  symm
  refine (hasSum_integral_of_dominated_convergence (fun a y => ‖F a y‖) m
    (fun _ => .of_forall (fun _ => le_rfl))
    (.of_forall fun y => (s y).summable.norm) ?_ (.of_forall s)).tsum_eq
  obtain ⟨C,e⟩ := hf.abs_bound
  apply (i.norm.mul_const C).mono' (AEStronglyMeasurable.tsum (fun a => (m a).norm))
  filter_upwards with y
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  simp only [F,norm_mul,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (e _) (norm_nonneg _)

variable [SecondCountableTopology Y]

lemma Print.swap (hf : Print f) {η : Y → Ade L} (c : Continuous η)
    (jcont : Continuous j) (i : Integrable j μ) :
    (∫ y, j y ∂μ) * holoMean L (leaf f) =
      holoMean L (fun x => ∑' a : L, ∫ y, j y * f (η y + x + Ade.diag a) ∂μ) := by
  have d : Amp.Dominated μ (fun x y => j y * leaf f (η y + x)) := by
    obtain ⟨C,e⟩ := hf.bound
    exact ⟨(jcont.comp continuous_snd).mul (hf.continuous.comp
      ((c.comp continuous_snd).add continuous_fst)), fun _ _ => ⟨_,i.norm.mul_const C,
        .of_forall fun y x _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (e _) (norm_nonneg _)⟩⟩
  simp_rw [← show ∀ x, (∫ y, j y * leaf f (η y + x) ∂μ) = _ from
    fun x => hf.integral (η:=fun y => η y + x) (c.add continuous_const) i]
  rw [← integral_mul_const, Amp.integral_swap _ d]
  congr 1
  funext y
  rw [Amp.eval_left _ _ (show Continuous (fun x => leaf f (η y + x)) from
    hf.continuous.comp (continuous_const.add continuous_id')),
      holoMean_shift hf.continuous (leaf_periodic _)]

variable [AddCommGroup Y] [IsTopologicalAddGroup Y]
  [LocallyCompactSpace Y] [T2Space Y] [Measure.IsAddHaarMeasure μ]


lemma Print.mute (hf : Print f)
    (τ : Y →+ Ade L) (ct : Continuous τ) {z : Ade L → Y} (cz : Continuous z)
    (shift : ∀ x y, z (x + τ y) = z x + y)
    (cj : Continuous j) (i : Integrable j μ) (zero : (∫ y, j y ∂μ) = 0)
    (fac : ∀ x, ∃ a : ℂ, ∀ y, f (x + τ y) = a * j (z x + y)) :
    holoMean L (leaf f) = 0 := by
  choose k hk using fac
  have e x : f x = k x * j (z x) := by simpa using hk x 0
  by_cases hz : ∀ y, j y = 0
  · have zeroFn : leaf f = fun _ => 0 := by funext x; simp [leaf,e,hz]
    rw [zeroFn,holoMean_const]
  push Not at hz
  obtain ⟨w,hw⟩ := hz
  have ee x : k x = f (x + τ (w - z x)) / j w := by
    rw [hk, add_sub_cancel, mul_div_cancel_right₀ _ hw]
  have c : Continuous k := by
    rw [show k = _ from funext ee]
    exact (hf.cont.comp (continuous_id'.add (ct.comp (continuous_const.sub cz)))).div_const _
  have flat x y : k (x + τ y) = k x := by
    rw [ee,ee x,shift,add_assoc,← map_add,show y + (w - (z x + y)) = w - z x by abel]
  let h y : ℂ := ‖j y‖
  have ch : Continuous h := Complex.continuous_ofReal.comp cj.norm
  let g x := k x * h (z x)
  have pg : Print g := hf.mono (c.mul (ch.comp cz)) (fun x => by simp [g,h,e x])
  have m : (∫ y, h y ∂μ) ≠ 0 := by
    rw [show h = _ from rfl,integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr (integral_pos_of_integrable_nonneg_nonzero
      cj.norm i.norm (fun _ => norm_nonneg _) (norm_ne_zero_iff.mpr hw)).ne'
  have s : Continuous (fun y => τ (-y)) := ct.comp continuous_neg
  apply (mul_eq_zero.mp _).resolve_left m
  rw [hf.swap s ch i.norm.ofReal, ← show (∫ y, j y ∂μ) * holoMean L (leaf g) = 0 from
    by rw [zero, zero_mul], pg.swap s cj i]
  congr 1
  funext x
  congr 1
  funext a
  simp_rw [add_assoc,add_comm (τ _)]
  conv_rhs => rw [← integral_sub_left_eq_self _ _ (z (x + Ade.diag a))]
  congr 1
  funext y
  simp only [hk,g,shift,flat,← sub_eq_add_neg,sub_sub_cancel]
  ring

end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Pitch -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}


namespace Theta

def pitch (f : Ade L → ℂ) (a : L) :=
  holoMean L (fun x => Ade.ψ (Ade.diag a * x) * leaf f x)

lemma pitch_def (f : Ade L → ℂ) (a : L) :
    pitch f a = holoMean L (fun x => Ade.ψ (Ade.diag a * x) * leaf f x) := by rfl

namespace Print

variable {f g : Ade L → ℂ}

lemma pitch_sub (hf : Print f) (hg : Print g) (a : L) :
    pitch (fun x => f x - g x) a = pitch f a - pitch g a := by
  unfold pitch
  rw [← Amp.eval_sub]
  · congr 1; funext x
    rw [leaf, (hf.summable x).tsum_sub (hg.summable x),mul_sub]
    rfl
  · exact (Ade.continuous_ψ.comp (by fun_prop)).mul hf.continuous
  · exact (Ade.continuous_ψ.comp (by fun_prop)).mul hg.continuous

lemma pitch_const_mul (hf : Print f) (c : ℂ) (a : L) :
    pitch (fun x => c * f x) a = c * pitch f a := by
  unfold pitch
  rw [← Amp.eval_left]
  · congr 1; funext x
    rw [leaf,tsum_mul_left,mul_left_comm]; rfl
  · exact (Ade.continuous_ψ.comp (by fun_prop)).mul hf.continuous

lemma leaf_eq (hf : Print f) (hg : Print g) (e : ∀ a, pitch f a = pitch g a) :
    leaf f = leaf g :=
  holo_eq_of_coeff hf.continuous (leaf_periodic _) hg.continuous (leaf_periodic _) e

open MeasureTheory
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {μ : Measure Y} {j : Y → ℂ}
  [AddCommGroup Y] [IsTopologicalAddGroup Y]
  [LocallyCompactSpace Y] [T2Space Y] [Measure.IsAddHaarMeasure μ]

lemma mute_pitch (hf : Print f) (a : L)
    (τ : Y →+ Ade L) (ct : Continuous τ) {z : Ade L → Y} (cz : Continuous z)
    (shift : ∀ x y, z (x + τ y) = z x + y)
    (cj : Continuous j) (i : Integrable j μ)
    (zero : (∫ y, Ade.ψ (Ade.diag a * τ y) * j y ∂μ) = 0)
    (fac : ∀ x, ∃ c : ℂ, ∀ y, f (x + τ y) = c * j (z x + y)) :
    pitch f a = 0 := by
  let F x := Ade.ψ (Ade.diag a * x) * f x
  have e : pitch f a = holoMean L (leaf F) := by
    rw [pitch_def]
    congr 1; funext x
    rw [leaf,← tsum_mul_left,leaf]
    refine tsum_congr fun b => ?_
    unfold F
    rw [mul_add,AddChar.map_add_eq_mul,← map_mul Ade.diag,Ade.ψ_diag,mul_one]
  rw [e]
  have c : Continuous (fun x => Ade.ψ (Ade.diag a * x)) :=
    Ade.continuous_ψ.comp (continuous_const.mul continuous_id')
  have p : Print F := hf.mono (c.mul hf.cont) (by simp [F,Ade.norm_ψ])
  refine p.mute τ ct cz shift ((c.comp ct).mul cj) ?_ zero (fun x => ?_)
  · exact i.mono (((c.comp ct).mul cj).aestronglyMeasurable)
      (.of_forall (fun y => by simp [Ade.norm_ψ]))
  obtain ⟨d,h⟩ := fac x
  refine ⟨Ade.ψ (Ade.diag a * (x - τ (z x))) * d, fun y => ?_⟩
  change Ade.ψ _ * f _ = _ * (Ade.ψ (Ade.diag a * τ (z x + y)) * _)
  rw [h, mul_mul_mul_comm _ d, ← AddChar.map_add_eq_mul, ← mul_add,map_add τ,
      ← add_assoc,sub_add_cancel]

end Print
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Core -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

structure Duet (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    extends Flight K L where
  two : d = 2

namespace Duet
variable (t : Duet K L)
variable (v : Spot K r)

abbrev Over := {w : Spot L r // w.under t.i = v}

lemma over_nonempty : Nonempty (t.Over v) :=
  (Spot.under_surjective t.i v).elim fun w h => ⟨⟨w,h⟩⟩

abbrev J := (w : t.Over v) → w.val.F

scoped instance : Nonempty (t.Over v) := t.over_nonempty v

def ι : v.F →+* t.J v :=
  RingHom.pi (fun w => Spot.map t.i w.property)

def ear : Ade L →+* t.J v :=
  RingHom.pi (fun w => w.val.place.read)

lemma ι_apply (x : v.F) (w : t.Over v) :
    t.ι v x w = Spot.map t.i w.property x := by rfl

lemma ear_apply (x : Ade L) (w : t.Over v) : t.ear v x w = w.val.place.read x := by rfl

lemma continuous_ear : Continuous (t.ear v) :=
  continuous_pi (fun w => w.val.place.continuous_read)

lemma ι_ear (x : Ade K) :
    t.ι v (v.place.read x) = t.ear v (Ade.map t.i x) := by
  funext w
  rw [ι_apply, ear_apply, Place.read_def,Place.read_def,Ade.map_apply]
  exact Spot.map_read _ _ _

lemma ext {x y : Ade L}
    (h : ∀ v : Place K, t.ear v.spot x = t.ear v.spot y) : x = y :=
  Ade.ext_place fun w => congrFun (h (w.under t.i)) ⟨w.spot,rfl⟩

lemma norm_ι (x : v.F) : ‖t.ι v x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro w
    rw [ι_apply,Spot.map_norm]
  · obtain ⟨w⟩ := t.over_nonempty v
    simpa only [ι_apply,Spot.map_norm] using norm_le_pi_norm (t.ι v x) w

lemma ι_inj : Function.Injective (t.ι v) := (t.ι v).injective

lemma continuous_ι : Continuous (t.ι v) :=
  continuous_pi (fun w => Spot.continuous_map t.i w.property)

lemma norm_ι_mul (x : v.F) (y : t.J v) :
    ‖t.ι v x * y‖ = ‖x‖ * ‖y‖ := by
  apply le_antisymm
  · simpa only [norm_ι] using norm_mul_le (t.ι v x) y
  by_cases hx : x = 0
  · simp [hx]
  have h := norm_mul_le (t.ι v x⁻¹) (t.ι v x * y)
  rw [norm_ι,norm_inv,← mul_assoc,← map_mul,inv_mul_cancel₀ hx,map_one,one_mul] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hx)).mp h

def post : t.J v →* Ade L where
  toFun x := ∏ w : t.Over v, w.val.place.post (x w)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

lemma post_def (x : t.J v) : t.post v x = ∏ w : t.Over v, w.val.place.post (x w) := by rfl

lemma continuous_post : Continuous (t.post v) := by
  change Continuous (fun x : t.J v => ∏ w : t.Over v, w.val.place.post (x w))
  exact continuous_finsetProd _ (fun w _ =>
    w.val.place.continuous_post.comp (continuous_apply w))

lemma ear_post (x : t.J v) : t.ear v (t.post v x) = x := by
  funext w
  rw [ear_apply,post_def,map_prod,Finset.prod_eq_single w]
  · exact Place.read_post ..
  · intro u _ ne
    exact Place.read_post_of_ne (fun h => ne (Subtype.ext (by simpa using h.symm))) _
  · simp

lemma ear_surj : Function.Surjective (t.ear v) := fun x => ⟨_, t.ear_post v x⟩

lemma under_place (w : t.Over v) :
    w.val.place.under t.i = v.place :=
  congrArg Spot.place w.property

variable {v} {r' : Row} {v' : Spot K r'}

lemma ear_post_ne (h : v'.place ≠ v.place) (x : t.J v) :
    t.ear v' (t.post v x) = 1 := by
  funext w
  rw [ear_apply,post_def,map_prod]
  exact Finset.prod_eq_one (fun u _ => Place.read_post_of_ne
    (fun e => h (by rw [← t.under_place _ w, e, t.under_place])) _)

variable (v)


def send : t.J v →+ Ade L where
  toFun x := ∑ w : t.Over v, w.val.place.send (x w)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

lemma send_def (x : t.J v) :
    t.send v x = ∑ w : t.Over v, w.val.place.send (x w) := by rfl

lemma continuous_send : Continuous (t.send v) := by
  change Continuous (fun x : t.J v => ∑ w : t.Over v, w.val.place.send (x w))
  exact continuous_finsetSum _ (fun w _ =>
    w.val.place.continuous_send.comp (continuous_apply w))

lemma ear_send (x : t.J v) : t.ear v (t.send v x) = x := by
  funext w
  rw [ear_apply,send_def,map_sum,Finset.sum_eq_single w]
  · exact Place.read_send ..
  · intro u _ ne
    exact Place.read_send_of_ne (fun h => ne (Subtype.ext (by simpa using h.symm))) _
  · simp

variable {v}

lemma ear_send_ne (h : v'.place ≠ v.place) (x : t.J v) :
    t.ear v' (t.send v x) = 0 := by
  funext w
  rw [ear_apply,send_def,map_sum]
  exact Finset.sum_eq_zero (fun u _ => Place.read_send_of_ne
    (fun e => h (by rw [← t.under_place _ w, e, t.under_place])) _)

variable (v)

lemma ext_at {x y : Ade L} (h : t.ear v x = t.ear v y)
    (h' : ∀ w : Place K, w ≠ v.place → t.ear w.spot x = t.ear w.spot y) : x = y :=
  t.ext fun w => by
    by_cases hw : w = v.place
    · subst w; exact h
    · exact h' w hw

lemma send_mul (x : t.J v) (y : Ade L) :
    t.send v x * y = t.send v (x * t.ear v y) := by
  refine t.ext_at v ?_ (fun w h => ?_)
  · rw [map_mul,ear_send,ear_send]
  · rw [map_mul,t.ear_send_ne (v':=w.spot) h,t.ear_send_ne (v':=w.spot) h,zero_mul]

abbrev ιU := Units.map (t.ι v).toMonoidHom
abbrev earU := Units.map (t.ear v).toMonoidHom
abbrev postU := Units.map (t.post v)

lemma continuous_ιU : Continuous (t.ιU v) :=
  Units.continuous_map (t.continuous_ι v)

lemma continuous_earU : Continuous (t.earU v) :=
  Units.continuous_map (t.continuous_ear v)

lemma continuous_postU : Continuous (t.postU v) :=
  Units.continuous_map (t.continuous_post v)

lemma earU_postU (x : (t.J v)ˣ) : t.earU v (t.postU v x) = x :=
  Units.ext (t.ear_post ..)

lemma post_ι (x : v.F) :
    t.post v (t.ι v x) = Ade.map t.i (v.place.post x) := by
  refine t.ext_at v ?_ (fun w h => ?_)
  · rw [ear_post, ← ι_ear,Place.read_post]
  · rw [t.ear_post_ne (v':=w.spot) h, ← ι_ear,
        Place.read_post_of_ne (w:=w.spot.place) h, map_one]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

