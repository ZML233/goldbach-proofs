import Conjectures.Bsd.LfunctionRational.Part02
import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part05
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part21
import Conjectures.Bsd.LfunctionRational.Part40
import Conjectures.Bsd.LfunctionRational.Part48
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.ValuationSubring

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Falls -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}



omit [DistribMulAction GQ M] in
lemma stable_k {U : Subgroup (Kq q)} [hU : U.Normal]
    (hx : Stable q U x) (k) :
    Stable q U (hereK q k • x) := by
  intro g hg
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← map_inv, ← map_mul, ← map_mul]
  exact hx _ (by simpa [mul_assoc] using hU.conj_mem _ hg k⁻¹)

lemma d_sl (hx : Stable q det.ker x) (hj : x ∈ a.J) :
    a.d x = 0 := by
  have z := a.d_manin x hj 1 1 (by simp)
  rw [← PadicInt.coe_one, ← kin_upper, ← kin_lower, hereG_kin, hereG_kin,
      hx _ (by simp), hx _ (by simp)] at z
  exact add_eq_left.mp z

lemma zero_sl (hx : Stable q det.ker x) (hj : x ∈ a.J) :
    x = 0 :=
  a.d_detect _ hj fun k => a.d_sl (stable_k hx k) (a.j_shift hj _)

lemma lift_sl (hx : Stable q det.ker x)
    (e : ∀ k, a.r (hereK q k • x) = 0) :
    a.b • x = 0 :=
  a.zero_sl (hx.smul _) (a.r_detect _ (a.spherical x hx)
    (fun _ => by rw [smul_comm, map_nsmul, e, smul_zero]))

lemma lift_sph (hx : Sph q x) (e : a.r x = 0) :
    a.b • x = 0 :=
  a.lift_sl (hx.stable _) fun _ => by rw [hx.eq, e]

variable [SMulCommClass GA GQ M]


lemma unram {t} (ht : t ∈ inertia q) (hx : Stable q det.ker x) :
    a.b • (double q t x - x) = 0 := by
  have hy := hx.smul (loc q t)
  refine a.lift_sl ((stable_k hy _).sub hx) ?_
  intro k
  rw [smul_sub, map_sub, sub_eq_zero, ← a.r_double (hereK q k • x) t ht]
  congr 1
  rw [double, double, ← smul_comm (hereK q k) (loc q t), ← mul_smul, ← mul_smul,
      ← inv_smul_eq_iff, ← mul_smul, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
  exact hy _ (by rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
    mul_comm (det k) (det (mirror q t)), inv_mul_cancel])

variable {n : ℕ}

lemma r_inertia (hx : Stable q (flag q n) x) {t} (ht : t ∈ inertia q) :
    a.r (loc q t • x) = a.r x := by
  rw [← a.r_double x t ht, double, smul_comm, mirror, hx _ (diagA_mem_flag ..)]

lemma r_f (hx : Stable q (flag q n) x) :
    a.r (loc q (frob q) • x) = q.val • a.r (arm q • x) := by
  rw [← a.r_inertia (hx.smul _) a.isFr, ← mul_smul, ← map_mul, inv_mul_cancel_right,
      ← a.r_fr, ← smul_comm (arm q), inv_smul_smul]

lemma r_up (hx : Stable q (flag q n) x) :
    a.r (Up q x) = a.r (loc q (frob q) • x) := by
  rw [Up_eq, map_sum, a.r_f hx, arm]
  simp only [Hecke.alpha, map_mul, mul_smul, a.r_upper, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

lemma r_beta (hx : Sph q x) :
    a.r (hereG q (Hecke.beta q) • x) =
    q.val • a.r (Zq q • (loc q (frob q))⁻¹ • x) := by
  have mul : arm q * hereG q (Hecke.beta q) = Zq q := by
    rw [arm, ← map_mul, Zq]
    congr 1
    apply GL2.ext <;> simp [Hecke.beta]
  have z := a.r_f ((hx.stable (flag q 1)).W.smul (loc q (frob q))⁻¹)
  rwa [smul_inv_smul, hx.W_one, ← smul_comm (hereG q _), ← mul_smul, mul] at z

omit [DistribMulAction GQ M] [SMulCommClass GA GQ M] in
lemma sph_z (hx : Sph q x) :
    Sph q (Zq q • x) := by
  intro k _
  rw [← mul_smul, (Subgroup.mem_center_iff.mp (Zq_mem_center q)), mul_smul, hx.eq]

lemma es (hx : Sph q x) :
    a.b • (Hec q x -
      (loc q (frob q) • x + q.val • Zq q • (loc q (frob q))⁻¹ • x)) = 0 := by
  apply a.lift_sph (hx.hec.sub ((hx.smul _).add ((sph_z (hx.smul _)).smul _)))
  rw [map_sub, map_add, Hec_eq, map_add, a.r_up (hx.stable (flag q 1)),
      a.r_beta hx, map_nsmul, sub_self]

lemma d_inertia (hx : Stable q (flag q n) x) (hj : x ∈ a.J)
    {t} (ht : t ∈ inertia q) :
    a.d (loc q t • x) = a.d x := by
  rw [← a.d_double x hj t ht, double, smul_comm, mirror, hx _ (diagA_mem_flag ..)]

lemma d_f (hx : Stable q (flag q n) x) (hj : x ∈ a.J) :
    a.d (loc q (frob q) • x) = -(q.val • a.d (Wq q 1 • x)) := by
  have z : arm q • x = hereG q turn • Wq q 1 • x := by
    rw [← mul_smul, Wq, ← map_mul, Hecke.w, pow_one, mul_inv_cancel_left, arm]
  have e : a.d (loc q a.φ • x) = q.val • a.d (arm q • x) := by
    rw [← a.d_fr _ (a.j_shift hj _), ← smul_comm (arm q), inv_smul_smul]
  rw [← a.d_inertia (hx.smul _) (a.j_loc hj _) a.isFr, ← mul_smul, ← map_mul,
      inv_mul_cancel_right, e, z, a.d_turn _ (a.j_shift hj _), smul_neg]
end Model
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Backwash -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

lemma wild_mirror {q : Primes} {t} (ht : t ∈ wild q) :
    mirror q t ∈ ball q 1 := by
  simp [mem_ball_entries, mirror]
  rw [← map_one (residue q 1), residue_eq_iff, pow_one, ← toZMod_eq_zero, map_sub,
      ← cycl₁_val, cycl₁_wild q ht, map_one, Units.val_one, sub_self]

namespace Model

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}

variable [SMulCommClass GA GQ M]
variable {t : GLoc q}



lemma spill_k (ht : t ∈ North.wild q) (hx : Stable q (ball q 1) x) (k) :
    hereK q k • spill q t x = double q t (hereK q k • x) - hereK q k • x := by
  rw [spill, double, smul_sub, smul_comm, smul_comm (hereK q (mirror q t)),
      stable_k hx k _ (wild_mirror ht)]

lemma spill_mem (ht : t ∈ North.wild q) (hx : Stable q (ball q 1) x) :
    spill q t x ∈ a.J := by
  refine a.r_detect _ (a.wild t ht _ hx) ?_
  intro k
  rw [spill_k ht hx, map_sub, a.r_double _ t (wild_le_inertia q ht), sub_self]

lemma spill_j (ht : t ∈ North.wild q) (hx : Stable q (ball q 1) x)
    (hj : x ∈ a.J) :
    spill q t x = 0 := by
  refine a.d_detect _ (a.spill_mem ht hx) ?_
  intro k
  rw [spill_k ht hx, map_sub, a.d_double _ (a.j_shift hj _) t (wild_le_inertia q ht), sub_self]

include a in
lemma wild_bound (ht : t ∈ North.wild q) (hx : Stable q (ball q 1) x) :
    spill q t (spill q t x) = 0 :=
  a.spill_j ht ((hx.smul _).sub hx) (a.spill_mem ht hx)
end Model
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Surge -/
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



namespace Shelf

variable (s : Sound W)
include h s

lemma spherical (hx : Stable q det.ker x) :
    b • x ∈ field C :=
  h.anchor.read s fun _ hg => h.plain _ (s.held_top hg hx)

lemma alt : Alt q (Sect W) ≤ field C := by
  intro x hx
  refine Alt.induction (P := fun x => x ∈ field C) hx ?_
    (field C).zero_mem (fun _ _ => (field C).add_mem) (fun _ => (field C).neg_mem)
  intro u hu d x hi
  refine h.anchor.read s fun g hg => ?_
  have d' (l) : (evG l (g * u * g⁻¹)).det = 1 := by simp [d]
  let a : Link := ⟨g * u * g⁻¹, 1, by rw [dpos_one d', map_one]⟩
  have e : g * u = a.ga * g := (inv_mul_cancel_right _ _).symm
  rw [Sect.sub_apply, Sect.shift_apply, e, s.carry a rfl]
  exact h.differences _ (s.bound hg hi) a rfl (by simp [a, hu]) d'

lemma surge [SMulCommClass GA GQ (Sect W)] (t) (ht : t ∈ North.wild q)
    (hx : Stable q (ball q 1) x) :
    spill q t x ∈ field C := by
  have e : loc q t • x = double q t x := by
    rw [double, smul_comm, hx _ (wild_mirror ht)]
  refine h.anchor.read s fun g hg => ?_
  rw [spill, Sect.sub_apply, e, s.at_double hg _ t (wild_le_inertia q ht)]
  exact h.wild _ (s.held hg hx) t ht

lemma band :
    ∃ k : Kq q, orderOf (GL2.map PadicInt.toZMod k) = q.val ^ 2 - 1 ∧
      ∀ x : Sect W, Stable q (ball q 1) x →
        echoTame q k (q.val + 1) x ∈ field C := by
  obtain ⟨k, e, ord, see⟩ := h.torus
  refine ⟨k, ord, fun x hx => h.anchor.read s fun g hg => ?_⟩
  rw [s.echo hg x k e]
  exact see _ (s.held hg hx)
end Shelf
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Edge -/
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
variable {R C J : AddSubgroup W} {b : ℕ} {w : W}
variable (h : Shelf q R C b)








variable (q J) in
def moraine : AddSubgroup W where
        carrier := {w | w ∈ J ∧ ∀ D, Channel q J D → D w 1 turn = 0}
        zero_mem' := ⟨J.zero_mem, fun _ hd => hd.zero ..⟩
  /- -/ add_mem' := by
          rintro v w ⟨hv,ev⟩ ⟨hw,ew⟩
          exact ⟨J.add_mem hv hw, fun D hd => by rw [hd.add hv hw, ev D hd, ew D hd, add_zero]⟩
        neg_mem' := by
          rintro w ⟨hw,ew⟩
          exact ⟨J.neg_mem hw, fun D hd => by rw [hd.neg hw, ew D hd, neg_zero]⟩

variable (q J) in
def edge : W →+ (W ⧸ moraine q J) := QuotientAddGroup.mk' _

lemma edge_zero : edge q J w = 0 ↔
    w ∈ J ∧ ∀ D, Channel q J D → D w 1 turn = 0 :=
  QuotientAddGroup.eq_zero_iff _

lemma edge_eq {v} (hv : v ∈ J) (hw : w ∈ J)
    (e : ∀ D, Channel q J D → D v 1 turn = D w 1 turn) :
    edge q J v = edge q J w := by
  rw [← sub_eq_zero, ← map_sub, edge_zero]
  exact ⟨J.sub_mem hv hw, fun D hd => by rw [hd.sub hv hw, e D hd, sub_self]⟩

lemma Channel.slot_edge (hw : w ∈ J) {D} (hd : Channel q J D) (x hx) :
    D (slot q x hx • w) 1 turn = D w (x⁻¹ * 1) (x⁻¹ * turn) :=
  hd.move w hw _ _ rfl 1 (inertia q).one_mem (by simp) _ _

namespace Anchored

variable (a : Anchored q J)
include a

lemma edge_turn (hw : w ∈ J) :
    edge q J (slot q turn (by simp) • w) = -edge q J w := by
  rw [← map_neg]
  refine edge_eq (a.slot_mem hw ..) (J.neg_mem hw) fun D hd => ?_
  rw [hd.neg hw, hd.slot_edge hw, hd.reverse hw]

lemma edge_split (hw : w ∈ J) (x y) (e : x*y = 1) :
    edge q J (slot q (upper x) (by simp) • w) +
    edge q J (slot q (lower y) (by simp) • w) = edge q J w := by
  rw [← map_add]
  refine edge_eq (J.add_mem (a.slot_mem hw ..) (a.slot_mem hw ..)) hw fun D hd => ?_
  rw [hd.add (a.slot_mem hw ..) (a.slot_mem hw ..),
      hd.slot_edge hw, hd.slot_edge hw, hd.subdivide hw _ _ e]

lemma edge_bow (hw : w ∈ J) (t ht) :
    edge q J (bow q t ht • w) = edge q J w := by
  refine edge_eq (a.bow_mem hw ..) hw fun D hd => ?_
  rw [hd.move w hw _ (kin q (mirror q t)) rfl t ht rfl,
      mirror, kin_diagA, ← map_inv, hd.diagonal hw]

lemma edge_skid (hw : w ∈ J) :
    edge q J (skid q • w) = q.val • edge q J w := by
  rw [← map_nsmul]
  refine edge_eq (a.skid_mem hw) (J.nsmul_mem hw _) fun D hd => ?_
  rw [hd.slide w hw, hd.diagonal hw, hd.nsmul hw]

lemma edge_held (hw : w ∈ J) (held : Held q ⊤ w) : edge q J w = 0 := by
  have u : slot q (upper 1) (by simp) = tab q (upper 1) (by simp) :=
    Duo.ext (by simp [← hereG_kin]) rfl
  have l : slot q (lower 1) (by simp) = tab q (lower 1) (by simp) :=
    Duo.ext (by simp [← hereG_kin]) rfl
  have e := a.edge_split hw 1 1 (one_mul _)
  rw [u, l, held.top, held.top] at e
  exact add_eq_left.mp e

end Anchored

namespace Shelf

include h

lemma edge_detect (hw : w ∈ ice q R C)
    (e : ∀ k hk, edge q (ice q R C) (tab q k hk • w) = 0) : w = 0 := by
  by_contra hw0
  obtain ⟨D, hd, x, y, nz⟩ := h.graph w hw hw0
  refine nz (hd.detect hw ?_ x y)
  intro k hk
  have z := (edge_zero.mp (e k hk)).2 D hd
  rw [tab, hd.slot_edge hw] at z
  exact z

lemma separates (held : Held q ⊤ w) (hc : w ∈ C) (hr : w ∈ R) :
    w = 0 := by
  have hw : w ∈ ice q R C := ⟨hc, held.invisible_of hr⟩
  refine h.edge_detect hw ?_
  intro k hk
  rw [held.top]
  exact h.ice_anchor.edge_held hw held
end Shelf
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Spring -/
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










variable (q R C b) in
structure LowPoint (v y : W) : Prop where
  cartier : y ∈ C
  held : Held q ⊤ y
  residue : y - b • v ∈ R

section
omit [DistribMulAction QG W] [DistribMulAction GQ (Sect W)]
variable {v v' y y' : W}

lemma LowPoint.add (p : LowPoint q R C b v y) (p' : LowPoint q R C b v' y') :
    LowPoint q R C b (v+v') (y+y') where
  cartier := C.add_mem p.cartier p'.cartier
  held _ _ _ := by rw [smul_add, p.held.top, p'.held.top]
  residue := by
    rw [smul_add, add_sub_add_comm]
    exact R.add_mem p.residue p'.residue

variable (q R C b) in
def lowerPoint (v : W) : W :=
  Classical.epsilon (LowPoint q R C b v)

include h

lemma LowPoint.unique (p : LowPoint q R C b v y) (p' : LowPoint q R C b v y') :
    y = y' := by
  refine sub_eq_zero.mp (h.separates (p.held.sub p'.held) (C.sub_mem p.cartier p'.cartier) ?_)
  simpa using R.sub_mem p.residue p'.residue

lemma LowPoint.move (p : LowPoint q R C b v y)
    {a : Link} (ha : a.base = 1) (hi : evG q a.ga ∈ integral q)
    (ht : (evG q a.ga).c = 0) :
    LowPoint q R C b (a • v) (a • y) where
  cartier := h.anchor.plain p.cartier ha
  held := p.held.move hi
  residue := by
    rw [smul_comm, ← smul_sub]
    exact h.residue a 1 (by simp [ha]) ht _ p.residue

lemma Shelf.lowerPoint_ok (hc : v ∈ C) (hv : Held q (flag q 1) v) :
    LowPoint q R C b v (lowerPoint q R C b v) := by
  obtain ⟨z, hz⟩ := h.lift v hc hv
  exact Classical.epsilon_spec ⟨z, hz.1, hz.2.1, hz.2.2⟩

end

variable (s : Sound W)
include h s

namespace Shelf

lemma low_away (hx : Shallow q x) (hg : evG q g = 1) :
    LowPoint q R C b (x g) (lowerPoint q R C b (x g)) :=
  h.lowerPoint_ok (h.alt s hx.alt g) (s.held hg hx.fixed)

lemma low_compat (hx : Shallow q x)
    (γ : QG) (g : GA) (k : Kq q) (hg : evG q g = 1)
    (e : qrat q γ * kin q k = 1) :
    lowerPoint q R C b (x (irat γ * g * hereK q k)) =
      γ • lowerPoint q R C b (x g) := by
  
  
  let d := diagA k.det
  let l := k * d⁻¹
  have hl : l.det = 1 := by simp [l, d]
  let r : Link := ⟨irat γ, 1, by simp⟩
  let a := r * tab q l hl
  have ha : a.base = 1 := by simp [a, r]
  have ev : evG q a.ga = kin q d⁻¹ := by
    simp [a, r, l, ← mul_assoc, e]
  have p := h.low_away s hx hg
  have z : x (irat γ * g * hereK q k) = a • x g := by
    have c : Commute g (hereK q l) :=
      commute_hereG _ (by rw [hg]; exact Commute.one_left _)
    have m : irat γ * g * hereK q k = a.ga * g * hereK q d := by
      change _ = irat γ * hereK q l * g * hereK q d
      rw [mul_assoc (irat γ) (hereK q l), ← c.eq, ← mul_assoc (irat γ),
          mul_assoc (_ * g), ← map_mul]
      simp [l]
    rw [m, ← Sect.shift_apply, hx.fixed d (diagA_mem_flag ..), s.carry _ ha]
  refine (h.low_away s hx (g := irat γ * g * hereK q k) (by simp [hg, e])).unique h ?_
  have y : γ • lowerPoint q R C b (x g) = a • lowerPoint q R C b (x g) := by
    unfold a
    rw [mul_smul, p.held.top, s.rat r γ rfl rfl]
  rw [z, y]
  refine p.move h ha ⟨_, ev.symm⟩ ?_
  rw [ev]
  unfold d
  rw [← map_inv, kin_diagA, diagA_c]

lemma spring_exists (hx : Shallow q x) :
    ∃ y : Sect W, Sph q y ∧
      ∀ g, evG q g = 1 → LowPoint q R C b (x g) (y g) := by
  let v g := lowerPoint q R C b (x g)
  obtain ⟨y, sph, val⟩ := extend_sph (dense_qrat q) v
    (x.smooth.mono fun _ e _ g _ => congrArg (lowerPoint q R C b) (e g))
    (h.low_compat s hx)
  exact ⟨y, sph, fun g hg => (val g hg).symm ▸ h.low_away s hx hg⟩


lemma spring [SMulCommClass GA GQ (Sect W)] :
    ∃ f : Sect W → Sect W, Runoff q f ∧
      ∀ x, Shallow q x → ∀ g, evG q g = 1 → f x g - b • x g ∈ R := by
  let f (x : Sect W) := Classical.epsilon (fun y : Sect W => Sph q y ∧
    ∀ g, evG q g = 1 → LowPoint q R C b (x g) (y g))
  have pt {x : Sect W} (hx : Shallow q x) :
      Sph q (f x) ∧ ∀ g, evG q g = 1 → LowPoint q R C b (x g) (f x g) :=
    Classical.epsilon_spec (h.spring_exists s hx)
  have away {u x} (e : evG q u = 1) (hx : Shallow q x) :
      f (u • x) = u • f x :=
    ext_away (dense_qrat q) fun g hg =>
      ((pt (hx.away e)).2 g hg).unique h ((pt hx).2 (g*u) (by simp [hg, e]))
  refine ⟨f, ⟨?_, away, fun hx => (pt hx).1, ?_⟩,
    fun _ hx g hg => ((pt hx).2 g hg).residue⟩
  · intro x y hx hy
    exact ext_away (dense_qrat q) fun g hg =>
      ((pt (hx.add hy)).2 g hg).unique h (((pt hx).2 g hg).add ((pt hy).2 g hg))
  · intro x hx hc
    exact s.centered (q:=q) fun z hz e => by rw [← away e hx, hc z hz]
end Shelf
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Needle -/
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





namespace Shelf

section
omit [DistribMulAction Link W] [DistribMulAction GQ (Sect W)]

variable (q R) in

def needle : Sect W →+ ({g // evG q g = 1} → W ⧸ R) where
  toFun x g := QuotientAddGroup.mk' R (x g.val)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma needle_zero : needle q R x = 0 ↔ ∀ g, evG q g = 1 → x g ∈ R := by
  rw [funext_iff, Subtype.forall]
  exact forall₂_congr fun g _ => QuotientAddGroup.eq_zero_iff (x g)

lemma needle_eq {y} (e : ∀ g, evG q g = 1 → x g - y g ∈ R) :
    needle q R x = needle q R y := by
  rw [← sub_eq_zero, ← map_sub]
  exact needle_zero.mpr e

end

variable (s : Sound W)
include h s

lemma r_detect (hx : x ∈ field C)
    (e : ∀ k, needle q R (hereK q k • x) = 0) :
    x ∈ field (ice q R C) := by
  refine h.ice_anchor.read s fun g hg => ⟨hx g, mem_invisible.mpr ?_⟩
  intro k _
  rw [← s.at_tab hg]
  exact needle_zero.mp (e k) g hg

variable (q R C) in
abbrev chips := needle q (moraine q (ice q R C))

lemma d_detect (hx : x ∈ field (ice q R C))
    (e : ∀ k, chips q R C (hereK q k • x) = 0) :
    x = 0 := by
  refine zero_away (dense_qrat q) _ fun g hg => h.edge_detect (hx g) ?_
  intro k _
  rw [← s.at_tab hg]
  exact congrFun (e k) ⟨g,hg⟩

omit s h [DistribMulAction GQ (Sect W)] in
lemma chips_at (x : Sect W) (g) :
    chips q R C x g = edge q (ice q R C) (x g.val) := rfl

lemma d_turn (hx : x ∈ field (ice q R C)) :
    chips q R C (hereG q turn • x) = -chips q R C x := by
  funext g
  rw [Pi.neg_apply, chips_at, chips_at, s.at_slot g.2 _ turn (by simp)]
  exact h.ice_anchor.edge_turn (hx g.val)

lemma d_manin (hx : x ∈ field (ice q R C)) (z w) (e : z*w = 1) :
    chips q R C (hereG q (upper z) • x) + chips q R C (hereG q (lower w) • x) =
    chips q R C x := by
  funext g
  rw [Pi.add_apply, chips_at, chips_at, chips_at,
      s.at_slot g.2 _ (upper z) (by simp), s.at_slot g.2 _ (lower w) (by simp)]
  exact h.ice_anchor.edge_split (hx g.val) z w e

variable [SMulCommClass GA GQ (Sect W)]


lemma model : Nonempty (Model q (Sect W)) := by
  obtain ⟨f, hf, low⟩ := h.spring s
  obtain ⟨k, ord, torus⟩ := h.band s
  refine ⟨{
    b := b
    pos := h.pos
    φ := glide q
    isFr := glide_adjust q
    C := field C
    J := field (ice q R C)
    R := {g // evG q g = 1} → W ⧸ R
    D := {g // evG q g = 1} → W ⧸ moraine q (ice q R C)
    r := needle q R
    d := chips q R C
    r_detect _ := h.r_detect s
    r_upper := ?_
    r_double := ?_
    r_fr := ?_
    j_shift hx := field_shift hx
    j_loc hx := h.ice_anchor.gal s hx
    d_detect _ := h.d_detect s
    d_turn _ := h.d_turn s
    d_manin _ := h.d_manin s
    d_double := ?_
    d_fr := ?_
    spherical _ := h.spherical s
    differences := h.alt s
    wild t ht _ := h.surge s t ht
    band := k
    band_order := ord
    torus := torus
    lower := f
    runoff := hf
    match_lower := ?_
  }⟩
  · intro x z
    refine needle_eq fun _ hg => ?_
    rw [s.at_slot hg _ (upper z) (by simp)]
    exact h.r_upper _ z
  · intro x t ht
    refine needle_eq fun _ hg => ?_
    rw [s.at_double hg x t ht]
    exact h.r_inertia _ t ht
  · intro x
    rw [← map_nsmul]
    refine needle_eq fun _ hg => ?_
    rw [s.at_skid hg]
    exact h.r_froben _
  · intro x hx t ht
    funext g
    rw [chips_at, chips_at, s.at_double g.2 x t ht]
    exact h.ice_anchor.edge_bow (hx g.val) t ht
  · intro x hx
    funext g
    rw [Pi.smul_apply, chips_at, chips_at, s.at_skid g.2]
    exact h.ice_anchor.edge_skid (hx g.val)
  · intro x hx
    rw [← map_nsmul]
    exact needle_eq (low x hx)
end Shelf
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Charts -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology









variable {q : Primes} {A : Type*}

def AtFlag (n : ℕ) (F : Gq q → A) : Prop :=
  ∀ (g) (k : Kq q), k ∈ flag q n → F (g * kin q k) = F g

def Balanced (F : Gq q → A) : Prop :=
  ∀ (z : ℤ_[q]ˣ) (g), F (kin q (diagA z) * g) = F g


def NFixed (F : Gq q → A) : Prop :=
  ∀ x g, F (upper x * g) = F g

variable {n : ℕ} {F : Gq q → A}

lemma AtFlag.base (h : AtFlag n F) {k} (hk : k ∈ flag q n) :
    F (kin q k) = F 1 := by simpa using h 1 k hk

lemma AtFlag.lines (h : AtFlag n F) {k k' : Kq q}
    (e : Agree (kin q k) (kin q k')) :
    F (kin q k') = F (kin q k) := by
  simpa using h (kin q k) _ (agree_flag e n)

lemma AtFlag.chart (h : AtFlag n F) (k : Kq q) :
    ∃ t : ℤ_[q], F (kin q k) = F (kin q (lower t)) ∨
      F (kin q k) = F (turn * kin q (lower t)) := by
  obtain ⟨k', e, t, r⟩ := kin_chart (kin q k)
  refine ⟨t, ?_⟩
  rw [h.lines e]
  rcases r with rfl|rfl
  · exact Or.inl rfl
  · right
    rw [map_mul, kin_turn]

lemma AtFlag.low (h : AtFlag n F) (t : ℤ_[q]) (ht : (q.val : ℤ_[q]) ^ n ∣ t) :
    F (kin q (lower t)) = F 1 :=
  h.base (by rwa [mem_flag, lower_c, residue_eq_zero_iff])

lemma Balanced.unit (h : Balanced F) (hf : AtFlag n F) (t : ℤ_[q]) (z : ℤ_[q]ˣ) :
    F (kin q (lower (t * z))) = F (kin q (lower t)) := by
  have c : diagA z * lower (t * z) = lower t * diagA z := by apply GL2.ext <;> simp
  rw [← h z, ← map_mul, c, map_mul]
  exact hf _ _ (diagA_mem_flag ..)

lemma NFixed.w (h : NFixed F) (x : ℚ_[q]) :
    F (turn * lower x) = F turn := by
  have c : turn * lower x = upper (-x) * turn := by apply GL2.ext <;> simp
  rw [c]
  exact h _ _

lemma NFixed.base (h : NFixed F) (x : ℚ_[q]) : F (upper x) = F 1 := by simpa using h x 1


lemma NFixed.iw (h : NFixed F) (hf : AtFlag 1 F) (k : Kq q) :
    F (kin q k) = F 1 ∨ F (kin q k) = F turn := by
  by_cases hu : IsUnit k.c
  · right
    obtain ⟨t, ht⟩ := hu.exists_right_inv
    let k' := upper (-(k.a * t)) * k
    have e : Agree (kin q turn) (kin q k') := by
      rw [agree_kin]
      have z : k'.a = 0 := by dsimp [k']; simp; linear_combination -k.a * ht
      rw [mul_c, z, inv_d, turn_a]
      simp
    simpa only [k', map_mul, kin_upper, h _ _, kin_turn] using hf.lines e
  · left
    exact hf.base (by rw [mem_flag, residue_eq_zero_iff, pow_one]; exact (padic_not_isUnit ..).mp hu)

variable [AddCommGroup A]


structure Arc (F : Gq q → A) : Prop where
  skew (g) : F (turn * g) = - F g
  split (x y : ℚ_[q]) (h : x * y = 1) (g) :
    F (upper x * g) + F (lower y * g) = F g

lemma Arc.base (h : Arc F) {x y} (e : x * y = 1) :
    F (upper x) + F (lower y) = F 1 := by simpa using h.split _ _ e 1


lemma Arc.iw (h : Arc F) (hf : AtFlag 1 F) (e : F 1 = 0) (k : Kq q) :
    F (kin q k) = 0 := by
  obtain ⟨t, ht⟩ := hf.chart k
  have low : F (kin q (lower t)) = 0 := by
    by_cases hu : IsUnit t
    · obtain ⟨s, hs⟩ := hu.exists_left_inv
      have he : (s : ℚ_[q]) * t = 1 := by rw [← PadicInt.coe_mul, hs]; simp
      have eq := h.base he
      rw [← kin_upper, hf.base (upper_mem_flag ..), ← kin_lower] at eq
      exact add_eq_left.mp eq
    · rw [hf.low, e]
      rwa [pow_one, ← padic_not_isUnit]
  rcases ht with ht|ht
  · exact ht.trans low
  · rw [ht, h.skew, low, neg_zero]
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.High -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

open Finset

variable {q : Primes} {A : Type*} [AddCommGroup A] {n : ℕ} {F : Gq q → A}


structure Deep (n : ℕ) (F : Gq q → A) : Prop where
  hn : 2 ≤ n
  flag : AtFlag n F
  sym : Balanced F
  top : ∑ i : Fin q.val, F (upper (-(i.val / (q.val : ℚ_[q])))) = 0
  bot (g : Gq q) :
    ∑ i : Fin q.val, F (g * kin q (lower ((q.val : ℤ_[q]) ^ (n-1) * i.val))) = 0

private lemma digit_unit {i : Fin q.val} (h : i ≠ 0) : IsUnit (i.val : ℤ_[q]) := by
  rw [padic_isUnit_natCast]
  exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (fun e => h (Fin.ext e))) i.isLt

private lemma add_unit_mul (a b i : ℤ_[q]) (h : ¬b ∣ a) :
    ∃ z : ℤ_[q]ˣ, a + b * i = a * z := by
  obtain ⟨c, rfl⟩ := (ValuationRing.dvd_total a b).resolve_right h
  have hc : ¬IsUnit c := by
    intro hc
    obtain ⟨d, hd⟩ := hc.exists_right_inv
    exact h ⟨d, by rw [mul_assoc, hd, mul_one]⟩
  have u : IsUnit (1 + c*i) := by
    rw [padic_isUnit, map_add, map_mul, map_one]
    rw [padic_isUnit, not_not] at hc
    simp [hc]
  exact ⟨u.unit, by rw [IsUnit.unit_spec]; ring⟩

private lemma summing {f : Fin q.val → A} (s : ∑ i, f i = 0)
    {x y : A} (a : f 0 = x) (b : ∀ i ≠ 0, f i = y) :
    x + (q.val - 1) • y = 0 := by
  rw [← add_sum_erase _ _ (mem_univ 0), a,
      sum_congr rfl (g := fun _ => y) (fun i hi => b i (mem_erase.mp hi).1)] at s
  simpa [card_erase_of_mem] using s

namespace Deep

variable (h : Deep n F)
include h

private lemma last :
    F 1 + (q.val - 1) • F (kin q (lower ((q.val : ℤ_[q]) ^ (n-1)))) = 0 := by
  apply summing (h.bot 1) (by simp)
  intro i e
  rw [one_mul]
  exact h.sym.unit h.flag _ (digit_unit e).unit

private lemma rim (t : ℤ_[q]) (ht : ¬ (q.val : ℤ_[q]) ^ (n-1) ∣ t) :
    q.val • F (kin q (lower t)) = 0 := by
  have all (i : Fin q.val) :
      F (kin q (lower t) * kin q (lower ((q.val : ℤ_[q]) ^ (n-1) * i.val))) =
      F (kin q (lower t)) := by
    obtain ⟨z, zt⟩ := add_unit_mul _ _ i.val ht
    rw [← map_mul, ← lower_add, zt]
    exact h.sym.unit h.flag _ z
  have hb := h.bot (kin q (lower t))
  simpa only [all, sum_const, card_univ, Fintype.card_fin] using hb

private lemma rim_or (t : ℤ_[q]) (ht : ¬(q.val : ℤ_[q]) ^ n ∣ t) :
    q.val • F (kin q (lower t)) = 0 ∨
    F 1 + (q.val - 1) • F (kin q (lower t)) = 0 := by
  by_cases hr : (q.val : ℤ_[q]) ^ (n-1) ∣ t
  · obtain ⟨u, rfl⟩ := hr
    have hu : IsUnit u := by
      by_contra hh
      rw [padic_not_isUnit] at hh
      apply ht
      simpa only [← pow_succ, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) h.hn)] using
        (mul_dvd_mul_left ((q.val : ℤ_[q]) ^ (n-1)) hh)
    right
    rw [← hu.unit_spec, h.sym.unit h.flag _ hu.unit]
    exact h.last
  · left
    exact h.rim t hr

private lemma top_arc (ha : Arc F) :
    q.val • F 1 = (q.val - 1) • F (kin q (lower (q.val : ℤ_[q]))) := by
  let y := F (kin q (lower (q.val : ℤ_[q])))
  have s : F 1 + (q.val - 1) • (F 1 - y) = 0 := by
    apply summing h.top (by simp)
    intro i e
    let z := (digit_unit e).unit
    let d := -z⁻¹
    rw [eq_sub_iff_add_eq]
    unfold y
    rw [← h.sym.unit h.flag _ d, kin_lower]
    apply ha.base
    have nz : (q.val : ℚ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
    simp only [d, Units.val_neg, PadicInt.coe_mul, PadicInt.coe_neg, PadicInt.coe_natCast]
    rw [mul_neg, neg_mul_neg, ← mul_assoc, div_mul_cancel₀ _ nz]
    have e1 : (i.val : ℤ_[q]) * (↑z⁻¹ : ℤ_[q]) = 1 := z.mul_inv
    simpa using congrArg (fun t : ℤ_[q] => (t : ℚ_[q])) e1
  rwa [smul_sub, ← add_sub_assoc, add_comm (F 1), ← succ_nsmul, Nat.sub_add_cancel q.property.pos,
    sub_eq_zero] at s

private lemma base_arc (ha : Arc F) :
    q.val ^ 2 • F 1 = 0 ∨ (q.val + 1) • F 1 = 0 := by
  have hz : (q.val : ℤ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
  have notdvd : ¬ (q.val : ℤ_[q]) ^ n ∣ (q.val : ℤ_[q]) := by
    intro d
    obtain ⟨x, hx⟩ := (pow_dvd_pow _ h.hn).trans d
    have e : (q.val : ℤ_[q]) * x = 1 := mul_left_cancel₀ hz (by rw [mul_one, ← mul_assoc, ← sq, ← hx])
    exact (padic_not_isUnit ..).mpr dvd_rfl (isUnit_iff_exists_inv.mpr ⟨_, e⟩)
  rcases h.rim_or _ notdvd with hz|hz
  · left
    rw [pow_two, mul_smul, h.top_arc ha, smul_comm, hz, smul_zero]
  · right
    rw [succ_nsmul, add_comm, h.top_arc ha, hz]

private lemma base_n (hf : NFixed F) : q.val • F 1 = 0 := by simpa [hf.base] using h.top

private lemma turn_n (hf : NFixed F) : q.val • F turn = 0 := by
  simpa [hf.w] using h.bot turn

end Deep


lemma annihilate {a b : ℕ} (d : a ∣ b) {x : A} (h : a • x = 0) :
    b • x = 0 := by obtain ⟨_, rfl⟩ := d; rw [mul_comm, mul_smul, h, smul_zero]

def slip (q : Primes) := (q.val ^ 2 * (q.val + 1)) * (q.val - 1)

lemma slip_pos (q : Primes) : 0 < slip q := by
  have := q.property.two_le
  unfold slip
  exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) (by omega)


lemma Deep.slip_zero (h : Deep n F) (hr : NFixed F ∨ Arc F) (k : Kq q) :
    slip q • F (kin q k) = 0 := by
  let b := q.val ^ 2 * (q.val + 1)
  have hb : q.val ∣ b := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have hs : b ∣ slip q := dvd_mul_right _ _
  have hq := hb.trans hs
  have hb0 : b • F 1 = 0 := by
    rcases hr with hi|hi
    · exact annihilate hb (h.base_n hi)
    · rcases h.base_arc hi with ha|ha
      · exact annihilate (dvd_mul_right _ _) ha
      · exact annihilate (dvd_mul_left _ _) ha
  obtain ⟨t, ht⟩ := h.flag.chart k
  have low : slip q • F (kin q (lower t)) = 0 := by
    by_cases hd : (q.val : ℤ_[q]) ^ n ∣ t
    · rw [h.flag.low t hd]
      exact annihilate hs hb0
    rcases h.rim_or _ hd with e|e
    · exact annihilate hq e
    · have e' : b • (F 1 + (q.val - 1) • F (kin q (lower t))) = 0 := by rw [e, smul_zero]
      rwa [smul_add, hb0, zero_add, ← mul_smul] at e'
  rcases ht with e|e
  · rwa [e]
  rw [e]
  rcases hr with hi|hi
  · rw [kin_lower, hi.w]
    exact annihilate hq (h.turn_n hi)
  · rw [hi.skew, smul_neg, low, neg_zero]
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Samples -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

variable {q : Primes} {n : ℕ}
variable {M : Type*} [AddCommGroup M] [DistribMulAction GA M] {x : M}



lemma new_top (hx : New q n x) (hn : 2 ≤ n) :
    ∑ i : Fin q.val, hereG q (upper (-(i.val / (q.val : ℚ_[q])))) • x = 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have eq (i : Fin q.val) :
      Hecke.w q (r+2) * upper (-(i.val / (q.val : ℚ_[q]))) =
        kin q (Hecke.lower q (r+1) i) * Hecke.w q (r+2) := by
    have : (q.val : ℚ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
    apply GL2.ext <;> simp [Hecke.lower]
    rw [pow_succ]
    field_simp
  apply MulAction.injective (Wq q (r+2))
  dsimp only
  rw [smul_zero, Finset.smul_sum]
  have hz := hx.right
  rw [Lower_succ_succ] at hz
  refine (Finset.sum_congr rfl ?_).trans hz
  intro i _
  rw [Wq, ← mul_smul, ← map_mul, eq, map_mul, mul_smul, hereG_kin]

variable {A : Type*} [AddCommGroup A]

variable (q) in
def sample (f : M →+ A) (x : M) (g : Gq q) :=
  f (hereG q g • x)

lemma sample_one (f : M →+ A) (x : M) : sample q f x 1 = f x := by simp [sample]

lemma sample_stable (f : M →+ A) {U} (h : Stable q U x) (g) (k : Kq q)
    (hk : k ∈ U) :
    sample q f x (g * kin q k) = sample q f x g := by
  rw [sample, map_mul, mul_smul, hereG_kin, h _ hk]; rfl

lemma sample_flag (f : M →+ A) (h : Stable q (flag q n) x) :
    AtFlag n (sample q f x) := sample_stable f h

variable {f : M →+ A}

lemma sample_deep (hx : New q n x) (hn : 2 ≤ n)
    (sym : Balanced (sample q f x)) :
    Deep n (sample q f x) where
  hn := hn
  flag := sample_flag f hx.stable
  sym := sym
  top := by unfold sample; rw [← map_sum, new_top hx hn, map_zero]
  bot g := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hz := hx.left
    rw [Lower_succ_succ] at hz
    unfold sample
    simp only [map_mul, hereG_kin, mul_smul]
    simp_rw [mul_comm ((q.val : ℤ_[q]) ^ _)]
    rw [← map_sum, ← Finset.smul_sum]
    change f (hereG q g • ∑ i, hereK q (Hecke.lower q (r+1) i) • x) = 0
    rw [hz, smul_zero, map_zero]

lemma sample_iw_vanish (hx : New q 1 x) (z : f x = 0)
    (h : NFixed (sample q f x)) (k : Kq q) :
    q.val • sample q f x (kin q k) = 0 := by
  rcases h.iw (sample_flag f hx.stable) k with e|e
  · rw [e, sample_one, z, smul_zero]
  rw [e]
  have sum : ∑ i, sample q f x (kin q (Hecke.neighbor q i)) = 0 := by
    simp only [sample, hereG_kin, ← map_sum, ← Lower_one, hx.left, map_zero]
  rw [Fintype.sum_option] at sum
  simpa only [Hecke.neighbor, map_one, map_mul, kin_upper, kin_turn, h _ _, sample_one,
    z, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using sum
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Canyons -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}





lemma r_fixed (x : M) : NFixed (sample q a.r x) := by
  intro z g
  rw [sample, map_mul, mul_smul, a.r_upper]; rfl

lemma arc (hx : x ∈ a.J) : Arc (sample q a.d x) where
  skew g := by simp only [sample, map_mul, mul_smul, a.d_turn _ (a.j_shift hx _)]
  split z w e g := by
    simp only [sample, map_mul, mul_smul]
    exact a.d_manin _ (a.j_shift hx _) z w e

lemma modal {m : ℕ} (hx : x ∈ a.C)
    (e : ∀ k, m • sample q a.r x (kin q k) = 0) :
    m • x ∈ a.J := by
  refine a.r_detect _ (a.C.nsmul_mem hx _) ?_
  intro k
  rw [smul_comm, map_nsmul, ← hereG_kin]
  exact e k

lemma null {m : ℕ} (hx : x ∈ a.J)
    (e : ∀ k, m • sample q a.d x (kin q k) = 0) :
    m • x = 0 := by
  refine a.d_detect _ (a.J.nsmul_mem hx _) ?_
  intro k
  rw [smul_comm, map_nsmul, ← hereG_kin]
  exact e k

variable [SMulCommClass GA GQ M]

lemma r_balanced (hx : Inert q x) : Balanced (sample q a.r x) := by
  intro z g
  obtain ⟨t, ht, rfl⟩ := cycl_onto_inertia q z
  unfold sample
  rw [map_mul, hereG_kin, mul_smul, ← a.r_double (hereG q g • x) t ht,
      double, hx.shift _ _ ht, mirror]

lemma d_balanced (hx : Inert q x) (hj : x ∈ a.J) : Balanced (sample q a.d x) := by
  intro z g
  obtain ⟨t, ht, rfl⟩ := cycl_onto_inertia q z
  unfold sample
  rw [map_mul, hereG_kin, mul_smul, ← a.d_double _ (a.j_shift hj _) t ht,
      double, hx.shift _ _ ht, mirror]

include a in
lemma high {n : ℕ} (hn : 2 ≤ n) (hx : x ∈ Alt q M) (h : New q n x) :
    slip q ^ 2 • x = 0 := by
  have hj := a.modal (a.differences hx)
    ((sample_deep h hn (a.r_balanced (Alt.inert hx))).slip_zero (Or.inl (a.r_fixed x)))
  have bd := a.d_balanced (Alt.inert ((Alt q M).nsmul_mem hx _)) hj
  rw [sq, mul_smul]
  exact a.null hj ((sample_deep (h.smul _) hn bd).slip_zero (Or.inr (a.arc hj)))
end Model
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Islands -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}



lemma detect_iw (hx : Stable q (flag q 1) x) (hj : x ∈ a.J) (e : a.d x = 0) : x = 0 := by
  apply a.d_detect x hj
  intro k
  rw [← hereG_kin]
  exact (a.arc hj).iw (sample_flag _ hx) (by rw [sample_one, e]) k

variable [SMulCommClass GA GQ M]

lemma special (h : New q 1 x) (hj : x ∈ a.J) :
    loc q (frob q) • x - q.val • Up q x = 0 := by
  rw [h.up_one, smul_neg, sub_neg_eq_add]
  apply a.detect_iw ((h.stable.smul _).add (h.W.stable.smul _))
    (a.J.add_mem (a.j_loc hj _) (a.J.nsmul_mem (a.j_shift hj _) _))
  rw [map_add, map_nsmul, a.d_f h.stable hj, neg_add_cancel]

lemma special_of_missing (m : ℕ)
    (hx : x ∈ Alt q M) (h : New q 1 x) (e : m • a.r x = 0) :
    (q.val * m) • (loc q (frob q) • x - q.val • Up q x) = 0 := by
  have hj : (q.val * m) • x ∈ a.J := by
    rw [mul_smul]
    exact a.modal (a.C.nsmul_mem (a.differences hx) _)
      (sample_iw_vanish (h.smul _) (by rw [map_nsmul, e]) (a.r_fixed _))
  rw [smul_sub, ← smul_comm (loc q _), smul_comm (q.val * _) q.val, ← Up_smul]
  exact a.special (h.smul _) hj

lemma mazur (hx : x ∈ Alt q M) (h : New q 1 x) (z : a.lower x = 0) :
    (q.val * a.b) • (loc q (frob q) • x - q.val • Up q x) = 0 := by
  apply a.special_of_missing a.b hx h
  rw [← a.match_lower _ ⟨hx, h.stable⟩, z, map_zero]

lemma quadratic (hx : x ∈ Alt q M) (h : New q 1 x) :
    let y := loc q (frob q) • x - Up q x
    (q.val * a.b) • (loc q (frob q) • y - q.val • Up q y) = 0 := by
  dsimp only
  apply a.special_of_missing
  · rw [h.up_one, sub_neg_eq_add]
    exact (Alt q M).add_mem (Alt.localGal hx _) (Alt.shift hx _)
  · rw [h.up_one, sub_neg_eq_add]
    exact (h.smul _).add h.W
  · rw [map_sub, a.r_up h.stable, sub_self, smul_zero]
end Model
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Corner -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology







open Finset

variable {q : Primes} {A : Type*} [AddCommGroup A] {F : Gq q → A}

omit [AddCommGroup A] in
private lemma lift_upper
    (lev : ∀ g k, k ∈ ball q 1 → F (g * kin q k) = F g)
    (k : Kq q) (i : ZMod q) (x : ℤ_[q]) (hx : PadicInt.toZMod x = i) :
    F (upper (i.val : ℚ_[q]) * kin q k) = F (upper (x : ℚ_[q]) * kin q k) := by
  let a := (i.val : ℤ_[q])
  have e : residue q 1 a = residue q 1 x := by
    rw [residue_eq_iff, pow_one, ← toZMod_eq_zero]
    simp [a, hx]
  have e1 : Kq.res q 1 (upper a) = Kq.res q 1 (upper x) := by apply GL2.ext <;> simp [e]
  have e2 : (upper x * k)⁻¹ * (upper a * k) ∈ ball q 1 := by simp [mem_ball, e1]
  have f := lev (kin q (upper x * k)) _ e2
  rw [← map_mul, mul_inv_cancel_left] at f
  simpa only [a, map_mul, kin_upper, PadicInt.coe_natCast] using f


lemma Arc.principal (h : Arc F)
    (lev : ∀ g k, k ∈ ball q 1 → F (g * kin q k) = F g)
    (r : ℕ)
    (e : ∀ k : Kq q, r • (∑ i : ZMod q, F (upper (i.val : ℚ_[q]) * kin q k)) = 0)
    (k : Kq q) :
    (r * (q.val + 1)) • F (kin q k) = 0 := by
  let s := (Equiv.inv (ZMod q)).trans (Equiv.neg _)
  let g := kin q k
  have step (i : ZMod q) :
      F (upper (i.val : ℚ_[q]) * g) -
        F (upper ((s i).val : ℚ_[q]) * kin q (turn * k)) =
      F g + if i = 0 then F g else 0 := by
    rw [map_mul, kin_turn]
    change F _ - F (_ * (turn * g)) = _
    by_cases hi : i = 0
    · subst i
      simp [s, h.skew]
    rw [ite_eq_right hi, add_zero]
    have u : IsUnit (i.val : ℤ_[q]) := by
      rw [padic_isUnit]
      simpa using hi
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have hy' := congrArg PadicInt.toZMod hy
    rw [map_mul, map_one, map_natCast, ZMod.natCast_zmod_val] at hy'
    have hs : PadicInt.toZMod (-y) = s i := by
      simpa [s] using (eq_inv_of_mul_eq_one_right hy')
    change F _ - F (_ * (turn * kin q k)) = _
    rw [← kin_turn (q:=q), ← map_mul, lift_upper lev (turn * k) _ (-y) hs,
        map_mul, kin_turn, PadicInt.coe_neg]
    let z := (y : ℚ_[q])
    have rot : upper (-z) * turn = turn * lower z := by apply GL2.ext <;> simp
    rw [← mul_assoc, rot, mul_assoc, h.skew, sub_neg_eq_add]
    exact h.split _ _ (by unfold z; rw [← PadicInt.coe_natCast, ← PadicInt.coe_mul, hy]; simp) g
  have z := sum_congr (s₁ := univ) rfl (fun i _ => step i)
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, sum_ite_eq', ite_eq_left (mem_univ _),
      ← succ_nsmul, sum_sub_distrib, s.sum_comp
        (fun i => F (upper (i.val : ℚ_[q]) * kin q (turn * k)))] at z
  unfold g at z
  rw [mul_smul, ← z, smul_sub, e, e, sub_self]
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Rifts -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}

open Finset

variable (q) in
def Low (x : M) : Prop :=
  ∀ k, downstream q (hereK q k • x) = 0

variable (q M) in
def low : AddSubgroup M where
        carrier := {x | Low q x}
        zero_mem' := by intro k; simp [downstream, swell, echoTame]
  /- -/ add_mem' := by
          intro x y hx hy k
          convert add_eq_zero_iff_eq_neg.mpr (show downstream q (hereK q k • x) =
            -downstream q (hereK q k • y) by rw [hx k, hy k, neg_zero]) using 1
          simp [downstream, swell, echoTame, sum_add_distrib]
        neg_mem' := by
          intro x hx k
          convert show -(downstream q (hereK q k • x)) = 0 from by rw [hx k, neg_zero] using 1
          simp [downstream, swell, echoTame]

lemma Low.shift (h : Low q x) (k) : Low q (hereK q k • x) := by
  intro g
  rw [← mul_smul, ← map_mul, h]

lemma Low.nsmul (h : Low q x) (n : ℕ) : Low q (n • x) := (low q M).nsmul_mem h n

section
variable [SMulCommClass GA GQ M]

lemma downstream_pow (y : M) (i : ℕ) :
    downstream q (loc q (tau q) ^ i • y) = loc q (tau q) ^ i • downstream q y := by
  let f := loc q (tau q)
  have e : swell q (f ^ i • y) = f ^ i • swell q y := by
    simp only [swell, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  unfold downstream echoTame
  rw [e, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← smul_comm (hereK q _) (_ ^ i), ← mul_smul, ← mul_smul,
      (Commute.pow_pow_self f j i).eq]

lemma Low.pow (h : Low q x) (i : ℕ) : Low q (loc q (tau q) ^ i • x) := by
  intro k
  rw [smul_comm, downstream_pow, h, smul_zero]

lemma Low.echo (h : Low q x) (t) (n) : Low q (echoTame q t n x) :=
  (low q M).sum_mem fun _ _ => (h.pow _).shift _

end

lemma double_echo (n : ℕ) (x : M) :
    echoTame q (mirror q (tau q)) n x = ∑ i ∈ range n, double q (tau q ^ i) x := by
  simp only [echoTame, double, mirror, map_pow]

lemma r_swell (x : M) :
    a.r (swell q x) = q.val • a.r x := by
  simp only [swell, map_sum, ← hereG_kin, kin_upper, a.r_upper, sum_const, card_univ, ZMod.card]

lemma r_downstream (x : M) :
    a.r (downstream q x) = ((q.val ^ 2 - 1) * q.val) • a.r x := by
  simp only [downstream, double_echo, map_sum,
    a.r_double _ _ ((inertia q).pow_mem (tau_mem q) _),
    sum_const, card_range, a.r_swell, mul_smul]

lemma rise (h : Low q x) (hc : x ∈ a.C) :
    ((q.val ^ 2 - 1) * q.val) • x ∈ a.J := by
  refine a.modal hc ?_
  intro k
  rw [sample, hereG_kin, ← a.r_downstream, h, map_zero]

lemma d_downstream (hj : x ∈ a.J) :
    a.d (downstream q x) = (q.val ^ 2 - 1) • a.d (swell q x) := by
  have hy : swell q x ∈ a.J := a.J.sum_mem fun _ _ => a.j_shift hj _
  simp only [downstream, double_echo, map_sum,
    a.d_double _ hy _ ((inertia q).pow_mem (tau_mem q) _),
    sum_const, card_range]

lemma vanish (h : Low q x) (hx : Stable q (ball q 1) x) (hj : x ∈ a.J) :
    ((q.val ^ 2 - 1) * (q.val + 1)) • x = 0 := by
  refine a.null hj ((a.arc hj).principal (sample_stable _ hx) _ ?_)
  intro k
  have e : (q.val ^ 2 - 1) • a.d (swell q (hereK q k • x)) = 0 := by
    rw [← a.d_downstream (a.j_shift hj _), h, map_zero]
  simpa only [sample, map_mul, mul_smul, swell, map_sum, ← hereG_kin, kin_upper,
    PadicInt.coe_natCast] using e

def crack (q : Primes) := ((q.val ^ 2 - 1) * (q.val + 1)) * ((q.val ^ 2 - 1) * q.val)

lemma crack_pos (q : Primes) : 0 < crack q := by
  have : 0 < q.val := q.property.pos
  have m : 0 < q.val ^ 2 - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ q.property.one_lt (by decide))
  exact Nat.mul_pos (Nat.mul_pos m (Nat.succ_pos _)) (Nat.mul_pos m this)

variable [SMulCommClass GA GQ M]

lemma dl (hx : Stable q (ball q 1) x) (h : Low q x) :
    crack q • echoTame q a.band (q.val + 1) x = 0 := by
  rw [crack, mul_smul]
  have hy := h.echo a.band (q.val + 1)
  refine a.vanish (hy.nsmul _) (Stable.smul ?_ _) (a.rise hy (a.torus x hx))
  exact Stable.sum fun _ _ => stable_k (hx.smul _) _
end Model
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Basin -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)

variable [SMulCommClass GA GQ M]

include a in

theorem limits : ∃ b, Case q M b := by
  let b := (q.val * a.b) * (slip q ^ 2 * crack q)
  have qm : q.val * a.b ∣ b := dvd_mul_right _ _
  have m : a.b ∣ b := (dvd_mul_left _ _).trans qm
  have deep : slip q ^ 2 ∣ b := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have tame : crack q ∣ b := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact ⟨b, {
    pos := Nat.mul_pos (Nat.mul_pos q.property.pos a.pos)
      (Nat.mul_pos (pow_pos (slip_pos q) _) (crack_pos q))
    unram _ ht _ hx := annihilate m (a.unram ht hx)
    es _ hx := annihilate m (a.es hx)
    high _ hn _ hx h := annihilate deep (a.high hn hx h)
    quadratic _ hx h := annihilate qm (a.quadratic hx h)
    mazur := ⟨a.lower, a.runoff, fun _ hx h e => annihilate qm (a.mazur hx h e)⟩
    wild _ ht _ hx := a.wild_bound ht hx
    dl := ⟨a.band, a.band_order, fun _ hx h => annihilate tame (a.dl hx h)⟩
  }⟩
end Model
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Coda -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Glacier

variable [Analytic.Globe]

lemma Glacier.sound (p : Primes) : Sound (Analytic.V p) where
  gal := Analytic.sect_action
  rat a γ hg hb w := by
    have h : a = Duo.rat cyclHat γ := Duo.ext hg hb
    rw [h, Analytic.rat_smul]
  center := Analytic.scalar_V


theorem spec [Geometry] : Spec where
  holds p q ne := by
    obtain ⟨_, _, _, h⟩ := Geometry.holds p q ne
    obtain ⟨m⟩ := h.model (Glacier.sound p)
    exact m.limits
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Envelope -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto Analytic North


structure Admissible {p : Primes} (U : Subgroup GQ) (N bottom : ℕ)
    (t : Primes → ℤ_[p]) (s : Sect (V p)) : Prop where
  kill : p.val • s = 0
  centered : Centered s
  fixed : Fixed (Level.full N) s
  galois (σ) : σ ∈ U → σ • s = s
  stage (k : KA) : At N (s (ig k))
  eigen (q : Primes) : bottom < q.val → ¬ q.val ∣ N → Hec q s = t q • s


class Envelope : Prop where
  bound (p : Primes) (U : Subgroup GQ) (hU : IsOpen (U : Set GQ))
      (B : ℕ) (hB : B ≠ 0) (bottom : ℕ) :
    ∃ C : ℕ, ∀ (r : ℕ) (t : Primes → ℤ_[p]) (S : Finset (Sect (V p))),
      (∀ s ∈ S, Admissible U (B*p.val^r) bottom t s) →
      S.card ≤ p.val ^ (C * p.val^r * (r+1)^C)

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Arc -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Manifold
open UpperHalfPlane
open Real (pi)
open Metric

open Matrix
open scoped MatrixGroups

def skew (N : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; -(N:ℤ), 1], by simp [det_fin_two_of]⟩


def circleR (N : ℕ) : ℝ := Real.exp (-(2*pi / N^6))

variable {N : ℕ}
lemma sphere_arc {z : ℂ} (hz : z ∈ sphere 0 (circleR N)) : ‖z‖ = circleR N := by
  simpa [mem_sphere] using hz

variable [NeZero N]

lemma circleR_lt : circleR N < 1 := by
  rw [circleR,Real.exp_lt_one_iff, neg_lt_zero]
  have := level_pos N; have := Real.pi_pos
  positivity

lemma circleR_eq (τ : ℍ) :
    ‖q N τ‖ = circleR N ↔ τ.im = 1/N^5 := by
  rw [q, Function.Periodic.norm_qParam,circleR,Real.exp_injective.eq_iff]
  rw [show -(2*pi / N^6) = -2*pi*(1/N^5)/N by ring]
  rw [div_left_inj₀ (level_pos N).ne', mul_right_inj' (by
    rw [neg_mul]; exact neg_ne_zero.mpr (by positivity))]
  rfl

lemma pre_q {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ < 1) :
    ∃ τ : ℍ, q N τ = z :=
  ⟨⟨_,Function.Periodic.im_invQParam_pos_of_norm_lt_one (level_pos N) hz' hz⟩,
    Function.Periodic.qParam_right_inv (level_pos N).ne' hz⟩

lemma pre_q_circle {z : ℂ} (hz : ‖z‖ = circleR N) :
    ∃ τ : ℍ, q N τ = z ∧ τ.im = 1/N^5 := by
  obtain ⟨τ,rfl⟩ := pre_q (N:=N)
    (norm_ne_zero_iff.mp (hz ▸ (Real.exp_pos _).ne')) (hz ▸ circleR_lt)
  exact ⟨τ,rfl,(circleR_eq τ).mp hz⟩

open ModularGroup in
lemma arc_high {τ : ℍ} (hy : τ.im = 1/N^5) (hx : |τ.re - 1/N| ≤ 1/N^5) :
    (N:ℝ)^3/2 ≤ (skew N • τ).im := by
  have np := level_pos N
  rw [ModularGroup.im_smul_eq_div_normSq,
    le_div_iff₀ (Complex.normSq_pos.mpr (denom_ne_zero _ _))]
  have d : Complex.normSq (denom (skew N) τ) =
      N^2*((τ.re - 1/N)^2 + τ.im^2) := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [skew]
    field_simp; ring
  rw [d,hy]
  calc
    _ ≤ (N:ℝ)^3/2 * (N^2 * ((1/N^5)^2 + (1/N^5)^2)) := by
        rw [← sq_abs (τ.re - _)]
        gcongr
    _ = _ := by field_simp; ring

lemma arc_lift {z : ℂ} (hz : ‖z‖ = circleR N) :
    ∃ ζ : rootsOfUnity (N^6) ℂ, ∃ τ : ℍ, q N τ = (ζ.val:ℂ)*z ∧
      (N:ℝ)^3/2 ≤ (skew N • τ).im := by
  have np := level_pos N
  obtain ⟨t,rfl,hy⟩ := pre_q_circle hz
  let x := (1/N - t.re)*N^5
  let j := ⌊x⌋
  let h := (j:ℝ)/N^5
  let τ : ℍ := h +ᵥ t
  have hx : |τ.re - 1/N| ≤ 1/N^5 := by
    have e : τ.re - 1/N = (j-x)/N^5 := by
      simp [τ,h,x]; field_simp; ring
    rw [e,abs_div,abs_of_pos (pow_pos np _)]
    gcongr
    rw [abs_le]; constructor
    · linarith [Int.lt_floor_add_one x]
    · linarith [Int.floor_le x]
  let ζ := Complex.exp (2 * pi * Complex.I * h / N)
  have he : ζ ^ (N^6) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I j]
    congr 1
    dsimp only [h]
    push_cast
    have : (N:ℂ) ≠ 0 := by exact_mod_cast np.ne'
    field_simp
  refine ⟨rootsOfUnity.mkOfPowEq _ he, τ, ?_, arc_high (by simpa [τ] using hy) hx⟩
  change q N τ = ζ * q N t
  simp only [ζ,τ,q,Function.Periodic.qParam,coe_vadd, Complex.ofReal_natCast]
  rw [mul_add,add_div,Complex.exp_add]

lemma circle_max {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {B : ℝ} (hb : ∀ z, ‖z‖ = circleR N → ‖g z‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ circleR N) : ‖g z‖ ≤ B := by
  have hp : 0 < circleR N := Real.exp_pos _
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U:=closedBall 0 (circleR N)) isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    rw [isClosed_closedBall.closure_eq]
    exact hg.mono (closedBall_subset_ball circleR_lt)
  · rw [frontier_closedBall]
    exact fun z hz => hb z (sphere_arc hz)
    exact hp.ne'
  · exact subset_closure (by simpa using hz)

open Finset

lemma turn_norm {J : ℕ} [NeZero J] (ζ : rootsOfUnity J ℂ) (z : ℂ) :
    ‖(ζ.val:ℂ)*z‖ = ‖z‖ := by
  have : (ζ.val:ℂ)^J = 1 := by rw [← Units.val_pow_eq_pow_val,
    (show ζ.val^J = 1 from ζ.property), Units.val_one]
  rw [norm_mul,Complex.norm_eq_one_of_pow_eq_one this (NeZero.ne _), one_mul]

lemma around {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {B C : ℝ} {J : ℕ} [NeZero J]
    (hb : ∀ z, ‖z‖ = circleR N → ‖g z‖ ≤ Real.exp B)
    (hc : ∀ z, ‖z‖ = circleR N → ∃ ζ : rootsOfUnity J ℂ,
      ‖g ((ζ.val:ℂ)*z)‖ ≤ Real.exp (B-C)) :
    ‖g 0‖ ≤ Real.exp (B-C/J) := by
  classical
  let := Fintype.ofFinite (rootsOfUnity J ℂ)
  have card : Fintype.card (rootsOfUnity J ℂ) = J :=
    (Nat.card_eq_fintype_card.symm.trans (Complex.card_rootsOfUnity J))
  let G (z : ℂ) := ∏ ζ : rootsOfUnity J ℂ, g ((ζ.val:ℂ)*z)
  have h0 : ‖G 0‖ ≤ Real.exp (J*B-C) := by
    refine circle_max (N:=N) ?_ ?_ (by rw [norm_zero]; exact (Real.exp_pos _).le)
    · refine .fun_finsetProd fun i _ => hg.comp (by fun_prop) ?_
      intro z hz; simpa only [mem_ball_zero_iff,turn_norm] using hz
    · intro z hz
      obtain ⟨ζ,hζ⟩ := hc z hz
      unfold G; rw [norm_prod]
      calc
        _ ≤ ∏ i, Real.exp (B-(if i=ζ then C else 0)) := by
          apply prod_le_prod₀ (by intros; positivity)
          intro i _
          split
          · rename_i hi; exact hi ▸ hζ
          · rw [sub_zero]; exact hb _ ((turn_norm ..).trans hz)
        _ = _ := by simp [← Real.exp_sum,sum_sub_distrib,card]
  apply le_of_pow_le_pow_left₀ (NeZero.ne J) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul,mul_sub,mul_div_cancel₀ _ (level_pos J).ne']
  simpa [G,card] using h0


lemma high_q (hn : (10:ℝ) ≤ N) (τ : ℍ) (ht : (N:ℝ)^3/2 ≤ τ.im) :
    ‖q N τ‖ ≤ Real.exp (-(2*N^2)) * circleR N := by
  have np := level_pos N
  rw [q, Function.Periodic.norm_qParam,circleR,← Real.exp_add,Real.exp_le_exp,neg_mul,
    neg_mul,neg_div,← neg_add,neg_le_neg_iff]
  calc
    _ ≤ 2*(N:ℝ)^2 + 1 := by
        have hi : (10:ℝ)^6 ≤ (N:ℝ)^6 := by gcongr
        gcongr
        rw [div_le_one (by positivity)]
        linarith [Real.pi_lt_four]
    _ ≤ 3*N^2 := by nlinarith
    _ = 2*3*(N^3/2)/N := by field_simp
    _ ≤ _ := by gcongr; exact Real.pi_gt_three.le; exact ht


lemma circle_gain (hn : (10:ℝ) ≤ N)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {m : ℕ} {A : ℝ} {f : ℍ → ℂ}
    (he : ∀ τ, f τ = q N τ ^ m * g (q N τ))
    (hi : ∀ τ, f (skew N • τ) = f τ)
    (hb : ∀ τ : ℍ, τ.im = 1/N^5 → ‖f τ‖ ≤ Real.exp A) :
    ‖g 0‖ ≤ Real.exp (A-m/N^4) := by
  let B := A+m*(2*pi/N^6)
  have hp : 0 < circleR N := Real.exp_pos _
  have bg (z) (hz : ‖z‖ = circleR N) : ‖g z‖ ≤ Real.exp B := by
    rw [← mul_le_mul_iff_right₀ (pow_pos hp m)]
    obtain ⟨τ,rfl,ht⟩ := pre_q_circle hz
    have b := hb τ ht
    rw [he,norm_mul,norm_pow,hz] at b
    refine b.trans ?_
    dsimp [circleR,B]
    rw [← Real.exp_nat_mul, ← Real.exp_add,mul_neg, neg_add_eq_sub,
/- -/ add_sub_cancel_right]
  let C := m * (2 * (N:ℝ)^2)
  refine (around (C:=C) (J:=N^6) hg bg ?_).trans ?_
  · intro z hz
    obtain ⟨ζ,τ,e,ht⟩ := arc_lift hz
    have H := high_q hn _ ht
    have H' := circle_max hg bg (H.trans (mul_le_of_le_one_left hp.le (by
      rw [Real.exp_le_one_iff,neg_nonpos]; positivity)))
    have E : ‖f τ‖ = circleR N^m*‖g ((ζ.val:ℂ)*z)‖ := by
      rw [he,e,norm_mul,norm_pow,turn_norm,hz]
    refine ⟨ζ,?_⟩
    rw [← mul_le_mul_iff_right₀ (pow_pos hp m),← E,← hi,he,norm_mul,norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) H m) H'
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_comm (Real.exp _),mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add,mul_neg,
      neg_add_eq_sub]
  · rw [Real.exp_le_exp,Nat.cast_pow]
    have np := level_pos N
    have : 2*pi/(N:ℝ)^6 ≤ 1/N^4 := by field_simp; nlinarith [Real.pi_lt_four]
    calc
      _ ≤ A + m*(1/(N:ℝ)^4) - C/N^6 := by dsimp [B]; gcongr
      _ = _ := by dsimp [C]; field_simp; ring

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Shade -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Manifold
open UpperHalfPlane
open Real (pi)
open Metric

open Filter hiding pi
open scoped MatrixGroups LaurentSeries

private lemma high_bound {N : ℕ} [NeZero N] {f : ℍ → ℂ}
    (hf : Weak N 0 f) :
    ∃ C : ℝ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ τ : ℍ, 1/2 ≤ τ.im → ‖f τ‖ ≤ Real.exp (C+D*τ.im) := by
  let s := expansion N f
  have rep : LaurentSeries.Represents s 1 s.sumAt := by
    intro z hz hw
    obtain ⟨τ,rfl⟩ := pre_q (N:=N) hz hw
    rw [(hf.hasSum τ).sumAt]; exact hf.hasSum τ
  obtain ⟨g,hg,e,_⟩ := rep.normal
  let r := Real.exp (-(2*pi*(1/2))/N)
  have np := level_pos N
  have pp := Real.pi_pos
  have rp : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) np)
  obtain ⟨C,hc⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
    (hg.continuousOn.mono (closedBall_subset_ball rp))
  let d := -2*pi*s.order / N
  refine ⟨C,|d|,abs_nonneg d, fun τ ht => ?_⟩

  have L : ‖q N τ‖ = Real.exp (-(2*pi*τ.im)/N) := by
    rw [q,Function.Periodic.norm_qParam,neg_mul,neg_mul]; rfl
  have hL : q N τ ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall,dist_zero_right,L]
    unfold r
    gcongr
  rw [← (hf.hasSum τ).sumAt,e (q_mem N τ)]
  dsimp only
  have eint (b : ℝ) (n : ℤ) : Real.exp (n*b) = Real.exp b ^ n := by
    exact_mod_cast Complex.exp_int_mul (b:ℂ) n
  rw [norm_mul,norm_zpow,L,← eint,add_comm,Real.exp_add]
  refine mul_le_mul ?_ ((hc _ hL).trans (by linarith [Real.add_one_le_exp C]))
    (norm_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_le_exp]
  exact le_trans (show _ ≤ d*τ.im by unfold d; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (le_abs_self d) τ.im_pos.le)

private lemma height_bound (g : SL(2, ℤ)) (τ : ℍ) (ht : τ.im ≤ 1) :
    (g • τ).im ≤ 1 / τ.im := by
  have ht' := τ.im_pos
  rw [ModularGroup.im_smul_eq_div_normSq,
    div_le_div_iff₀ (Complex.normSq_pos.mpr (denom_ne_zero _ _)) ht',one_mul,← sq]
  have sqi {i : ℤ} (h : i ≠ 0) : (1:ℝ) ≤ (i:ℝ)^2 := by
    have : (1:ℤ) ≤ i^2 := by rcases lt_or_gt_of_ne h with h|h <;> nlinarith
    exact_mod_cast this
  by_cases z : g 1 0 = 0
  · have ne : g 1 1 ≠ 0 := by
      intro h
      exact denom_ne_zero g τ (by rw [ModularGroup.denom_apply,z,h]; simp)
    rw [ModularGroup.denom_apply,z,Int.cast_zero,zero_mul,zero_add]
    simp
    nlinarith [sqi ne]
  · apply le_trans _ (c_mul_im_sq_le_normSq_denom g τ)
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (sqi z)

lemma shade {b : ℕ} [NeZero b] {f : ℍ → ℂ}
    (hf : Weak b 0 f) :
    ∀ᶠ N : ℕ in atTop, ∀ τ : ℍ, τ.im = 1/N^5 → ‖f τ‖ ≤ Real.exp ((N:ℝ)^6) := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ α : Deck b, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ≤ N^5 →
      ‖act 0 α f τ‖ ≤ Real.exp ((N:ℝ)^6) := by
    refine eventually_all.mpr fun α => ?_
    obtain ⟨C,D,hD,h⟩ := high_bound (hf.acted α)
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|C|+D))]
      with N hn hN τ ht hi
    refine (h τ ht).trans (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ |C| * N^5 + D*N^5 := by
          gcongr
          exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
            (one_le_pow₀ (by exact_mod_cast hn)))
      _ ≤ _ := by
          rw [← add_mul,pow_succ' (N:ℝ) 5]
          gcongr
  filter_upwards [eventually_ge_atTop 1,h] with N hn h τ ht
  obtain ⟨g,hg⟩ := ModularGroup.exists_one_half_le_im_smul τ

  have hub := height_bound g τ (by
    rw [ht]
    exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by exact_mod_cast hn)) |>.trans
      (by norm_num))
  rw [ht,one_div_one_div] at hub
  specialize h (OAI.NumberTheory.Transcendence.MixedTate.Modular.red b g⁻¹) _ hg hub
  rwa [hf.act_red,slash_weight_zero,inv_smul_smul] at h

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Num -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)


variable {p : Primes} {x : ℂ}

lemma primeZ (p : Primes) : Prime (p.val : ℤ) :=
  Nat.prime_iff_prime_int.mp p.prop

def atP (p : Primes) : Subring ℂ where
        carrier := {x | ∃ a : ℤ, ¬ (p.val:ℤ) ∣ a ∧ IsIntegral ℤ (a * x)}
        zero_mem' := ⟨1, (primeZ p).not_dvd_one, by simp [isIntegral_zero]⟩
        one_mem' := ⟨1, (primeZ p).not_dvd_one, by simp [isIntegral_one]⟩
        neg_mem' := by
          rintro x ⟨a,ha,hx⟩
          exact ⟨a,ha,by rw [mul_neg]; exact hx.neg⟩
        mul_mem' := by
          rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
          refine ⟨a*b,(primeZ p).not_dvd_mul ha hb, ?_⟩
          rw [Int.cast_mul,mul_mul_mul_comm]
          exact hx.mul hy
  /- -/ add_mem' := by
          rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
          refine ⟨a*b,(primeZ p).not_dvd_mul ha hb, ?_⟩
          rw [Int.cast_mul, show (a:ℂ)*b*(x+y) = b*(a*x) + a*(b*y) by ring]
          exact ((isIntegral_intCast b).mul hx).add ((isIntegral_intCast a).mul hy)


lemma atP_of (hx : IsIntegral ℤ x) : x ∈ atP p :=
  ⟨1, (primeZ p).not_dvd_one, by simpa⟩

lemma atP_pow {n : ℕ} (hn : n ≠ 0) (hx : x^n ∈ atP p) :
    x ∈ atP p := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain _|n := n
  · contradiction
  refine ⟨a,ha,IsIntegral.of_pow (Nat.succ_pos n) ?_⟩
  rw [mul_pow,pow_succ (a:ℂ),mul_assoc]
  exact ((isIntegral_intCast a).pow _).mul hx

lemma atP_inv {a : ℤ} (ha : ¬ (p.val:ℤ) ∣ a) : (a:ℂ)⁻¹ ∈ atP p := by
  refine ⟨a,ha,?_⟩
  have : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  rw [mul_inv_cancel₀ (by exact_mod_cast this)]
  exact isIntegral_one

lemma atP_map (σ : ℂ →+* ℂ) (hx : x ∈ atP p) : σ x ∈ atP p := by
  obtain ⟨a,ha,hx⟩ := hx
  refine ⟨a,ha,?_⟩
  have e : IsIntegral ℤ (σ (a*x)) := hx.map σ.toIntAlgHom
  simpa only [map_mul, map_intCast] using e


lemma integral_of_loc (h : ∀ p, x ∈ atP p) : IsIntegral ℤ x := by
        let I : Ideal ℤ := {
          carrier := {a | IsIntegral ℤ (a*x)}
          zero_mem' := by simp [isIntegral_zero]
    /- -/ add_mem' := by
            simp only [Set.mem_ofPred_eq, Int.cast_add, add_mul]
            exact fun ha hb => ha.add hb
          smul_mem' := by
            simp only [Set.mem_ofPred_eq, smul_eq_mul, Int.cast_mul, mul_assoc]
            exact fun a _ hb => (isIntegral_intCast a).mul hb }
        obtain ⟨b,hb⟩ := Submodule.IsPrincipal.principal I
        change I = Ideal.span {b} at hb
        have hu : IsUnit b := by
          rw [Int.isUnit_iff_natAbs_eq]
          by_contra hn
          obtain ⟨d,hd,hdb⟩ := Int.exists_prime_and_dvd hn
          obtain ⟨a,ha,ha'⟩ := h ⟨d.natAbs, Int.prime_iff_natAbs_prime.mp hd⟩
          have hai : a ∈ I := ha'
          rw [hb,Ideal.mem_span_singleton] at hai
          exact ha (by simpa using hdb.trans hai)
        have : (1:ℤ) ∈ I := by
          rw [hb,Ideal.mem_span_singleton]
          exact hu.dvd
        change IsIntegral ℤ ((↑(1:ℤ):ℂ)*x) at this
        simpa using this


def stock (L : Subfield ℂ) (p : Primes) : Subring ℂ :=
  L.toSubring ⊓ atP p

variable {L : Subfield ℂ}
open NumberField

lemma mem_stock : x ∈ stock L p ↔ x ∈ L ∧ x ∈ atP p := .rfl

def lamp (L : Subfield ℂ) : (𝓞 L) →+* ℂ :=
  L.subtype.comp (algebraMap _ L)


lemma lamp_mem (a : 𝓞 L) : lamp L a ∈ L := a.val.property

lemma lamp_integral (a : 𝓞 L) : IsIntegral ℤ (lamp L a) :=
  show IsIntegral ℤ (L.subtype.toIntAlgHom a.val) from
    (show IsIntegral ℤ (a.val) from a.property).map _

lemma lamp_injective : Function.Injective (lamp L) :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

lemma lamp_range (h : x ∈ L) (hi : IsIntegral ℤ x) : ∃ a, lamp L a = x :=
  ⟨⟨⟨x,h⟩, (isIntegral_algHom_iff L.subtype.toIntAlgHom
    (fun _ _ => Subtype.ext)).mp hi⟩, rfl⟩

instance [NumberField L] : IsPrincipalIdealRing (stock L p) := by
  let P : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : P.IsPrime := (Ideal.span_singleton_prime (primeZ p).ne_zero).mpr (primeZ p)
  let f : 𝓞 L →+* stock L p := (lamp L).codRestrict _ fun a =>
    mem_stock.mpr ⟨lamp_mem a, atP_of (lamp_integral a)⟩
  let : Algebra (𝓞 L) (stock L p) := f.toAlgebra
  let S := Algebra.algebraMapSubmonoid (𝓞 L) P.primeCompl
  have : IsLocalization S (stock L p) := by
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨_,a,ha,rfl⟩
      have hn : ¬ (p.val : ℤ) ∣ a := mt Ideal.mem_span_singleton.mpr ha
      have ha' : a ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
      change IsUnit (f (a:𝓞 L))
      rw [map_intCast]
      refine isUnit_iff_exists_inv.mpr ⟨⟨(a:ℂ)⁻¹, mem_stock.mpr
        ⟨inv_mem (intCast_mem ..), atP_inv hn⟩⟩,Subtype.ext ?_⟩
      simpa using mul_inv_cancel₀ (show (a:ℂ) ≠ 0 by exact_mod_cast ha')
    · rintro ⟨y,h⟩
      obtain ⟨hL,a,ha,hi⟩ := mem_stock.mp h
      obtain ⟨b,hb⟩ := lamp_range (L:=L) (mul_mem (intCast_mem ..) hL) hi
      refine ⟨⟨b, ⟨a, a, mt Ideal.mem_span_singleton.mp ha, rfl⟩⟩, Subtype.ext ?_⟩
      change y * lamp L a = lamp L b
      rw [hb, map_intCast, mul_comm]
    · intro a b hab
      have e : a = b := lamp_injective (congrArg (Subtype.val : stock L p → ℂ) hab)
      exact ⟨1, by rw [e]⟩
  have hS : S ≤ nonZeroDivisors _ := by
    intro a ha
    have := IsLocalization.map_units (stock L p) (⟨a, ha⟩ : S)
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    exact this.ne_zero (map_zero _)
  have := IsLocalization.isDedekindDomain _ hS (stock L p)
  apply IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 L) P

  exact mt Ideal.span_singleton_eq_bot.mp (primeZ p).ne_zero


abbrev Alphabet (L : Subfield ℂ) (m : ℕ) :=
  𝓞 L ⧸ Ideal.span {(m : 𝓞 L)}

lemma card_Alphabet (L : Subfield ℂ) [NumberField L] (m : ℕ) :
    Nat.card (Alphabet L m) = m ^ Module.finrank ℚ L := by
  rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
  exact (Ideal.absNorm_eq_natCard _).symm

def spells {m : ℕ} (x : ℂ) (b : Alphabet L m) : Prop :=
  ∃ a : 𝓞 L, Ideal.Quotient.mk _ a = b ∧ lamp L a = x

lemma spells_exists {m : ℕ} (hx : x ∈ L) (hi : IsIntegral ℤ x) :
    ∃ b : Alphabet L m, spells x b := by
  obtain ⟨a,ha⟩ := lamp_range hx hi
  exact ⟨_,a,rfl,ha⟩

lemma spells_div {m : ℕ} {y : ℂ} {b : Alphabet L m} (hx : spells x b) (hy : spells y b)
    (hm : m ≠ 0) : IsIntegral ℤ ((x-y)/m) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (ha.trans hc.symm))
  rw [← map_sub,hd,map_mul,map_natCast,mul_div_cancel_left₀ _ (by exact_mod_cast hm)]
  exact lamp_integral d


def Near (p : Primes) (x y : ℂ) := (x-y)/p.val ∈ atP p

lemma Near.symm {y} (h : Near p x y) : Near p y x := by
  unfold Near
  rw [← neg_sub,neg_div]
  exact neg_mem h

lemma Near.trans {y z} (h : Near p x y) (k : Near p y z) : Near p x z := by
  unfold Near
  rw [show x-z = x-y+(y-z) by ring, add_div]
  exact add_mem h k

def spellsNear (p : Primes) (x : ℂ) (b : Alphabet L p.val) : Prop :=
  ∃ y, Near p x y ∧ spells y b

lemma spellsNear_exists (hx : x ∈ stock L p) :
    ∃ b : Alphabet L p.val, spellsNear p x b := by
  obtain ⟨hL, a,ha,hi⟩ := mem_stock.mp hx
  obtain ⟨u,v,e⟩ := (primeZ p).coprime_iff_not_dvd.mpr ha
  obtain ⟨b,hb⟩ := spells_exists (m := p.val) (L := L)
    (mul_mem (intCast_mem ..) (mul_mem (intCast_mem ..) hL))
    ((isIntegral_intCast v).mul hi)
  refine ⟨b,_,?_,hb⟩
  have : (v:ℂ)*a = 1-u*p.val := by exact_mod_cast eq_sub_of_add_eq' e
  unfold Near
  rw [← mul_assoc,this, sub_mul, one_mul, sub_sub_cancel,
    mul_right_comm, mul_div_cancel_right₀ _ (by exact_mod_cast p.prop.ne_zero)]
  exact mul_mem (intCast_mem ..) (mem_stock.mp hx).2


lemma spellsNear_close {y : ℂ} {b : Alphabet L p.val}
    (hx : spellsNear p x b) (hy : spellsNear p y b) : Near p x y := by
  obtain ⟨_,ha,ha'⟩ := hx
  obtain ⟨_,hc,hc'⟩ := hy
  exact ha.trans (hc.trans (atP_of (spells_div hc' ha' p.prop.ne_zero))).symm

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Ink -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open PowerSeries


def ink (R : Subring ℂ) : Subring ℂ⟦X⟧ :=
  (PowerSeries.map R.subtype).range

variable {R : Subring ℂ} {A B : ℂ⟦X⟧} {c : ℂ}

lemma mem_ink : A ∈ ink R ↔ ∀ i, coeff i A ∈ R := by
  constructor
  · rintro ⟨B,rfl⟩ i
    rw [coeff_map]
    exact (coeff i B).property
  · intro h
    refine ⟨mk (fun i => ⟨_, h i⟩), ?_⟩
    ext i
    rw [coeff_map, coeff_mk]
    rfl

lemma ink_C (h : c ∈ R) : C c ∈ ink R := by
  rw [mem_ink]
  intro i
  rw [coeff_C]
  split
  · exact h
  · exact zero_mem _

lemma ink_mono {S : Subring ℂ} (h : R ≤ S) : ink R ≤ ink S :=
  fun _ hA => mem_ink.mpr fun _ => h (mem_ink.mp hA _)

lemma ink_rescale (hc : c ∈ R) (h : A ∈ ink R) : rescale c A ∈ ink R := by
  rw [mem_ink] at h ⊢
  intro i
  rw [coeff_rescale]
  exact mul_mem (pow_mem hc _) (h _)

lemma ink_expand (h : A ∈ ink R) (k : ℕ) (hk : k ≠ 0) :
    expand k hk A ∈ ink R := by
  rw [mem_ink] at h ⊢
  intro i
  rw [coeff_expand]

  split
  · exact h _
  · exact zero_mem _

lemma ink_map {S : Subring ℂ} (σ : ℂ →+* ℂ) (hσ : ∀ c ∈ R, σ c ∈ S)
    (h : A ∈ ink R) : PowerSeries.map σ A ∈ ink S :=
  mem_ink.mpr fun i => by rw [coeff_map]; exact hσ _ (mem_ink.mp h _)

open Finset in
lemma jet_step (S : AddSubgroup ℂ) {i : ℕ} (hi : 0 < i)
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 1)
    (h : ∀ a b, 0 < a → 0 < b → a+b = i → coeff a A * coeff b B ∈ S) :
    coeff i (A*B) - (coeff i A + coeff i B) ∈ S := by
  rw [coeff_mul, ← sub_sub]
  have e₁ : (i,0) ∈ antidiagonal i := mem_antidiagonal.mpr (add_zero _)
  have e₂ : (0,i) ∈ ((antidiagonal i).erase (i,0)) :=
    mem_erase.mpr ⟨by simp [hi.ne], mem_antidiagonal.mpr (zero_add _)⟩
  rw [← sum_erase_add _ _ e₁]
  simp only [coeff_zero_eq_constantCoeff, hb, mul_one, add_sub_cancel_right]
  rw [← sum_erase_add _ _ e₂]
  simp only [coeff_zero_eq_constantCoeff, ha, one_mul, add_sub_cancel_right]
  apply sum_mem
  rintro ⟨a,b⟩ hm
  simp only [mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hm
  exact h a b (by omega) (by omega) hm.2.2

structure Jet (n : ℕ) (A : ℂ⟦X⟧) : Prop where
  unit : constantCoeff A = 1
  van i : 0 < i → i < n → coeff i A = 0

lemma rescale_C (c d : ℂ) : rescale c (C d) = C d := by
  ext (_|n) <;> simp [coeff_rescale, coeff_C]

namespace Jet

variable {n i : ℕ}

lemma shrink (h : Jet n A) (hi : i ≤ n) : Jet i A :=
  ⟨h.unit, fun j hj hj' => h.van j hj (hj'.trans_le hi)⟩

lemma push (h : Jet n A) (hz : coeff n A = 0) : Jet (n+1) A := by
  refine ⟨h.unit, fun j hj hj' => ?_⟩
  rcases eq_or_ne j n with rfl|hne
  · exact hz
  · exact h.van j hj (by omega)

lemma one (n) : Jet n 1 :=
  ⟨map_one _, fun i hi _ => by simp [coeff_one, hi.ne']⟩

lemma step (h : Jet n A) (hb : constantCoeff B = 1) (hi : 0 < i) (hin : i ≤ n) :
    coeff i (A*B) = coeff i A + coeff i B :=
  sub_eq_zero.mp (jet_step ⊥ hi h.unit hb (fun a b ha hb e => by
    rw [h.van a ha (by omega), zero_mul]
    exact zero_mem _))

lemma mul (ha : Jet n A) (hb : Jet n B) : Jet n (A*B) := by
  refine ⟨by rw [map_mul,ha.unit,hb.unit,one_mul], fun i hi hin => ?_⟩
  rw [ha.step hb.unit hi hin.le, ha.van _ hi hin, hb.van _ hi hin, add_zero]

lemma pow (h : Jet n A) (k : ℕ) : Jet n (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one n
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma coeff_pow (h : Jet n A) (hn : 0 < n) (k : ℕ) :
    coeff n (A^k) = k * coeff n A := by
  induction k with
  | zero => simp [coeff_one, hn.ne']
  | succ k ih =>
    rw [pow_succ, (h.pow k).step h.unit hn le_rfl, ih]
    rw [Nat.cast_succ, add_mul, one_mul]

lemma root {k : ℕ} (hk : k ≠ 0) (h : Jet n (A^k)) (ha : constantCoeff A = 1) :
    Jet n A := by
  refine ⟨ha, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hin
    have hv : Jet i A := ⟨ha, fun j hj hji => ih j hji hj (hji.trans hin)⟩
    have e := h.van i hi hin
    rw [hv.coeff_pow hi] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hk)

lemma rescale (h : Jet n A) (c : ℂ) : Jet n (rescale c A) := by
  refine ⟨?_, fun i hi hin => by rw [coeff_rescale,h.van i hi hin,mul_zero]⟩
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp [h.unit]

lemma expand (h : Jet n A) (k) (hk) : Jet (n*k) (expand k hk A) := by
  refine ⟨?_, fun i hi hin => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_expand]
    simp [h.unit]
  rw [coeff_expand]
  split
  · next hd =>
    exact h.van _ (Nat.div_pos (Nat.le_of_dvd hi hd) (by omega))
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr hin)
  · rfl

lemma map (h : Jet n A) (σ : ℂ →+* ℂ) : Jet n (PowerSeries.map σ A) := by
  refine ⟨?_, fun i hi hin => by rw [coeff_map, h.van i hi hin,map_zero]⟩
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h.unit,map_one]

lemma adjust (hn : 0 < n) (hc : c ∈ R) :
    ∃ D ∈ ink R, Jet n D ∧ coeff n D = c ∧ ∃ E ∈ ink R, D * E = 1 := by
  let F : R⟦X⟧ := 1 + monomial n ⟨c,hc⟩
  have hf : coeff 0 F = 1 := by
    rw [show F = _ from rfl, map_add,coeff_monomial, ite_eq_right hn.ne, add_zero]
    simp
  have hu : IsUnit F := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,hf]
    exact isUnit_one
  obtain ⟨G,e⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨_,⟨F,rfl⟩,⟨?_,?_⟩,?_,_,⟨G,rfl⟩,by rw [← map_mul,e,map_one]⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,hf,map_one]
  · intro i hi hin
    simp [coeff_map, F, coeff_one, hi.ne', coeff_monomial, hin.ne]
  · simp [coeff_map, F, coeff_one, hn.ne']

end Jet



lemma ink_root {p : ℕ} (hp : p ≠ 0) (ha : constantCoeff A = 1)
    (h : ∀ i, 0 < i → coeff i (A^p) / p^2 ∈ R) : A ∈ ink R := by
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  have all (i : ℕ) : 0 < i → ∀ k : ℕ, coeff i (A^k) / p ∈ R := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have rem (k : ℕ) : (coeff i (A^k) - k*coeff i A) / p^2 ∈ R := by
        induction k with
        | zero => simp [coeff_one, hi.ne']
        | succ k hk =>
          let S : AddSubgroup ℂ := {
            carrier := {x | x / p^2 ∈ R}
            zero_mem' := by simp
      /- -/ add_mem' := by simp only [Set.mem_ofPred_eq, add_div]; exact fun h h' => add_mem h h'
            neg_mem' := by simp only [Set.mem_ofPred_eq, neg_div]; exact fun h => neg_mem h }
          have e := jet_step S (A:=A^k) hi (by rw [map_pow,ha,one_pow]) ha (by
            intro a b ha hb e
            change _ / _ ∈ R
            rw [sq, ← div_mul_div_comm]
            exact mul_mem (ih a (by omega) ha k)
              (by simpa only [pow_one] using ih b (by omega) hb 1))
          rw [pow_succ, Nat.cast_succ, add_mul, one_mul,
            show ∀ x y z t : ℂ, x - (z+t) = (x-(y+t))+(y-z) by intros;ring,
      /- -/ add_div]
          exact add_mem e hk
      have e₁ := sub_mem (h i hi) (rem p)
      rw [← sub_div, sub_sub_cancel, sq, mul_div_mul_left _ _ hp'] at e₁
      intro k
      have e₂ := add_mem (mul_mem (rem k) (natCast_mem R p))
        (mul_mem (natCast_mem R k) e₁)
      rwa [sq,← div_div, div_mul_cancel₀ _ hp',
        ← mul_div_assoc, ← add_div, sub_add_cancel] at e₂
  rw [mem_ink]
  rintro (_|i)
  · rw [coeff_zero_eq_constantCoeff_apply,ha]
    exact one_mem _
  · have e := mul_mem (all (i+1) (by omega) 1) (natCast_mem R p)
    rwa [pow_one,div_mul_cancel₀ _ hp'] at e


def Fleck (R : Subring ℂ) (p n : ℕ) (F : ℂ⟦X⟧) (b : ℂ) : Prop :=
  ∃ c ∈ R, ∃ H ∈ ink R, ∃ A ∈ ink R,
    Jet n A ∧ coeff n A = b ∧ F = C c * H^p * A


namespace Fleck

variable {p n m : ℕ} {F F' : ℂ⟦X⟧} {b b' : ℂ}

lemma ink_mem (h : Fleck R p n F b) : F ∈ ink R := by
  obtain ⟨_,hc,_,hh,_,ha,_,_,rfl⟩ := h
  exact mul_mem (mul_mem (ink_C hc) (pow_mem hh _)) ha

lemma value (h : Fleck R p n F b) : b ∈ R := by
  obtain ⟨_,_,_,_,_,ha,_,rfl,_⟩ := h
  exact mem_ink.mp ha _

lemma shrink (h : Fleck R p n F b) (hm : 0 < m) (hmn : m < n) :
    Fleck R p m F 0 := by
  obtain ⟨_,hc,_,hh,_,ha,hj,_,rfl⟩ := h
  exact ⟨_,hc,_,hh,_,ha,hj.shrink hmn.le,hj.van _ hm hmn,rfl⟩

lemma widen {S : Subring ℂ} (h : Fleck R p n F b) (le : R ≤ S) :
    Fleck S p n F b := by
  obtain ⟨_,hc,_,hh,_,ha,hj,hb,rfl⟩ := h
  exact ⟨_,le hc,_,ink_mono le hh,_, ink_mono le ha,hj,hb,rfl⟩

lemma one (hn : 0 < n) : Fleck R p n 1 0 :=
  ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, .one _, by simp [coeff_one, hn.ne'], by simp⟩

lemma mul (h : Fleck R p n F b) (h' : Fleck R p n F' b') (hn : 0 < n) :
    Fleck R p n (F*F') (b+b') := by
  obtain ⟨_,hc,_,hh,_,ha,hj,rfl,rfl⟩ := h
  obtain ⟨_,hc',_,hh',_,ha',hj',rfl,rfl⟩ := h'
  refine ⟨_, mul_mem hc hc', _,mul_mem hh hh', _, mul_mem ha ha', hj.mul hj',
    hj.step hj'.unit hn le_rfl, ?_⟩
  rw [map_mul, mul_pow]
  ring

lemma rescale (h : Fleck R p n F b) (hc : c ∈ R) :
    Fleck R p n (rescale c F) (c^n*b) := by
  obtain ⟨_,hd,_,hh,_,ha,hj,rfl,rfl⟩ := h
  exact ⟨_,hd,_,ink_rescale hc hh,_,ink_rescale hc ha,hj.rescale c,
    coeff_rescale ..,by rw [map_mul,map_mul,map_pow,rescale_C]⟩

lemma expand (h : Fleck R p n F b) (k) (hk) :
    Fleck R p (n*k) (expand k hk F) b := by
  obtain ⟨_,hd,_,hh,_,ha,hj,rfl,rfl⟩ := h
  exact ⟨_,hd,_,ink_expand hh k hk,_,ink_expand ha k hk,hj.expand k hk,
    by simp [coeff_expand,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk)],
    by rw [map_mul,map_mul,map_pow, expand_C]⟩


lemma map {S : Subring ℂ} (h : Fleck R p n F b) (σ : ℂ →+* ℂ)
    (hs : ∀ x ∈ R, σ x ∈ S) : Fleck S p n (PowerSeries.map σ F) (σ b) := by
  obtain ⟨_,hd,_,hh,_,ha,hj,rfl,rfl⟩ := h
  exact ⟨_,hs _ hd,_,ink_map σ hs hh,_,ink_map σ hs ha,hj.map σ,
    coeff_map .., by rw [map_mul,map_mul,map_pow,map_C]⟩

lemma push (h : Fleck R p n F b) (hn : 0 < n) (hp : p ≠ 0) (hb : b/p ∈ R) :
    ∃ z, Fleck R p (n+1) F z := by
  obtain ⟨D,hd,jd,ed,E,he,e⟩ := Jet.adjust hn (neg_mem hb)
  obtain ⟨c,hc,H,hh,A,ha,ja,eb,rfl⟩ := h
  refine ⟨_,_,hc,_,mul_mem hh he,_, mul_mem ha (pow_mem hd p), ?_,rfl,?_⟩
  · apply (ja.mul (jd.pow p)).push
    rw [ja.step (jd.pow p).unit hn le_rfl, jd.coeff_pow hn, ed, eb, mul_neg,
      mul_div_cancel₀ _ (by exact_mod_cast hp), add_neg_cancel]
  · calc C c*H^p*A = C c*H^p*A*(D*E)^p := by rw [e, one_pow,mul_one]
         _ = _ := by rw [mul_pow,mul_pow]; ring

lemma scaled_root {q : Primes} (h : Fleck (atP q) p n (F^p) b) (hp : p ≠ 0)
    (hc : c ∈ atP q) (hn : c^n / p^2 ∈ atP q) :
    PowerSeries.rescale c F ∈ ink (atP q) := by
  by_cases hf : F = 0
  · rw [hf,map_zero]; exact zero_mem _
  obtain ⟨d,hd,H,hh,A,ha,j,_,e⟩ := h
  obtain ⟨hd',hh'⟩ : d ≠ 0 ∧ H ≠ 0 := by
    constructor <;> rintro rfl <;> simp [hf,hp] at e
  obtain ⟨G,rfl⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hp).mp
    (show H^p ∣ F^p by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have eg : G^p = C d * A := by
    rw [mul_pow,mul_comm _ (H^p),mul_assoc] at e
    exact mul_left_cancel₀ (pow_ne_zero _ hh') e
  let z := constantCoeff G
  have ez : z^p = d := by simpa [j.unit] using congrArg constantCoeff eg
  have hz : z ≠ 0 := by intro e; rw [e,zero_pow hp] at ez; exact hd' ez.symm
  rw [map_mul]
  refine mul_mem (ink_rescale hc hh) ?_
  let D := C z⁻¹ * PowerSeries.rescale c G
  have ed : D^p = PowerSeries.rescale c A := by
    rw [show D = _ from rfl, mul_pow, ← map_pow, inv_pow, ez, ← map_pow,eg,map_mul,
      rescale_C, ← mul_assoc, ← map_mul,inv_mul_cancel₀ hd',map_one,one_mul]

  have eq : PowerSeries.rescale c G = C z * D := by
    dsimp only [D]
    rw [← mul_assoc,← map_mul, mul_inv_cancel₀ hz,map_one,one_mul]
  rw [eq]
  refine mul_mem (ink_C (atP_pow hp (ez.symm ▸ hd))) (ink_root hp ?_ ?_)
  · dsimp only [D]
    rw [map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
      pow_zero,one_mul, coeff_zero_eq_constantCoeff_apply]
    exact inv_mul_cancel₀ hz
  · intro i hi
    rw [ed,coeff_rescale]
    rcases lt_or_ge i n with hil|hin
    · rw [j.van i hi hil,mul_zero,zero_div]; exact zero_mem _
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hin
    rw [pow_add,mul_assoc,mul_div_right_comm]
    exact mul_mem hn (mul_mem (pow_mem hc _) (mem_ink.mp ha _))

end Fleck
end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Puff -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

def puff (N : ℕ) [NeZero N] : ℂ⟦X⟧ →+* Series :=
  (widen N).toRingHom.comp (algebraMap _ (ℂ⸨X⸩))

variable {N M : ℕ} [NeZero N] [NeZero M]

lemma puff_apply (G : ℂ⟦X⟧) : puff N G = widen N (G : ℂ⸨X⸩) := rfl

lemma puff_coeff (G : ℂ⟦X⟧) (i : ℕ) :
    (puff N G).coeff (i/N) = coeff i G := by
  rw [puff_apply, ← Int.cast_natCast (R := ℚ), ← expn_apply,widen_coeff]
  simp

lemma puff_out (G : ℂ⟦X⟧) {r : ℚ} (h : ¬ ∃ i : ℕ, r = i/N) :
    (puff N G).coeff r = 0 := by
  rw [puff_apply]
  by_cases hr : r ∈ Set.range (expn N)
  · obtain ⟨i,rfl⟩ := hr
    rw [widen_coeff]
    cases i with
    | ofNat i => exact False.elim (h ⟨i, by simp [expn_apply]⟩)
    | negSucc i => rw [PowerSeries.coeff_coe, ite_eq_left (by omega)]
  · exact widen_out _ hr


lemma puff_inj : Function.Injective (puff N) := by
  intro x y h
  ext i
  rw [← puff_coeff (N:=N), h,puff_coeff]

lemma puff_C (c : ℂ) : puff N (C c) = HahnSeries.C c := by
  rw [puff_apply,coe_C,widen_C]

lemma puff_expand_coeff {a : ℚ} (ha : a ≠ 0) (d : ℕ+)
    (hd : a / N = (d:ℚ) / M) (G : ℂ⟦X⟧) (r : ℚ) :
    (puff M (expand d.val d.pos.ne' G)).coeff (a*r) =
      (puff N G).coeff r := by
  have e (i : ℕ) : a*((i:ℚ)/N) = ((d.val*i:ℕ):ℚ)/M := by
    rw [Nat.cast_mul]
    linear_combination (i:ℚ)*hd
  by_cases h : ∃ i : ℕ, r = i/N
  · obtain ⟨i,rfl⟩ := h
    rw [e,puff_coeff,puff_coeff,coeff_expand,ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ d.pos]
  rw [puff_out G h]
  by_cases h' : ∃ j : ℕ, a*r = j/M
  · obtain ⟨j,ej⟩ := h'
    rw [ej,puff_coeff,coeff_expand,ite_eq_right]
    rintro ⟨i,rfl⟩
    exact h ⟨i, mul_left_cancel₀ ha (by rw [ej,e])⟩
  · exact puff_out _ h'

lemma puff_expand (d : ℕ+) (G : ℂ⟦X⟧) :
    puff (N*d) (expand d.val d.pos.ne' G) = puff N G := by
  ext r
  simpa only [one_mul] using
    puff_expand_coeff (N:=N) (M:=N*d) one_ne_zero d
      (by push_cast; field_simp) G r

lemma puff_map (σ : ℂ →+* ℂ) (G : ℂ⟦X⟧) (r : ℚ) :
    (puff N (PowerSeries.map σ G)).coeff r = σ ((puff N G).coeff r) := by
  by_cases h : ∃ i : ℕ, r = i/N
  · obtain ⟨i,rfl⟩ := h; rw [puff_coeff,puff_coeff,coeff_map]
  · rw [puff_out _ h,puff_out _ h,map_zero]

lemma puff_based {L : Subfield ℂ} {G : ℂ⟦X⟧} (h : G ∈ ink L.toSubring) {f : X}
    (hf : qxp f = puff N G) : f ∈ based L := by
  rw [mem_based,hf]
  intro r
  by_cases h' : ∃ i : ℕ, r = i/N
  · obtain ⟨i,rfl⟩ := h'
    rw [puff_coeff]
    exact mem_ink.mp h i
  · rw [puff_out _ h']
    exact zero_mem _

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Cavity -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)


variable {R : Type*} [CommRing R] {P f : R} {n : ℕ}


def Cavity (n : ℕ) (P f : R) : Prop :=
  ∃ a b c d : R, b ≠ 0 ∧ ¬ P ∣ c ∧ ¬ P ∣ d ∧ f * d * b^n = c * a^n

lemma Cavity.of_mul {s : R} (hP : Prime P) (hs : ¬ P ∣ s)
    (h : Cavity n P (f*s)) : Cavity n P f := by
  obtain ⟨a,b,c,d,hb,hc,hd,e⟩ := h
  exact ⟨a,b,c,s*d,hb,hc,hP.not_dvd_mul hs hd, by rw [← mul_assoc f, e]⟩

lemma Cavity.of_mul_pow [IsDomain R] {s : R} (hs : s ≠ 0)
    (h : Cavity n P (f*s^n)) : Cavity n P f := by
  obtain ⟨a,b,c,d,hb,hc,hd,e⟩ := h
  exact ⟨a,s*b,c,d,mul_ne_zero hs hb,hc,hd, by rw [mul_pow, ← e]; ac_rfl⟩

lemma Cavity.dvd_pow [IsDomain R] [WfDvdMonoid R] (h : Cavity n P f) (hP : Prime P)
    (hf : P ∣ f) : P^n ∣ f := by
  obtain ⟨a,b,c,d,hb,hc,hd,e⟩ := h
  induction b using (wellFounded_dvdNotUnit (α := R)).induction generalizing a with
  | h b ih =>
    have ha : P ∣ a := by
      apply hP.dvd_of_dvd_pow
      exact (hP.dvd_or_dvd (e ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hf _) _)).resolve_left hc
    by_cases hb' : P ∣ b
    · obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb'
      have hn : b ≠ 0 := right_ne_zero_of_mul hb
      apply ih b ⟨hn,P,hP.not_isUnit,mul_comm _ _⟩ a hn
      rw [mul_comm P a, mul_comm P b, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at e
      exact mul_right_cancel₀ (pow_ne_zero _ hP.ne_zero) e
    · apply hP.pow_dvd_of_dvd_mul_right _ hd
      apply hP.pow_dvd_of_dvd_mul_right n (b:=b^n) (mt hP.dvd_of_dvd_pow hb')
      rw [e]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ha _) _

variable {K : Type*} [Field K]


def fraction (i : R →+* K) (x : K) : Prop :=
  ∃ a b : R, b ≠ 0 ∧ x * i b = i a


def apart (i : R →+* K) (hP : Prime P) : Subring K where
        carrier := {x | ∃ a b, ¬ P ∣ b ∧ x * i b = i a}
        one_mem' := ⟨1,1,hP.not_dvd_one,one_mul _⟩
        zero_mem' := ⟨0,1,hP.not_dvd_one, by rw [zero_mul,map_zero]⟩
        neg_mem' := by
          rintro x ⟨a,b,h,e⟩
          exact ⟨-a,b,h, by rw [neg_mul,e,map_neg]⟩
        mul_mem' := by
          rintro x y ⟨a,b,h,e⟩ ⟨c,d,k,g⟩
          exact ⟨a*c,b*d,hP.not_dvd_mul h k, by rw [map_mul,mul_mul_mul_comm,e,g,map_mul]⟩
  /- -/ add_mem' := by
          rintro x y ⟨a,b,h,e⟩ ⟨c,d,k,g⟩
          exact ⟨a*d+c*b,b*d,hP.not_dvd_mul h k, by
            rw [map_add,map_mul,map_mul,map_mul,add_mul,← mul_assoc,e,mul_comm (i b) (i d),
              ← mul_assoc,g]⟩

lemma fraction.apart_or_inv [IsDomain R] [WfDvdMonoid R] {i : R →+* K}
    (hi : Function.Injective i) (hP : Prime P)
    {x} (h : fraction i x) : x ∈ apart i hP ∨ x⁻¹ ∈ apart i hP := by
  by_cases hx : x = 0
  · exact .inl (hx.symm ▸ zero_mem _)
  obtain ⟨a,b,hb,e⟩ := h
  induction b using (wellFounded_dvdNotUnit (α := R)).induction generalizing a with
  | h b ih =>
    by_cases h : ¬ P ∣ b
    · exact .inl ⟨a,b,h,e⟩
    by_cases ha : ¬ P ∣ a
    · exact .inr ⟨b,a,ha, by rw [← e, inv_mul_cancel_left₀ hx]⟩
    obtain ⟨a,rfl⟩ := not_not.mp ha
    obtain ⟨b,rfl⟩ := not_not.mp h
    have hn : b ≠ 0 := right_ne_zero_of_mul hb
    apply ih b ⟨hn,P,hP.not_isUnit,mul_comm _ _⟩ a hn
    rw [map_mul,map_mul,mul_left_comm] at e
    exact mul_left_cancel₀ ((map_ne_zero_iff i hi).mpr hP.ne_zero) e

lemma cavity_apart {i : R →+* K} (hi : Function.Injective i) (hP : Prime P)
    {x y : K} (hx : fraction i x) (h : y ∈ apart i hP) (h' : y⁻¹ ∈ apart i hP)
    (hne : y ≠ 0) (e : i f = y * x^n) : Cavity n P f := by
  obtain ⟨a,b,hb,ex⟩ := hx
  obtain ⟨c,d,hd,ey⟩ := h
  obtain ⟨r,s,hs,ey'⟩ := h'
  have er : r*c = s*d := hi (by rw [map_mul,map_mul,← ey',← ey,mul_mul_mul_comm,
    inv_mul_cancel₀ hne,one_mul])
  refine ⟨a,b,c,d,hb,fun hc => hP.not_dvd_mul hs hd
    (er ▸ dvd_mul_of_dvd_right hc _),hd,hi ?_⟩
  rw [map_mul,map_mul,map_pow,map_mul,map_pow,← ex,← ey,mul_pow,e]
  ac_rfl


def apartVal [IsDomain R] [WfDvdMonoid R] {i : R →+* K}
    (hi : Function.Injective i) (hP : Prime P) {T : Type*} [Field T] {j : T →+* K}
    (h : ∀ x, fraction i (j x)) : ValuationSubring T where
  toSubring := (apart i hP).comap j
  mem_or_inv_mem' x := by
    change j x ∈ apart i hP ∨ j (x⁻¹) ∈ apart i hP
    rw [map_inv₀]
    exact (h x).apart_or_inv hi hP

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.UFD -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open PowerSeries UniqueFactorizationMonoid

section Split
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]


def slanted (P : R⟦X⟧) : Prop := ∀ c : R, c ≠ 0 → ¬ P ∣ C c

private lemma vertical {P : R⟦X⟧} (hP : Prime P) (h : ¬ slanted P) :
    ∃ c : R, ¬ IsUnit (C c) ∧ C c ∣ P := by
  unfold slanted at h
  push Not at h
  obtain ⟨c,hc,hd⟩ := h
  induction c using (wellFounded_dvdNotUnit (α := R)).induction with
  | h c ih =>
    obtain ⟨s,hs⟩ := hd
    have e : c = constantCoeff P * constantCoeff s := by
      rw [← map_mul, ← hs, constantCoeff_C]
    rw [e,map_mul] at hs
    have hn : ¬IsUnit (constantCoeff P) := mt isUnit_iff_constantCoeff.mpr hP.not_isUnit
    rcases hP.dvd_or_dvd (dvd_of_mul_right_eq _ hs.symm) with hp|hp
    · obtain ⟨t,ht⟩ := hp
      have un : IsUnit t := by
        rw [isUnit_iff_constantCoeff]
        have ee := congrArg constantCoeff ht
        rw [constantCoeff_C,map_mul] at ee
        have : constantCoeff P ≠ 0 := left_ne_zero_of_mul (e ▸ hc)
        rw [show constantCoeff t = 1 from mul_left_cancel₀ this (by rw [← ee,mul_one])]
        exact isUnit_one
      obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp un
      exact ⟨_, by rw [isUnit_iff_constantCoeff, constantCoeff_C]; exact hn,
        u, by rw [ht,mul_assoc,hu,mul_one]⟩
    · have : constantCoeff s ≠ 0 := right_ne_zero_of_mul (e ▸ hc)
      exact ih _ ⟨this,_,hn,e.trans (mul_comm _ _)⟩ this hp

private lemma splitter {p : ℕ} (hp : p ≠ 0) {F : R⟦X⟧} (hne : F ≠ 0)
    (h : ∀ P, Prime P → slanted P → Cavity p P F) :
    ∃ c H A, constantCoeff A = 1 ∧ F = C c * H^p * A := by
  induction F using (wellFounded_dvdNotUnit (α := R⟦X⟧)).induction with
  | h F ih =>
    by_cases hu : IsUnit F
    · obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_constantCoeff.mp hu)
      refine ⟨constantCoeff F, 1, C d * F, ?_, ?_⟩
      · rw [map_mul,constantCoeff_C,mul_comm,hd]
      · rw [one_pow, mul_one, ← mul_assoc, ← map_mul, hd, map_one, one_mul]
    obtain ⟨P,hi,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hne

    have hP := hi.prime
    by_cases hs : slanted P
    · obtain ⟨G,e⟩ := (h P hP hs).dvd_pow hP hd
      rw [mul_comm] at e
      have hg := left_ne_zero_of_mul (e ▸ hne)
      have hp' : ¬ IsUnit (P^p) := mt (isUnit_pow_iff hp).mp hP.not_isUnit
      obtain ⟨c,H,A,hA,d⟩ := ih G ⟨hg,_,hp',e⟩ hg
        (fun Q hq sq => Cavity.of_mul_pow hP.ne_zero (e ▸ h Q hq sq))
      exact ⟨c,H*P,A,hA,by rw [e,d,mul_pow]; ac_rfl⟩
    · obtain ⟨b,hb,hbd⟩ := vertical hP hs
      obtain ⟨G,e⟩ := hbd.trans hd
      rw [mul_comm] at e
      have hg := left_ne_zero_of_mul (e ▸ hne)
      have hb' : b ≠ 0 := by rintro rfl; rw [map_zero,mul_zero] at e; exact hne e
      obtain ⟨c,H,A,hA,d⟩ := ih G ⟨hg,_,hb,e⟩ hg
        (fun Q hq sq => Cavity.of_mul hq (sq b hb') (e ▸ h Q hq sq))
      exact ⟨c*b,H,A,hA,by rw [e,d,map_mul]; ac_rfl⟩
end Split

variable {R : Subring ℂ} [IsPrincipalIdealRing R] {p : ℕ}

lemma origin_fleck (hp : p ≠ 0) {F : R⟦X⟧} (hne : F ≠ 0)
    (h : ∀ P, Prime P → slanted P → Cavity p P F) :
    ∃ b, Fleck R p 1 (PowerSeries.map R.subtype F) b := by
  obtain ⟨c,H,A,ha,rfl⟩ := splitter hp hne h
  refine ⟨_,c,c.property,_,⟨H,rfl⟩,_,⟨A,rfl⟩,⟨?_,by intros; omega⟩,rfl,?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,ha,
      map_one]
  · rw [map_mul,map_mul,map_C,map_pow]; rfl


lemma ink_of_fraction_root {K : Type*} [Field K] {i : ℂ⟦X⟧ →+* K}
    (hi : Function.Injective i) (hp : p ≠ 0) {G : ℂ⟦X⟧}
    (h : fraction (i.comp (PowerSeries.map R.subtype)) (i G))
    (hpow : G^p ∈ ink R) : G ∈ ink R := by
  let j := PowerSeries.map R.subtype
  have hj : Function.Injective j := map_injective R.subtype Subtype.val_injective
  obtain ⟨a,b,hb,e⟩ := h
  have eq : G * j b = j a := hi (by rw [map_mul]; exact e)
  obtain ⟨F,hF⟩ := hpow
  obtain ⟨t,ht⟩ := (pow_dvd_pow_iff_dvd hp).mp (show b^p ∣ a^p from
    ⟨F,hj (by rw [map_mul,map_pow,map_pow,hF, ← eq,mul_pow,mul_comm])⟩)

  rw [ht, map_mul, mul_comm _ (j t)] at eq
  exact ⟨t,mul_right_cancel₀ ((map_ne_zero_iff j hj).mpr hb) eq.symm⟩

private lemma ink_root_factor (hp : p ≠ 0) {G H A : ℂ⟦X⟧}
    (hg : G ∈ ink R) (hh : H ∈ ink R) (ha : A ∈ ink R)
    (hne : G ≠ 0) (e : G^p = H^p * A) :
    ∃ T ∈ ink R, T^p = A ∧ G = H*T ∧ T ≠ 0 := by
  let j := PowerSeries.map R.subtype
  have hj : Function.Injective j := map_injective R.subtype Subtype.val_injective
  have hn := left_ne_zero_of_mul (e ▸ (pow_ne_zero p hne))
  obtain ⟨g,rfl⟩ := hg
  obtain ⟨h,rfl⟩ := hh
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨t,ht⟩ := (pow_dvd_pow_iff_dvd hp).mp
    (show h^p ∣ g^p from ⟨a,hj (by rw [map_pow,map_mul,map_pow]; exact e)⟩)
  rw [ht, map_mul] at hne e ⊢
  rw [mul_pow] at e
  exact ⟨_,⟨t,rfl⟩,mul_left_cancel₀ hn e,rfl,right_ne_zero_of_mul hne⟩


lemma Fleck.value_zero (hp : p ≠ 0) {n} (hn : 0 < n) {G : ℂ⟦X⟧} {b}
    (h : Fleck R p n (G^p) b) (hg : G ∈ ink R) (hne : G ≠ 0) :
    b/p ∈ R := by
  obtain ⟨c,hc,H,hh,A,ha,ja,rfl,e⟩ := h
  rw [mul_comm (C c), mul_assoc] at e
  obtain ⟨T,ht,et,_,hnt⟩ := ink_root_factor hp hg hh
    (mul_mem (ink_C hc) ha) hne e
  have ez : constantCoeff T ^ p = c := by
    rw [← map_pow, et, map_mul, constantCoeff_C, ja.unit, mul_one]
  have hz : constantCoeff T ∈ R := by
    simpa only [coeff_zero_eq_constantCoeff] using mem_ink.mp ht 0
  rw [← ez,map_pow] at et
  obtain ⟨D,hd,rfl,eq,_⟩ := ink_root_factor hp ht (ink_C hz) ha hnt et
  have hnn : constantCoeff T ≠ 0 := by
    intro h0
    rw [h0,map_zero,zero_mul] at eq
    exact hnt eq
  have j := ja.root hp <| mul_left_cancel₀ hnn (by
    simpa using (congrArg constantCoeff eq.symm))
  rw [j.coeff_pow hn, mul_div_cancel_left₀ _ (by exact_mod_cast hp)]
  exact mem_ink.mp hd _

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Room -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Polynomial IntermediateField

noncomputable abbrev dim (L : Subfield ℂ) := Module.finrank ℚ L


lemma adjoin_root (L : Subfield ℂ) [NumberField L] {n : ℕ} (hn : n ≠ 0) {x : ℂ}
    (hx : x^n ∈ L) :
    ∃ E : Subfield ℂ, NumberField E ∧ L ≤ E ∧ x ∈ E ∧ dim E ≤ dim L * n := by
  have hm := monic_X_pow_sub_C (⟨x^n,hx⟩ : L) hn
  have hz : aeval x (Polynomial.X^n - C (⟨x^n,hx⟩ : L)) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]; exact sub_self _
  have hi : IsIntegral L x := ⟨_,hm,hz⟩
  have := adjoin.finiteDimensional hi
  let E := (↥L)⟮x⟯
  refine ⟨E.toSubfield, NumberField.of_module_finite L E,
    fun y h => E.algebraMap_mem ⟨y,h⟩, mem_adjoin_simple_self _ _, ?_⟩
  change Module.finrank ℚ E ≤ Module.finrank ℚ L * n
  rw [← Module.finrank_mul_finrank ℚ L E, adjoin.finrank hi]
  apply Nat.mul_le_mul_left
  simpa using natDegree_le_of_dvd (minpoly.dvd L x hz) hm.ne_zero

lemma adjoin_mu (L : Subfield ℂ) [NumberField L] (N : ℕ) [NeZero N] :
    ∃ E : Subfield ℂ, NumberField E ∧ L ≤ E ∧ HasRoots E N ∧ dim E ≤ dim L * N := by
  have h := Complex.isPrimitiveRoot_exp N (NeZero.ne _)
  obtain ⟨E,hE,le,hx,d⟩ := adjoin_root L (NeZero.ne N)
    (x := Complex.exp _) (by rw [h.pow_eq_one]; exact one_mem _)
  exact ⟨E,hE,le,.of_primitive h hx,d⟩

def view (L : Subfield ℂ) : IntermediateField ℚ ℂ :=
  L.toIntermediateField (fun q => by rw [eq_ratCast,Rat.cast_def]; exact div_mem (intCast_mem ..) (natCast_mem ..))

lemma common (K L : Subfield ℂ) [NumberField K] [NumberField L] :
    ∃ E : Subfield ℂ, NumberField E ∧ K ≤ E ∧ L ≤ E := by
  let E := view K ⊔ view L
  have : FiniteDimensional ℚ (view K) := inferInstanceAs (FiniteDimensional ℚ K)
  have : FiniteDimensional ℚ (view L) := inferInstanceAs (FiniteDimensional ℚ L)
  exact ⟨E.toSubfield, NumberField.of_module_finite ℚ E,
    show view K ≤ E from le_sup_left, show view L ≤ E from le_sup_right⟩


lemma field_image (L : Subfield ℂ) [NumberField L] (σ : ℂ →+* ℂ) :
    ∃ E : Subfield ℂ, NumberField E ∧ ∀ x ∈ L, σ x ∈ E := by
  refine ⟨(σ.comp L.subtype).fieldRange, ?_, fun x h => ⟨⟨x,h⟩,rfl⟩⟩
  let f := (σ.comp L.subtype).rangeRestrictField
  refine NumberField.of_ringEquiv L _ (RingEquiv.ofBijective f ⟨f.injective,?_⟩)
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Canvas -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

def port (N : ℕ) [NeZero N] (R : Subring ℂ) : R⟦X⟧ →+* Series :=
  (puff N).comp (PowerSeries.map R.subtype)

lemma port_inj {N} [NeZero N] {R} : Function.Injective (port N R) :=
  puff_inj.comp (map_injective R.subtype Subtype.val_injective)


class Canvas : Prop where
  frac {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {L} [NumberField (↥(L : Subfield ℂ))] (hL : HasRoots L N)
    (q : Primes) {f : X} (hf : f ∈ fiber N L) :
    fraction (port N (stock L q)) (qxp f)
  horizontal {N : ℕ} (hN : 3 ≤ N)
    {L} [NumberField (↥(L : Subfield ℂ))] (hL : HasRoots L N)
    (v : ValuationSubring (fiber N L))
    (h : ∀ c : ℂ, ∀ hc : c ∈ L,
      (⟨constX c, (constX_mem_fiber (N:=N)).mpr hc⟩ : fiber N L) ∈ v)
    {n} (f : fiber N L) (hf : Horiz (fiber N L) n f) :
    ∃ z : fiber N L, z ≠ 0 ∧ (f / z^n) ∈ v ∧ (f / z^n)⁻¹ ∈ v




def Mark (N : ℕ) [NeZero N] {p : Primes} (w : V p) (G : ℂ⟦X⟧) : Prop :=
  ∃ f, Rep p.val w f ∧ qxp f = (puff N G)^p.val


structure Fine (L : Subfield ℂ) (N : ℕ) [NeZero N] {p : Primes}
    (w : V p) (G : ℂ⟦X⟧) : Prop where
  ink_mem : G ∈ ink L.toSubring
  integral : ∀ i, IsIntegral ℤ (coeff i (G^p.val))
  witness : ∃ f, Rep p.val w f ∧ qxp f = (puff N G)^p.val ∧ Horiz (fiber N L) p.val f

variable {N : ℕ} [NeZero N] {p : Primes} {w : V p} {G : ℂ⟦X⟧} {L : Subfield ℂ}

lemma Fine.mark (h : Fine L N w G) : Mark N w G :=
  let ⟨f,hf,e,_⟩ := h.witness
  ⟨f,hf,e⟩

lemma Mark.ne (h : Mark N w G) : G ≠ 0 := by
  obtain ⟨f,hf,e⟩ := h
  rintro rfl
  rw [map_zero,zero_pow p.prop.ne_zero] at e
  exact (map_ne_zero qxp).mpr hf.ne e

lemma Mark.kill (h : Mark N w G) : p.val • w = 0 :=
  let ⟨_,hf,_⟩ := h
  hf.kill


open NumberField in
private lemma constant_apart [NumberField L] {q}
    {P : (stock L q)⟦X⟧} (hP : Prime P) (hs : slanted P)
    {c : ℂ} (hc : c ∈ L) : qxp (constX c) ∈ apart (port N (stock L q)) hP := by
  obtain ⟨x,y,hy,e⟩ := IsFractionRing.div_surjective (𝓞 L) (⟨c,hc⟩ : L)
  have sub (a : 𝓞 L) : lamp L a ∈ stock L q :=
    mem_stock.mpr ⟨lamp_mem a, atP_of (lamp_integral a)⟩
  have hn : lamp L y ≠ 0 := (map_ne_zero_iff _ lamp_injective).mpr
    (nonZeroDivisors.ne_zero hy)
  have e' : lamp L x / lamp L y = c := by
    change L.subtype _ / L.subtype _ = c
    rw [← map_div₀,e]
    rfl
  refine ⟨C ⟨_,sub x⟩, C ⟨_,sub y⟩,
    hs _ (fun h => hn (congrArg Subtype.val h)),?_⟩
  rw [qxp_constX, port, RingHom.comp_apply, map_C, RingHom.comp_apply,map_C,
    puff_C,puff_C,← map_mul]
  exact congrArg HahnSeries.C ((div_eq_iff hn).mp e').symm


lemma Fine.fleck [Canvas] [NumberField L] (h : Fine L N w G)
    (hN : 3 ≤ N) (hL : HasRoots L N) (q : Primes) :
    ∃ b, Fleck (stock L q) p.val 1 (G^p.val) b := by
  have : G^p.val ∈ ink (stock L q) :=
    mem_ink.mpr fun i => mem_stock.mpr
      ⟨mem_ink.mp (pow_mem h.ink_mem _) i, atP_of (h.integral i)⟩
  obtain ⟨A,ha⟩ := this
  have hn : A ≠ 0 := fun e => pow_ne_zero p.val h.mark.ne (by rw [← ha,e,map_zero])
  rw [← ha]
  refine origin_fleck p.prop.ne_zero hn ?_
  obtain ⟨f,_,e,hf⟩ := h.witness
  let y : fiber N L := ⟨f,hf.mem⟩
  let j := qxp.toRingHom.comp (fiber N L).subtype
  have fr (z) : fraction (port N (stock L q)) (j z) :=
    Canvas.frac hN hL q z.property
  intro P hP hs
  obtain ⟨z,nz,hz,hz'⟩ := Canvas.horizontal hN hL
    (apartVal port_inj hP fr) (fun _ hc => constant_apart hP hs hc) y hf
  have ny : y ≠ 0 := fun e => hf.ne (congrArg Subtype.val e)
  change j (_⁻¹) ∈ apart _ hP at hz'
  rw [map_inv₀] at hz'
  refine cavity_apart port_inj hP (fr z) hz hz'
    ((map_ne_zero j).mpr (div_ne_zero ny (pow_ne_zero _ nz))) ?_
  rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ nz),
    port, RingHom.comp_apply, ha, map_pow, ← e]
  rfl


lemma stock_mono {E : Subfield ℂ} (q) (hle : L ≤ E) : stock L q ≤ stock E q :=
  fun _ h => mem_stock.mpr ⟨hle (mem_stock.mp h).1,(mem_stock.mp h).2⟩

lemma Mark.zero (h : Mark N (0 : V p) G) : ∃ g, qxp g = puff N G := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,rfl⟩ := hf.of_zero
  have hg' : qxp g ^ p.val ≠ 0 := by
    rw [← map_pow]; exact (map_ne_zero _).mpr hf.ne
  rw [map_pow] at e
  have he : (puff N G / qxp g) ^ p.val = 1 := by
    rw [div_pow,← e,div_self hg']
  have : NeZero p.val := ⟨p.prop.ne_zero⟩
  have hp := (Complex.isPrimitiveRoot_exp p.val p.prop.ne_zero).map_of_injective
    (qxp.toRingHom.comp constX).injective
  obtain ⟨i,_,ei⟩ := hp.eq_pow_of_pow_eq_one he
  refine ⟨(constX (Complex.exp (2 * Real.pi * Complex.I / p.val)))^i*g, ?_⟩
  rw [map_mul,map_pow]
  exact ((div_eq_iff (fun e => hg' (by rw [e, zero_pow p.prop.ne_zero]))).mp ei.symm).symm


lemma Mark.clean [Canvas] [NumberField L] (h : Mark N (0 : V p) G)
    (hg : G ∈ ink L.toSubring) (hpow : G^p.val ∈ ink (stock L p)) :
    G ∈ ink (stock L p) := by
  obtain ⟨g,e⟩ := h.zero
  obtain ⟨m,hm,hgm⟩ := full_cover g
  let d : ℕ+ := ⟨3*m, by omega⟩
  obtain ⟨E,hE,hle,hr,_⟩ := adjoin_mu L (N*d)
  have hge : g ∈ fiber (N*d) E := ⟨full_mono
    (dvd_mul_of_dvd_right (dvd_mul_left m 3) N) hgm,
    based_mono hle (puff_based hg e)⟩
  have hd : 3 ≤ N*d := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (NeZero.pos N))
    exact Nat.le_mul_of_pos_right _ hm
  have ht : expand d.val d.pos.ne' G ∈ ink (stock E p) := by
    apply ink_of_fraction_root (puff_inj (N:=N*d)) p.prop.ne_zero
    · rw [puff_expand, ← e]
      exact Canvas.frac hd hr p hge
    · rw [← map_pow]
      exact ink_expand (ink_mono (stock_mono p hle) hpow) _ _
  refine mem_ink.mpr fun i => ?_
  have hi := mem_ink.mp ht (d.val*i)
  rw [coeff_expand,ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ d.pos] at hi
  exact mem_stock.mpr ⟨mem_ink.mp hg i,(mem_stock.mp hi).2⟩

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Separation -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

section

open Polynomial IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]


private lemma trace_root [FiniteDimensional K E] {p : ℕ} (hp : p.Prime)
    {x : E} {a : K} (hx : x^p = algebraMap K E a)
    (ha : ∀ b : K, b^p ≠ a) :
    Algebra.trace K E x = 0 := by
  have m : X^p - C a = minpoly K x :=
    minpoly.eq_of_irreducible_of_monic
      ((X_pow_sub_C_irreducible_iff_of_prime hp).mpr ha)
      (by rw [map_sub,map_pow,aeval_X,aeval_C,hx,sub_self])
      (monic_X_pow_sub_C _ hp.ne_zero)
  have hb := hp.one_lt
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, ← m, nextCoeff_of_natDegree_pos,
    natDegree_X_pow_sub_C, coeff_sub, coeff_X_pow, coeff_C,
    ite_eq_right (by omega), ite_eq_right (by omega), sub_self, neg_zero, mul_zero]
  rw [natDegree_X_pow_sub_C]
  exact hp.pos

private lemma separate {p : ℕ} (hp : p.Prime) [CharZero K]
    {ι : Type*} [Fintype ι] (x : ι → E) (a : ι → K)
    (hne : ∀ i, x i ≠ 0) (hx : ∀ i, x i^p = algebraMap K E (a i))
    (ha : ∀ i j, i ≠ j → ∀ b : K, b^p ≠ a i / a j)
    (c : ι → K) (e : ∑ i, algebraMap K E (c i) * x i = 0)
    (j : ι) : c j = 0 := by
  let L := adjoin K (Set.range x)
  have : FiniteDimensional K L :=
    finiteDimensional_adjoin (by
      rintro _ ⟨i,rfl⟩
      exact IsIntegral.of_pow hp.pos (by rw [hx]; exact isIntegral_algebraMap))


  let X' (i : ι) : L := ⟨x i, subset_adjoin K _ (Set.mem_range_self _)⟩
  have hX (i) : (X' i)^p = algebraMap K L (a i) := Subtype.ext (hx i)
  have hXj : X' j ≠ 0 := fun h => hne j (congrArg L.val h)
  have h : Algebra.trace K L (∑ i, c i • (X' i / X' j)) = 0 := by
    refine Eq.trans ?_ (map_zero (Algebra.trace K L))
    congr 1
    apply L.val.injective
    simp only [Algebra.smul_def,map_sum,map_mul,map_div₀,map_zero,
      ← mul_div_assoc,← Finset.sum_div]
    exact (congrArg (· / x j) e).trans (zero_div _)
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · rw [div_self hXj,Algebra.smul_def, mul_one,Algebra.trace_algebraMap,
      nsmul_eq_mul,mul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast Module.finrank_pos.ne')
  · intro i _ hn
    rw [map_smul, trace_root hp (ha:=ha i j hn), smul_zero]
    rw [div_pow,hX,hX,map_div₀]
end


open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

variable {N : ℕ} [NeZero N] {p : Primes}

private lemma powers {D : ℂ⟦X⟧} (hd : D ≠ 0) (hz : constantCoeff D = 0)
    {k : ℕ} (c : Fin k → ℤ) (e : ∑ i, (c i : ℂ⟦X⟧) * D^i.val = 0) :
    ∀ i, c i = 0 := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    rw [Fin.sum_univ_succ] at e
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,
      ← mul_assoc,← Finset.sum_mul] at e
    have e' := congrArg constantCoeff e
    rw [map_add,map_mul,hz,mul_zero,add_zero,map_intCast,map_zero] at e'
    have c₀ : c 0 = 0 := by exact_mod_cast e'
    rw [c₀,Int.cast_zero,zero_add,mul_eq_zero] at e
    exact Fin.cases c₀ (ih _ (e.resolve_right hd))


lemma separate_columns {ι : Type*} [Fintype ι] (w : ι → V p)
    (hw : Function.Injective w) (G : ι → ℂ⟦X⟧) (hg : ∀ i, Mark N (w i) (G i))
    {D : ℂ⟦X⟧} (hd : D ≠ 0) (hz : constantCoeff D = 0)
    (hx : ∃ x, qxp x = puff N D) (k : ℕ) (c : ι × Fin k → ℤ)
    (e : ∑ i, c i * (D^i.2.val * G i.1) = 0) : ∀ i, c i = 0 := by
  obtain ⟨x,hx⟩ := hx
  let : Algebra X Series := qxp.toRingHom.toAlgebra
  choose a ha ea using (fun i => hg i)
  let v (i) : X := ∑ j : Fin k, c (i,j) * x^j.val
  have hv : ∀ i, v i = 0 := by
    apply separate p.prop (fun i => puff N (G i)) a
    · exact fun i => (map_ne_zero_iff _ puff_inj).mpr ((hg i).ne)
    · exact fun i => (ea i).symm
    · exact fun i j h b e => h (hw (((ha i).eq_iff (ha j) p.prop.ne_zero).mpr ⟨b,e⟩))
    · change ∑ i, qxp (v i) * _ = 0
      rw [Fintype.sum_prod_type] at e
      simpa only [v,map_sum, map_mul,map_pow,map_intCast,hx,Finset.sum_mul,
        mul_assoc,map_zero] using congrArg (puff N) e
  rintro ⟨i,j⟩
  refine powers hd hz (fun j => c (i,j)) ?_ j
  apply puff_inj (N:=N)
  simpa only [v,map_sum,map_mul,map_pow,map_intCast,map_zero,hx] using congrArg qxp (hv i)

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

