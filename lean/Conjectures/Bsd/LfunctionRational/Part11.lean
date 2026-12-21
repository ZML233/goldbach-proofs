import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part10
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Telescoping -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable {M N : ℕ}

def down (d : N ∣ M) := ZMod.castHom d (ZMod N)

def shuttle (d : N ∣ M) : ZMod N →+ ZMod M :=
  ZMod.lift N ⟨(AddMonoidHom.mulLeft (↑(M/N) : ZMod M)).comp (Int.castAddHom _),
    by
      change (↑(M/N) : ZMod M) * ((N:ℤ):ZMod M) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, Nat.div_mul_cancel d, ZMod.natCast_self]⟩

lemma shuttle_int (d : N ∣ M) (x : ℤ) :
    shuttle d x = ↑(M/N) * (x : ZMod M) :=
  ZMod.lift_castAddHom _ _ _

lemma shuttle_nat (d : N ∣ M) (x : ℕ) :
    shuttle d x = ↑(M/N) * (x : ZMod M) := by simpa using shuttle_int d x

lemma shuttle_down (d : N ∣ M) (x : ZMod M) :
    shuttle d (down d x) = ↑(M/N) * x := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, shuttle_int]

lemma shuttle_val [NeZero N] (d : N ∣ M) (x : ZMod N) :
    shuttle d x = ↑(M/N) * (x.val : ZMod M) := by
  rw [← shuttle_nat, ZMod.natCast_zmod_val]

def hoist (d : N ∣ M) : Col N →+ Col M :=
  AddMonoidHom.prodMap (shuttle d) (shuttle d)

def lower (d : N ∣ M) : Col M →+ Col N :=
  AddMonoidHom.prodMap (down d).toAddMonoidHom (down d).toAddMonoidHom

lemma hoist_fst (d : N ∣ M) (P) : (hoist d P).1 = shuttle d P.1 := rfl
lemma hoist_snd (d : N ∣ M) (P) : (hoist d P).2 = shuttle d P.2 := rfl
lemma lower_fst (d : N ∣ M) (P) : (lower d P).1 = down d P.1 := rfl
lemma lower_snd (d : N ∣ M) (P) : (lower d P).2 = down d P.2 := rfl

lemma enlarge_eq [NeZero N] (d : N ∣ M) (P) :
    enlarge M P = hoist d P :=
  Prod.ext (shuttle_val d P.1).symm (shuttle_val d P.2).symm

lemma lower_surj (d : N ∣ M) : Function.Surjective (lower d) := by
  intro P
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective d P.1
  obtain ⟨y,hy⟩ := ZMod.castHom_surjective d P.2
  exact ⟨(x,y), Prod.ext hx hy⟩

lemma hoist_lower (d : N ∣ M) (P) :
    hoist d (lower d P) = (M/N) • P := by
  ext <;> simp [hoist_fst, hoist_snd, lower_fst, lower_snd, shuttle_down, nsmul_eq_mul]

lemma lower_hoist (d : N ∣ M) (P) :
    lower d (hoist d P) = (M/N) • P := by
  obtain ⟨P,rfl⟩ := lower_surj d P
  rw [hoist_lower, map_nsmul]

lemma col_kill (P : Col N) : N • P = 0 := by
  ext <;> simp [nsmul_eq_mul]

lemma lower_spin (d : N ∣ M) (g) (P) :
    lower d (spin g P) = spin (GL2.map (down d) g) (lower d P) := by
  ext <;> simp [spin_fst, spin_snd, lower_fst, lower_snd]

lemma spin_hoist (d : N ∣ M) (g) (P) :
    spin g (hoist d P) = hoist d (spin (GL2.map (down d) g) P) := by
  obtain ⟨P,rfl⟩ := lower_surj d P
  rw [← lower_spin, hoist_lower, hoist_lower, map_nsmul]

lemma down_trans {L : ℕ} (d : N ∣ M) (e : M ∣ L) (x) :
    down d (down e x) = down (d.trans e) x := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  simp

lemma lower_trans {L : ℕ} (d : N ∣ M) (e : M ∣ L) (P) :
    lower d (lower e P) = lower (d.trans e) P :=
  Prod.ext (down_trans d e _) (down_trans d e _)

lemma hoist_trans {L : ℕ} (d : N ∣ M) (e : M ∣ L) (P) :
    hoist e (hoist d P) = hoist (d.trans e) P := by
  obtain ⟨P,rfl⟩ := lower_surj (d.trans e) P
  rw [hoist_lower, ← lower_trans d e, hoist_lower, map_nsmul, hoist_lower,
    ← mul_smul, mul_comm, ← Nat.mul_div_assoc _ d, Nat.div_mul_cancel e]

lemma index_pos [NeZero M] (d : N ∣ M) : 0 < M/N :=
  Nat.pos_of_ne_zero fun e => NeZero.ne M (by
    simpa [e] using (Nat.div_mul_cancel d).symm)

variable [NeZero N] [NeZero M]

lemma down_res (d : N ∣ M) (k) :
    GL2.map (down d) (KA.res M k) = KA.res N k :=
  KA.cast_res d k

lemma lower_sail (d : N ∣ M) (k) (P) :
    lower d (sail k P) = sail k (lower d P) := by rw [sail, lower_spin, down_res]

lemma sail_hoist (d : N ∣ M) (k) (P) :
    sail k (hoist d P) = hoist d (sail k P) := by rw [sail, spin_hoist, down_res]

lemma val_shuttle (d : N ∣ M) (x) :
    (shuttle d x).val = (M/N) * x.val := by
  rw [shuttle_val, ← Nat.cast_mul, ZMod.val_natCast_of_lt]
  exact (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (index_pos d)).trans_eq
    (Nat.div_mul_cancel d)

lemma shuttle_inj (d : N ∣ M) : Function.Injective (shuttle d) := by
  intro x y e
  have h := congrArg ZMod.val e
  rw [val_shuttle, val_shuttle] at h
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (index_pos d) h)

lemma hoist_inj (d : N ∣ M) : Function.Injective (hoist d) := by
  intro x y e
  exact Prod.ext (shuttle_inj d (congrArg Prod.fst e)) (shuttle_inj d (congrArg Prod.snd e))

lemma hoist_ne (d : N ∣ M) {P} (h : P ≠ 0) : hoist d P ≠ 0 := by
  simpa only [map_zero] using (hoist_inj d).ne h

lemma Apart.lift {P Q} (h : Apart P Q) (d : N ∣ M) : Apart (hoist d P) (hoist d Q) where
  left := hoist_ne d h.left
  right := hoist_ne d h.right
  sum := by rw [← map_add]; exact hoist_ne d h.sum
  diff := by rw [← map_sub]; exact hoist_ne d h.diff

open ZMod (stdAddChar)

omit [NeZero N] in
lemma divide_index (d : N ∣ M) (z : ℂ) :
    (↑(M/N) * z) / (M:ℂ) = z / (N:ℂ) := by
  have hn : N ≠ 0 := by rintro rfl; simp [NeZero.ne] at d
  rw [div_eq_div_iff (by simp [NeZero.ne]) (by simp [hn]), mul_comm _ z, mul_assoc,
    ← Nat.cast_mul, Nat.div_mul_cancel d]

lemma char_shuttle (d : N ∣ M) (x) :
    stdAddChar (shuttle d x) = stdAddChar x := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  rw [shuttle_int, ← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, Int.cast_mul, Int.cast_natCast, mul_left_comm, divide_index d]

lemma dewdrop_hoist (d : N ∣ M) (P) : dewdrop (hoist d P) = dewdrop P := by
  simp only [dewdrop, hoist_fst, hoist_snd, char_shuttle,
    (shuttle_inj d).eq_iff' (map_zero _)]

lemma arg_hoist (d : N ∣ M) (P) :
    arg (asRow (hoist d P)) = arg (asRow P) := by
  funext τ
  simp [arg, asRow, hoist_fst, hoist_snd, ← map_neg, val_shuttle,
    mul_assoc, ← mul_add, divide_index d]

lemma tx_hoist (d : N ∣ M) (P) : tx (hoist d P) = tx P := by
  funext τ
  rw [tx, tx, torsion, torsion, arg_hoist]

lemma ratio_hoist (d : N ∣ M) (P Q R S) :
    ratio (hoist d P) (hoist d Q) (hoist d R) (hoist d S) = ratio P Q R S := by
  simp only [ratio, tx_hoist]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Stout -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

def Stout (q : Primes) {N} (P : Col N) : Prop :=
  ∃ (b m : ℕ), ¬ q.val ∣ b ∧ b • m • P = 0 ∧ m • P ≠ 0

structure Pair (q : Primes) {N} (P Q : Col N) : Prop where
  left : Stout q P
  right : Stout q Q
  sum : Stout q (P+Q)
  diff : Stout q (P-Q)

variable {q : Primes} {N M : ℕ} {P Q R S : Col N} {v : AbsoluteValue ℂ ℝ}

namespace Stout

lemma ne (h : Stout q P) : P ≠ 0 := by
  rintro rfl
  simp [Stout] at h

lemma tame (hq : ¬ q.val ∣ N) (h : P ≠ 0) : Stout q P :=
  ⟨N,1,hq,col_kill _,by simpa⟩

lemma from_mul {b : ℕ} (hq : ¬ q.val ∣ b) (h : b • P = 0) (hn : P ≠ 0) :
    Stout q P :=
  ⟨b,1,hq,by rw [one_smul, h],by simpa⟩

lemma neg (h : Stout q P) : Stout q (-P) := by
  simpa only [Stout, smul_neg, Ne, neg_eq_zero] using h

lemma map (h : Stout q P) (f : Col N →+ Col M) (hf : Function.Injective f) :
    Stout q (f P) := by
  simpa only [Stout, ← map_nsmul, Ne, hf.eq_iff' (map_zero f)] using h

lemma rotate (h : Stout q P) (g) : Stout q (spin g P) :=
  h.map _ (spin_injective g)

variable [NeZero N] [NeZero M]

lemma lift (h : Stout q P) (d : N ∣ M) : Stout q (hoist d P) :=
  h.map _ (hoist_inj d)

lemma of_lower (d : M ∣ N) (hq : ¬ q.val ∣ M) (h : lower d P ≠ 0) :
    Stout q P := by
  refine ⟨M,N/M,hq,?_⟩
  rw [← hoist_lower d, ← map_nsmul, col_kill, map_zero]
  exact ⟨rfl,hoist_ne d h⟩

lemma unit (h : Stout q P) (hv : Reduces v q) : v (dewdrop P) = 1 := by
  rw [dewdrop]
  split
  next e =>
    obtain ⟨b,m,hq,hz,hn⟩ := h
    apply ice_tame_power (m := m) hv hq
    · rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow,
        ← Prod.smul_fst, ← Prod.smul_fst, hz, Prod.fst_zero, AddChar.map_zero_eq_one]
    · rw [← AddChar.map_nsmul_eq_pow]
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N)), ← Prod.smul_fst]
      exact ZMod.injective_stdAddChar.ne fun t => hn (Prod.ext t (by simp [e]))
  exact map_one _

end Stout

lemma Apart.tame (h : Apart P Q) (hq : ¬ q.val ∣ N) : Pair q P Q :=
  ⟨.tame hq h.left, .tame hq h.right, .tame hq h.sum, .tame hq h.diff⟩

namespace Pair

lemma apart (h : Pair q P Q) : Apart P Q :=
  ⟨h.left.ne, h.right.ne, h.sum.ne, h.diff.ne⟩

lemma map (h : Pair q P Q) (f : Col N →+ Col M) (hf : Function.Injective f) :
    Pair q (f P) (f Q) where
  left := h.left.map f hf
  right := h.right.map f hf
  sum := by rw [← map_add]; exact h.sum.map f hf
  diff := by rw [← map_sub]; exact h.diff.map f hf

lemma rotate (h : Pair q P Q) (g) : Pair q (spin g P) (spin g Q) :=
  h.map _ (spin_injective g)

variable [NeZero N]

lemma lift [NeZero M] (h : Pair q P Q) (d : N ∣ M) :
    Pair q (hoist d P) (hoist d Q) :=
  h.map _ (hoist_inj d)

lemma bead_unit (h : Pair q P Q) (hv : Reduces v q) : bead v P Q = 1 := by
  rw [bead, h.left.unit hv, h.right.unit hv, h.sum.unit hv, h.diff.unit hv]
  simp

variable [Weighted]

lemma gauss (h : Pair q P Q) (d : Pair q R S) (hv : Reduces v q) :
    gaussV v (ratio P Q R S) = 1 := by
  rw [gauss_ratio hv.nonarch h.apart d.apart, h.bead_unit hv, d.bead_unit hv, div_one]

lemma flake (h : Pair q P Q) (d : Pair q R S) (hv : Reduces v q) :
    Flake v (ratio P Q R S) := by
  apply Flake.make hv.nonarch (fun _ => (bright_ratio h.apart d.apart).inside)
  rintro a ⟨k,e⟩
  rw [smul_ratio e.symm h.left.ne h.right.ne d.apart]
  exact (h.rotate _).gauss (d.rotate _) hv

end Pair



def east (N : ℕ) : Col N := (1,0)
def north (N : ℕ) : Col N := (0,1)
def both (N : ℕ) : Col N := (1,1)

lemma one_mod (h : 3 ≤ N) : (1 : ZMod N) ≠ 0 := by
  rw [← Nat.cast_one, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma double_mod (h : 3 ≤ N) : (1 : ZMod N) + 1 ≠ 0 := by
  rw [← Nat.cast_one, ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma apart_std (h : 3 ≤ N) : Apart (east N) (north N) := by
  have g := one_mod h
  constructor
  · exact fun e => g (congrArg Prod.fst e)
  · exact fun e => g (congrArg Prod.snd e)
  · exact fun e => g (by simpa [east,north] using congrArg Prod.fst e)
  · exact sub_ne_zero.mpr fun e => g (congrArg Prod.fst e)

lemma apart_east (h : 3 ≤ N) : Apart (both N) (east N) where
  left e := one_mod h (congrArg Prod.snd e)
  right := (apart_std h).left
  sum e := one_mod h (by simpa [both,east] using congrArg Prod.snd e)
  diff := sub_ne_zero.mpr fun e => one_mod h (congrArg Prod.snd e)

lemma apart_north (h : 3 ≤ N) : Apart (both N) (north N) where
  left := (apart_east h).left
  right := (apart_std h).right
  sum e := one_mod h (by simpa [both,north] using congrArg Prod.fst e)
  diff := sub_ne_zero.mpr fun e => one_mod h (congrArg Prod.fst e)

lemma east_add (h : 3 ≤ N) : east N + east N ≠ 0 :=
  fun e => double_mod h (congrArg Prod.fst e)

lemma north_add (h : 3 ≤ N) : north N + north N ≠ 0 :=
  fun e => double_mod h (congrArg Prod.snd e)

lemma lower_east (d : N ∣ M) : lower d (east M) = east N :=
  Prod.ext (map_one (down d)) (map_zero (down d))

lemma lower_north (d : N ∣ M) : lower d (north M) = north N :=
  Prod.ext (map_zero (down d)) (map_one (down d))

lemma spin_detect {g : GL2 (ZMod N)}
    (h : spin g (east N) = east N) (h' : spin g (north N) = north N) : g = 1 := by
  simp [Prod.ext_iff, east, north, spin_fst, spin_snd] at h h'
  exact GL2.ext h.1 h'.1 h.2 h'.2

lemma sail_level [NeZero N] {k : KA} (hk : k ∈ (Level.full N).ka) (P : Col N) :
    sail k P = P := by rw [sail,(Level.mem_full ..).mp hk,spin_one]

lemma sail_level_hoist [NeZero N] [NeZero M] {k : KA} (hk : k ∈ (Level.full N).ka)
    (d : N ∣ M) (P) : sail k (hoist d P) = hoist d P := by
  rw [sail_hoist,sail_level hk]



lemma changed_column [NeZero N] [NeZero M] (d : M ∣ N) (hM : 3 ≤ M)
    {k : KA} (hk : k ∈ (Level.full M).ka) (h : KA.res N k ≠ 1) :
    ∃ P : Col N, Apart (sail k P) P := by
  obtain ⟨P,hP,hd⟩ : ∃ P : Col N, sail k P ≠ P ∧ lower d P + lower d P ≠ 0 := by
    by_cases e : sail k (east N) = east N
    · exact ⟨north N, fun f => h (spin_detect e f), by rw [lower_north]; exact north_add hM⟩
    · exact ⟨east N, e, by rw [lower_east]; exact east_add hM⟩
  have hn : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  refine ⟨P, spin_ne _ hn, hn, fun e => hd ?_, sub_ne_zero.mpr hP⟩
  simpa only [map_add, lower_sail, sail_level hk, map_zero] using congrArg (lower d) e

lemma detect_tame [Weighted] {b} (hb : Pedestal b) (hv : Reduces v q)
    (d : b ∣ N) (hq : ¬ q.val ∣ N) {K} (hK : HasRoots K N)
    {a : CX} (ha : a.ga ∈ (Level.full b).ga) (h : a.ga ∉ (Level.full N).ga) :
    ∃ f ∈ fiber N K, a • f ∈ fiber N K ∧ Flake v f ∧ Flake v (a • f - f) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  have : NeZero N := ⟨by rintro rfl; exact hq (dvd_zero _)⟩
  obtain ⟨k,hk,e⟩ := (Level.mem_ga ..).mp ha
  obtain ⟨P,hP⟩ := changed_column d hb.large hk (fun he =>
    h ((Level.mem_ga ..).mpr ⟨k,(Level.mem_full ..).mpr he,e⟩))
  have hs := (apart_std hb.large).lift d
  have g := sub_ne_zero.mp hP.diff
  have ht : Apart P (hoist d (east b)) := by
    refine ⟨hP.right, hs.left, fun h => g ?_, fun h => g ?_⟩
    · rw [eq_neg_of_add_eq_zero_left h, map_neg, sail_level_hoist hk]
    · rw [sub_eq_zero.mp h, sail_level_hoist hk]
  refine ⟨_, ratio_mem hK hP.right hs.left hs, ?_⟩
  rw [smul_ratio e.symm hP.right hs.left hs, sail_level_hoist hk, sail_level_hoist hk,
    sub_ratio hP.left hP.right hs.left hs]
  exact ⟨ratio_mem hK hP.left hs.left hs, (ht.tame hq).flake (hs.tame hq) hv,
    (hP.tame hq).flake (hs.tame hq) hv⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Still -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open ModularGroup

def Still (b : ℕ) (γ : SG) : Prop := (sg (ZMod b) γ).c = 0

variable {b : ℕ} {γ δ : SG}

namespace Still

lemma one : Still b 1 := by rw [Still,map_one,GL2.one_c]

lemma mul (h : Still b γ) (h' : Still b δ) : Still b (γ*δ) := by
  rw [Still,map_mul,GL2.mul_c,h,h',zero_mul,mul_zero,add_zero]

lemma inv (h : Still b γ) : Still b γ⁻¹ := by
  rw [Still,map_inv,GL2.inv_c,h,neg_zero,mul_zero]

lemma inv_iff : Still b γ⁻¹ ↔ Still b γ :=
  ⟨fun h => inv_inv γ ▸ h.inv, inv⟩

lemma right (h : Still b γ) : Still b (δ*γ) ↔ Still b δ :=
  ⟨fun e => mul_inv_cancel_right δ γ ▸ e.mul h.inv, fun e => e.mul h⟩

lemma t : Still b T := by
  rw [Still,sg_c]
  exact Int.cast_zero

lemma not_s (hb : Pedestal b) : ¬ Still b S := by
  rw [Still,sg_c, show S.val 1 0 = 1 by rfl, Int.cast_one]
  exact one_mod hb.large

lemma by_s : Still b (γ*S⁻¹) ↔ (sg (ZMod b) γ).d = 0 := by
  have e : sg (ZMod b) S = GL2.turn := by
    apply GL2.ext
    · exact Int.cast_zero
    · change ((-1:ℤ) : ZMod b) = -1; simp
    · exact Int.cast_one
    · exact Int.cast_zero
  rw [Still,map_mul,map_inv,e,GL2.mul_c,GL2.inv_a,GL2.inv_c]
  simp

lemma units (hb : Pedestal b) :
    ∀ x y : ZMod b, x*y=1 → x=y ∧ (y=1 ∨ y= -1) := by
  rcases hb with rfl | rfl <;> decide

lemma diag (h : Still b γ) (hb : Pedestal b) :
    let g := sg (ZMod b) γ
    g.a = g.d ∧ (g.d = 1 ∨ g.d = -1) := by
  apply units hb
  have e := congrArg Units.val (det_sg (ZMod b) γ)
  rwa [GL2.val_det,h,mul_zero,sub_zero] at e

open scoped Matrix

lemma upper (h : Still b γ) (hb : Pedestal b) :
    ∃ δ r, sg (ZMod b) δ = sg (ZMod b) γ ∧ Line (sgQ δ) 1 r := by
  let g := sg (ZMod b) γ
  obtain ⟨ha,hd⟩ := h.diag hb
  obtain ⟨D,u,v⟩ : ∃ D : ℤ, D*D=1 ∧ (D : ZMod b) = g.d := by
    rcases hd with e|e
    · exact ⟨1, by decide, (Int.cast_one ..).trans e.symm⟩
    · exact ⟨-1, by decide, by simp [g,e]⟩
  obtain ⟨B,w⟩ := ZMod.intCast_surjective g.b
  let δ : SG := ⟨!![D,B; 0,D], by simpa [Matrix.det_fin_two]⟩
  refine ⟨δ, (B:ℚ)/D, ?_, ?_⟩
  · apply GL2.ext
    · exact v.trans ha.symm
    · exact w
    · rw [h]; exact Int.cast_zero
    · exact v
  · have dn : D ≠ 0 := fun e => zero_ne_one ((zero_mul D).symm.trans
      (show 0 * D = 1 by rw [← e,u]))
    have l := line_of_upper (sgQ δ) Int.cast_zero
    change Line (sgQ δ) ((D : ℚ) / D) ((B : ℚ) / D) at l
    rwa [div_self (show (D : ℚ) ≠ 0 by exact_mod_cast dn)] at l

lemma preserves (h : Still b γ) (hb : Pedestal b) {x} (hx : x ∈ full b) :
    far (sgAct γ x) = far x := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨δ,r,e,l⟩ := h.inv.upper hb
  have hγ : sg (ZMod b) γ = sg (ZMod b) δ⁻¹ := by rw [map_inv,e,map_inv,inv_inv]
  have l' : Line (sgQ δ⁻¹)⁻¹ 1 r := by rw [map_inv,inv_inv]; exact l
  have z (j) : (qxp (sgAct δ⁻¹ x)).coeff j = 0 ↔ (qxp x).coeff j = 0 := by
    have f := l'.coeff x j
    rw [one_mul] at f
    rw [sgAct,f,mul_eq_zero,or_iff_right (Complex.exp_ne_zero _)]
  rw [sgAct_congr hx hγ, far_def, far_def]
  congr 1
  exact eq_of_forall_le_iff (fun c => by simp_rw [HahnSeries.le_orderTop_iff_forall,z])

end Still

noncomputable def flag (b : ℕ) (γ : SG) : ℕ := if (sg (ZMod b) γ).c = 0 then 1 else 0

lemma Still.flag (h : Still b γ) : FieldChart.flag b γ = 1 := ite_eq_left h

lemma flag_zero (h : ¬ Still b γ) : flag b γ = 0 := ite_eq_right h

lemma flag_right (h : Still b γ) : flag b (δ*γ) = flag b δ := by
  by_cases e : Still b δ
  · rw [e.flag,(e.mul h).flag]
  · rw [flag_zero e,flag_zero (h.right.not.mpr e)]

def charge (b : ℕ) (γ : SG) : ℝ := notch b ^ flag b γ

lemma charge_pos (b : ℕ) (γ : SG) : 0 < charge b γ :=
  pow_pos (Real.exp_pos _) _

lemma Still.charge_eq (h : Still b γ) : charge b γ = notch b := by
  rw [charge,h.flag,pow_one]

lemma charge_one (h : ¬ Still b γ) : charge b γ = 1 := by
  rw [charge,flag_zero h,pow_zero]

lemma charge_ge [NeZero b] (γ : SG) : 1 ≤ charge b γ :=
  one_le_pow₀ (notch_gt b).le

private lemma span_pattern (hb : Pedestal b) :
    ∀ c d : ZMod b,
      (c = 0 → d = 1 ∨ d = -1) →
      (d = 0 → c = 1 ∨ c = -1) →
      min (spanZ (c+d)) (spanZ c) + (if c = 0 then 1 else 0) =
        min (spanZ (c+d)) (spanZ d) + (if d = 0 then 1 else 0) := by
  rcases hb with rfl|rfl <;> decide

lemma span_profile (hb : Pedestal b) (γ) :
    let g := sg (ZMod b) γ
    let P := spin g (both b)
    span2 P (spin g (east b)) + flag b γ =
      span2 P (spin g (north b)) + flag b (γ*S⁻¹) := by
  intro g P
  have e : flag b (γ*S⁻¹) = if g.d = 0 then 1 else 0 := by
    split
    next h => exact (Still.by_s.mpr h).flag
    next h => exact flag_zero (Still.by_s.not.mpr h)
  have u (h : g.d = 0) : g.c = 1 ∨ g.c = -1 := by
    have v : -g.b * g.c = 1 := by
      have det : (g.det : ZMod b) = 1 := by rw [show g.det = 1 from det_sg ..]; rfl
      rw [GL2.val_det,h,mul_zero,zero_sub] at det
      rw [neg_mul,det]
    exact (Still.units hb _ _ v).2
  rw [e,flag]
  simpa only [P,span2,spin_snd,both,east,north,mul_one,mul_zero,add_zero,zero_add] using
    span_pattern hb g.c g.d (fun h => (Still.diag h hb).2) u

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.Algebra.Order.MultiplicationBounds -/
section
section

namespace OAI.OrderedMultiplication

variable {M : Type*} [MonoidWithZero M] [Preorder M] {a b : M}

theorem mul_le_one_of_nonneg_right [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

theorem mul_lt_one_of_left_lt [PosMulMono M]
    (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  (mul_le_of_le_one_right ha₀ hb).trans_lt ha

theorem mul_lt_one_of_right_lt [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b < 1) : a * b < 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans_lt hb

end OAI.OrderedMultiplication
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Pencil -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open Polynomial


structure Pencil (N : ℕ) (t : X) : Prop where
  mem : t ∈ full N
  far_eq : far t = notch N
  only (w) (hw : XPlace w) (hp : 1 < w t) : Agree (full N) w far

variable {N : ℕ} [NeZero N] {t x : X} {K : Subfield ℂ} {w : AbsoluteValue X ℝ}

lemma Pencil.pole (h : Pencil N t) : 1 < far t := h.far_eq.symm ▸ notch_gt N

lemma Pencil.poly [Weighted] (h : Pencil N t) (hx : x ∈ full N)
    (hbound : ∀ w, XPlace w → w t ≤ 1 → w x ≤ 1) :
    ∃ p : Polynomial ℂ, aeval t p = x := by
  apply polynomial_pole (fun y => y ∈ full N ∧ ∀ w, XPlace w → w t ≤ 1 → w y ≤ 1)
    t h.far_eq (fun _ hy => hy.1) _ _ ⟨hx,hbound⟩
  · rintro y ⟨hy,hb⟩ c n
    refine ⟨sub_mem hy (mul_mem (constX_mem_full ..) (pow_mem h.mem _)),
      fun w hw ht => ?_⟩
    rw [sub_eq_add_neg]
    refine (hw.nonarch ..).trans (max_le (hb w hw ht) ?_)
    rw [w.map_neg,map_mul,map_pow]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hw.trivial_le c) (pow_nonneg (w.nonneg _) _)
      (pow_le_one₀ (w.nonneg _) ht)
  · rintro y ⟨hy,hb⟩ hfar
    simp_rw [eq_comm (b := y)]
    exact constant fun w hw =>
      (le_or_gt (w t) 1).elim (hb w hw) (fun hp => (h.only w hw hp hy).mpr hfar)


structure Coordinate (N : ℕ) (t : X) : Prop where
  mem : t ∈ full N
  transc : Transcendental ℂ t
  poly (x : X) (hx : x ∈ full N) (h : ∀ w, XPlace w → w t ≤ 1 → w x ≤ 1) :
    ∃ p : Polynomial ℂ, aeval t p = x

lemma coordinate_by_rotation [Weighted] (ht : t ∈ full N)
    {γ : SG} (h : Pencil N (sgAct γ t)) : Coordinate N t where
  mem := ht
  transc hall := by
    obtain ⟨c,rfl⟩ := const_of_alg hall
    have hp := h.pole
    rw [sgAct,ratAct_const] at hp
    exact (far_const_le _).not_gt hp
  poly x hx hb := by
    obtain ⟨p,hp⟩ := h.poly (sgAct_full hx γ) (fun w hw => hb _ (turn_place hw γ))
    let i : X →ₐ[ℂ] X := { sgAct γ with commutes' := ratAct_const _ }
    exact ⟨p, i.injective ((aeval_algHom_apply i t p).symm.trans hp)⟩

namespace Coordinate

variable [Weighted]

omit [NeZero N] in
lemma polynomial (h : Coordinate N t) (ht : t ∈ based K) (hx : x ∈ fiber N K)
    (hb : ∀ w, XPlace w → w t ≤ 1 → w x ≤ 1) :
    ∃ p : Polynomial ℂ, Here K p ∧ x = aeval t p := by
  obtain ⟨p,rfl⟩ := h.poly x hx.1 hb
  exact ⟨p,here_of_eval ht h.transc hx.2,rfl⟩

omit [NeZero N] in
private lemma clear_aux (h : Coordinate N t) (hx : x ∈ full N) {s : Set (Set X)} (hs : s.Finite)
    (hc : ∀ w, XPlace w → w t ≤ 1 → closedUnit (full N) w ∉ s → w x ≤ 1) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ x * aeval t p ∈ (aeval (R := ℂ) t).range := by
  induction s, hs using Set.Finite.induction_on generalizing x with
  | empty =>
    refine ⟨1,one_ne_zero,?_⟩
    rw [map_one,mul_one]
    exact h.poly x hx (fun w hw ht => hc w hw ht (Set.notMem_empty _))
  | @insert u s _ _ ih =>
    by_cases hex : ∃ w, XPlace w ∧ w t ≤ 1 ∧ closedUnit (full N) w = u
    swap
    · exact ih hx (fun w hw ht hw' =>
        hc w hw ht (not_or.mpr ⟨fun e => hex ⟨w,hw,ht,e⟩,hw'⟩))
    obtain ⟨w,hw,ht,rfl⟩ := hex
    obtain ⟨c,lt⟩ := residue hw ht
    have grow := (tendsto_pow_atTop_nhds_zero_of_lt_one (w.nonneg _) lt).const_mul (w x)
    rw [mul_zero] at grow
    obtain ⟨n,hn⟩ := (grow.eventually_lt_const zero_lt_one).exists
    let q := (Polynomial.X - C c)^n
    have hq : aeval t q = (t - constX c)^n := by rw [map_pow,map_sub,aeval_X,aeval_C]
    have hm := mul_mem hx (eval_full h.mem q)
    obtain ⟨p,hp,eq⟩ := ih hm (fun v hv vt nv => by
      by_cases e : closedUnit (full N) v = closedUnit (full N) w
      · rw [(Agree.ball_iff.mp e) hm,map_mul,hq,map_pow]
        exact hn.le
      rw [map_mul,hq,map_pow]
      refine OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hc v hv vt (not_or.mpr ⟨e,nv⟩)) (pow_nonneg (v.nonneg _) _)
        (pow_le_one₀ (v.nonneg _) ?_)
      rw [sub_eq_add_neg]
      apply (hv.nonarch ..).trans
      rw [v.map_neg]
      exact max_le vt (hv.trivial_le c))
    exact ⟨q*p, mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hp,
      by rw [map_mul,← mul_assoc]; exact eq⟩

lemma rational (h : Coordinate N t) (ht : t ∈ based K) (hx : x ∈ fiber N K) :
    ∃ p q : Polynomial ℂ, Here K p ∧ Here K q ∧ q ≠ 0 ∧ x = aeval t p / aeval t q := by
  apply descend_rat ht h.transc hx.2
  by_cases e : x = 0
  · exact ⟨1,one_ne_zero,by rw [e,zero_mul]; exact zero_mem _⟩
  exact h.clear_aux hx.1 (finite_support N e) (fun w hw _ hmem =>
    not_lt.mp fun gt => hmem ⟨w,⟨hw,gt.ne'⟩,rfl⟩)

end Coordinate

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Rod -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open ModularGroup

structure Rod (b : ℕ) (γ δ : SG) (x : X) : Prop extends Bright x where
  mem {K} (hK : HasRoots K b) : x ∈ fiber b K
  profile (u : SG) :
    far (sgAct u x) = charge b (u*γ⁻¹) / charge b (u*δ⁻¹)
  gauss_turn {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b) (u : SG) :
    gaussV v (sgAct u x) = 1

structure Bar (b : ℕ) (γ δ : SG) (x : X) : Prop extends Rod b γ δ x where
  separates : ¬ Still b (γ*δ⁻¹)

variable {b : ℕ} {γ δ η : SG} {x y : X}

namespace Rod

lemma full (h : Rod b γ δ x) : x ∈ full b := (h.mem (HasRoots.top _)).1

lemma mul (h : Rod b γ δ x) (h' : Rod b δ η y) : Rod b γ η (x*y) where
  toBright := h.toBright.mul h'.toBright
  mem hK := mul_mem (h.mem hK) (h'.mem hK)
  profile u := by
    rw [map_mul,map_mul,h.profile,h'.profile,
      div_mul_div_cancel₀ (charge_pos ..).ne']
  gauss_turn hv hq u := by
    rw [map_mul,map_mul,h.gauss_turn hv hq,h'.gauss_turn hv hq,mul_one]

lemma inv (h : Rod b γ δ x) : Rod b δ γ x⁻¹ where
  toBright := h.toBright.inv
  mem hK := inv_mem (h.mem hK)
  profile u := by rw [map_inv₀,map_inv₀,h.profile,inv_div]
  gauss_turn hv hq u := by rw [map_inv₀,map_inv₀,h.gauss_turn hv hq,inv_one]

lemma one (h : Still b δ) : Rod b 1 δ 1 where
  toBright := .one
  mem _ := one_mem _
  profile u := by
    have e : charge b (u * δ⁻¹) = charge b u := by rw [charge,flag_right h.inv,charge]
    rw [map_one,map_one,e,inv_one,mul_one,div_self (charge_pos ..).ne']
  gauss_turn _ _ u := by rw [map_one,map_one]

lemma gauss_id (h : Rod b γ δ x) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b) :
    gaussV v x = 1 := by simpa only [sgAct_one] using h.gauss_turn hv hq 1

lemma rotate [Weighted] [NeZero b] (h : Rod b γ δ x) (v : SG) :
    Rod b (γ * v⁻¹) (δ * v⁻¹) (sgAct v x) where
  toBright := h.toBright.rotate _
  mem hK := sgAct_fiber hK (h.mem hK) _
  profile u := by
    rw [← sgAct_mul,h.profile,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,← mul_assoc]
  gauss_turn hv hq u := by rw [← sgAct_mul,h.gauss_turn hv hq]

end Rod

variable [Weighted]

lemma bar_haupt (hb : Pedestal b) : Bar b 1 S (haupt b) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  rw [haupt,stopDelta_eq]
  change Bar _ _ _ (ratio (both b) (east b) (both b) (north b))
  have h := apart_east hb.large
  have d := apart_north hb.large
  refine { toBright := bright_ratio h d
           mem := fun hK => ratio_mem hK h.left h.right d
           profile := fun u => ?_
           gauss_turn := fun hv hq u => ?_
           separates := ?_ }
  · rw [sg_ratio u h.left h.right d,far_ratio (h.rotate _) (d.rotate _), inv_one,mul_one,
      div_eq_div_iff (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans (notch_gt b))))
        (charge_pos ..).ne',
      charge,charge,mul_comm (notch b ^ flag b u),← pow_add,← pow_add]
    rw [(span_profile hb u).symm]
  · rw [sg_ratio u h.left h.right d]
    exact ((h.rotate _).tame hq).gauss ((d.rotate _).tame hq) hv
  · rw [one_mul, Still.inv_iff]
    exact Still.not_s hb

lemma any_rod (hb : Pedestal b) (γ δ : SG) : ∃ x, Rod b γ δ x := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  suffices h : ∀ g : SG, ∃ x, Rod b 1 g x by
    obtain ⟨x,hx⟩ := h γ
    obtain ⟨y,hy⟩ := h δ
    exact ⟨_, hx.inv.mul hy⟩
  intro g
  have gen : g ∈ Subgroup.closure {S,T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top g
  induction gen using Subgroup.closure_induction with
  | mem x h =>
    rcases h with rfl | rfl
    · exact ⟨_, (bar_haupt hb).toRod⟩
    · exact ⟨_, Rod.one Still.t⟩
  | one => exact ⟨_, Rod.one Still.one⟩
  | mul g h _ _ ig ih =>
    obtain ⟨x,hx⟩ := ig
    obtain ⟨y,hy⟩ := ih
    have hr := hx.rotate h⁻¹
    rw [inv_inv,one_mul] at hr
    exact ⟨_, hy.mul hr⟩
  | inv g _ ig =>
    obtain ⟨x,hx⟩ := ig
    have hr := hx.rotate g
    rw [one_mul,mul_inv_cancel] at hr
    exact ⟨_, hr.inv⟩

lemma any_bar (hb : Pedestal b) (h : ¬ Still b (γ * δ⁻¹)) :
    ∃ x, Bar b γ δ x :=
  (any_rod hb γ δ).imp fun _ hx => ⟨hx,h⟩

namespace Bar

omit [Weighted] in section

lemma inv (h : Bar b γ δ x) : Bar b δ γ x⁻¹ :=
  ⟨h.toRod.inv,
    by simpa only [mul_inv_rev,inv_inv] using Still.inv_iff.not.mpr h.separates⟩

lemma pole (h : Bar b γ δ x) : far (sgAct γ x) = notch b := by
  rw [h.profile,mul_inv_cancel,Still.one.charge_eq,charge_one h.separates,div_one]

lemma zero (h : Bar b γ δ x) : far (sgAct δ x) = (notch b)⁻¹ := by
  rw [← h.inv.pole,map_inv₀,map_inv₀,inv_inv]

lemma le [NeZero b] (h : Bar b γ δ x) {u} (hu : ¬ Still b (u*γ⁻¹)) :
    far (sgAct u x) ≤ 1 := by
  rw [h.profile,charge_one hu,div_le_one (charge_pos ..)]
  exact charge_ge _

lemma zero_lt [NeZero b] (h : Bar b γ δ x) : far (sgAct δ x) < 1 :=
  h.zero.trans_lt (inv_lt_one_of_one_lt₀ (notch_gt _))

lemma meets [NeZero b] (h : Bar b γ δ x) {u} (hu : far (sgAct u x) < 1) :
    Still b (u*δ⁻¹) := by
  by_contra hz
  rw [h.profile,charge_one hz,div_one] at hu
  exact hu.not_ge (charge_ge _)

end

lemma rotate [NeZero b] (h : Bar b γ δ x) (v : SG) :
    Bar b (γ * v⁻¹) (δ * v⁻¹) (sgAct v x) :=
  ⟨h.toRod.rotate v, by rw [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]; exact h.separates⟩

lemma only (h : Bar b γ δ x) (hb : Pedestal b) {w} (hw : XPlace w) (hp : 1 < w x) :
    Agree (full b) w (turn far γ) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  have hc : Cusp w := by
    by_contra hc
    exact hp.ne' (h.inside hw hc)
  obtain ⟨u,e⟩ := agree_cusp b hw hc
  have s : Still b (u*γ⁻¹) := by
    by_contra no
    exact hp.not_ge ((e h.full).mpr (h.le no))
  intro y hy
  have f := s.preserves hb (sgAct_full hy γ)
  rw [← sgAct_mul,inv_mul_cancel_right] at f
  rw [e hy,turn_apply,f,turn_apply]

lemma coordinate (h : Bar b γ δ x) (hb : Pedestal b) : Coordinate b x := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  have r := h.rotate γ
  rw [mul_inv_cancel] at r
  exact coordinate_by_rotation h.full ⟨r.full,h.pole,
    fun w hw hp => turn_one far ▸ r.only hb hw hp⟩

end Bar

omit [Weighted] in
lemma sg_const (u : SG) (c : ℂ) :
    sgAct u (constX c) = constX c := ratAct_const _ _

lemma Rod.lead_unit (h : Rod b γ δ x) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b) :
    v (wickLead x) = 1 := by rw [← h.gauss hv.nonarch,h.gauss_id hv hq]

lemma Rod.lead (h : Rod b γ δ x) (u : SG) : Rod b u u (constX (wickLead x)) := by
  have n := (map_ne_zero wickLead).mpr h.ne
  exact
    { toBright := .const n
      mem := fun hK => constX_mem_fiber.mpr (wickLead_mem (h.mem hK).2)
      profile := fun v => by rw [sg_const,far_const n,div_self (charge_pos ..).ne']
      gauss_turn := fun hv hq v => by rw [sg_const,gauss_const hv.nonarch,h.lead_unit hv hq] }

namespace Bar

omit [Weighted] in
lemma multiply (h : Bar b γ δ x) (h' : Rod b γ γ y) :
    Bar b γ δ (y*x) := ⟨h'.mul h.toRod, h.separates⟩

lemma diff_const (h : Bar b γ δ x) (h' : Bar b γ η y)
    (hb : Pedestal b) (hf : turn far γ (x-y) < notch b) :
    ∃ c, x - y = constX c := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  have m := sub_mem h.full h'.full
  have f := far_step (sgAct_full m γ) 0 (by rwa [pow_one])
  rw [pow_zero] at f
  apply constant
  intro w hw
  rcases le_or_gt (w x) 1 with wx|wx
  · rcases le_or_gt (w y) 1 with wy|wy
    · rw [sub_eq_add_neg]
      exact (hw.nonarch ..).trans (max_le wx (by rw [w.map_neg]; exact wy))
    exact ((h'.only hb hw wy) m).mpr f
  exact ((h.only hb hw wx) m).mpr f

lemma shift (h : Bar b γ δ x) (hb : Pedestal b) (hη : ¬ Still b (γ*η⁻¹)) :
    ∃ c, Bar b γ η (x - constX c) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨y,h'⟩ := any_bar hb hη
  let r := y⁻¹*x
  have u : far (sgAct γ r) = 1 := by
    rw [show r = y⁻¹*x from rfl, map_mul,map_inv₀,map_mul,map_inv₀,
      h'.pole,h.pole,notch,inv_mul_cancel₀ (Real.exp_ne_zero _)]
  let z := constX (wickLead (sgAct γ r))
  have hz : Bar b γ η (z*y) :=
    h'.multiply (((h'.toRod.inv.mul h.toRod).rotate γ).lead γ)
  have f : turn far γ (x-z*y) < notch b := by
    have e : x = r*y := by rw [show r = y⁻¹*x from rfl,mul_comm,mul_inv_cancel_left₀ h'.ne]
    rw [e,← sub_mul,turn_apply,map_mul,map_mul,h'.pole,map_sub,
      show sgAct γ z = z from sg_const ..]
    exact mul_lt_of_lt_one_left (Real.exp_pos _) (wickLead_res u)
  obtain ⟨c,hc⟩ := h.diff_const hz hb f
  exact ⟨c, by rwa [← hc, sub_sub_cancel]⟩

end Bar

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Tips -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable {x : X} {w : AbsoluteValue X ℝ} {c d : ℂ}

lemma res_unique (hw : XPlace w) (hc : w (x-constX c) < 1) (hd : w (x-constX d) < 1) :
    c = d := by
  by_contra e
  apply (hw.trivial _ (sub_ne_zero.mpr e)).not_lt
  rw [map_sub, show constX c - constX d = (x-constX d) - (x-constX c) by abel,
    sub_eq_add_neg (x - _)]
  exact (hw.nonarch ..).trans_lt (max_lt hd (by rw [w.map_neg]; exact hc))

lemma res_le (hw : XPlace w) (hc : w (x-constX c) < 1) : w x ≤ 1 := by
  rw [← sub_add_cancel x (constX c)]
  exact (hw.nonarch ..).trans (max_le hc.le (hw.trivial_le c))

lemma res_at_far (hc : far (x-constX c) < 1) :
    (qxp x).coeff 0 = c :=
  res_unique far_place (far_sub_coeff (res_le far_place hc)) hc

lemma far_lead_eq (hc : far (x-constX c) < 1) (hn : c ≠ 0) :
    wickLead x = c := by
  have e : far x = 1 := by
    refine (res_le far_place hc).eq_or_lt.resolve_right (fun h => ?_)
    exact hn (res_unique far_place hc (by simpa))
  exact res_unique far_place (wickLead_res e) hc

lemma far_turn_cusp (γ) : Cusp (turn far γ) :=
  (cusp_turn ..).mpr (show 1 < far jX by rw [far_jX]; exact notch_gt _)

variable [Weighted] {b : ℕ}

open ModularGroup

lemma far_haupt (hb : Pedestal b) : far (haupt b) = notch b := by
  simpa only [sgAct_one] using (bar_haupt hb).pole

lemma tip_zero (hb : Pedestal b) : 0 ∈ tips b := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  refine mem_tips.mpr ⟨_, turn_place far_place S, far_turn_cusp _, ?_⟩
  rw [map_zero,sub_zero]
  exact (bar_haupt hb).zero_lt

lemma tip_bar (hb : Pedestal b) (hc : c ∈ tips b) :
    ∃ γ, Bar b 1 γ (haupt b - constX c) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨w,hw,hc,l⟩ := mem_tips.mp hc
  have h := bar_haupt hb
  obtain ⟨γ,e⟩ := agree_cusp b hw hc
  have n : ¬ Still b γ := by
    have le := (e h.full).mp (res_le hw l)
    intro s
    rw [turn_apply,s.preserves hb h.full,far_haupt hb] at le
    exact (notch_gt b).not_ge le
  have nk : ¬ Still b (1*γ⁻¹) := by rwa [one_mul, Still.inv_iff]
  obtain ⟨d,hd⟩ := h.shift hb nk
  have eq : c = d := res_unique hw l ((e.lt hd.full).mpr hd.zero_lt)
  exact ⟨γ,eq.symm ▸ hd⟩

lemma edge_bar (hb : Pedestal b) (h : Edge b x) :
    ∃ γ δ, Bar b γ δ x := by
  rcases h with rfl | ⟨c,hc,rfl⟩
  · exact ⟨_,_,(bar_haupt hb).inv⟩
  exact ⟨_,tip_bar hb hc⟩

lemma tip_mem (hb : Pedestal b) {K} (hK : HasRoots K b) (hc : c ∈ tips b) :
    c ∈ K := by
  obtain ⟨γ,h⟩ := tip_bar hb hc
  have m := sub_mem ((bar_haupt hb).mem hK) (h.mem hK)
  rwa [sub_sub_cancel,constX_mem_fiber] at m

lemma cusp_iff (hb : Pedestal b) (hw : XPlace w) :
    Cusp w ↔ ∃ t, Edge b t ∧ w t < 1 := by
  constructor
  · intro hc
    rcases le_or_gt (w (haupt b)) 1 with le|gt
    · obtain ⟨c,h⟩ := residue hw le
      exact ⟨_, .tip (mem_tips.mpr ⟨_,hw,hc,h⟩),h⟩
    · exact ⟨_, .inv_haupt, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ gt⟩
  · rintro ⟨t,ht,l⟩
    obtain ⟨_,_,h⟩ := edge_bar hb ht
    exact of_not_not fun hc => l.ne (h.inside hw hc)

lemma tip_finite (hb : Pedestal b) : (tips b).Finite := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  apply ((finite_sg_orbit (haupt b)).image (fun x => (qxp x).coeff 0)).subset
  intro c hc
  obtain ⟨γ,h⟩ := tip_bar hb hc
  have l := h.zero_lt
  rw [map_sub,sg_const] at l
  exact ⟨_,⟨γ,rfl⟩,res_at_far l⟩

lemma edge_coord (hb : Pedestal b) (h : Edge b x) : Coordinate b x := by
  obtain ⟨_,_,r⟩ := edge_bar hb h
  exact r.coordinate hb

lemma edge_mem (hb : Pedestal b) (h : Edge b x) {K} (hK : HasRoots K b) :
    x ∈ fiber b K := by
  obtain ⟨_,_,r⟩ := edge_bar hb h
  exact r.mem hK

variable {v : AbsoluteValue ℂ ℝ} {q : Primes}

lemma tip_diff (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (hc : c ∈ tips b) (hd : d ∈ tips b) (hne : c ≠ d) : v (c-d) = 1 := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨γ,h⟩ := tip_bar hb hc
  obtain ⟨_,r⟩ := tip_bar hb hd
  have l : far (sgAct γ (haupt b - constX d) - constX (c-d)) < 1 := by
    rw [← sg_const γ (c-d),← map_sub,map_sub constX]
    convert h.zero_lt using 3
    abel
  rw [← far_lead_eq l (sub_ne_zero.mpr hne)]
  exact (r.rotate γ).lead_unit hv hq

namespace Bar

open HahnSeries

variable {γ δ : SG}

private lemma safe_aux (h : Bar b γ δ x) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (hf : far x ≠ 1) (c : ℂ) :
    1 ≤ gaussV v (x - constX c) := by
  have n : (qxp x).order ≠ 0 := fun e => hf (by
    rw [far_def, ← order_eq_orderTop_of_ne_zero ((map_ne_zero _).mpr h.ne), e]
    exact mag_zero)
  have l := ((h.light.sub (.const c)).peak hv.nonarch).upper (qxp x).order
  rwa [map_sub,coeff_sub,qxp_constX,C_apply,coeff_single,ite_eq_right n,sub_zero,
    ← wickLead_eq,h.lead_unit hv hq] at l

lemma safe (h : Bar b γ δ x) (hb : Pedestal b)
    (hv : Reduces v q) (hq : ¬ q.val ∣ b) (c : ℂ) :
    1 ≤ gaussV v (x - constX c) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  by_cases s : Still b γ
  · apply h.safe_aux hv hq _ c
    rw [← s.preserves hb h.full,h.pole]
    exact (notch_gt b).ne'
  obtain ⟨d,r⟩ := h.shift hb (η := 1) (by rwa [inv_one,mul_one])
  have l := r.zero_lt
  rw [sgAct_one] at l
  have step := r.safe_aux hv hq l.ne (c-d)
  rwa [map_sub constX, sub_sub, add_comm, sub_add_cancel] at step

end Bar

lemma gauss_circuit (N : ℕ) [NeZero N] (hv : Reduces v q) (a : CX) :
    ∃ u γ, Reduces u q ∧
      ∀ x ∈ full N, gaussV v (a • x) = gaussV u (sgAct γ x) := by
  obtain ⟨d,⟨k,hk⟩,_,e⟩ := gauss_ride_integral hv.nonarch a
  obtain ⟨γ,_,f⟩ := opposite_model N hk.symm
  let u := v.comp d.base.toRingEquiv.toRingHom.injective
  have hu : Reduces u q := by
    exact ⟨fun x y => by change v (d.base _) ≤ _; rw [map_add]; exact hv.nonarch ..,
      by change v (d.base _) < _; rw [map_natCast]; exact hv.small⟩
  refine ⟨u,γ,hu, fun x hx => ?_⟩
  rw [e,f x hx]
  exact gauss_diag hv.nonarch hu.nonarch _ (fun _ => rfl) _

lemma edge_safe (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (hx : Edge b x) (a : CX) :
    gaussV v (a • x) = 1 ∧ ∀ c, 1 ≤ gaussV v (a • x - constX c) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨_,_,h⟩ := edge_bar hb hx
  obtain ⟨u,γ,hu,e⟩ := gauss_circuit b hv a
  refine ⟨(e x h.full).trans (h.gauss_turn hu hq _), fun c => ?_⟩
  obtain ⟨c,rfl⟩ := a.base.surjective c
  rw [← smul_constX,← smul_sub,e _ (sub_mem h.full (constX_mem_full ..)),
    map_sub (sgAct γ),sg_const]
  exact (h.rotate γ).safe hb hu hq c

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Sprigs -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable {b N : ℕ}

lemma spanZ_one (h : 3 ≤ N) : spanZ (1 : ZMod N) = 1 := by
  have : NeZero N := ⟨by omega⟩
  have hv : (1 : ZMod N).val = 1 := by
    rw [← Nat.cast_one,ZMod.val_natCast_of_lt (by omega)]
  have n := (spanZ_eq_zero _).not.mpr (one_mod h)
  rw [spanZ,hv] at *
  omega

lemma pm_one [NeZero N] {x : ZMod N} (h : spanZ x = 1) : x = 1 ∨ x = -1 := by
  unfold spanZ at h
  rcases min_choice x.val (-x).val with e|e
  · left
    rw [← Nat.cast_one,← h,e,ZMod.natCast_zmod_val]
  · right
    rw [← Nat.cast_one,← h,e,ZMod.natCast_zmod_val,neg_neg]

lemma notch_pos (N) : 0 < notch N := Real.exp_pos _

variable [NeZero b] [NeZero N]

lemma notch_step (d : b ∣ N) : notch N ^ (N/b) = notch b := by
  rw [notch,notch,← Real.exp_nat_mul,Nat.cast_div d (by simp [NeZero.ne])]
  congr 1
  field_simp [NeZero.ne]

lemma down_sg (d : b ∣ N) (u : SG) :
    GL2.map (down d) (sg (ZMod N) u) = sg (ZMod b) u := by
  rw [← res_sgK,down_res,res_sgK]

lemma still_east {u : SG} (hu : Still b u) (d : b ∣ N) :
    (spin (sg (ZMod N) u) (hoist d (east b))).2 = 0 := by
  rw [spin_hoist,down_sg,hoist_snd,spin_snd,hu]
  simp [east]

lemma still_span {u : SG} (hu : Still b u) (hb : Pedestal b)
    (d : b ∣ N) {T : Col N} (hT : T.2 = 1) :
    1 ≤ spanZ (spin (sg _ u) T).2 := by
  have f : down d (spin (sg _ u) T).2 = (sg (ZMod b) u).d := by
    rw [← lower_snd,lower_spin,down_sg,spin_snd,hu,lower_snd,hT,map_one]
    simp
  by_contra! h
  rw [Nat.lt_one_iff,spanZ_eq_zero] at h
  rw [h,map_zero] at f
  rcases (hu.diag hb).2 with e|e
  · exact one_mod hb.large (f.trans e).symm
  · exact one_mod hb.large (neg_eq_zero.mp (f.trans e).symm)

lemma stout_test {q} (hb : Pedestal b) (hq : ¬ q.val ∣ b)
    (d : b ∣ N) {T : Col N} (hT : T.2 = 1) :
    Pair q T (T + hoist d (east b)) := by
  have z : (hoist d (east b)).2 = 0 := map_zero (shuttle d)
  have f (P : Col N) (h : down d P.2 ≠ 0) : Stout q P :=
    .of_lower d hq (fun e => h (congrArg Prod.snd e))
  constructor
  · apply f; rw [hT,map_one]; exact one_mod hb.large
  · apply f; rw [Prod.snd_add,hT,z,add_zero,map_one]; exact one_mod hb.large
  · apply f; rw [Prod.snd_add,Prod.snd_add,hT,z,add_zero,map_add,map_one]
    exact double_mod hb.large
  · rw [← sub_sub,sub_self,zero_sub]
    exact (((apart_std hb.large).tame hq).left.lift d).neg

variable [Weighted] {v : AbsoluteValue ℂ ℝ} {q : Primes} {K : Subfield ℂ}

lemma sprig (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (d : b ∣ N) (hK : HasRoots K N) {T : Col N} (hT : T.2 = 1) :
    ∃ F ∈ fiber N K, Bright F ∧ Flake v F ∧
      ∀ u, Still b u →
        far (sgAct u F) = (notch N ^ spanZ (spin (sg _ u) T).2)⁻¹ := by
  have h := stout_test hb hq d hT
  have s := ((apart_std hb.large).tame hq).lift d
  refine ⟨_, ratio_mem hK h.left.ne h.right.ne s.apart, bright_ratio h.apart s.apart,
    h.flake s hv, fun u hu => ?_⟩
  rw [sg_ratio u h.left.ne h.right.ne s.apart, far_ratio (h.apart.rotate _) (s.apart.rotate _),
    span2,span2,map_add,Prod.snd_add,still_east hu d,spanZ_zero,add_zero,min_self]
  simp

lemma rotate_flake {x} (h : Flake v x) (γ : SG) : Flake v (sgAct γ x) :=
  companion_rat _ _ ▸ h.smul _

variable {t : X} {γ δ : SG}

lemma sprig_riser (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (d : b ∣ N) (hK : HasRoots K N) (ht : Bar b γ δ t)
    {T : Col N} (hT : T.2 = 1) :
    ∃ f R, R = f ^ (N/b) / t ∧ R ∈ full N ∧
      Riser v N K t (turn far δ) f R ∧
      ∀ u, turn far u t < 1 → 1 ≤ turn far u R →
        spanZ (spin (sg _ (u*δ⁻¹)) T).2 = 1 := by
  obtain ⟨F,hF,hbri,hf,profile⟩ := sprig hb hv hq d hK hT
  let f := sgAct δ⁻¹ F
  let R := f ^ (N/b) / t
  have tm := fiber_mono d le_rfl (ht.mem (hK.of_dvd d))
  have fm : f ∈ fiber N K := sgAct_fiber hK hF _
  have fl := rotate_flake hf δ⁻¹
  have rm : R ∈ fiber N K := div_mem (pow_mem fm _) tm
  have test (u : SG) (hu : turn far u t < 1) :
      turn far u f ≤ 1 ∧ turn far u R ≤ 1 ∧
        (turn far u R = 1 ↔ spanZ (spin (sg _ (u * δ⁻¹)) T).2 = 1) := by
    have s := ht.meets hu
    have e : turn far u t = (notch b)⁻¹ := by
      have h := s.preserves hb (sgAct_full ht.full δ)
      rwa [← sgAct_mul,inv_mul_cancel_right,ht.zero] at h
    unfold R f
    rw [map_div₀ (turn far u),e,map_pow,turn_apply,← sgAct_mul,profile _ s,
      inv_pow,pow_right_comm,notch_step d,inv_div_inv]
    have m := still_span s hb d hT
    generalize spanZ (spin (sg _ (u*δ⁻¹)) T).2 = n at m ⊢
    refine ⟨inv_le_one_of_one_le₀ (one_le_pow₀ (notch_gt N).le), ?_⟩
    have g := notch_gt b
    have p := pow_pos (notch_pos b) n
    rw [div_le_one p,div_eq_one_iff_eq p.ne']
    constructor
    · simpa only [pow_one] using (pow_right_strictMono₀ g).monotone m
    · rw [eq_comm, ← (pow_right_strictMono₀ g).injective.eq_iff (a := n),pow_one]
  refine ⟨f, R, rfl, rm.1, ⟨fm, fl, ?_, ?_⟩, fun u hu le₁ =>
    (test u hu).2.2.mp ((test u hu).2.1.antisymm le₁)⟩
  · intro w hw lt
    have c : Cusp w := by
      by_contra hc
      exact lt.ne (ht.inside hw hc)
    obtain ⟨u,e⟩ := agree_cusp N hw c
    obtain ⟨l,r,_⟩ := test u ((e.lt tm.1).mp lt)
    exact ⟨(e fm.1).mpr l, (e rm.1).mpr r⟩
  · have g := hb.large.trans (Nat.le_of_dvd (NeZero.pos N) d)
    have e : turn far δ R = 1 :=
      (test δ ht.zero_lt).2.2.mpr (by
        rw [mul_inv_cancel,map_one,spin_one,hT,spanZ_one g])
    have br : Bright R := ((hbri.rotate _).pow _).div ht.toBright
    refine ⟨wickLead (sgAct δ R),wickLead_mem (sgAct_fiber hK rm _).2,?_,?_⟩
    · rw [← (br.rotate δ).gauss hv.nonarch]
      unfold R
      rw [map_div₀,map_pow,map_div₀,map_pow,ht.gauss_turn hv hq,
        (rotate_flake fl δ).gauss,one_pow,div_one]
    · rw [turn_apply,map_sub (sgAct δ),sg_const]
      exact wickLead_res e

omit [Weighted] [NeZero b] in
lemma choose_test (hb : Pedestal b) (d : b ∣ N) (g : GL2 (ZMod N)) (hd : g.det = 1)
    (hk : GL2.map (down d) g = 1) :
    ∃ T : Col N, T.2 = 1 ∧ (spanZ (spin g T).2 = 1 → ∃ x, g = GL2.upper x) := by
  have sign (T : Col N) (hT : T.2 = 1) (h : spanZ (spin g T).2 = 1) :
      (spin g T).2 = 1 := by
    have e : down d (spin g T).2 = 1 := by
      rw [← lower_snd,lower_spin,hk,spin_one,lower_snd,hT,map_one]
    apply (pm_one h).resolve_right
    intro hs
    rw [hs,map_neg,map_one] at e
    exact double_mod hb.large (eq_neg_iff_add_eq_zero.mp e.symm)
  by_cases h : spanZ (spin g (north N)).2 = 1
  swap
  · exact ⟨north N,rfl,fun e => (h e).elim⟩
  refine ⟨both N,rfl,fun h' => ?_⟩
  have e := sign (north N) rfl h
  have e' := sign (both N) rfl h'
  simp only [spin_snd,north,both,mul_zero,mul_one,zero_add] at e e'
  have z : g.c = 0 := by rw [e] at e'; simpa using e'
  refine ⟨g.b,GL2.ext ?_ rfl z e⟩
  have t := congrArg Units.val hd
  rwa [GL2.val_det,e,z,mul_zero,mul_one,sub_zero] at t

lemma packet (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (d : b ∣ N) (hK : HasRoots K N) (hedge : Edge b t) :
    ∃ w k₀, Sprue v b N K t w k₀ := by
  obtain ⟨γ,δ,ht⟩ := edge_bar hb hedge
  refine ⟨turn far δ,sgK δ,turn_place far_place δ,ht.zero_lt,det_sgK δ,?_⟩
  intro a ha k e hk
  have hd : KA.det k = 1 := by rw [← dpos_ig,← e,a.eqn,ha,map_one]
  obtain ⟨T,hT,h⟩ := choose_test hb d (KA.res N (sgK δ * k * (sgK δ)⁻¹)) (by
    rw [KA.det_res,map_mul KA.det,map_mul KA.det,map_inv KA.det,hd,
      mul_one,mul_inv_cancel,map_one]) (by
    rw [down_res,map_mul,map_mul,map_inv,(Level.mem_full ..).mp hk,
      mul_one,mul_inv_cancel])
  obtain ⟨f,R,r,m,ri,test⟩ := sprig_riser hb hv hq d hK ht hT
  refine ⟨f,R,r,ri,fun le => h ?_⟩
  obtain ⟨u,hu⟩ := exists_sgK_res hd N
  have model (x) (hx : x ∈ full N) :
      turn far δ (a • x) = turn far (δ*u) x := by
    rw [turn_apply,turn_apply,companion_beam ha,e,beam_sg hd hx hu,sgAct_mul]
  have ht' : a • t = t := full_fixed ht.full ((Level.mem_ga ..).mpr ⟨k,hk,e.symm⟩) ha
  have lt : turn far (δ*u) t < 1 := by
    rw [← model t (full_mono d ht.full),ht']
    exact ht.zero_lt
  rw [model R m] at le
  rw [map_mul,map_mul,← hu,← map_mul,← map_mul,← map_mul,← map_inv,← map_mul,res_sgK]
  exact test _ lt le

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Teeth -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

lemma dewdrop_zero (N : ℕ) [NeZero N] : dewdrop (0 : Col N) = 0 := by
  simp [dewdrop]

lemma gauss_ratio_dew [Weighted] {N} [NeZero N] {P Q R S : Col N} {v q}
    (hv : Reduces v q) (hP : Stout q P) (hQ : Stout q Q)
    (h : Stout q (P+Q)) (d : Pair q R S) :
    gaussV v (ratio P Q R S) = v (dewdrop (P-Q)) := by
  by_cases e : P = Q
  · rw [e, ratio_self, sub_self, dewdrop_zero, map_zero, map_zero]
  have a : Apart P Q := ⟨hP.ne, hQ.ne, h.ne, sub_ne_zero.mpr e⟩
  rw [gauss_ratio hv.nonarch a d.apart, d.bead_unit hv, div_one, bead,
    hP.unit hv, hQ.unit hv, h.unit hv]
  simp

def rootCol (q : Primes) (n : ℕ) : ℤ_[q] × ℤ_[q] →+ Col (q.val ^ n) :=
  AddMonoidHom.prodMap (Auto.residue q n).toAddMonoidHom (Auto.residue q n).toAddMonoidHom

lemma sail_rootCol (q : Primes) (n : ℕ) (k) (T) :
    sail k (rootCol q n T) = rootCol q n (column (k q) T) := by
  rw [sail,KA.res_prime_power]
  ext <;> simp [rootCol, spin_fst, spin_snd, column, Kq.res]

lemma rootCol_step (q : Primes) (n : ℕ) (T) :
    rootCol q (n+1) (q.val • T) =
      hoist (pow_dvd_pow q.val (Nat.le_succ n)) (rootCol q n T) := by
  have e : rootCol q n T =
      lower (pow_dvd_pow q.val (Nat.le_succ n)) (rootCol q (n+1) T) :=
    (Prod.ext (castHom_residue q (Nat.le_succ n) _) (castHom_residue q (Nat.le_succ n) _)).symm
  have d : q.val ^ (n+1) / q.val ^ n = q.val := by
    rw [pow_succ,Nat.mul_div_cancel_left _ (pow_pos q.prop.pos n)]
  rw [map_nsmul,e,hoist_lower,d]

lemma col_blend {b} [NeZero b] {q : Primes} (hq : ¬ q.val ∣ b) (n : ℕ)
    {P : Col b} (hP : P ≠ 0) (T : Col (q.val^n)) :
    Stout q (hoist (dvd_mul_right b (q.val ^ n)) P + hoist (dvd_mul_left _ b) T) := by
  refine ⟨b, q.val^n, hq, ?_⟩
  rw [smul_add, ← map_nsmul, ← map_nsmul, col_kill T, map_zero, add_zero,
    ← map_nsmul, col_kill, map_zero]
  refine ⟨rfl, hoist_ne _ (fun e => hP ?_)⟩
  have g := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (col_kill P))
  rwa [((q.prop.coprime_iff_not_dvd.mpr hq).pow_left n).gcd_eq_one,
    addOrderOf_dvd_iff_nsmul_eq_zero, one_smul] at g

variable {b : ℕ} [NeZero b] {q : Primes}

lemma teeth (n : ℕ) (T) :
    tooth b q n T = ratio
      (hoist (dvd_mul_right b (q.val ^ n)) (east b) + hoist (dvd_mul_left _ b) (rootCol q n T))
      (hoist (dvd_mul_right ..) (east b))
      (hoist (dvd_mul_right ..) (north b))
      (hoist (dvd_mul_right ..) (east b)) := by
  rw [tooth,stopDelta_eq]
  simp only [enlarge_eq (dvd_mul_right b (q.val ^ n)),
    enlarge_eq (dvd_mul_left (q.val^n) b)]
  rfl

lemma teeth_zero (n : ℕ) : tooth b q n 0 = 0 := by
  rw [teeth,map_zero,map_zero,add_zero,ratio_self]

lemma teeth_step (n : ℕ) (T) : tooth b q (n+1) (q.val • T) = tooth b q n T := by
  have d := Nat.mul_dvd_mul_left b (pow_dvd_pow q.val (Nat.le_succ n))
  rw [teeth,teeth]
  conv_rhs => rw [← ratio_hoist d]
  simp only [rootCol_step,map_add,hoist_trans]

variable [Weighted] (hb : Pedestal b) (hq : ¬ q.val ∣ b)
include hb hq

lemma teeth_mem (n : ℕ) {K} (hK : HasRoots K (b * q.val ^ n)) (T) :
    tooth b q n T ∈ fiber (b * q.val ^ n) K := by
  rw [teeth]
  have hs := apart_std hb.large
  have d := hs.symm.lift (dvd_mul_right b (q.val ^ n))
  exact ratio_mem hK (col_blend hq _ hs.left _).ne d.right d

lemma teeth_action (n : ℕ) (T) {a : CX} {k} (ha : a.ga = ig k)
    (hk : k ∈ (Level.full b).ka) :
    a • tooth b q n T = tooth b q n (column (k q) T) := by
  have hs := apart_std hb.large
  have d := hs.symm.lift (dvd_mul_right b (q.val ^ n))
  rw [teeth,smul_ratio ha (col_blend hq _ hs.left _).ne d.right d,teeth,
    map_add,sail_level_hoist hk,sail_hoist,sail_rootCol,sail_level_hoist hk]

lemma teeth_pair (n : ℕ) (S T) :
    ∃ P Q R D : Col (b * q.val ^ n), Stout q P ∧ Stout q Q ∧ Stout q (P+Q) ∧
      Pair q R D ∧
      P-Q = hoist (dvd_mul_left _ b) (rootCol q n (S-T)) ∧
      tooth b q n S - tooth b q n T = ratio P Q R D := by
  have hs := apart_std hb.large
  have d := (hs.symm.tame hq).lift (dvd_mul_right b (q.val ^ n))
  have hP := col_blend hq n hs.left (rootCol q n S)
  have hQ := col_blend hq n hs.left (rootCol q n T)
  rw [teeth,teeth]
  refine ⟨_,_,_,_,hP,hQ,?_,d,?_,sub_ratio hP.ne hQ.ne d.right.ne d.apart⟩
  · rw [add_add_add_comm, ← map_add, ← map_add]
    exact col_blend hq _ (east_add hb.large) _
  · rw [map_sub,map_sub,add_sub_add_left_eq_sub]

lemma teeth_unit (n : ℕ) (S T) (h : dew q n (S - T) ≠ 0)
    {w} (hw : XPlace w) (hc : ¬ Cusp w) :
    w (tooth b q n S - tooth b q n T) = 1 := by
  obtain ⟨P,Q,_,_,hP,hQ,hs,d,f,e⟩ := teeth_pair hb hq n S T
  rw [e]
  refine (bright_ratio ⟨hP.ne,hQ.ne,hs.ne,?_⟩ d.apart).inside hw hc
  rw [f]
  apply hoist_ne
  intro g
  apply h
  change dewdrop (rootCol q n (S-T)) = 0
  rw [g,dewdrop_zero]

lemma teeth_action_gauss {v} (hv : Reduces v q) (n : ℕ) (S T)
    {a : CX} {k} (ha : a.ga = ig k) :
    gaussV v (a • (tooth b q n S - tooth b q n T)) =
      v (dew q n (column (k q) (S - T))) := by
  obtain ⟨P,Q,_,_,hP,hQ,hs,d,f,e⟩ := teeth_pair hb hq n S T
  have g : Stout q (sail k P + sail k Q) := by rw [← map_add]; exact hs.rotate _
  rw [e, smul_ratio ha hP.ne hQ.ne d.apart,
    gauss_ratio_dew hv (hP.rotate _) (hQ.rotate _) g (d.rotate _),
    ← map_sub, f, sail_hoist, sail_rootCol, dewdrop_hoist]
  rfl

lemma teeth_gauss {v} (hv : Reduces v q) (n : ℕ) (S T) :
    gaussV v (tooth b q n S - tooth b q n T) = v (dew q n (S-T)) := by
  obtain ⟨_,_,_,_,hP,hQ,hs,d,f,e⟩ := teeth_pair hb hq n S T
  rw [e, gauss_ratio_dew hv hP hQ hs d, f, dewdrop_hoist]
  rfl

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Burin -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane ModularForm
open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open scoped Manifold

open Derivative EisensteinSeries

lemma diff_discr (τ : ℍ) : D discriminant τ = E2 τ * discriminant τ := by
  have h : discriminant = (1728 : ℂ)⁻¹ • (⇑E₄ ^ 3 - ⇑E₆ ^ 2) := by
    ext z; rw [discriminant_eq_E₄_cube_sub_E₆_sq, div_eq_inv_mul]; rfl
  have h4 := (weakE4.pow 3).holo
  have h6 := (weakE6.pow 2).holo
  rw [h, normalizedDerivOfComplex_smul _ _ (h4.sub h6),
    normalizedDerivOfComplex_sub _ _ h4 h6,
    normalizedDerivOfComplex_pow _ _ weakE4.holo, normalizedDerivOfComplex_pow _ _ weakE6.holo]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
    Pi.natCast_apply, diff_E4, diff_E6]
  norm_num; ring

lemma diff_j :
    D j = (fun _ => (-1 : ℂ)) * (⇑E₄ ^ 2 * ⇑E₆) / discriminant := by
  have h : j * discriminant = ⇑E₄ ^ 3 := by
    funext z
    rw [Pi.mul_apply, Pi.pow_apply, j]
    exact div_mul_cancel₀ _ (discriminant_ne_zero z)
  have he := congrArg D h
  rw [normalizedDerivOfComplex_mul _ _ weakJ.holo weakD.holo,
    normalizedDerivOfComplex_pow _ _ weakE4.holo] at he
  ext τ
  rw [Pi.div_apply, eq_div_iff (discriminant_ne_zero τ)]
  have h1 := congrFun h τ
  have h2 := congrFun he τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply,
    diff_discr, diff_E4] at h1 h2 ⊢
  norm_num at h2
  linear_combination h2 - E2 τ * h1

variable (K : Subfield ℂ)

lemma wired_E4 : Wired 1 K 4 E₄ := Wired.of_coeff weakE4 (overE4 K.toSubring)

lemma wired_E6 : Wired 1 K 6 E₆ := Wired.of_coeff weakE6 (overE6 K.toSubring)

lemma wired_D : Wired 1 K 12 discriminant := Wired.of_coeff weakD (overD K.toSubring)

lemma wired_j : Wired 1 K 0 j := Wired.of_coeff weakJ (overJ K.toSubring)

lemma wired_Dj : Wired 1 K 2 (D j) := by
  rw [diff_j]
  exact ((Wired.C (neg_mem (one_mem K))).mul
    (((wired_E4 K).pow 2).mul (wired_E6 K))).div (wired_D K) discriminant_ne_zero

open Polynomial (aeval)
variable {K}

lemma wired_Dj_poly {p : Polynomial ℂ} (hp : Here K p) :
    Wired 1 K 0 (face (aeval jX p)) ∧ Wired 1 K 2 (D (face (aeval jX p))) := by
  obtain ⟨p,rfl⟩ := hp.lift
  clear hp
  induction p using Polynomial.induction_on with
  | C a =>
      rw [Polynomial.map_C, Polynomial.aeval_C, face_const, normalizedDerivOfComplex_const]
      exact ⟨Wired.C a.2, Wired.zero⟩
  | add p q ip iq =>
      rw [Polynomial.map_add, map_add, (jX_light.eval _).face_add (jX_light.eval _),
        normalizedDerivOfComplex_add _ _ ip.1.weak.holo iq.1.weak.holo]
      exact ⟨ip.1.add iq.1, ip.2.add iq.2⟩
  | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X,
        (jX_light.eval _).face_mul jX_light, face_jX,
        normalizedDerivOfComplex_mul _ _ ih.1.weak.holo weakJ.holo]
      exact ⟨ih.1.mul (wired_j K), (ih.2.mul (wired_j K)).add (ih.1.mul (wired_Dj K))⟩

variable [Weighted] {N : ℕ} [NeZero N]

lemma spot_uniformizer_of_unit {u : ℍ → ℂ} (hu : Wired N K 2 u) (hn : ∀ z, u z ≠ 0)
    {τ} {x : X} (hx : x ∈ based K) (hs : 1 < spot τ x) :
    ∃ t ∈ fiber N K, spot τ t = tint := by
  obtain ⟨p,hp,hp0,h⟩ := denom_here hx
  let y := aeval jX p
  have yn : y ≠ 0 := eval_ne jX_transc hp0
  have yl : Light y := jX_light.eval _
  have yz : face y τ = 0 := by
    rw [← yl.spot_lt]
    by_contra! h'
    have h'' := one_lt_mul_of_lt_of_le hs h'
    rw [← map_mul] at h''
    exact (h.spot_le τ).not_gt h''
  obtain ⟨hw,hd⟩ := wired_Dj_poly hp
  have ym : y ∈ fiber N K := by
    rw [← yl.shape_face]
    exact (hw.level (one_dvd N)).fiber
  let g := D (face y) / u
  have hg : Wired N K 0 g := (hd.level (one_dvd N)).div hu hn
  have he : g * u = D (face y) := funext fun z => div_mul_cancel₀ _ (hn z)
  have ho := ord_D yl.holo yz
  rw [← he, ord_mul hg.weak.holo hu.weak.holo,
    (ord_eq_zero hu.weak.holo).mpr (hn τ), add_zero] at ho
  refine ⟨y / shape g, div_mem ym hg.fiber, ?_⟩
  have h1 : fade 1 = tint := pow_one tint
  have hs' : spot τ y = spot τ (shape g) * tint := by
    rw [yl.spot_eq, ← ho, fade_add, h1, (works hg.weak).light.spot_eq,
      (works hg.weak).face_shape]
  have hpos := (spot τ).pos yn
  rw [hs'] at hpos
  rw [map_div₀, hs', mul_div_cancel_left₀ _ (left_ne_zero_of_mul hpos.ne')]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Content -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable [Weighted] {N : ℕ} [NeZero N] {K : Subfield ℂ}

lemma spot_uniformizer (hN : 3 ≤ N) (hK : HasRoots K N)
    {τ} {x : X} (hx : x ∈ based K) (hs : 1 < spot τ x) :
    ∃ t ∈ fiber N K, spot τ t = tint :=
  spot_uniformizer_of_unit ((apart_std hN).wired hK) (apart_std hN).tx_ne hx hs

lemma far_uniformizer (hN : 3 ≤ N) (hK : HasRoots K N) :
    ∃ t ∈ fiber N K, far t = (notch N)⁻¹ := by
  have h := apart_north hN
  have d := apart_std hN
  refine ⟨_, ratio_mem hK h.left h.right d, ?_⟩
  rw [far_ratio h d]
  simp [span2,both,north,east,spanZ_zero,spanZ_one hN]

lemma anchor_uniformizer (hN : 3 ≤ N) (hK : HasRoots K N)
    {a x} (hx : x ∈ based K) (hs : 1 < anchor a x) :
    ∃ t ∈ fiber N K, 0 < anchor a t ∧ anchor a t < 1 ∧
      ∀ f ∈ full N, f ≠ 0 → ∃ i : ℤ, anchor a f = anchor a t ^ i := by
  cases a with
  | none =>
      obtain ⟨t,ht,he⟩ := far_uniformizer hN hK
      refine ⟨t,ht,?_⟩
      rw [anchor, he, inv_pos]
      refine ⟨one_pos.trans (notch_gt N), inv_lt_one_of_one_lt₀ (notch_gt N),
        fun f hf hn => ?_⟩
      obtain ⟨i,hi⟩ := far_range hf hn
      exact ⟨-i, by rw [hi, zpow_neg, inv_zpow, inv_inv]⟩
  | some c =>
      rw [anchor] at hs ⊢
      obtain ⟨t,ht,he⟩ := spot_uniformizer hN hK hx hs
      exact ⟨t,ht, by rw [he]; exact ⟨tint_pos,tint_lt,fun _ _ hn => spot_range _ hn⟩⟩

lemma uniformizer {w} (hw : XPlace w) (hN : 3 ≤ N) (hK : HasRoots K N)
    (h : ∃ f ∈ fiber N K, 1 < w f) :
    ∃ t ∈ fiber N K, t ≠ 0 ∧ w t < 1 ∧
      ∀ f ∈ full N, f ≠ 0 → ∃ i : ℤ, w f = w t ^ i := by
  obtain ⟨x,hx,hs⟩ := h
  obtain ⟨z,γ,e⟩ := agree_anchor N hw
  rw [← not_le, e (mem_fiber.mp hx).1, not_le, turn_apply] at hs
  obtain ⟨u,hu,hp,hl,hr⟩ := anchor_uniformizer hN hK (mem_fiber.mp (sgAct_fiber hK hx γ)).2 hs
  let t := sgAct γ⁻¹ u
  have ht := sgAct_fiber hK hu γ⁻¹
  have tm : t ∈ full N := (mem_fiber.mp ht).1
  have he : turn (anchor z) γ t = anchor z u := by
    rw [turn_apply, show sgAct γ t = u by
      rw [show t = sgAct γ⁻¹ u from rfl, ← sgAct_mul, mul_inv_cancel, sgAct_one]]
  rw [← he] at hp hl
  refine ⟨t,ht,fun h => hp.ne' (by rw [h,map_zero]),(e.lt tm).mpr hl, fun f hf hn => ?_⟩
  obtain ⟨i,hi⟩ := hr _ (sgAct_full hf γ) ((map_ne_zero _).mpr hn)
  refine ⟨i, ?_⟩
  rw [← map_zpow₀, e.eq hf (zpow_mem tm _), map_zpow₀, he, turn_apply, hi]

end FieldChart

lemma Pedestal.nz {b : ℕ} (h : Pedestal b) : NeZero b := ⟨by have := h.large; omega⟩

open FieldChart OAI.NumberTheory.Transcendence.MixedTate.Elliptic

theorem passive [Weighted] : Passive where
  based_fg := based_fg
  jX_mem := jX_mem
  jX_transcendental := jX_transc
  residue hw _ hf := residue hw hf
  nontriv_full := nontriv_full
  uniformizer {w} hw {N} hN {K} hK h := by
    have : NeZero N := ⟨by omega⟩
    exact uniformizer hw hN hK h
  finite_support {f} hf {N} hN := by
    have : NeZero N := ⟨hN.ne'⟩
    exact finite_support N hf
  constant := constant
  gauss_nonarch := gauss_nonarch
  gauss_const := gauss_const
  gauss_value hv _ _ hf := gauss_value hv hf
  haupt_mem hb _ hK := by
    simpa only [inv_inv] using inv_mem (edge_mem hb Edge.inv_haupt hK)
  tips_mem hb _ hK _ hc := tip_mem hb hK hc
  tips_zero := tip_zero
  tips_finite := tip_finite
  cusp_iff hb _ hw := cusp_iff hb hw
  edge_transcendental hb _ ht := (edge_coord hb ht).transc
  polynomial hb _ ht _ hK _ hf h :=
    (edge_coord hb ht).polynomial (mem_fiber.mp (edge_mem hb ht hK)).2 hf h
  rational hb _ ht _ hK _ hf := by
    have := hb.nz
    exact (edge_coord hb ht).rational (mem_fiber.mp (edge_mem hb ht hK)).2 hf
  tips_diff hb _ _ hv hq _ _ hc hd h := tip_diff hb hv hq hc hd h
  gauss_edge hb _ _ hv hq _ ht := by simpa only [one_smul] using edge_safe hb hv hq ht 1
  tooth_mem hb _ hq n _ hK T := by have := hb.nz; exact teeth_mem hb hq n hK T
  tooth_zero hb _ _ n := by have := hb.nz; exact teeth_zero n
  tooth_step hb _ _ n T := by have := hb.nz; exact teeth_step n T
  gauss_tooth hb _ _ hv hq n := by have := hb.nz; exact teeth_gauss hb hq hv n
  tooth_unit hb _ hq n := by have := hb.nz; exact teeth_unit hb hq n

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Lace -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped Manifold OnePoint

def tilt (F : ℍ → ℂ) (γ : SG) : ℍ → ℂ :=
  fun τ => F ((sgQ γ)⁻¹ • τ)

lemma tilt_one (F : ℍ → ℂ) : tilt F 1 = F := by
  funext _; simp [tilt]

structure Lace (N : ℕ) (F : ℍ → ℂ) : Prop where
  holo : MDiff F
  tilts (γ : SG) : Expands N (tilt F γ)

variable {N n : ℕ} {F G : ℍ → ℂ}

lemma Lace.expands (h : Lace N F) : Expands N F :=
  tilt_one F ▸ h.tilts 1

lemma Lace.sub (h : Lace N F) (k : Lace N G) : Lace N (F-G) where
  holo := h.holo.sub k.holo
  tilts γ := (h.tilts γ).sub (k.tilts γ)

lemma Lace.smul (h : Lace N F) (c : ℂ) : Lace N (c • F) where
  holo := mdifferentiable_const.mul h.holo
  tilts γ := (h.tilts γ).smul c

lemma Lace.pow (h : Lace N F) (n : ℕ) : Lace N (F^n) where
  holo := h.holo.pow n
  tilts γ := (h.tilts γ).pow n

lemma Lace.rotate (h : Lace N F) (γ : SG) : Lace N (tilt F γ) where
  holo := h.holo.comp (mdiff_QG_smul _)
  tilts δ := by
    have e : tilt (tilt F γ) δ = tilt F (δ*γ) := by
      funext τ; simp [tilt,mul_smul]
    exact e.symm ▸ h.tilts _

variable [NeZero N]

lemma sg_mem {γ : SG} (h : γ ∈ Gamma N) : sgQ γ ∈ GammaQ N := by
  rw [GammaQ_eq]; exact ⟨γ,h,rfl⟩

lemma Lace.weak (h : Lace N F) (hf : ∀ g ∈ GammaQ N, ∀ τ, F (g • τ) = F τ) :
    Weak N 0 F where
  holo := h.holo
  fixed γ hγ := funext fun τ => by rw [slash_weight_zero,← sgQ_smul,hf _ (sg_mem hγ)]
  expansions γ := by
    have e : F ∣[(0:ℤ)] γ = tilt F γ⁻¹ := by
      funext τ
      rw [slash_weight_zero,tilt,map_inv,inv_inv,sgQ_smul]
    exact e.symm ▸ h.tilts _

def Rise (N : ℕ) : QG := sgQ (ModularGroup.T ^ (N : ℤ))

lemma rise_mem (N : ℕ) [NeZero N] : Rise N ∈ GammaQ N :=
  sg_mem (by simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma N N dvd_rfl)

lemma rise_fix (N : ℕ) : Rise N • (∞ : Auto.P) = ∞ := by
  rw [QG.smul_infty_eq]
  change ((ModularGroup.T ^ (N:ℤ)).val 1 0 : ℚ) = 0
  rw [ModularGroup.coe_T_zpow]; exact Int.cast_zero

omit [NeZero N] in
lemma period_of_rise (h : ∀ τ, F (Rise N • τ) = F τ) : Period N F := by
  
  intro z
  let w := z + ((N : ℝ) : ℂ)
  have e : w.im = z.im := by simp [w]
  change F (ofComplex w) = F (ofComplex z)
  rcases le_or_gt z.im 0 with hz | hz
  · rw [ofComplex_apply_of_im_nonpos hz, ofComplex_apply_of_im_nonpos (e.le.trans hz)]
  · rw [← h (ofComplex z), Rise,sgQ_smul,modular_T_zpow_smul]
    congr 1
    ext1
    rw [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (hz.trans_le e.ge)]
    simp [w,add_comm]

open Filter

lemma slow_of_pow (hn : n ≠ 0) (h : Slow (F^n)) : Slow F := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨C,hC⟩ := (Asymptotics.isBigO_one_iff ℝ).mp hk
  refine ⟨k,(Asymptotics.isBigO_one_iff ℝ).mpr ⟨max C 1,?_⟩⟩
  rw [eventually_map] at hC ⊢
  filter_upwards [hC] with τ ht
  simp only [Pi.mul_apply,Pi.pow_apply,norm_mul,norm_pow] at ht ⊢
  by_cases hz : 1 ≤ ‖F τ‖
  · exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hz hn) (by positivity)).trans
      (ht.trans (le_max_left ..))
  · exact le_trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (not_le.mp hz).le (by positivity)
      (pow_le_one₀ (norm_nonneg _) (q_mem 1 τ).2.le)) (le_max_right ..)

lemma lace_of_parabolic (hF : MDiff F)
    (hs : ∀ γ, Slow (tilt F γ))
    (hp : ∀ g ∈ GammaQ N, ∀ z : Auto.P, g • z = z → ∀ τ, F (g • τ) = F τ) :
    Lace N F where
  holo := hF
  tilts γ := by
    apply (hs γ).expands _ (hF.comp (mdiff_QG_smul _))
    apply period_of_rise
    intro τ
    have e := GammaQ.conj_sgQ γ⁻¹ (rise_mem N)
    rw [map_inv,inv_inv] at e
    simpa only [tilt,mul_smul,smul_inv_smul] using hp _ e ((sgQ γ)⁻¹ • (∞ : Auto.P))
      (by rw [mul_smul,smul_inv_smul,mul_smul,rise_fix]) ((sgQ γ)⁻¹ • τ)

variable {x : X}

lemma Lace.read (h : Lace N F) (hm : x ∈ full N) (hl : Light x)
    (he : F^n = face x) : Reads N x (expansion N F ^ n) := by
  rw [← (h.expands.has.pow n).eq,he]
  exact hl.read hm

variable [Weighted]

lemma Rooted.period (h : Rooted N n x F) : Period N F :=
  period_of_rise (h.parabolic (rise_mem N) (rise_fix N))

lemma Rooted.lace (h : Rooted N n x F) : Lace N F :=
  lace_of_parabolic h.holo (fun γ => slow_of_pow h.ne (h.rotate γ).weak.expands.slow)
    (fun _ hg _ he => h.parabolic hg he)

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular (ord ord_pow ord_eq_top)

lemma Lace.anchor_value (hN : 3 ≤ N) (hn : n ≠ 0) (h : Lace N F)
    (hm : x ∈ full N) (hl : Light x) (hx : x ≠ 0) (he : F^n = face x) (z) :
    ∃ y ∈ full N, anchor z x = anchor z (y^n) := by
  cases z with
  | none =>
      obtain ⟨t,mt,ht⟩ := far_uniformizer hN (HasRoots.top N)
      refine ⟨t ^ (expansion N F).order,zpow_mem (mem_fiber.mp mt).1 _,?_⟩
      rw [anchor,(h.read hm hl he).far_eq hx,map_pow,map_zpow₀,ht,HahnSeries.order_pow,
        nsmul_eq_mul,zpow_neg,mul_comm (n : ℤ),zpow_mul,zpow_natCast,inv_zpow,inv_pow]
  | some c =>
      rw [anchor]
      generalize (j_surj c).choose = τ
      obtain ⟨a,ha⟩ := (spot_place τ).nontriv
      obtain ⟨t,mt,ht⟩ := spot_uniformizer hN (HasRoots.top N) (by rw [based_top]; trivial) ha
      have m : ord τ F ≠ ⊤ := by
        rw [Ne,ord_eq_top h.holo]
        rintro rfl
        exact hl.face_ne hx (he.symm.trans (zero_pow hn))
      lift (ord τ F) to ℕ using m with i e
      refine ⟨t ^ i,pow_mem (mem_fiber.mp mt).1 _,?_⟩
      rw [map_pow,map_pow,ht,hl.spot_eq,← he,ord_pow h.holo,← e,nsmul_eq_mul,
        ← Nat.cast_mul,fade_coe,Nat.mul_comm,pow_mul]

lemma Lace.rooted (hN : 3 ≤ N) (hn : n ≠ 0) (h : Lace N F)
    (hm : x ∈ full N) (hl : Light x) (hx : x ≠ 0) (he : F^n = face x) :
    Rooted N n x F := by
  refine ⟨hn,⟨hm,hx,fun w hw => ?_⟩,hl,h.holo,he⟩
  obtain ⟨z,γ,e⟩ := agree_anchor N hw
  obtain ⟨y,my,ey⟩ := (h.rotate γ).anchor_value hN hn (sgAct_full hm γ)
    (hl.rat _) ((map_ne_zero _).mpr hx) (by rw [sgAct,hl.face_rat,← he]; rfl) z
  have mt := sgAct_full my γ⁻¹
  have eq : w x = w (sgAct γ⁻¹ y ^ n) := by
    rw [e.eq hm (pow_mem mt _),turn_apply,ey,turn_apply,map_pow (sgAct γ),
      ← sgAct_mul,mul_inv_cancel,sgAct_one]
  exact ⟨_,mt,by rw [map_div₀,← eq,div_self (w.pos hx).ne']⟩

lemma Lace.grow (hN : 3 ≤ N) (hn : n ≠ 0) (h : Lace N F)
    (hf : F ≠ 0) (inv : ∀ g ∈ GammaQ N, ∀ τ, F (g • τ)^n = F τ ^ n) :
    Rooted N n (shape (F^n)) F := by
  have hw := (h.pow n).weak inv
  have l := (works hw).light
  have e := (works hw).face_shape
  refine h.rooted hN hn (shape_full hw) l ?_ e.symm
  intro hz
  rw [hz,face_zero] at e
  exact hf (funext fun τ => eq_zero_of_pow_eq_zero (congrFun e.symm τ))

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Whirl -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped Manifold

variable {p : Primes} {w v : V p} {f g : QG → Divs p}
variable {N k : ℕ} {x y : X} {F G : ℍ → ℂ}

lemma loop_iff : Loop w f ↔ ∃ k x F, Flicker w f k x F := by
  rw [Loop,stopDelta_eq]

namespace Flicker

lemma loop (h : Flicker w f k x F) : Loop w f :=
  loop_iff.mpr ⟨_,_,_,h⟩

lemma nonzero (h : Flicker w f k x F) : F ≠ 0 := by
  rintro rfl
  exact h.light.face_ne h.rep.ne (by rw [← h.root,zero_pow (pp_nz p k)])

lemma raise (h : Flicker w f k x F) (m : ℕ) : Flicker w f (k+m) (x^(p.val^m)) F where
  rep := by rw [pow_add]; exact h.rep.raise _
  light := h.light.pow _
  holo := h.holo
  root := by rw [pow_add,pow_mul,h.root,h.light.face_pow]
  dance := h.dance

lemma add (h : Flicker w f k x F) (h' : Flicker v g k y G) :
    Flicker (w+v) (f+g) k (x*y) (F*G) where
  rep := h.rep.add h'.rep
  light := h.light.mul h'.light
  holo := h.holo.mul h'.holo
  root := by rw [mul_pow,h.root,h'.root,h.light.face_mul h'.light]
  dance := by
    filter_upwards [h.dance,h'.dance] with γ hγ hγ' τ
    rw [Pi.mul_apply,Pi.mul_apply,Pi.add_apply,hγ,hγ',chime_add,mul_mul_mul_comm]

lemma move [Globe] (h : Flicker w f k x F) (δ : QG) :
    Flicker (δ • w) (fun γ => f (δ⁻¹ * γ * δ)) k (ratAct δ x)
      (fun τ => F (δ⁻¹ • τ)) where
  rep := by rw [← companion_rat]; exact h.rep.rat δ
  light := h.light.rat δ
  holo := h.holo.comp (mdiff_QG_smul _)
  root := by rw [h.light.face_rat,← h.root]; rfl
  dance := by
    filter_upwards [(tendsto_conj_congr δ⁻¹).eventually h.dance] with γ hγ τ
    simpa only [inv_inv,mul_smul,smul_inv_smul] using hγ (δ⁻¹ • τ)

lemma zero_of_germ (h : Flicker w f k x F) (hf : GermEq f 0) : w = 0 := by
  have hi : ∀ᶠ g in congrFilter, ∀ τ, F (g • τ) = F τ := by
    filter_upwards [hf,h.dance] with g e d τ
    rw [d,e,Pi.zero_apply,chime_zero,one_mul]
  obtain ⟨N,hn,inv⟩ := congrFilter_iff.mp hi
  have : NeZero N := ⟨hn⟩
  have slow (γ : SG) : Slow (tilt F γ) := by
    have hx := h.light.works
    rw [← h.root] at hx
    obtain ⟨m,_,hw⟩ := hx.level
    exact slow_of_pow (pp_nz p k) (weak_slow hw _)
  have wF := works ((lace_of_parabolic h.holo slow (fun g hg _ _ => inv g hg)).weak inv)
  exact (h.rep.zero_iff (pp_nz p k)).mpr
    ⟨shape F,by rw [← wF.shape_pow,h.root,h.light.shape_face]⟩

end Flicker

lemma FieldChart.Light.eventually_fixed (h : Light x) :
    ∀ᶠ g in congrFilter, ∀ τ, face x (g • τ) = face x τ := by
  obtain ⟨N,_,hf⟩ := h.works.level
  filter_upwards [eventually_GammaQ N] with g hg
  exact weak_fixed hf hg

lemma function_ne {G : ℍ → ℂ} (h : G ≠ 0) : ∃ τ, G τ ≠ 0 :=
  not_forall.mp (fun e => h (funext e))

lemma Flicker.germ_of_zero (h : Flicker 0 f k x F) : GermEq f 0 := by
  obtain ⟨z,hz⟩ := h.rep.of_zero
  obtain ⟨a,b,la,lb,bn,rfl⟩ := light_surj z
  rw [div_pow,div_eq_iff (pow_ne_zero _ bn)] at hz
  have e : (F * face b) ^ (p.val ^ k) = face a ^ (p.val ^ k) := by
    rw [mul_pow,h.root,← lb.face_pow,← la.face_pow,← h.light.face_mul (lb.pow _),hz]
  obtain ⟨c,hc,ce⟩ := proportional (pp_nz p k) (h.holo.mul lb.holo) la.holo e
  have nn : F * face b ≠ 0 := by
    intro he
    exact (h.light.mul (lb.pow (p.val^k))).face_ne (mul_ne_zero h.rep.ne (pow_ne_zero _ bn))
      (by rw [h.light.face_mul (lb.pow _), lb.face_pow, ← h.root,← mul_pow,
        he,zero_pow (pp_nz p k)])
  obtain ⟨τ,nt⟩ := function_ne nn
  filter_upwards [h.dance,la.eventually_fixed,lb.eventually_fixed] with g hd ha hb
  have ea : (F * face b) (g • τ) = (F * face b) τ := by
    rw [ce,Pi.smul_apply,Pi.smul_apply,ha]
  apply chime_injective
  rw [Pi.zero_apply,chime_zero]
  rw [Pi.mul_apply,hd,hb,mul_assoc] at ea
  exact mul_right_cancel₀ nt (by rw [one_mul]; exact ea)

namespace Loop

lemma congr (h : Loop w f) (e : GermEq f g) : Loop w g := by
  obtain ⟨k,x,F,h⟩ := loop_iff.mp h
  refine loop_iff.mpr ⟨k,x,F,{h with dance := ?_}⟩
  filter_upwards [e,h.dance] with γ he d τ
  rw [d,he]

lemma zero_iff (h : Loop w f) : w = 0 ↔ GermEq f 0 := by
  obtain ⟨k,x,F,h⟩ := loop_iff.mp h
  exact ⟨by rintro rfl; exact h.germ_of_zero,h.zero_of_germ⟩

lemma add (h : Loop w f) (h' : Loop v g) : Loop (w+v) (f+g) := by
  obtain ⟨k,x,F,h⟩ := loop_iff.mp h
  obtain ⟨l,y,G,h'⟩ := loop_iff.mp h'
  have i := h'.raise k
  rw [add_comm] at i
  exact ((h.raise l).add i).loop

lemma zero : Loop (0 : V p) 0 :=
  loop_iff.mpr ⟨0,1,1,Rep.one,Light.one,mdifferentiable_const,
    by rw [face_one,one_pow], .of_forall (by simp [chime_zero])⟩

lemma nsmul (h : Loop w f) (n : ℕ) : Loop (n • w) (n • f) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h

lemma smul (h : Loop w f) (r : ℤ_[p]) : Loop (r • w) (r • f) := by
  obtain ⟨k,hk⟩ := V.torsion w
  rw [Primary.smul_eq_residue r hk]
  apply (h.nsmul _).congr
  filter_upwards [(h.nsmul _).zero_iff.mp hk] with γ e
  rw [Pi.smul_apply,Pi.zero_apply] at e
  exact (Primary.smul_eq_residue r e).symm

lemma neg (h : Loop w f) : Loop (-w) (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma unique (h : Loop w f) (h' : Loop v g) : w = v ↔ GermEq f g := by
  have e := (h.add h'.neg).zero_iff
  simpa only [← sub_eq_add_neg,sub_eq_zero,GermEq,EventuallyEq,Pi.sub_apply,Pi.zero_apply] using e

lemma shift [Globe] (h : Loop w f) (γ : QG) :
    Loop (γ • w) (fun x => f (γ⁻¹ * x * γ)) := by
  obtain ⟨_,_,_,h⟩ := loop_iff.mp h
  exact (h.move γ).loop

end Loop
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Hecke -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace Hecke

variable (q : Primes)


def w (n : ℕ) : Gq q :=
  GL2.turn⁻¹ * GL2.diagA (uniformizer q ^ n)

def alpha (i : Fin q.val) : Gq q :=
  GL2.upper (i.val : ℚ_[q]) * GL2.diagA (uniformizer q)

def beta : Gq q :=
  GL2.diagD (uniformizer q)


def neighbor : Option (Fin q.val) → Kq q
  | none => 1
  | some i => GL2.upper (i.val : ℤ_[q]) * GL2.turn

def lower (n : ℕ) (i : Fin q.val) : Kq q :=
  GL2.lower ((i.val : ℤ_[q]) * (q.val : ℤ_[q]) ^ n)

end Hecke

variable (q : Primes)


def Wq (n : ℕ) : GA := hereG q (Hecke.w q n)


def Zq : GA := hereG q (GL2.scalar (uniformizer q))

lemma Zq_mem_center : Zq q ∈ Subgroup.center GA :=
  hereG_mem_center _ (GL2.scalar_mem_center _)



structure Batch where
  ι : Type
  [fin : Fintype ι]
  term : ι → Gq q

instance {q : Primes} (B : Batch q) : Fintype B.ι := B.fin

namespace Hecke

def upBatch : Batch q := {ι := Fin q.val, term := alpha q}

def transfer : Option (Fin q.val) → Gq q
  | none => beta q
  | some i => alpha q i

def batch : Batch q := {ι := Option (Fin q.val), term := transfer q}

def lowerBatch : ℕ → Batch q
  | 0 => {ι := Empty, term := Empty.elim}
  | 1 => {ι := Option (Fin q.val), term := fun i => kin q (neighbor q i)}
  | n + 2 => {ι := Fin q.val, term := fun i => kin q (lower q (n+1) i)}

end Hecke

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]

def Batch.act {q : Primes} (b : Batch q) : X → X :=
  curtain (fun x => ∑ i, hereG q (b.term i) • x)

lemma Batch.act_eq {q : Primes} (b : Batch q) (x : X) :
    b.act x = ∑ i, hereG q (b.term i) • x :=
  congrFun (curtain_eq _) x


def Up : X → X := (Hecke.upBatch q).act


def Hec : X → X := (Hecke.batch q).act


def Lower (n : ℕ) : X → X := (Hecke.lowerBatch q n).act

structure New (n : ℕ) (x : X) : Prop where
  stable : Stable q (flag q n) x
  left : Lower q n x = 0
  right : Lower q n (Wq q n • x) = 0

lemma Up_eq (x : X) :
    Up q x = ∑ i, hereG q (Hecke.alpha q i) • x :=
  (Hecke.upBatch q).act_eq x

lemma Hec_formula (x : X) :
    Hec q x = ∑ i, hereG q (Hecke.transfer q i) • x :=
  (Hecke.batch q).act_eq x

lemma Hec_eq (x : X) :
    Hec q x = Up q x + hereG q (Hecke.beta q) • x := by
  rw [Hec_formula, Up_eq, Fintype.sum_option, add_comm]
  rfl

@[simp] lemma Lower_zero_idx (x : X) : Lower q 0 x = 0 := by
  rw [Lower, Batch.act_eq]
  change (∑ _ : Empty, _) = 0
  simp

lemma Lower_one (x : X) :
    Lower q 1 x = ∑ i, hereK q (Hecke.neighbor q i) • x :=
  (Hecke.lowerBatch q 1).act_eq x

lemma Lower_succ_succ (n : ℕ) (x : X) :
    Lower q (n + 2) x = ∑ i, hereK q (Hecke.lower q (n+1) i) • x :=
  (Hecke.lowerBatch q (n + 2)).act_eq x

@[simp] lemma new_zero_iff (x : X) : New q 0 x ↔ Sph q x := by
  constructor
  · intro h; simpa using h.stable
  · intro h; exact ⟨by simpa, by simp, by simp⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Batch -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X]
  [AddCommGroup Y] [DistribMulAction GA Y]
  {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]

namespace Batch

variable {q : Primes} (b : Batch q)

lemma act_zero : b.act (0 : X) = 0 := by simp [act_eq]

lemma act_add (x y : X) :
    b.act (x+y) = b.act x + b.act y := by simp [act_eq, Finset.sum_add_distrib]

lemma act_sub (x y : X) :
    b.act (x-y) = b.act x - b.act y := by simp [act_eq, smul_sub, Finset.sum_sub_distrib]

lemma act_neg (x : X) :
    b.act (-x) = -b.act x := by simp [act_eq]

lemma act_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    b.act (r • x) = r • b.act x := by
  simp_rw [act_eq, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ r x

def actL (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X] :
    Module.End R X where
  toFun := b.act
  map_add' := b.act_add
  map_smul' := b.act_smul

lemma act_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    b.act (∑ i ∈ s, f i) = ∑ i ∈ s, b.act (f i) :=
  map_sum (b.actL ℤ) f s


lemma map_local (f : F) (x : X)
    (hf : ∀ g, f (hereG q g • x) = hereG q g • f x) :
    f (b.act x) = b.act (f x) := by simp [act_eq, hf]

lemma map (f : F) (hf : ∀ (g : GA) t, f (g • t) = g • f t) (x : X) :
    f (b.act x) = b.act (f x) :=
  b.map_local f x (fun _ => hf ..)

lemma commute_shift (a : GA) (h : ∀ g, Commute a (hereG q g)) (x : X) :
    b.act (a • x) = a • b.act x := by
  rw [act_eq, act_eq, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_smul, ← mul_smul, (h _).eq]

lemma away {l : Primes} (n : q ≠ l) (g : Gq l) (x : X) :
    b.act (hereG l g • x) = hereG l g • b.act x :=
  b.commute_shift _ (fun _ => commute_hereG_ne n.symm ..) x

lemma commute {l : Primes} (c : Batch l) (n : q ≠ l) (x : X) :
    b.act (c.act x) = c.act (b.act x) := by
  simp_rw [c.act_eq, b.act_sum, b.away n]

end Batch

section

variable {p q : Primes} {U : Subgroup (Kq p)} {x : X} {n : ℕ}

lemma Stable.batch (h : Stable p U x) (ne : p ≠ q) (b : Batch q) :
    Stable p U (b.act x) := by
  rw [b.act_eq]
  exact Stable.sum fun _ _ => h.away ne _

lemma Centered.batch (h : Centered x) (b : Batch q) :
    Centered (b.act x) := by
  rw [b.act_eq]
  exact Centered.sum fun _ _ => h.shift _

lemma New.map_local (h : New p n x) (f : F)
    (hf : ∀ (g : Gq p) (t : X), f (hereG p g • t) = hereG p g • f t) :
    New p n (f x) where
  stable := h.stable.map_local f (fun _ _ => hf ..)
  left := by
    rw [Lower, ← Batch.map_local (hf := fun _ => hf ..), ← Lower, h.left, map_zero]
  right := by
    rw [Wq, ← hf, Lower, ← Batch.map_local (hf := fun _ => hf ..),
      ← Lower, ← Wq, h.right, map_zero]

lemma New.batch (h : New p n x) (ne : p ≠ q) (b : Batch q) :
    New p n (b.act x) :=
  h.map_local (b.actL ℤ) (b.away ne.symm)

end

section
variable (q : Primes)

@[simp] lemma Hec_zero : Hec q (0 : X) = 0 := (Hecke.batch q).act_zero

@[simp] lemma Hec_add (x y : X) :
    Hec q (x+y) = Hec q x + Hec q y := (Hecke.batch q).act_add x y

@[simp] lemma Hec_sub (x y : X) :
    Hec q (x-y) = Hec q x - Hec q y := (Hecke.batch q).act_sub x y

@[simp] lemma Hec_neg (x : X) : Hec q (-x) = - Hec q x := (Hecke.batch q).act_neg x

@[simp] lemma Hec_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    Hec q (r • x) = r • Hec q x := (Hecke.batch q).act_smul r x

lemma Hec_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    Hec q (∑ i ∈ s, f i) = ∑ i ∈ s, Hec q (f i) :=
  (Hecke.batch q).act_sum s f

lemma map_Hec (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t) (x : X) :
    f (Hec q x) = Hec q (f x) :=
  (Hecke.batch q).map f hf x

lemma Hec_shift {g : GA} (h : evG q g = 1) (x : X) :
    Hec q (g • x) = g • Hec q x :=
  (Hecke.batch q).commute_shift _ (fun _ => commute_hereG _ (by rw [h]; exact Commute.one_left _)) x

variable {R : Type*} [Semiring R] [Module R X] [SMulCommClass GA R X]

variable (R) in
def HecL : Module.End R X := (Hecke.batch q).actL R

@[simp] lemma HecL_apply (x : X) :
    HecL q R x = Hec q x := rfl

variable {q} {p : Primes} {U : Subgroup (Kq p)} {L : Level} {x : X} {m : ℕ}

lemma Stable.Hec_away (h : Stable p U x) (ne : p ≠ q) :
    Stable p U (Hec q x) := h.batch ne (Hecke.batch q)

lemma New.Hec_away (h : New p m x) (ne : p ≠ q) :
    New p m (Hec q x) := h.batch ne (Hecke.batch q)

lemma Centered.Hec (h : Centered x) :
    Centered (Hec q x) := h.batch (Hecke.batch q)

end

section
variable (q : Primes)

@[simp] lemma Up_zero : Up q (0 : X) = 0 := (Hecke.upBatch q).act_zero

@[simp] lemma Up_add (x y : X) :
    Up q (x+y) = Up q x + Up q y := (Hecke.upBatch q).act_add x y

@[simp] lemma Up_sub (x y : X) :
    Up q (x-y) = Up q x - Up q y := (Hecke.upBatch q).act_sub x y

@[simp] lemma Up_neg (x : X) : Up q (-x) = - Up q x := (Hecke.upBatch q).act_neg x

@[simp] lemma Up_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    Up q (r • x) = r • Up q x := (Hecke.upBatch q).act_smul r x

lemma Up_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    Up q (∑ i ∈ s, f i) = ∑ i ∈ s, Up q (f i) :=
  (Hecke.upBatch q).act_sum s f

lemma map_Up (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t) (x : X) :
    f (Up q x) = Up q (f x) :=
  (Hecke.upBatch q).map f hf x

lemma Up_shift {g : GA} (h : evG q g = 1) (x : X) :
    Up q (g • x) = g • Up q x :=
  (Hecke.upBatch q).commute_shift _ (fun _ => commute_hereG _ (by rw [h]; exact Commute.one_left _)) x

variable {R : Type*} [Semiring R] [Module R X] [SMulCommClass GA R X]

variable (R) in
def UpL : Module.End R X := (Hecke.upBatch q).actL R

@[simp] lemma UpL_apply (x : X) :
    UpL q R x = Up q x := rfl

variable {q} {p : Primes} {U : Subgroup (Kq p)} {L : Level} {x : X} {m : ℕ}

lemma Stable.Up_away (h : Stable p U x) (ne : p ≠ q) :
    Stable p U (Up q x) := h.batch ne (Hecke.upBatch q)

lemma New.Up_away (h : New p m x) (ne : p ≠ q) :
    New p m (Up q x) := h.batch ne (Hecke.upBatch q)

lemma Centered.Up (h : Centered x) :
    Centered (Up q x) := h.batch (Hecke.upBatch q)

end

section
variable (q : Primes) (n : ℕ)

@[simp] lemma Lower_zero : Lower q n (0 : X) = 0 := (Hecke.lowerBatch q n).act_zero

@[simp] lemma Lower_add (x y : X) :
    Lower q n (x+y) = Lower q n x + Lower q n y := (Hecke.lowerBatch q n).act_add x y

@[simp] lemma Lower_sub (x y : X) :
    Lower q n (x-y) = Lower q n x - Lower q n y := (Hecke.lowerBatch q n).act_sub x y

@[simp] lemma Lower_neg (x : X) : Lower q n (-x) = - Lower q n x := (Hecke.lowerBatch q n).act_neg x

@[simp] lemma Lower_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    Lower q n (r • x) = r • Lower q n x := (Hecke.lowerBatch q n).act_smul r x

lemma Lower_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    Lower q n (∑ i ∈ s, f i) = ∑ i ∈ s, Lower q n (f i) :=
  (Hecke.lowerBatch q n).act_sum s f

lemma map_Lower (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t) (x : X) :
    f (Lower q n x) = Lower q n (f x) :=
  (Hecke.lowerBatch q n).map f hf x

lemma Lower_shift {g : GA} (h : evG q g = 1) (x : X) :
    Lower q n (g • x) = g • Lower q n x :=
  (Hecke.lowerBatch q n).commute_shift _ (fun _ => commute_hereG _ (by rw [h]; exact Commute.one_left _)) x

variable {R : Type*} [Semiring R] [Module R X] [SMulCommClass GA R X]

variable (R) in
def LowerL : Module.End R X := (Hecke.lowerBatch q n).actL R

@[simp] lemma LowerL_apply (x : X) :
    LowerL q n R x = Lower q n x := rfl

variable {q} {p : Primes} {U : Subgroup (Kq p)} {L : Level} {x : X} {m : ℕ}

lemma Stable.Lower_away (h : Stable p U x) (ne : p ≠ q) :
    Stable p U (Lower q n x) := h.batch ne (Hecke.lowerBatch q n)

lemma New.Lower_away (h : New p m x) (ne : p ≠ q) :
    New p m (Lower q n x) := h.batch ne (Hecke.lowerBatch q n)

lemma Centered.Lower (h : Centered x) :
    Centered (Lower q n x) := h.batch (Hecke.lowerBatch q n)

end

section

variable {q : Primes} {n : ℕ} {x y : X}

lemma New.zero : New q n (0 : X) :=
  ⟨Stable.zero, by simp, by simp⟩

lemma New.add (hx : New q n x) (hy : New q n y) : New q n (x + y) :=
  ⟨hx.stable.add hy.stable, by simp [hx.left,hy.left], by simp [hx.right,hy.right]⟩

lemma New.neg (h : New q n x) : New q n (-x) :=
  ⟨h.stable.neg, by simp [h.left], by simp [h.right]⟩

lemma New.sub (hx : New q n x) (hy : New q n y) : New q n (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def newGroup (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
          (q : Primes) (n : ℕ) :
          AddSubgroup X where
        carrier := {x | New q n x}
        zero_mem' := New.zero
  /- -/ add_mem' := New.add
        neg_mem' := New.neg

lemma New.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, New q n (f i)) :
    New q n (∑ i ∈ s, f i) :=
  (newGroup X q n).sum_mem h

lemma New.fintype_sum {ι : Type*} [Fintype ι] {f : ι → X}
    (h : ∀ i, New q n (f i)) :
    New q n (∑ i, f i) :=
  New.sum (fun i _ => h i)

lemma New.smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (h : New q n x) (r : R) : New q n (r • x) :=
  ⟨h.stable.smul _, by simp [h.left], by rw [smul_comm _ r, Lower_smul,h.right,smul_zero]⟩

def newSpace (R : Type*) [Semiring R]
          (X : Type*) [AddCommGroup X] [DistribMulAction GA X]
          [Module R X] [SMulCommClass GA R X]
          (q : Primes) (n : ℕ) :
          Submodule R X where
        carrier := {x | New q n x}
        zero_mem' := New.zero
  /- -/ add_mem' := New.add
        smul_mem' r _ h := New.smul h r

lemma mem_newSpace (R : Type*) [Semiring R]
    [Module R X] [SMulCommClass GA R X] :
    x ∈ newSpace R X q n ↔ New q n x := Iff.rfl

end

lemma Hec_comm (p q : Primes) (x : X) : Hec p (Hec q x) = Hec q (Hec p x) := by
  rcases eq_or_ne p q with rfl|ne
  · rfl
  exact (Hecke.batch p).commute (Hecke.batch q) ne x

lemma Up_comm (p q : Primes) (x : X) : Up p (Up q x) = Up q (Up p x) := by
  rcases eq_or_ne p q with rfl|ne
  · rfl
  exact (Hecke.upBatch p).commute (Hecke.upBatch q) ne x

lemma Hec_Up {p q : Primes} (ne : p ≠ q) (x : X) :
    Hec p (Up q x) = Up q (Hec p x) :=
  (Hecke.batch p).commute (Hecke.upBatch q) ne x

lemma New.map {p : Primes} {n : ℕ} {x : X} (h : New p n x)
    (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t) :
    New p n (f x) := h.map_local _ (fun _ => hf _)

lemma New.shift {q : Primes} {n : ℕ} {x : X} (h : New q n x) {g : GA} (e : evG q g = 1) :
    New q n (g • x) :=
  h.map_local (DistribSMul.toAddMonoidHom X g) (by
    intro a t
    change g • hereG q a • t = hereG q a • g • t
    rw [← mul_smul, ← mul_smul]
    have c : Commute g (hereG q a) := commute_hereG _ (by rw [e]; exact Commute.one_left _)
    rw [c.eq])

lemma new_map_iff {p : Primes} {n : ℕ} {x : X}
    (f : F) (hf : ∀ (g : GA) (t : X), f (g • t) = g • f t)
    (hi : Function.Injective f) :
    New p n (f x) ↔ New p n x := by
  refine ⟨fun h => ⟨(stable_map_iff f hf hi).mp h.stable, hi ?_, hi ?_⟩, fun h => h.map _ hf⟩
  · rw [map_Lower _ _ f hf, h.left, map_zero]
  · rw [map_Lower _ _ f hf, hf, h.right, map_zero]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Fricke -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace GL2

variable {R : Type*} [CommRing R]

lemma turn_inv :
    (turn : GL2 R)⁻¹ = ⟨0,1,-1,0,by simp⟩ := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply GL2.ext <;> simp

end GL2

variable (q : Primes) (n : ℕ)

namespace Hecke

@[simp] lemma w_a : (w q n).a = 0 := by simp [w, GL2.turn_inv, -map_pow]
@[simp] lemma w_b : (w q n).b = 1 := by simp [w, GL2.turn_inv, -map_pow]
@[simp] lemma w_c : (w q n).c = -((q.val : ℚ_[q]) ^ n) := by simp [w, GL2.turn_inv, -map_pow]
@[simp] lemma w_d : (w q n).d = 0 := by simp [w, GL2.turn_inv, -map_pow]

lemma w_sq :
    w q n * w q n = GL2.scalar (-(uniformizer q ^ n)) := by
  apply GL2.ext <;> simp

lemma conjugate_w_exists (k : Kq q) (h : k ∈ flag q n) :
    ∃ k' ∈ flag q n, kin q k * w q n = w q n * kin q k' := by
  rw [mem_flag, residue_eq_zero_iff] at h
  obtain ⟨c,e⟩ := h
  let k' : Kq q :=
    ⟨k.d, -c, -((q.val : ℤ_[q]) ^ n * k.b), k.a, by
      convert k.unit using 1
      rw [e]
      ring⟩
  refine ⟨k', ?_, ?_⟩
  · rw [mem_flag, residue_eq_zero_iff]
    exact dvd_neg.mpr (dvd_mul_right ..)
  · apply GL2.ext <;> simp [k',e,mul_comm]


end Hecke

lemma Wq_sq :
    Wq q n * Wq q n =
      (Zq q ^ n) * hereK q (GL2.scalar (-1)) := by
  rw [Wq, ← map_mul, Hecke.w_sq, Zq, ← map_pow,
    ← hereG_kin, ← map_mul, kin_scalar, ← map_pow, ← map_mul]
  congr 2
  ext
  simp

lemma Wq_sq_center : Wq q n * Wq q n ∈ Subgroup.center GA := by
  rw [Wq, ← map_mul, Hecke.w_sq]
  exact hereG_mem_center _ (GL2.scalar_mem_center _)

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X] {x : X} {q n}

lemma Stable.W (h : Stable q (flag q n) x) :
    Stable q (flag q n) (Wq q n • x) := by
  intro k hk
  obtain ⟨k',hk',e⟩ := Hecke.conjugate_w_exists q n k hk
  rw [Wq, ← hereG_kin, ← mul_smul, ← map_mul, e, map_mul, mul_smul,
    hereG_kin, h k' hk']

lemma Stable.W_W (h : Stable q (flag q n) x) :
    Wq q n • Wq q n • x = (Zq q ^ n) • x := by
  rw [← mul_smul, Wq_sq, mul_smul, h _ (scalar_mem_flag ..)]

lemma New.W (h : New q n x) : New q n (Wq q n • x) where
  stable := h.stable.W
  left := h.right
  right := by
    have c := Subgroup.mem_center_iff.mp (Wq_sq_center q n)
    rw [← mul_smul, Lower, Batch.commute_shift _ _ (fun _ => (c _).symm),
      ← Lower, h.left, smul_zero]

lemma Fixed.W {L : Level} (h : Fixed L x) (e : L q = flag q n) :
    Fixed L (Wq q n • x) := by
  intro p
  rcases eq_or_ne p q with rfl|ne
  · rw [e]
    exact ((h p).mono e.ge).W
  exact (h p).away ne _

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Reps -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology



structure Reps {G : Type*} [Group G] (S : Set G) (V : Subgroup G)
    {ι : Type*} (g : ι → G) : Prop where
  mem (i : ι) : g i ∈ S
  cover (x : G) (hx : x ∈ S) : ∃ i, (g i)⁻¹ * x ∈ V
  unique (i j : ι) : (g i)⁻¹ * g j ∈ V → i = j

namespace Reps

variable {G : Type*} [Group G] {S : Set G} {V U : Subgroup G}
  {ι κ : Type*} {g : ι → G} {h : κ → G}


lemma exists_equiv (r : Reps S V g) (s : Reps S V h) :
    ∃ e : ι ≃ κ, ∀ i, (g i)⁻¹ * h (e i) ∈ V := by
  choose e he using fun i => s.cover _ (r.mem i)
  choose f hf using fun j => r.cover _ (s.mem j)
  simp_rw [← QuotientGroup.eq] at he hf
  refine ⟨⟨e, f, fun i => ?_, fun j => ?_⟩, fun i => QuotientGroup.eq.mp (he i).symm⟩
  · exact r.unique _ _ (QuotientGroup.eq.mp ((hf _).trans (he _)))
  · exact s.unique _ _ (QuotientGroup.eq.mp ((he _).trans (hf _)))

lemma sum_equiv [Fintype ι] [Fintype κ] (r : Reps S V g) (s : Reps S V h)
    {Y : Type*} [AddCommMonoid Y] {u : ι → Y} {v : κ → Y}
    (e : ∀ i j, (g i)⁻¹ * h j ∈ V → u i = v j) :
    ∑ i, u i = ∑ j, v j := by
  obtain ⟨f,hf⟩ := r.exists_equiv s
  exact Fintype.sum_equiv f _ _ (fun i => e _ _ (hf i))

lemma left (r : Reps U V g) {a : G} (ha : a ∈ U) :
    Reps U V (fun i => a * g i) where
  mem i := U.mul_mem ha (r.mem i)
  cover x hx := by
    simpa [mul_assoc] using r.cover _ (U.mul_mem (U.inv_mem ha) hx)
  unique i j := by simpa [mul_assoc] using r.unique i j

lemma map {H : Type*} [Group H] (r : Reps U V g)
    (f : G →* H) (hf : Function.Injective f) :
    Reps (U.map f) (V.map f) (fun i => f (g i)) where
  mem i := ⟨_,r.mem i,rfl⟩
  cover := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := r.cover x hx
    exact ⟨i,_,hi,by simp⟩
  unique i j := by
    rintro ⟨x,hx,e⟩
    apply r.unique
    rw [← map_inv, ← map_mul] at e
    rwa [← hf e]

section
variable {X : Type*} [AddCommMonoid X] [DistribMulAction G X] [Fintype ι]

lemma trace_eq [Fintype κ] (r : Reps S V g) (s : Reps S V h)
    {x : X} (hx : ∀ a ∈ V, a • x = x) :
    ∑ i, g i • x = ∑ j, h j • x :=
  r.sum_equiv s (by
    intro i j e
    have := hx _ e
    rwa [mul_smul, inv_smul_eq_iff, eq_comm] at this)

lemma fixed_trace (r : Reps U V g) {x : X} (hx : ∀ a ∈ V, a • x = x)
    {a : G} (ha : a ∈ U) :
    a • (∑ i, g i • x) = ∑ i, g i • x := by
  simpa [Finset.smul_sum, mul_smul] using (r.left ha).trace_eq r hx

end

end Reps

universe u

lemma exists_reps {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S : Set G} {V : Subgroup G} (c : IsCompact S) (o : IsOpen (V : Set G)) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : ι → G), Reps S V g := by
  let T := (QuotientGroup.mk : G → G ⧸ V) '' S
  have := QuotientGroup.discreteTopology o
  have h : T.Finite := (c.image QuotientGroup.continuous_mk).finite_of_discrete
  choose g hg e using fun i : T => show ∃ x ∈ S, QuotientGroup.mk x = i.val from i.property
  refine ⟨T, h.fintype, g, hg, fun x hx => ?_, fun i j he => Subtype.ext ?_⟩
  · exact ⟨⟨_,x,hx,rfl⟩, QuotientGroup.eq.mp (e _)⟩
  · rw [← e, ← e]
    exact QuotientGroup.eq.mpr he

lemma Level.Good.reps {L M : Level} (h : L.Good) (k : M.Good) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → KA), Reps L.ka M.ka g :=
  exists_reps h.compact_ka k.isOpen_ka

lemma Reps.ig_map {L M : Level} {ι : Type*} {g : ι → KA}
    (h : Reps L.ka M.ka g) : Reps L.ga M.ga (fun i => ig (g i)) :=
  h.map _ ig_injective

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Neighbors -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable (q : Primes)

lemma mem_flag_one (k : Kq q) :
    k ∈ flag q 1 ↔ PadicInt.toZMod k.c = 0 := by
  rw [mem_flag, residue_eq_zero_iff, pow_one, toZMod_eq_zero]

namespace Hecke

private lemma inv_neighbor (i : Fin q.val) :
    (neighbor q (some i))⁻¹ =
      ⟨0,1,-1,i.val,by simp⟩ := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply GL2.ext <;> simp [neighbor]

lemma inv_neighbor_mem (i : Fin q.val) (k : Kq q) :
    (neighbor q (some i))⁻¹ * k ∈ flag q 1 ↔
      PadicInt.toZMod k.a = i.val * PadicInt.toZMod k.c := by
  rw [mem_flag_one, inv_neighbor]
  simp

  rw [neg_add_eq_zero]

lemma fin_injective : Function.Injective (fun i : Fin q.val => (i.val : ZMod q.val)) := by
  intro i j e
  apply Fin.ext
  simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using congrArg ZMod.val e

lemma neighbor_reps :
    Reps (⊤ : Subgroup (Kq q)) (flag q 1) (neighbor q) where
  mem _ := Subgroup.mem_top _
  cover k _ := by
    by_cases h : PadicInt.toZMod k.c = 0
    · exact ⟨none, by simpa [neighbor, mem_flag_one]⟩
    let z := PadicInt.toZMod k.a / PadicInt.toZMod k.c
    refine ⟨some ⟨z.val, z.val_lt⟩, ?_⟩
    rw [inv_neighbor_mem, Fin.val_mk, ZMod.natCast_zmod_val, div_mul_cancel₀ _ h]
  unique i j := by
    cases i with
    | none =>
      cases j
      · simp
      · simp [neighbor, mem_flag_one]
    | some i =>
      rw [inv_neighbor_mem]
      cases j
      · simp [neighbor]
      · simp [neighbor]
        intro h
        exact fin_injective q h.symm

end Hecke

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Spherical -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

lemma hereK_injective (q : Primes) : Function.Injective (hereK q) := by
  intro x y h
  apply kin_injective
  simpa using congrArg (evG q) h

namespace Hecke

variable (q : Primes)

lemma neighbor_mul_w (i : Fin q.val) :
    kin q (neighbor q (some i)) * w q 1 = alpha q i := by
  simp [neighbor, w, alpha, mul_assoc]

lemma w_eq_beta :
    w q 1 = beta q * kin q GL2.turn⁻¹ := by
  apply GL2.ext <;> simp [beta, GL2.turn_inv]

end Hecke

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]
  {q : Primes} {x : X}

lemma Reps.stable {U V : Subgroup (Kq q)} {ι : Type*} [Fintype ι] {f : ι → Kq q}
    (r : Reps U V f) (h : Stable q V x) :
    Stable q U (∑ i, hereK q (f i) • x) := by
  intro k hk
  apply (r.map _ (hereK_injective q)).fixed_trace ?_ ⟨_,hk,rfl⟩
  rintro _ ⟨_,v,rfl⟩
  exact h _ v

lemma Stable.sph_lower_one (h : Stable q (flag q 1) x) :
    Sph q (Lower q 1 x) := by
  rw [Lower_one]
  exact (Hecke.neighbor_reps q).stable h


lemma Sph.lower_one (h : Sph q x) : Lower q 1 x = (q.val + 1 : ℕ) • x := by
  rw [Lower_one]
  simp [h.eq]

lemma Lower_one_W (q : Primes) (x : X) :
    Lower q 1 (Wq q 1 • x) = Up q x + Wq q 1 • x := by
  rw [Lower_one, Fintype.sum_option, add_comm, Wq, Up_eq]
  simp_rw [← hereG_kin, ← mul_smul, ← map_mul, Hecke.neighbor_mul_w]
  simp [Hecke.neighbor]

lemma Sph.W_one (h : Sph q x) :
    Wq q 1 • x = hereG q (Hecke.beta q) • x := by
  rw [Wq, Hecke.w_eq_beta, map_mul, mul_smul, hereG_kin, h.eq]

lemma Sph.lower_one_W (h : Sph q x) :
    Lower q 1 (Wq q 1 • x) = Hec q x := by
  rw [Lower_one_W, h.W_one, Hec_eq]

lemma Sph.hec (h : Sph q x) : Sph q (Hec q x) := by
  rw [← h.lower_one_W]
  exact (h.stable _).W.sph_lower_one

lemma New.up_one (h : New q 1 x) : Up q x = -(Wq q 1 • x) := by
  rw [eq_neg_iff_add_eq_zero, ← Lower_one_W, h.right]

lemma Fixed.hec {L : Level} (h : Fixed L x) (s : Sph q x) :
    Fixed L (Hec q x) := by
  intro p
  rcases eq_or_ne p q with rfl|ne
  · exact s.hec.stable _
  exact (h p).Hec_away ne

lemma Sph.shift_eq (h : Sph q x) (g : GA)
    (hg : evG q g ∈ integral q) :
    g • x = GA.keep {q}ᶜ g • x := by
  obtain ⟨k,hk⟩ := hg
  have e : GA.keep {q}ᶜ g * hereK q k = g := by
    apply GA.ext
    intro l
    rcases eq_or_ne l q with rfl|ne
    · simp [hk]
    · simp [ne]
  rw [← h.eq k]
  rw [← mul_smul, ← mul_smul, e]
  rw [mul_smul, h.eq]

lemma Sph.shift (h : Sph q x) (g : GA) (hg : evG q g ∈ integral q) :
    Sph q (g • x) := by
  rw [h.shift_eq g hg]
  exact h.shift_of_one (by simp)

lemma Sph.shift_hec (h : Sph q x) (g : GA) (hg : evG q g ∈ integral q) :
    g • Hec q x = Hec q (g • x) := by
  rw [h.hec.shift_eq g hg, h.shift_eq g hg, Hec_shift _ (by simp)]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Localized -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable (p : Primes) (t : Primes → ℤ_[p])


def Diagnostic : Prop :=
  ∀ N : ℕ, N ≠ 0 → ∃ᶠ q : Primes in cofinite,
    (q.val ≡ 1 [MOD N]) ∧ IsUnit (t q - (q.val+1 : ℤ_[p]))

variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X] [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]
  [AddCommGroup Y] [DistribMulAction GA Y] [Module ℤ_[p] Y] [SMulCommClass GA ℤ_[p] Y]

def deviation (q : Primes) : Module.End ℤ_[p] X :=
  HecL q ℤ_[p] - t q • LinearMap.id

lemma deviation_apply (q : Primes) (x : X) :
    deviation p t q x = Hec q x - t q • x := rfl


def nilAt (q : Primes) (x : X) : Prop :=
  ∃ n : ℕ, (deviation p t q ^ n) x = 0


def Localized (x : X) : Prop :=
  ∀ᶠ q in cofinite, nilAt p t q x


variable {p t} {q : Primes} {x y : X}

lemma nilAt.eventually (h : nilAt p t q x) :
    ∀ᶠ n : ℕ in atTop, (deviation p t q ^ n) x = 0 := by
  obtain ⟨n,h⟩ := h
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Nat.sub_add_cancel hm, pow_add, mul_apply_eq_comp, h, map_zero]

lemma nilAt.of_eigen (h : Hec q x = t q • x) :
    nilAt p t q x :=
  ⟨1, by rw [pow_one, deviation_apply, h, sub_self]⟩

lemma nilAt.zero : nilAt p t q (0 : X) :=
  ⟨0, map_zero _⟩

lemma nilAt.add (hx : nilAt p t q x) (hy : nilAt p t q y) :
    nilAt p t q (x+y) := by
  obtain ⟨n,e,f⟩ := (hx.eventually.and hy.eventually).exists
  exact ⟨n, by rw [map_add, e, f, add_zero]⟩

lemma nilAt.smul (hx : nilAt p t q x) (a : ℤ_[p]) :
    nilAt p t q (a • x) := by
  obtain ⟨n,e⟩ := hx
  exact ⟨n, by rw [map_smul, e, smul_zero]⟩

lemma Localized.of_eigen (h : ∀ᶠ q in cofinite, Hec q x = t q • x) :
    Localized p t x :=
  h.mono fun _ => nilAt.of_eigen

lemma Localized.zero : Localized p t (0 : X) :=
  Eventually.of_forall fun _ => nilAt.zero

lemma Localized.add (hx : Localized p t x) (hy : Localized p t y) :
    Localized p t (x+y) :=
  (Filter.Eventually.and hx hy).mono fun _ h => h.1.add h.2

lemma Localized.smul (hx : Localized p t x) (a : ℤ_[p]) :
    Localized p t (a • x) :=
  Filter.Eventually.mono hx fun _ h => h.smul a

lemma Localized.neg (hx : Localized p t x) : Localized p t (-x) := by
  simpa using hx.smul (-1)

lemma Localized.sub (hx : Localized p t x) (hy : Localized p t y) :
    Localized p t (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable (p t X) in
def localSpace : Submodule ℤ_[p] X where
        carrier := {x | Localized p t x}
        zero_mem' := Localized.zero
  /- -/ add_mem' := Localized.add
        smul_mem' _ _ h := Localized.smul h _

lemma Localized.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, Localized p t (f i)) :
    Localized p t (∑ i ∈ s, f i) :=
  (localSpace p t X).sum_mem h

section

variable {F : Type*} [FunLike F X Y] [LinearMapClass F ℤ_[p] X Y]

variable (t) in
lemma map_deviation_pow (f : F) (hf : ∀ x, f (Hec q x) = Hec q (f x)) (n : ℕ) (x : X) :
    f ((deviation p t q ^ n) x) = (deviation p t q ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, deviation_apply, map_sub, map_smul, hf, ih]

lemma nilAt.map (h : nilAt p t q x) (f : F) (hf : ∀ x, f (Hec q x) = Hec q (f x)) :
    nilAt p t q (f x) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n, by rw [← map_deviation_pow t f hf, e, map_zero]⟩

lemma Localized.map_tail (h : Localized p t x) (f : F)
    (hf : ∀ᶠ q in cofinite, ∀ x, f (Hec q x) = Hec q (f x)) :
    Localized p t (f x) :=
  (hf.and h).mono (fun _ u => u.2.map f u.1)

lemma Localized.map (h : Localized p t x) (f : F)
    (hf : ∀ (g : GA) x, f (g • x) = g • f x) :
    Localized p t (f x) :=
  h.map_tail f (Eventually.of_forall fun _ => map_Hec _ f hf)

lemma localized_map_iff (f : F)
    (hf : ∀ (g : GA) x, f (g • x) = g • f x)
    (hi : Function.Injective f) :
    Localized p t (f x) ↔ Localized p t x := by
  refine ⟨fun h => Filter.Eventually.mono h ?_, fun h => h.map f hf⟩
  rintro q ⟨n,e⟩
  exact ⟨n, hi (by rw [map_zero, map_deviation_pow _ _ (map_Hec q f hf), e])⟩

end

variable (t)

lemma Sph.deviation_pow (h : Sph q x) (n : ℕ) :
    Sph q ((deviation p t q ^ n) x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, deviation_apply]
    exact ih.hec.sub (ih.smul _)

lemma Sph.shift_deviation_pow (h : Sph q x) (n : ℕ) (g : GA) (hg : evG q g ∈ integral q) :
    g • (deviation p t q ^ n) x = (deviation p t q ^ n) (g • x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, deviation_apply]
    rw [smul_sub, (h.deviation_pow t n).shift_hec g hg, smul_comm g (t q), ih]

variable {t}

lemma Localized.shift [AdSmooth X] (h : Localized p t x) (g : GA) :
    Localized p t (g • x) := by
  filter_upwards [h, eventually_sph x, g.eventually_integral] with q hx hs hg
  obtain ⟨n,e⟩ := hx
  exact ⟨n, by rw [← hs.shift_deviation_pow t n g hg, e, smul_zero]⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Paths -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto



structure Paths (W : Type*) [AddCommGroup W] where
  toFun : P → P → W
  chain : ∀ x y z, toFun x y + toFun y z = toFun x z

namespace Paths

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V]

instance : FunLike (Paths W) P (P → W) where
  coe := toFun
  coe_injective := by
    rintro ⟨⟩ ⟨⟩ h
    cases h; rfl

@[simp] lemma toFun_eq_coe (f : Paths W) : f.toFun = f := rfl

@[simp] lemma mk_apply (f : P → P → W) (h) (x y) :
    (⟨f,h⟩ : Paths W) x y = f x y := rfl

lemma ext {f g : Paths W} (h : ∀ x y, f x y = g x y) : f = g :=
  DFunLike.ext _ _ fun x => funext (h x)

variable (f g : Paths W) (x y z : P)

lemma join : f x y + f y z = f x z := f.chain x y z

@[simp] lemma self : f x x = 0 := by simpa using f.join x x x

lemma flip : f y x = - f x y := neg_eq_of_add_eq_zero_right (by rw [join,self]) |>.symm


lemma diff : f x z - f x y = f y z := by rw [← f.join x y z]; abel


def of (p : P → W) : Paths W where
  toFun x y := p y - p x
  chain _ _ _ := by abel

@[simp] lemma of_apply (p : P → W) (x y) :
    of p x y = p y - p x := rfl

instance : Zero (Paths W) :=
  ⟨⟨fun _ _ => 0, by simp⟩⟩

instance : Add (Paths W) :=
  ⟨fun f g => ⟨fun x y => f x y + g x y, fun x y z => by
    rw [add_add_add_comm, f.join, g.join]⟩⟩

instance : Neg (Paths W) :=
  ⟨fun f => ⟨fun x y => -f x y, fun x y z => by rw [← f.join x y z]; abel⟩⟩

instance : Sub (Paths W) :=
  ⟨fun f g => ⟨fun x y => f x y - g x y, fun x y z => by
    rw [← f.join x y z, ← g.join x y z]; abel⟩⟩

instance {R : Type*} [Semiring R] [Module R W] : SMul R (Paths W) :=
  ⟨fun r f => ⟨fun x y => r • f x y, fun _ _ _ => by rw [← smul_add, f.join]⟩⟩

instance : AddCommGroup (Paths W) :=
  Function.Injective.addCommGroup (fun f : Paths W => ⇑f) DFunLike.coe_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_apply : (0 : Paths W) x y = 0 := rfl
@[simp] lemma add_apply : (f+g) x y = f x y + g x y := rfl
@[simp] lemma neg_apply : (-f) x y = -f x y := rfl
@[simp] lemma sub_apply : (f-g) x y = f x y - g x y := rfl

def eval : Paths W →+ W where
  toFun f := f x y
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Paths W) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y :=
  map_sum (eval x y) f s

instance : SMul QG (Paths W) :=
  ⟨fun γ f => ⟨fun x y => f (γ⁻¹ • x) (γ⁻¹ • y), fun _ _ _ => f.join ..⟩⟩

lemma shift_apply (γ : QG) : (γ • f) x y = f (γ⁻¹ • x) (γ⁻¹ • y) := rfl

instance : DistribMulAction QG (Paths W) where
  one_smul _ := Paths.ext (by simp [shift_apply])
  mul_smul _ _ _ := Paths.ext (by simp [shift_apply, mul_smul])
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[simp] lemma shift_smul (γ : QG) : (γ • f) (γ • x) (γ • y) = f x y := by
  simp [shift_apply]

def map (u : W →+ V) : Paths W →+ Paths V where
  toFun f := ⟨fun x y => u (f x y), fun _ _ _ => by rw [← map_add, join]⟩
  map_zero' := Paths.ext fun _ _ => map_zero u
  map_add' _ _ := Paths.ext fun _ _ => map_add u _ _

@[simp] lemma map_apply (u : W →+ V) : map u f x y = u (f x y) := rfl

variable {R : Type*} [Semiring R] [Module R W] [Module R V]

def toFunAdd : Paths W →+ (P → P → W) where
  toFun f := f
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module R (Paths W) :=
  Function.Injective.module R toFunAdd DFunLike.coe_injective (fun _ _ => rfl)

instance : SMulCommClass QG R (Paths W) where
  smul_comm _ _ _ := rfl

@[simp] lemma smul_apply (r : R) : (r • f) x y = r • f x y := rfl

def mapL (u : W →ₗ[R] V) : Paths W →ₗ[R] Paths V where
  toFun := map u.toAddMonoidHom
  map_add' := map_add _
  map_smul' _ _ := Paths.ext fun _ _ => map_smul u _ _

@[simp] lemma mapL_apply (u : W →ₗ[R] V) : mapL u f x y = u (f x y) := rfl

end Paths

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

