import Conjectures.Bsd.LfunctionRational.Part07
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part52
import Conjectures.Bsd.LfunctionRational.Part62
import Conjectures.Bsd.LfunctionRational.Part63
import Conjectures.Bsd.LfunctionRational.Part64
import Conjectures.Bsd.LfunctionRational.Part67
import Conjectures.Bsd.LfunctionRational.Part68
import Conjectures.Bsd.LfunctionRational.Part88
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Padics.Hensel

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Salvo -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance NumberField

variable {K : Type} [Field K] [NumberField K]
variable {p : Nat.Primes} {S : Finset Nat.Primes}

structure Salvo (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) (p : Nat.Primes) where
  old : Breath K S
  new : Breath K S
  puff : Puff old new p
  radius : ℝ
  pos : 0 < radius
  thin : old.Thin radius
  avoid (q) (hq : q ∈ S) (x : North.QL q) (pow : x^(p:ℕ) = 1) (near : ‖x-1‖ ≤ radius) : x = 1

lemma salvo (K : Type) [Field K] [NumberField K] (hp : p ∈ S) :
    Nonempty (Salvo K S p) := by
  obtain ⟨r,pr,h⟩ := hush S p.2.pos
  obtain ⟨u,v,thin,⟨e⟩⟩ := puff_exists K hp pr
  exact ⟨⟨u,v,e,r,pr,thin,h⟩⟩

namespace Salvo
variable (s : Salvo K S p)

def reduce : s.new.Registry 1 →+ s.old.Registry 1 :=
  QuotientAddGroup.map _ _ (.id _) (by
    rintro _ ⟨⟨x,i⟩,rfl⟩
    exact ⟨(⟨_,s.puff.le x.2⟩,i),rfl⟩)

lemma paid_zero (x : s.old.U) (n : ℤ) :
    s.new.record 1 (s.old.print 1 (x,n)) = 0 ↔ s.puff.π x = 0 := by
  rw [(s.new.short _).exact,s.puff.test]
  refine ⟨?_, fun h ↦ ⟨(⟨_,h⟩,n),rfl⟩⟩
  rintro ⟨⟨y,i⟩,eq⟩
  have he : ((⟨_,s.puff.le y.2⟩ : s.old.U),i) = (x,n) := (s.old.short 1).inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact y.2

def winds := s.puff.π.comp (AddMonoidHom.fst s.old.U ℤ)

lemma winds_surj : Surjective s.winds := by
  intro y
  obtain ⟨x,rfl⟩ := s.puff.surj y
  exact ⟨(x,0),rfl⟩

def paid : (Arch K → (ZMod p)) →+ s.new.Registry 1 :=
  s.winds.liftOfSurjective s.winds_surj
    ⟨(s.new.record 1).comp (s.old.print 1),fun _ h ↦ (s.paid_zero _ _).mpr h⟩

lemma paid_eq (x : s.old.U × ℤ) :
    s.paid (s.winds x) = s.new.record 1 (s.old.print 1 x) := by simp [paid]

lemma paid_short :
    Short (rails.row (ZMod p)) (s.new.turn 1) (s.old.turn 1) s.paid s.reduce where
  left g x := by
    obtain ⟨x,rfl⟩ := s.winds_surj x
    have u : s.old.motion.Sync (rails.row (ZMod p)) s.winds := fun g x ↦ s.puff.sync g x.1
    rw [← u,paid_eq,paid_eq,(s.old.short _).left,(s.new.short _).right]
  right g x := by
    obtain ⟨x,rfl⟩ := (s.new.short _).surj x
    rfl
  inj := (injective_iff_map_eq_zero _).mpr (by
    intro x hx
    obtain ⟨x,rfl⟩ := s.winds_surj x
    rw [paid_eq] at hx
    exact (s.paid_zero _ _).mp hx)
  surj x := by
    obtain ⟨x,rfl⟩ := (s.old.short _).surj x
    exact ⟨s.new.record 1 x,rfl⟩
  exact x := by
    refine ⟨?_,?_⟩
    · obtain ⟨x,rfl⟩ := (s.new.short _).surj x
      change s.old.record 1 x = 0 → _
      rw [(s.old.short _).exact]
      rintro ⟨y,rfl⟩; exact ⟨_,s.paid_eq y⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := s.winds_surj y
      rw [paid_eq]; exact (s.old.short 1).vanish _

lemma pay_p (x : s.old.U × ℤ) :
    s.new.record 1 ((p:ℕ) • s.old.print 1 x) = 0 := by
  rw [map_nsmul,← paid_eq,← map_nsmul]
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul,map_zero]

end Salvo

abbrev PatchPoint (K : Type) [Field K] [NumberField K] (T : Finset Nat.Primes) :=
  ↥(overP K T)

def patches (T : Finset Nat.Primes) : Move (Deck K) (PatchPoint K T) where
  act g v := ⟨ports g v.val,by simpa only [mem_over,ports_p] using v.2⟩
  one _ := Subtype.ext (ports.one _)
  mul _ _ _ := Subtype.ext (ports.mul ..)

abbrev Tagline (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (T : Finset Nat.Primes) :=
  (PatchPoint K T → ZMod p) × (Rim K → ZMod p)

def tagline (p : Nat.Primes) (T : Finset Nat.Primes) :
    Dance (Deck K) (Tagline K p T) :=
  ((patches T).row (ZMod p)).prod (rims.row _)

def zone (p : Nat.Primes) (T : Finset Nat.Primes) :
          AddSubgroup (Cardboard K S) where
        carrier := {x | ∀ v, v.p ∉ T → (x.1.val v : ZMod p) = 0}
        zero_mem' _ _ := Int.cast_zero
  /- -/ add_mem' {x y} hx hy v hv := by
          change ((x.1.val v + y.1.val v : ℤ) : ZMod p) = 0
          rw [Int.cast_add,hx v hv,hy v hv,add_zero]
        neg_mem' {x} hx v hv := by
          change ((-x.1.val v : ℤ) : ZMod p) = 0
          rw [Int.cast_neg,hx v hv,neg_zero]

lemma zone_stable (p : Nat.Primes) (T : Finset Nat.Primes) :
    (cardboard (K := K) (S := S)).Stable (zone p T) := by
  intro g x hx v hv
  change ((tracks g x.1).val v : ZMod p) = 0
  rw [tracks_apply]; exact hx _ (by simpa)

abbrev zoned (p : Nat.Primes) (T : Finset Nat.Primes) :=
  (cardboard (K := K) (S := S)).sub (zone_stable p T)

def coat (p : Nat.Primes) (T : Finset Nat.Primes) :
    zone (K := K) (S := S) p T →+ Tagline K p T where
  toFun x := (fun v ↦ x.val.1.val v.val,fun a ↦ x.val.2 a)
  map_zero' := Prod.ext (funext fun _ ↦ Int.cast_zero) (funext fun _ ↦ Int.cast_zero)
  map_add' _ _ := Prod.ext (funext fun _ ↦ Int.cast_add ..) (funext fun _ ↦ Int.cast_add ..)

def stack (p : Nat.Primes) (T : Finset Nat.Primes) :
    Cardboard K S →+ zone (K := K) (S := S) p T :=
  ((p:ℕ) • AddMonoidHom.id _).codRestrict _ fun x v _ ↦ by
    change ((((p:ℕ) • x.1.val) v : ℤ) : ZMod p) = 0
    simp

lemma stack_sync (p : Nat.Primes) (T : Finset Nat.Primes) :
    (cardboard (K := K) (S := S)).Sync (zoned p T) (stack p T) :=
  fun g x ↦ Subtype.ext (map_nsmul (cardboard g) p x).symm

lemma stack_inj (p : Nat.Primes) (T : Finset Nat.Primes) :
    Injective (stack (K := K) (S := S) p T) :=
  fun _ _ e ↦ smul_right_injective _ p.2.ne_zero (congrArg Subtype.val e)

lemma coat_stack (p : Nat.Primes) (T : Finset Nat.Primes) (x : Cardboard K S) :
    coat p T (stack p T x) = 0 := by
  refine Prod.ext (funext fun v ↦ ?_) (funext fun a ↦ ?_)
  · change ((((p:ℕ) • x.1.val) v.val : ℤ) : ZMod p) = 0
    simp
  · change (((p:ℕ) • x.2 a : ℤ) : ZMod p) = 0
    simp

lemma zone_short (p : Nat.Primes) (T : Finset Nat.Primes) (dis : Disjoint T S) :
    Short (cardboard (K := K)) (zoned p T) (tagline p T)
      (stack (S := S) p T) (coat p T) where
  left := stack_sync p T
  right g x := Prod.ext
    (funext fun v ↦ congrArg (fun i : ℤ ↦ (i : ZMod p)) (tracks_apply g x.val.1 v.val)) rfl
  inj := stack_inj p T
  surj z := by
    let J : D K := Finsupp.onFinset (overP K T)
      (fun v ↦ if h : v ∈ overP K T then (z.1 ⟨v,h⟩).cast else 0)
      (by intro v; split <;> simp_all only [ne_eq,not_true_eq_false,imp_true_iff])
    have gone (v : V K) (h : v.p ∉ T) : J v = 0 :=
      dite_eq_right (mt (mem_over ..).mp h)
    have away : Away (overP K S) J := fun v hv ↦ gone v
      (Finset.disjoint_right.mp dis ((mem_over ..).mp hv))
    refine ⟨⟨(⟨J,away⟩,fun a ↦ (z.2 a).cast),fun v h ↦ ?_⟩,
      Prod.ext (funext fun v ↦ ?_) (funext fun a ↦ ZMod.intCast_zmod_cast _)⟩
    · exact show (J v : ZMod p) = _ from by rw [gone v h,Int.cast_zero]
    · change (J v.val : ZMod p) = z.1 v
      rw [show J v.val = (z.1 v).cast from dite_eq_left v.2,ZMod.intCast_zmod_cast]
  exact x := by
    refine ⟨fun hx ↦ ?_,by rintro ⟨_,rfl⟩; exact coat_stack ..⟩
    let J := x.val.1
    let m : ℤ := (p:ℕ)
    have div (y : ℤ) (h : (y : ZMod p) = 0) : (p:ℕ) • (y / m) = y := by
      rw [nsmul_eq_mul]
      exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
    let I := Finsupp.mapRange (· / m) (by simp) J.val
    have away : Away (overP K S) I := fun v hv ↦ by
      rw [Finsupp.mapRange_apply,J.2 v hv]; simp
    refine ⟨(⟨I,away⟩,fun a ↦ x.val.2 a / m),Subtype.ext (Prod.ext ?_ (funext fun a ↦
      div _ (congrFun (congrArg Prod.snd hx) a)))⟩
    refine Subtype.ext (Finsupp.ext fun v ↦ div _ ?_)
    by_cases h : v.p ∈ T
    · exact congrFun (congrArg Prod.fst hx) ⟨_,(mem_over ..).mpr h⟩
    exact x.2 v h
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Skip -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance NumberField

variable {K : Type} [Field K] [NumberField K]
variable {p : Nat.Primes} {S : Finset Nat.Primes}

namespace Salvo
variable (s : Salvo K S p) (T : Finset Nat.Primes)

def pages := (stack p T).comp (s.old.print 1)

lemma pages_sync : s.old.motion.Sync (zoned p T) (s.pages T) := by
  intro g x
  rw [pages,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    (s.old.short _).left,stack_sync]

abbrev Book := zone p T ⧸ (s.pages T).range

def flip := (zoned p T).quotient (s.pages_sync T).stable_range

def fold : zone (K := K) (S := S) p T →+ s.Book T := QuotientAddGroup.mk' _

lemma fold_sync : (zoned p T).Sync (s.flip T) (s.fold T) := (zoned p T).sync_quot _

def shelf : s.old.Registry 1 →+ s.Book T :=
  QuotientAddGroup.map _ _ (stack p T) (by rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩)

lemma shelf_eq (x) :
    s.shelf T (s.old.record 1 x) = s.fold T (stack p T x) := rfl

def leaf : s.Book T →+ Tagline K p T :=
  QuotientAddGroup.lift _ (coat p T) (by rintro _ ⟨x,rfl⟩; exact coat_stack ..)

lemma fold_surj : Surjective (s.fold T) := QuotientAddGroup.mk'_surjective _

lemma fold_zero (x) :
    s.fold T x = 0 ↔ ∃ y, s.pages T y = x :=
  QuotientAddGroup.eq_zero_iff _

lemma leaf_eq (x) : s.leaf T (s.fold T x) = coat p T x := rfl

lemma shelf_short (dis : Disjoint T S) :
    Short (s.old.turn 1) (s.flip T) (tagline p T) (s.shelf T) (s.leaf T) where
  left g x := by
    obtain ⟨x,rfl⟩ := (s.old.short _).surj x
    rw [← (s.old.short _).right,shelf_eq,shelf_eq,stack_sync,s.fold_sync]
  right g x := by
    obtain ⟨x,rfl⟩ := s.fold_surj T x
    rw [← s.fold_sync,leaf_eq,leaf_eq,(zone_short p T dis).right]
  inj := (injective_iff_map_eq_zero _).mpr (by
    intro x hx
    obtain ⟨x,rfl⟩ := (s.old.short _).surj x
    rw [shelf_eq,fold_zero] at hx
    obtain ⟨y,hy⟩ := hx
    exact (s.old.short 1 |>.exact _).mpr ⟨y,stack_inj p T hy⟩)
  surj x := by
    obtain ⟨x,rfl⟩ := (zone_short (K := K) p T dis).surj x
    exact ⟨s.fold T x,rfl⟩
  exact x := by
    constructor
    · obtain ⟨x,rfl⟩ := s.fold_surj T x
      rw [leaf_eq,(zone_short p T dis).exact]
      rintro ⟨y,rfl⟩; exact ⟨s.old.record 1 y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := (s.old.short _).surj y
      exact coat_stack p T y

def skip : s.Book T →+ s.new.Registry 1 :=
  QuotientAddGroup.lift _ ((s.new.record 1).comp (zone p T).subtype)
    (by rintro _ ⟨x,rfl⟩; exact s.pay_p x)

lemma skip_eq (x) : s.skip T (s.fold T x) = s.new.record 1 x.val := rfl

lemma skip_sync : (s.flip T).Sync (s.new.turn 1) (s.skip T) := by
  intro g x
  obtain ⟨x,rfl⟩ := s.fold_surj T x
  rw [← s.fold_sync, skip_eq, skip_eq, ← (s.new.short _).right]
  rfl

lemma skip_pair : Pairing p (s.skip T) ((s.shelf T).comp s.reduce) :=
  ⟨by
    intro x; obtain ⟨x,rfl⟩ := s.fold_surj T x
    rw [← map_nsmul]
    rfl, by
    intro x; obtain ⟨x,rfl⟩ := (s.new.short _).surj x
    rw [← map_nsmul]
    rfl⟩

abbrev Circle := (s.skip T).ker

abbrev Void := s.new.Registry 1 ⧸ (s.skip T).range

abbrev twirl := (s.skip_sync T).ker

abbrev fade := (s.skip_sync T).cok

def Sign (x : Token K) (y : s.Circle T) :=
  ∃ h : x ∈ s.new.U, ∃ t,
    s.fold T t = y.val ∧ s.new.print 1 (⟨x,h⟩,0) = t.val

lemma sign_make (x : Token K) (h : x ∈ s.new.U)
    (val : ∀ v : V K, v.p ∉ T → v.p ∉ S → (divAdd x v : (ZMod p)) = 0) :
    ∃ y, s.Sign T x y := by
  let z := s.new.print 1 (⟨x,h⟩,0)
  have t : z ∈ zone p T := by
    intro v hv
    by_cases hs : v.p ∈ S
    · rw [z.1.2 v ((mem_over ..).mpr hs),Int.cast_zero]
    · change ((s.new.ink _).val v : (ZMod p)) = 0
      rw [s.new.ink_val]
      exact val v hv hs
  exact ⟨⟨s.fold T ⟨_,t⟩,(s.new.short 1).vanish _⟩,h,⟨_,t⟩,rfl,rfl⟩

variable {s T}

lemma Sign.sub {x x' : Token K} {y y' : s.Circle T}
    (h : s.Sign T x y) (h' : s.Sign T x' y') :
    s.Sign T (x-x') (y-y') := by
  obtain ⟨hx,t,eq,val⟩ := h
  obtain ⟨hx',t',eq',val'⟩ := h'
  let d := sub_mem hx hx'
  have i : ((⟨_,d⟩,0) : s.new.U × ℤ) = (⟨_,hx⟩,0) - (⟨_,hx'⟩,0) := rfl
  have e := (congrArg (s.new.print 1) i).trans (map_sub ..)
  exact ⟨d,t-t',(map_sub _ _ _).trans (congrArg₂ (· - ·) eq eq'),
    e.trans (congrArg₂ (· - ·) val val')⟩

lemma Sign.act {x : Token K} {y : s.Circle T} (h : s.Sign T x y) (g : (Deck K)) :
    s.Sign T (tokens g x) (s.twirl T g y) := by
  obtain ⟨hx,t,eq,val⟩ := h
  let a := s.new.action g ⟨x,hx⟩
  have e : s.new.print 1 (a,0) = _ := (s.new.short _).left g (⟨x,hx⟩,0)
  exact ⟨a.2,zoned p T g t,(s.fold_sync T g t).trans (congrArg _ eq),
    e.trans (congrArg (cardboard g) val)⟩

lemma Sign.zero {x : Token K} {y : s.Circle T} (h : s.Sign T x y) :
    y = 0 ↔ ∃ z ∈ s.old.U, x = (p:ℕ) • z := by
  obtain ⟨hx,t,eq,val⟩ := h
  rw [Subtype.ext_iff,← eq, show (0 : s.Circle T).val = 0 from rfl,fold_zero]
  let x0 : s.old.U × ℤ := (⟨x,s.puff.le hx⟩,0)
  simp only [Subtype.ext_iff,← val]
  change (∃ a, (p:ℕ) • s.old.print 1 a = s.old.print 1 x0) ↔ _
  simp only [← map_nsmul,(s.old.short 1).inj.eq_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,a.1.2,congrArg (fun z ↦ z.1.val) ha.symm⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨(⟨_,hz⟩,0), Prod.ext (Subtype.ext he.symm) (show (p:ℕ) • (0:ℤ) = 0 from smul_zero _)⟩

variable (s T)

def rub : s.new.Registry 1 →+ s.Void T := QuotientAddGroup.mk' _

lemma rub_zone {x : Cardboard K S} (hx : x ∈ zone p T) :
    s.rub T (s.new.record 1 x) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨s.fold T ⟨x,hx⟩,rfl⟩

lemma rub_bind (w) : s.rub T (s.new.bind 1 w) = 0 :=
  s.rub_zone T (x := (0,w)) (fun _ _ ↦ Int.cast_zero)

def erase : Track K S →+ s.Void T :=
  (s.rub T).comp (s.new.file 1)

lemma erase_sync : tracks.Sync (s.fade T) (s.erase T) := fun g J ↦ by
  rw [erase,AddMonoidHom.comp_apply,s.new.file_sync]
  rfl

lemma erase_onto : Surjective (s.erase T) := by
  intro a
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨⟨J,w⟩,rfl⟩ := (s.new.short _).surj a
  refine ⟨J,?_⟩
  change s.rub T _ = s.rub T _
  rw [← s.new.join,map_add,rub_bind]
  exact (add_zero (s.rub T (s.new.file 1 J))).symm

lemma erase_ink (x) : s.erase T (s.new.ink x) = 0 := by
  have e := congrArg (s.rub T) (s.new.ink_join 1 (x,0))
  rw [map_add,rub_bind,map_zero] at e
  exact (add_zero _).symm.trans e
end Salvo
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Meter -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance NumberField

variable {K : Type} [Field K] [NumberField K]
variable {p : Nat.Primes} {S : Finset Nat.Primes}

open Gal

lemma pale_k (p : Nat.Primes) : Pale p (ZMod p) :=
  ⟨inferInstance,fun _ ↦ by simp⟩

lemma Pale.prod {A B : Type} [AddCommGroup A] [AddCommGroup B] (a : Pale p A) (b : Pale p B) :
    Pale p (A × B) :=
  have := a.fin
  have := b.fin
  ⟨inferInstance,fun _ ↦ Prod.ext (a.kills _) (b.kills _)⟩

namespace Spy
variable (L : Spy p (Deck K))

lemma rail_size (a : Arch K) :
    (p:ℕ)^3 ≤ Nat.card (sil L ((rails (K := K)).row (ZMod p))) := by
  have := ((pale_k p).pi (Arch K)).duet.sub (sil L ((rails (K := K)).row (ZMod p))) |>.fin
  have hit (x : sl p) :
      ∃ f : sil L ((rails (K := K)).row (ZMod p)), ∀ y, f.val y a = flash x y := by
    let d := L.beat.duet ((rails (K := K)).row (ZMod p))
    let z : sl p →+ Arch K → (ZMod p) :=
      { toFun := fun y b ↦ if b = a then flash x y else 0
        map_zero' := by ext; simp
        map_add' := fun y y' ↦ funext fun _ ↦ by rw [Pi.add_apply,map_add]; split <;> simp }
    refine ⟨⟨_,d.sweep_fixed ⊤ z⟩,fun y ↦ ?_⟩
    let _ := Fintype.ofFinite (⊤ : Subgroup (Deck K))
    change d.sweep ⊤ z y a = _
    rw [sweep_apply,AddMonoidHom.finsetSum_apply,Finset.sum_apply,Finset.sum_eq_single 1]
    · rw [Subgroup.coe_one,d.one]
      exact ite_eq_left rfl
    · intro g _ h
      have ne : rails g.val⁻¹ a ≠ a := fun e ↦ h (Subtype.ext
        (inv_eq_one.mp (rails_free ⊤ a _ True.intro e)))
      change (if rails g.val⁻¹ a = a then _ else _) = _
      rw [ite_eq_right ne]
    · simp
  choose f hf using hit
  rw [← card_sl]
  refine Nat.card_le_card_of_injective f (fun x y e ↦ L.flash_inj (DFunLike.ext _ _ ?_))
  intro t
  rw [← hf,← hf,e]

open scoped Matrix

structure Meter (L : Spy p (Deck K)) (T : Finset Nat.Primes) where
  arch : Arch K
  noon : Rim K
  day : (Deck K)
  flip : (L.R day).val = !![1,0;0,-1]
  atNoon : rims day noon = noon
  times (v : Rim K) : ∃ g, rims g noon = v
  spot : T → PatchPoint K T
  ring : T → (Deck K)
  clear (q) : L.Crisp (ring q)
  toll (q) : patches T (ring q) (spot q) = spot q
  reach (v : PatchPoint K T) : ∃ q g, patches T g (spot q) = v
  rims_free (Q : Subgroup (Deck K)) (h : Nat.card Q = p) (v : Rim K) : rims.Free Q v
  patch_free (Q : Subgroup (Deck K)) (h : Nat.card Q = p) (v : PatchPoint K T) :
    (patches T).Free Q v

variable {L} {T : Finset Nat.Primes}

namespace Meter
variable (m : Meter L T)

def gauge :
    L.sil (tagline p T) →+ ((ZMod p) × (ZMod p)) × (T → (ZMod p)) where
  toFun f :=
    (( (f.val (hi p)).2 m.noon, (f.val (lo p)).2 m.noon),
      fun q ↦ (f.val (pr (L.R (m.ring q)).val)).1 (m.spot q))
  map_zero' := rfl
  map_add' _ _ := rfl

lemma mono : Injective m.gauge := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have v := duet_still.mp f.2
  have patch (g x q) :
      (f.val (L.beat g x)).1 (patches T g (m.spot q)) =
        (f.val x).1 (m.spot q) := by
    rw [v]
    change (f.val x).1 (patches T g⁻¹ _) = _
    rw [Move.inv_act]
  have rim (g x) :
      (f.val (L.beat g x)).2 (rims g m.noon) =
        (f.val x).2 m.noon := by
    rw [v]
    change (f.val x).2 (rims g⁻¹ _) = _
    rw [Move.inv_act]
  refine Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)
  change f.val x = 0
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · obtain ⟨q,g,rfl⟩ := m.reach w
    let t : sl p →+ (ZMod p) :=
      { toFun := fun y ↦ (f.val y).1 (m.spot q)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
    have c := m.clear q
    have hz := L.dim_probe c.det c.cop c.reg t
      (fun y ↦ by have h := patch (m.ring q) y q; rw [m.toll] at h; exact h)
      (congrFun (congrArg Prod.snd hf) q)
    rw [← L.beat.act_inv g x,patch]
    exact DFunLike.congr_fun hz _
  · obtain ⟨g,rfl⟩ := m.times w
    let t : sl p →+ (ZMod p) :=
      { toFun := fun y ↦ (f.val y).2 m.noon
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
    have hd := congrArg Prod.fst hf
    have hz := L.days_probe m.flip t
      (fun y ↦ by have h := rim m.day y; rw [m.atNoon] at h; exact h)
      (congrArg Prod.fst hd) (congrArg Prod.snd hd)
    rw [← L.beat.act_inv g x,rim]
    exact DFunLike.congr_fun hz _

include m in
theorem budget (s : Salvo K S p)
    (dis : Disjoint T S)
    (poem : ∀ b : Breath K S, L.Poem (b.turn 1))
    (dim : L.Dimmed (s.fade T)) :
    Nat.card (L.sil (s.twirl T)) * Nat.card (sl p) ≤ (p:ℕ) ^ (T.card + 2) := by
  have pa := (pale_k p).pi (Arch K)
  have va : Winged p (rails.row (ZMod p) : Dance (Deck K) _) :=
    fun Q _ ↦ airy_row _ (rails_free Q)
  have pe := ((pale_k p).pi (PatchPoint K T)).prod ((pale_k p).pi (Rim K))
  have we : Winged p (tagline p T : Dance (Deck K) _) :=
    fun Q h ↦ (airy_row _ (m.patch_free Q h)).prod (airy_row _ (m.rims_free Q h))

  rw [card_sl]
  refine (Nat.mul_le_mul_left _ (L.rail_size m.arch)).trans ?_
  have fee : Nat.card (L.sil (s.twirl T)) * _ = _ :=
    L.verse_balance s.paid_short (s.shelf_short T dis) (s.skip_sync T)
      (s.skip_pair T) pa (va.verse L) pe we (poem _) (poem _) dim
  rw [fee]
  refine (Nat.card_le_card_of_injective _ m.mono).trans_eq ?_
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card,
    Nat.card_eq_fintype_card,Fintype.card_coe,pow_add,sq,mul_comm]

end Meter

lemma pale_both (s : Salvo K S p) (dis : Disjoint T S) :
    Pale p (s.Circle T) ∧ Pale p (s.Void T) :=
  have := (s.shelf_short T dis).finite
  (s.skip_pair T).pale

lemma sil_finite (L : Spy p (Deck K)) (s : Salvo K S p) (dis : Disjoint T S) :
    Finite (L.sil (s.twirl T)) :=
  ((pale_both s dis).1.duet.sub _).fin
end Spy
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Dispatcher -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S : Finset Nat.Primes}

structure Dispatcher (a : Gal.Anchor p) (S : Finset Nat.Primes)
    (K : Type) [Field K] [NumberField K] where
  b : Emb K
  send : GQ →* Deck K
  sends (g) : b.Sends g (send g)
  L : Spy p (Deck K)
  bar (g) : (L.R (send g)).val = a.bar.rho g
  hm : p ∈ S
  sky : ClearSky K S

lemma dispatch (hp : (p:ℕ)=3 ∨ (p:ℕ)=5) (had : a.bar.Adequate)
    (hm : p ∈ S) (hur : ∀ q ∉ S, a.bar.Ur q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (Dispatcher a S K) := by
  let r := a.bar.rho.toHomUnits
  have val (g) : (r g).val = a.bar.rho g := rfl
  have iff (g) : g ∈ r.ker ↔ a.bar.rho g = 1 :=
    ⟨fun e ↦ congrArg Units.val (show r g = 1 from e),fun e ↦ Units.ext e⟩
  have op : IsOpen (r.ker : Set GQ) := by
    rw [show _ = a.bar.rho ⁻¹' {1} from Set.ext iff]
    exact (isOpen_discrete _).preimage a.bar.continuous
  obtain ⟨K,f,n,b,eb⟩ := Emb.nest r.ker op
  obtain ⟨send,s⟩ := b.sender (.id GQ) (fun g ↦ b.sends_exists g (by
    rw [eb]
    intro z hz
    rw [MonoidHom.mem_ker] at hz ⊢
    rw [map_mul,map_mul,map_inv,hz,mul_one,inv_mul_cancel]))
  change ∀ g, b.Sends g (send g) at s
  have onto : Surjective send := fun t ↦
    let ⟨g,h⟩ := b.sent t; ⟨g,(s g).unique h⟩
  have ker (g) : send g = 1 ↔ g ∈ r.ker := by rw [(s _).ker,eb]
  let R := send.liftOfSurjective onto ⟨r,fun g ↦ (ker g).mp⟩
  have e (g) : R (send g) = r g := by simp [R]

  have bar (g) : (R (send g)).val = a.bar.rho g := by rw [e,val]
  have det (g) : dm (R (send g)) = cycl₁ p g := Units.ext (by
    rw [dm_val,bar,GRes.det_rho])
  refine ⟨K,f,n,⟨b,send,s,⟨R,?_,?_,?_,hp⟩,bar,hm,?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro x
    obtain ⟨g,rfl⟩ := onto x
    rw [e]; exact (ker _).mpr
  · intro u
    obtain ⟨g,-,eg⟩ := cycl₁_onto_inertia p u
    exact ⟨_,(det _).trans eg⟩
  · refine top_unique (had.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨_,(det _).trans hg,bar g⟩
  · intro q h
    rw [b.glass_iff,eb]
    intro g hg u
    have eg : r (loc q g) = 1 := (iff _).mpr (hur _ h _ hg)
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,eg,mul_one,inv_mul_cancel]

namespace Dispatcher
variable (d : Dispatcher a S K)

lemma onto : Surjective d.send := fun t ↦
  let ⟨g,h⟩ := d.b.sent t; ⟨g,(d.sends g).unique h⟩

lemma ker (g) : d.send g = 1 ↔ g ∈ d.b.den := (d.sends g).ker

lemma small (g) : ∀ᶠ h in 𝓝 g, d.send h = d.send g :=
  (d.b.eventually_smul g).mono fun h e ↦ (d.sends h).unique (by
    rw [Emb.Sends,e]; exact d.sends g)

lemma det (g) : dm (d.L.R (d.send g)) = cycl₁ p g :=
  Units.ext (by rw [dm_val,d.bar,GRes.det_rho])

lemma nightshade (g : GQ) :
    dm (d.L.R (d.send (g⁻¹*conjInf*g))) ≠ 1 := by
  rw [d.det,map_mul,map_mul,mul_comm _ (cycl₁ p g),map_inv,
    mul_inv_cancel_left,cycl₁_conjInf]
  intro e
  have e : (-1 : ZMod p) = 1 := congrArg Units.val e
  exact d.L.two (by rw [← one_add_one_eq_two,add_eq_zero_iff_neg_eq,e])

include d in
lemma night : IsTotallyComplex K := d.b.dark_iff.mpr fun g h ↦
  d.nightshade g (by rw [(d.ker _).mpr h,map_one,map_one])

lemma unram {q : Nat.Primes} (m : q ∉ S) (g) (h : g ∈ inertia q) :
    d.send (loc q g) = 1 :=
  (d.ker _).mpr (d.sky q m g h d.b)

lemma subcover (Q : Subgroup (Deck K)) (h : ∀ t ∈ Q, dm (d.L.R t) = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyComplex F)
      (i : F →+* K), Cover i Q ∧
        ∀ g, g ∈ (d.b.comp i).den ↔ d.send g ∈ Q := by
  obtain ⟨F,f,n,c,e⟩ := Emb.nest (Q.comap d.send)
    (isOpen_iff_mem_nhds.mpr fun g m ↦ (d.small g).mono fun u e ↦ by
      change d.send u ∈ Q; rw [e]; exact m)
  have iff (g) : g ∈ c.den ↔ d.send g ∈ Q := by rw [e]; rfl
  obtain ⟨i,rfl⟩ := Emb.pull (show d.b.den ≤ c.den from
    fun g m ↦ (iff g).mpr (by rw [(d.ker _).mpr m]; exact Q.one_mem))
  refine ⟨F,f,n,(d.b.comp i).dark_iff.mpr fun g m ↦
    d.nightshade g (h _ ((iff _).mp m)),i,(d.b.cover_iff ..).mpr fun g ↦ ?_,iff⟩
  rw [iff]
  refine ⟨fun m ↦ ⟨_,m,d.sends g⟩,?_⟩
  rintro ⟨t,mt,s⟩
  rwa [(d.sends g).unique s]

lemma killed (Q : Subgroup (Deck K)) (hp : Nat.card Q = p) (t) (m : t ∈ Q) :
    t ^ (p:ℕ) = 1 := by
  rw [← hp]
  exact congrArg Q.subtype (show (⟨t,m⟩ : Q) ^ Nat.card Q = _ from pow_card_eq_one')

lemma order_p (Q : Subgroup (Deck K)) (hp : Nat.card Q = p) (t) (m : t ∈ Q) :
    dm (d.L.R t) = 1 := Units.ext (by
  rw [← ZMod.pow_card (dm (d.L.R t)).val,← Units.val_pow_eq_pow_val,← map_pow,← map_pow,
    killed Q hp t m,map_one,map_one])

lemma poem (b : Breath K S) : d.L.Poem (b.turn 1) := by
  intro Q g gen hp e _
  obtain ⟨F,f,n,tc,i,h,-⟩ := d.subcover Q (d.order_p Q hp)
  exact e.vivid _ (h.rigid b d.sky 1 gen _ (fun t _ ↦ e.central t))

def noon : Rim K := InfinitePlace.mk d.b.air

lemma times (w : Rim K) : ∃ t, rims t d.noon = w := by
  obtain ⟨b,e⟩ := Emb.air.surjective w.embedding
  obtain ⟨g,rfl⟩ := d.b.trans b
  rw [← w.mk_embedding,← e]
  refine ⟨(d.send g)⁻¹,InfinitePlace.ext _ _ fun x ↦ ?_⟩
  rw [rims_apply,inv_inv]
  change ‖North.arch (d.b _)‖ = _
  rw [(d.sends g).apply]; rfl

lemma atNoon : rims (d.send conjInf) d.noon = d.noon := by
  refine InfinitePlace.ext _ _ fun x ↦ ?_
  rw [rims_apply,show (d.send conjInf)⁻¹ = d.send conjInf from
    inv_eq_of_mul_eq_one_right (by rw [← sq,← map_pow,conjInf_sq,map_one])]
  change ‖North.arch (d.b _)‖ = _
  rw [(d.sends _).apply,arch_conjInf,Complex.norm_conj]; rfl

lemma step (g : GQ) (q) :
    ports (d.send g)⁻¹ (post q d.b) = post q (g • d.b) := by
  rw [ports_post]; exact congrArg (post q) (d.sends g)

lemma visit (v : V K) : ∃ t, ports t (post v.p d.b) = v := by
  obtain ⟨b,e⟩ := Seed.send (v := v) rfl
  obtain ⟨g,rfl⟩ := d.b.trans b
  exact ⟨_,(d.step g _).trans e⟩

lemma p_free (v : V K) (m : v.p ∉ S) (c : d.L.Crisp (d.send (fr v.p)))
    (t : Deck K) (z : t^(p:ℕ) = 1) (e : ports t v = v) : t = 1 := by
  obtain ⟨u,h⟩ := d.visit v
  let k := u⁻¹ * (t * u)
  have hk : ports k (post v.p d.b) = post v.p d.b := by
    rw [ports.mul,ports.mul,h,e]
    exact (congrArg (ports u⁻¹) h.symm).trans (ports.inv_act ..)
  rw [ports_post] at hk
  obtain ⟨n,hn⟩ := ((d.sky _ m).fiber ..).mp hk.symm
  have power : d.send (fr v.p)^n = k⁻¹ := by
    rw [← map_zpow]
    exact (d.sends _).unique (by rw [Emb.Sends,inv_inv]; exact hn.symm)
  have kill : k ^ (p:ℕ) = 1 := by
    change (MulAut.conj u⁻¹ t) ^ (p:ℕ) = 1
    rw [← map_pow,z,map_one]
  have one : k = 1 := by
    rw [← orderOf_eq_one_iff,← Nat.dvd_one,← c.cop.gcd_eq_one]
    refine Nat.dvd_gcd ?_ (orderOf_dvd_of_pow_eq_one kill)
    rw [← orderOf_inv k]
    exact orderOf_dvd_of_mem_zpowers ⟨_,power⟩
  simpa [k] using congrArg (fun y ↦ u * y * u⁻¹) one

structure Good (n : ℕ) (q : Nat.Primes) : Prop where
  off : q ∉ S
  mod : (q:ℕ) ≡ 1 [MOD (p:ℕ)^n]
  crisp : d.L.Crisp (d.send (fr q))

lemma aux {n T} (h : ∀ q ∈ T, d.Good n q) : a.Aux S n T := by
  refine ⟨Finset.disjoint_left.mpr (fun _ m ↦ (h _ m).off),fun q m ↦ ⟨(h _ m).mod,?_⟩⟩
  have r := (h _ m).crisp.reg
  rw [d.bar] at r
  exact r

def meter {n T} (h : ∀ q ∈ T, d.Good n q) : d.L.Meter T where
  arch := d.b.air
  noon := d.noon
  day := d.send conjInf
  flip := by rw [d.bar,a.sigma]
  atNoon := d.atNoon
  times := d.times
  spot q := ⟨post q.val d.b,by rw [mem_over,post_p]; exact q.prop⟩
  ring q := d.send (fr q.val)
  clear q := (h _ q.prop).crisp
  toll q := Subtype.ext (by
    have e := d.step (fr q.val) q.val
    rw [fr,post_loc] at e
    exact (congrArg (ports _) e.symm).trans (ports.act_inv ..))
  reach v := let ⟨t,e⟩ := d.visit v.val; ⟨⟨_,mem_over.mp v.prop⟩,t,Subtype.ext e⟩
  rims_free Q hp v := by
    obtain ⟨F,f,n,tc,i,h,-⟩ := d.subcover Q (d.order_p Q hp)
    exact h.rims_free _
  patch_free Q hp v t m e :=
    let u := h _ (mem_over.mp v.prop)
    d.p_free _ u.off u.crisp t (killed Q hp t m) (congrArg Subtype.val e)
end Dispatcher
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Match -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S T : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)


def spark (x : (ZMod p)) : QB := North.zeta p ^ x.val

lemma strong (p : Nat.Primes) : IsPrimitiveRoot (North.zeta p) p :=
  primitive_zeta p.prop.pos.ne'

lemma spark_nat (n : ℕ) : spark (n : (ZMod p)) = North.zeta p ^ n := by
  rw [spark,ZMod.val_natCast]
  simpa only [← (strong p).eq_orderOf] using pow_mod_orderOf (North.zeta p) n

lemma spark_zero : spark (0 : (ZMod p)) = 1 := by simp [spark]

lemma spark_add (x y : (ZMod p)) : spark (x+y) = spark x * spark y := by
  rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,← Nat.cast_add]
  simp only [spark_nat,pow_add]

lemma spark_ne (x : (ZMod p)) : spark x ≠ 0 := pow_ne_zero _ ((strong p).ne_zero p.prop.pos.ne')

lemma spark_sub (x y : (ZMod p)) : spark (x-y) = spark x / spark y := by
  rw [eq_div_iff (spark_ne _),← spark_add,sub_add_cancel]

lemma spark_pow (x : (ZMod p)) : spark x ^ (p:ℕ) = 1 := by
  rw [spark,pow_right_comm,(strong p).pow_eq_one,one_pow]

lemma spark_inj : Injective (spark (p := p)) :=
  fun x y h ↦ by
    rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,
      (strong p).pow_inj x.val_lt y.val_lt h]

lemma spark_move (x : (ZMod p)) (g : GQ) :
    g (spark x) = spark ((cycl₁ p g).val * x) := by
  rw [← ZMod.natCast_zmod_val (cycl₁ p g).val,← ZMod.natCast_zmod_val x,
    ← Nat.cast_mul,spark_nat,spark_nat,pow_mul,map_pow,cycl₁_pow _ _ (strong p).pow_eq_one]

lemma den_cycl {g} (h : g ∈ d.b.den) : cycl₁ p g = 1 := by
  rw [← d.det,(d.ker _).mpr h,map_one,map_one]

lemma fixed_spark {g} (h : g ∈ d.b.den) (x : (ZMod p)) : g (spark x) = spark x := by
  rw [spark_move,d.den_cycl h,Units.val_one,one_mul]

def view (q : Nat.Primes) (g : GQ) : QB →+* QL q :=
  (via q).comp (g⁻¹).toRingEquiv.toRingHom

lemma view_mul (q t g x) : view q (t*g) (t x) = view q g x := by
  change via q ((t*g)⁻¹ (t x)) = _
  rw [mul_inv_rev,AlgEquiv.mul_apply,show t⁻¹ (t x)=x by simp]; rfl

lemma spark_norm (q g) (x : (ZMod p)) : ‖view q g (spark x)‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one p.prop.pos.ne').mp
  rw [← norm_pow,← map_pow,spark_pow,map_one,norm_one,one_pow]

structure Close (q : Nat.Primes) (g : GQ) (r : ℝ) (x y : QB) : Prop where
  left : ‖view q g x‖ = 1
  right : ‖view q g y‖ = 1
  bound : ‖view q g (x-y)‖ ≤ r

namespace Close
variable {q : Nat.Primes} {g : GQ} {r : ℝ} {x y z w : QB}

lemma make (lt : r < 1) (h : ‖view q g y‖ = 1)
    (b : ‖view q g (x-y)‖ ≤ r) : Close q g r x y := by
  refine ⟨?_,h,b⟩
  have t := (b.trans_lt lt).trans_eq h.symm
  rw [← sub_add_cancel x y,map_add,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm t.ne,
    max_eq_right t.le,h]

lemma symm (e : Close q g r x y) : Close q g r y x :=
  ⟨e.right,e.left,by rw [← neg_sub,map_neg,norm_neg]; exact e.bound⟩

lemma trans (e : Close q g r x y) (f : Close q g r y z) : Close q g r x z :=
  ⟨e.left,f.right,by
    rw [show x-z=x-y+(y-z) by abel,map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le e.bound f.bound)⟩

lemma mono (e : Close q g r x y) {s} (le : r ≤ s) : Close q g s x y :=
  ⟨e.left,e.right,e.bound.trans le⟩

lemma ne (e : Close q g r x y) : x ≠ 0 := by
  rintro rfl; simpa using e.left

lemma mul (e : Close q g r x y) (f : Close q g r z w) : Close q g r (x*z) (y*w) := by
  refine ⟨by rw [map_mul,norm_mul,e.left,f.left,one_mul],
    by rw [map_mul,norm_mul,e.right,f.right,one_mul],?_⟩
  rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring,map_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [map_mul,norm_mul,f.left,mul_one]; exact e.bound
  · rw [map_mul,norm_mul,e.right,one_mul]; exact f.bound

lemma inv (e : Close q g r x y) : Close q g r x⁻¹ y⁻¹ :=
  ⟨by rw [map_inv₀,norm_inv,e.left,inv_one],by rw [map_inv₀,norm_inv,e.right,inv_one],by
    rw [show x⁻¹ - y⁻¹ = (y-x)/x/y by field_simp [e.ne,e.symm.ne],
      map_div₀,map_div₀,norm_div,norm_div,e.left,e.right,div_one,div_one]
    exact e.symm.bound⟩

lemma div (e : Close q g r x y) (f : Close q g r z w) : Close q g r (x/z) (y/w) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact e.mul f.inv

lemma self (hr : 0 ≤ r) (h : ‖view q g x‖ = 1) : Close q g r x x :=
  ⟨h,h,by simp [hr]⟩

lemma pow (e : Close q g r x y) (n : ℕ) : Close q g r (x^n) (y^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact self ((norm_nonneg _).trans e.bound) (by simp)
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul e

lemma move (e : Close q g r x y) (t : GQ) : Close q (t*g) r (t x) (t y) :=
  ⟨by rw [view_mul,e.left],by rw [view_mul,e.right],by rw [← map_sub,view_mul]; exact e.bound⟩

lemma separate (e : Close q g r x y) (s : Salvo K S p) (m : q ∈ S)
    (le : r ≤ s.radius) (power : x^(p:ℕ) = y^(p:ℕ)) : x = y := by
  have : Close q g r (x/y) 1 := by
    have t := e.div (self ((norm_nonneg _).trans e.bound) e.right)
    rwa [div_self e.symm.ne] at t
  rw [← div_eq_one_iff_eq e.symm.ne]
  exact (view q g).injective (by
    rw [map_one]
    refine s.avoid q m _ ?_ (by simpa using this.bound.trans le)
    rw [← map_pow,div_pow,power,div_self (pow_ne_zero _ e.symm.ne),map_one])

end Close

structure Tuning (s : Salvo K S p) where
  r : ℝ
  pos : 0 < r
  lt : r < 1
  le : r ≤ s.radius
  enter : ∀ x : Token K, Soft S r (x.raw-1) → x ∈ s.new.U

lemma tuning (s : Salvo K S p) : Nonempty (Tuning s) := by
  obtain ⟨r,h,e⟩ := s.new.open_ball
  obtain ⟨t,p,l⟩ := exists_between (lt_min zero_lt_one (lt_min h s.pos))
  rw [lt_min_iff,lt_min_iff] at l
  exact ⟨⟨t,p,l.1,l.2.2.le,fun x h ↦ e x (h.mono l.2.1.le)⟩⟩

variable {s : Salvo K S p} (u : Tuning s)

def station : S := ⟨p,d.hm⟩

lemma gate (x : Token K)
    (h : ∀ (q : S) g, Close q.val g u.r (d.b x.raw) 1) : x ∈ s.new.U := by
  refine u.enter x fun q m b ↦ ?_
  obtain ⟨g,rfl⟩ := d.b.trans b
  have e := (h ⟨q,m⟩ g⁻¹).bound
  change ‖via q (g⁻¹⁻¹ _)‖ ≤ _ at e
  rw [inv_inv] at e
  change ‖via q (g (d.b _))‖ ≤ _
  rw [map_sub d.b,map_one]; exact e

lemma familiar (x : Token K) (m : x ∈ s.old.U) (q : S) g :
    Close q.val g s.radius (d.b x.raw) 1 :=
  ⟨s.old.calm x m q.prop (g⁻¹ • d.b),by simp,by
    have e := s.thin x m q.prop (g⁻¹ • d.b)
    change ‖via q.val (g⁻¹ (d.b _))‖ ≤ _ at e
    rw [map_sub d.b,map_one] at e; exact e⟩

def Match (z : S → GQ → (ZMod p)) (m : s.Circle T) :=
  ∃ (y : QB) (x : Token K), s.Sign T x m ∧ y^(p:ℕ) = d.b x.raw ∧
    ∀ (q : S) g, Close q.val g u.r y (spark (z q g))

namespace Match
variable {d u} {z z' : S → GQ → ZMod p} {m m' : s.Circle T}

lemma sub (h : d.Match u z m) (h' : d.Match u z' m') : d.Match u (z-z') (m-m') := by
  obtain ⟨y,x,sign,pow,close⟩ := h
  obtain ⟨y',x',sign',pow',close'⟩ := h'
  exact ⟨y/y',x-x',sign.sub sign',by rw [div_pow,pow,pow',Token.sub,map_div₀],fun q g ↦ by
    rw [Pi.sub_apply,Pi.sub_apply,spark_sub]; exact (close q g).div (close' q g)⟩

lemma move (h : d.Match u z m) (t : GQ) (v : (ZMod p))
    (e : ∀ q g, z' q (t*g) = (cycl₁ p t).val * z q g - v) :
    d.Match u z' (s.twirl T (d.send t) m) := by
  obtain ⟨y,x,sign,pow,close⟩ := h
  refine ⟨t y / spark v,_,sign.act _,?_,?_⟩
  · rw [div_pow,spark_pow,div_one,← map_pow,pow,tokens_raw,(d.sends _).apply]
  · intro q g
    rw [← mul_inv_cancel_left t g,e,spark_sub,← spark_move]
    exact ((close _ _).move t).div (.self u.pos.le (spark_norm ..))

lemma zero (h : d.Match u 0 m) : m = 0 := by
  obtain ⟨y,x,sign,pow,close⟩ := h
  simp only [Pi.zero_apply,spark_zero] at close
  have inv (t) (mt : t ∈ d.b.den) : t y = y := by
    have c := (close d.station 1).move t
    rw [map_one,mul_one] at c
    exact (c.trans (close _ _).symm).separate s d.station.prop u.le (by
      rw [← map_pow,pow]; exact DFunLike.congr_fun mt x.raw)
  obtain ⟨r,rfl⟩ := (d.b.foreign _).mp inv
  let a := Token.of r (fun e ↦ (close d.station 1).ne (by rw [e,map_zero]))
  exact sign.zero.mpr ⟨a,s.puff.le (d.gate u a close),
    Token.ext (d.b.injective (by rw [Token.nsmul,map_pow]; exact pow.symm))⟩

lemma unique (h : d.Match u z m) (h' : d.Match u z m') : m = m' := by
  have e := h.sub h'
  rw [sub_self] at e
  exact sub_eq_zero.mp e.zero

lemma blind (h : d.Match u z (0 : s.Circle T)) (e : z d.station 1 = 0) : z = 0 := by
  obtain ⟨y,x,sign,pow,close⟩ := h
  obtain ⟨w,m,rfl⟩ := sign.zero.mp rfl
  rw [Token.nsmul,map_pow] at pow
  have c := (close d.station 1).mono u.le
  rw [e,spark_zero] at c
  have ey := (c.trans (d.familiar w m _ _).symm).separate s d.station.prop le_rfl pow
  subst y
  funext q g
  exact spark_inj (((((close q g).mono u.le).symm.trans (d.familiar w m _ _)).separate
    s q.prop le_rfl (by rw [spark_pow,one_pow])).trans spark_zero.symm)

lemma inject (h : d.Match u z m) (h' : d.Match u z' m)
    (e : z d.station 1 = z' d.station 1) : z = z' := by
  have c := h.sub h'
  rw [sub_self] at c
  exact sub_eq_zero.mp (c.blind (sub_eq_zero.mpr e))
end Match
end Dispatcher
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Hook -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S T : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)


structure Hook (T : Finset Nat.Primes) (z : S → GQ → (ZMod p)) where
  χ : GQ → (ZMod p)
  start (q : S) (g) (t) (m : t ∈ d.b.den) : z q (t*g) = z q g - χ t
  finish (q : S) (g h) : z q (g * loc q.val h) = z q g
  quiet : ∀ᶠ t in 𝓝 1, χ t = 0
  usual : ∀ q ∉ S ∪ T, ∀ h ∈ inertia q, ∀ g, χ (g⁻¹ * loc q h * g) = 0

namespace Hook
variable {d} {z : S → GQ → ZMod p}
variable (b : d.Hook T z)

lemma one : b.χ 1 = 0 := b.quiet.self_of_nhds

lemma mul {t} (m : t ∈ d.b.den) {g} (n : g ∈ d.b.den) :
    b.χ (t*g) = b.χ t + b.χ g := by
  have e := b.start d.station 1 _ (d.b.den.mul_mem m n)
  rw [mul_assoc,b.start _ _ _ m,b.start _ _ _ n,sub_sub,add_comm (b.χ g)] at e
  exact sub_right_inj.mp e.symm

lemma inv {t} (m : t ∈ d.b.den) : b.χ t⁻¹ = -b.χ t := by
  rw [eq_neg_iff_add_eq_zero,← b.mul (d.b.den.inv_mem m) m,inv_mul_cancel,one]

def knot : Subgroup GQ where
  carrier := {t | t ∈ d.b.den ∧ b.χ t = 0}
  one_mem' := ⟨one_mem _,b.one⟩
  mul_mem' h n := ⟨mul_mem h.1 n.1,by rw [b.mul h.1 n.1,h.2,n.2,add_zero]⟩
  inv_mem' h := ⟨inv_mem h.1,by rw [b.inv h.1,h.2,neg_zero]⟩

lemma knot_open : IsOpen (b.knot : Set GQ) :=
  b.knot.isOpen_of_mem_nhds (inter_mem (d.b.den_open.mem_nhds d.b.den.one_mem) b.quiet)

variable {L : Type} [Field L] [NumberField L] {c : Emb L}

lemma sky (ec : c.den = b.knot) : ClearSky L (S ∪ T) := by
  intro q m
  rw [c.glass_iff,ec]
  exact fun h n g ↦ ⟨(d.b.glass_iff _).mp ((d.sky.mono Finset.subset_union_left) q m)
    _ n _, b.usual q m h n g⟩

lemma target (ec : c.den = b.knot) (v : V L) :
    ∃ x, ∀ (q : S) (g : GQ), post q.val (g⁻¹ • c) = v →
      c x = spark (z q g) := by
  by_cases hit : ∃ (q : S) (g : GQ), post q.val (g⁻¹ • c) = v
  swap; · exact ⟨0,fun q g e ↦ (hit ⟨_,_,e⟩).elim⟩
  obtain ⟨q,g,rfl⟩ := hit
  obtain ⟨x,h⟩ := (c.foreign (spark (z q g))).mp (by
    rw [ec]; exact fun t m ↦ d.fixed_spark m.1 _)
  refine ⟨x,fun r t e ↦ ?_⟩
  have : r = q := Subtype.ext (by simpa only [post_p] using congrArg V.p e)
  subst r
  obtain ⟨u,hu⟩ := ((post_spec q.val).fiber ..).mp e
  have m : g * loc q.val u * t⁻¹ ∈ b.knot := by
    rw [← ec]
    change _ • c = c
    rw [mul_smul,mul_smul,hu,smul_inv_smul]
  have w := b.start q t _ m.1
  rw [inv_mul_cancel_right,b.finish,m.2,sub_zero] at w
  rw [h,w]

lemma aim (ec : c.den = b.knot) (δ : Nat.Primes → ℝ)
    (pos : ∀ q, 0 < δ q) (lt : ∀ q, δ q < 1) :
    ∃ y, ∀ (q : S) g, Close q.val g (δ q.val) (c y) (spark (z q g)) := by
  choose x hx using b.target ec
  have (v : V L) : ∃ n : ℤ, v.digit ^ n ≤ δ v.p := by
    obtain ⟨n,h⟩ := (v.digit_tendsto.eventually (ge_mem_nhds (pos v.p))).exists
    exact ⟨_,h⟩
  choose n hn using this
  obtain ⟨y,h,-⟩ := approximate 0 (overP L S) x n
  refine ⟨y,fun q g ↦ .make (lt _) (spark_norm ..) ?_⟩
  have e := h (post q.val (g⁻¹ • c)) (by simp)
  rw [post_halo] at e
  rw [← hx _ q g rfl,← map_sub]
  exact e.trans (by simpa only [post_p] using hn (post q.val (g⁻¹ • c)))

def image : AddSubgroup (ZMod p) where
        carrier := {x | ∃ t ∈ d.b.den, b.χ t = x}
        zero_mem' := ⟨1,one_mem _,b.one⟩
  /- -/ add_mem' := by
          rintro _ _ ⟨g,m,rfl⟩ ⟨h,n,rfl⟩
          exact ⟨_,mul_mem m n,b.mul m n⟩
        neg_mem' := by
          rintro _ ⟨g,m,rfl⟩
          exact ⟨_,inv_mem m,b.inv m⟩

omit [NumberField L] in
lemma term (ec : c.den = b.knot) (y : L) (j : b.image) :
    ∃ w : QB, ∀ t ∈ d.b.den, b.χ t = j.val →
      w = t (c y) / spark j.val := by
  obtain ⟨g,m,h⟩ := j.prop
  refine ⟨g (c y) / spark j.val,fun t n e ↦ ?_⟩
  have u : g⁻¹ * t ∈ c.den := by
    rw [ec]
    exact ⟨mul_mem (inv_mem m) n,
      by rw [b.mul (inv_mem m) n,b.inv m,h,e,neg_add_cancel]⟩
  have v : t (c y) = g (c y) := g.symm.injective (by
    rw [AlgEquiv.symm_apply_apply]
    exact DFunLike.congr_fun u y)
  rw [v]

lemma root (ec : c.den = b.knot) {r : ℝ} (pos : 0 < r) (lt : r < 1) :
    ∃ y : QB, (∀ (q : S) g, Close q.val g r y (spark (z q g))) ∧
      ∀ t ∈ d.b.den, t y / spark (b.χ t) = y := by
  let n := Fintype.card b.image
  let δ (q) := r * ‖(n : QL q)‖
  have pn : 0 < n := Fintype.card_pos
  have pd (q) : 0 < δ q := mul_pos pos (norm_pos_iff.mpr (by exact_mod_cast pn.ne'))
  obtain ⟨x,hx⟩ := b.aim ec δ pd (fun q ↦ (mul_le_of_le_one_right pos.le
    (IsUltrametricDist.norm_natCast_le_one ..)).trans_lt lt)

  choose w hw using b.term ec x
  refine ⟨(∑ j, w j) / n,fun q g ↦ .make lt (spark_norm ..) ?_,fun t m ↦ ?_⟩
  · rw [div_sub' (show (n : QB) ≠ 0 by exact_mod_cast pn.ne'),map_div₀,norm_div,
      map_natCast,div_le_iff₀ (norm_pos_iff.mpr (by exact_mod_cast pn.ne'))]
    have sum : (∑ _ : b.image, spark (z q g)) = n * spark (z q g) := by simp [n]
    rw [← sum,← Finset.sum_sub_distrib,map_sum]
    refine Finset.sum_induction _ (fun y ↦ ‖y‖ ≤ δ q.val)
      (fun _ _ h e ↦ (IsUltrametricDist.norm_add_le_max ..).trans (max_le h e))
      (by rw [norm_zero]; exact (pd _).le) (fun j _ ↦ ?_)
    obtain ⟨t,m,e⟩ := j.prop
    have h := ((hx q (t⁻¹*g)).move t).div
      (.self (pd _).le (spark_norm _ _ j.val))
    rw [d.fixed_spark m,← spark_sub,← e,← b.start _ _ _ m,mul_inv_cancel_left,e] at h
    rw [hw j t m e]
    exact h.bound
  · rw [map_div₀,map_natCast,div_right_comm,map_sum,Finset.sum_div]
    congr 1
    let i : b.image := ⟨_,t,m,rfl⟩
    refine Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun j ↦ ?_)
    obtain ⟨g,h,e⟩ := j.prop
    change t (w j) / spark i.val = w (i+j)
    rw [hw j g h e, hw _ (t*g) (mul_mem m h) ((b.mul m h).trans (by rw [e]; rfl)),
      map_div₀,d.fixed_spark m,AddSubgroup.coe_add,spark_add,AlgEquiv.mul_apply]
    simp [div_eq_mul_inv,mul_assoc]

include b in
lemma realize {s : Salvo K S p} (u : Tuning s) :
    ∃ m : s.Circle T, d.Match u z m := by
  obtain ⟨L,f,n,c,ec⟩ := Emb.nest _ b.knot_open
  obtain ⟨y,h,e⟩ := b.root ec u.pos u.lt
  obtain ⟨w,pow⟩ := (d.b.foreign (y^(p:ℕ))).mp (by
    intro g m
    rw [map_pow,(div_eq_iff (spark_ne _)).mp (e g m),mul_pow,spark_pow,mul_one])
  have ne : w ≠ 0 := fun z ↦ pow_ne_zero (p:ℕ) (h d.station 1).ne (by rw [← pow,z,map_zero])
  let x := Token.of w ne
  have enter : x ∈ s.new.U := d.gate u x (by
    intro q g; rw [Token.of_raw,pow,← spark_pow (z q g)]; exact (h q g).pow _)

  obtain ⟨i,ei⟩ := Emb.pull (show c.den ≤ d.b.den by rw [ec]; exact fun _ m ↦ m.1)
  obtain ⟨v,rfl⟩ := (c.foreign y).mp (by
    rw [ec]
    intro t m
    have a := e t m.1; rwa [m.2,spark_zero,div_one] at a)
  have mul : i w = v^(p:ℕ) := c.injective (by rw [map_pow,← pow,← ei]; rfl)
  obtain ⟨m,sign⟩ := s.sign_make T x enter (by
    intro j t s
    obtain ⟨j,rfl⟩ := below_surj i j
    have g := b.sky ec _ (Finset.mem_union.not.mpr (not_or.mpr ⟨s,t⟩))
    rw [div_token,Token.of_raw,← g.div_below _ _ _ (below_p ..).symm,mul,divisor_pow]
    simp)
  exact ⟨m,c v,x,sign,pow.symm,h⟩
end Hook
end Dispatcher
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Stop -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Function NumberField Filter Topology

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset Nat.Primes}

structure Stop (b : Emb K) (S : Finset Nat.Primes) where
  q : Nat.Primes
  τ : GQ
  off : q ∉ S
  route : τ⁻¹ * fr q * τ ∈ b.den

namespace Stop
variable {b : Emb K}

def f (x : Stop b S) : b.den := ⟨_,x.route⟩
def v (x : Stop b S) : V K := post x.q (x.τ • b)
def pen (x : Stop b S) : D K := x.v.atom

lemma prime (x : Stop b S) : x.v.p = x.q := post_p ..

lemma away (x : Stop b S) : Away (overP K S) x.pen :=
  Away.atom (by rw [mem_over,x.prime]; exact x.off)

omit [NumberField K] in
lemma mem (x : Stop b S) : fr x.q ∈ (x.τ • b).den :=
  (b.den_smul ..).mpr x.route

lemma degree (sky : ClearSky K S) (x : Stop b S) : x.v.f = 1 :=
  ((sky _ x.off).fixed _).mp x.mem

lemma hue (sky : ClearSky K S) (x : Stop b S) (χ : Hum K) :
    χ.tint x.pen = χ.val b x.f.val := by
  rw [pen,χ.atom,χ.ping_eq (v := x.v) (sky _ x.off) _ rfl,degree sky,pow_one,χ.move _ x.mem]
  rfl

variable [IsTotallyComplex K]

lemma make {A : Type} [AddCommGroup A] {r : D K →+ A}
    (b : Emb K) (sky : ClearSky K S) (h : Smooth (overP K S) r)
    {J} (hj : Away (overP K S) J) :
    ∃ x : Stop b S, r x.pen = r J := by
  obtain ⟨w,⟨d,e⟩,off⟩ := ((h.find hj).and_eventually
    (V.p_cofinite.eventually (fresh S))).exists
  obtain ⟨c,ec⟩ := send (v := w) rfl
  obtain ⟨τ,rfl⟩ := b.trans c
  exact ⟨⟨w.p,τ,off,(b.den_smul ..).mp (((sky _ off).fixed _).mpr
    (by rw [ec,d]))⟩,show r (post w.p (τ • b)).atom = _ by rwa [ec]⟩

lemma triangle [Ells] (sky : ClearSky K S) (ne : S.Nonempty)
    {C : Type} [CommGroup C] [Finite C] (α : b.den →* C)
    (lc : ∀ᶠ g in 𝓝 (1:GQ), ∀ h, α ⟨g,h⟩ = 1)
    (unram : ∀ p ∉ S, ∀ g ∈ inertia p, ∀ t : GQ, ∀ h, α ⟨t⁻¹*loc p g*t,h⟩ = 1)
    (x y z : Stop b S) (e : α y.f = α z.f)
    {A : Type} [AddCommGroup A] {r : D K →+ A} (hr : Smooth (overP K S) r) :
    ∃ w : Stop b S, α w.f = α x.f ∧
      r w.pen = r x.pen + r y.pen - r z.pen := by
  have hum (ν : Additive C →+ Phase) : ∃ t : Tint K, Smooth (overP K S) t ∧
      ∀ w : Stop b S, t w.pen = ν (.ofMul (α w.f)) := by
    let c (g : GQ) := if h : g ∈ b.den then ν (.ofMul (α ⟨g,h⟩)) else 0
    obtain ⟨χ,s⟩ := Hum.extend b c (by
      intro g hg h hh
      dsimp only [c]
      rw [dite_eq_left hg,dite_eq_left hh,dite_eq_left (b.den.mul_mem hg hh),
        show (⟨g*h,_⟩ : b.den) = ⟨g,hg⟩*⟨h,hh⟩ from rfl,map_mul]
      exact map_add ν _ _) (lc.mono fun g e h ↦ by simp [c,h,e])
    have good : χ.On S := by
      intro p m g hg a
      obtain ⟨t,rfl⟩ := b.trans a
      have u := (b.glass_iff _).mp (sky _ m) _ hg t
      rw [χ.hush_smul]
      exact ⟨u,by rw [s _ u]; simp [c,u,unram p m _ hg t]⟩
    refine ⟨χ.tint,(Ells.law ne good).smooth.post χ.tones.subtype,fun w ↦ ?_⟩
    rw [hue sky,s _ w.f.prop]; exact dite_eq_left w.f.prop
  choose t h ht using hum
  have mix : Smooth (overP K S) (AddMonoidHom.pi t) := by
    choose n hn using h
    let _ := Fintype.ofFinite (Additive C →+ Phase)
    exact ⟨Finset.univ.sup n,fun x hx ↦ funext fun ν ↦
      hn ν x (hx.mono (deep_mono le_rfl (Finset.le_sup (Finset.mem_univ ν))))⟩
  obtain ⟨w,hw⟩ := make b sky (hr.prod mix) ((x.away.add y.away).sub z.away)
  rw [map_sub,map_add] at hw
  refine ⟨w,?_,congrArg Prod.fst hw⟩
  change Additive.ofMul (α w.f) = Additive.ofMul (α x.f)
  refine sub_eq_zero.mp (tone_separate fun ν ↦ ?_)
  rw [map_sub,sub_eq_zero]
  have e' : t ν w.pen = t ν x.pen + t ν y.pen - t ν z.pen :=
    congrFun (congrArg Prod.snd hw) ν
  rwa [ht,ht,ht,ht,e,add_sub_cancel_right] at e'

omit [IsTotallyComplex K]
variable {F : Type} [Field F] [NumberField F]

def below (x : Stop b S) (i : F →+* K) : Stop (b.comp i) S :=
  ⟨x.q,x.τ,x.off,congrArg (fun c : Emb K ↦ c.comp i) x.route⟩

lemma below_v (x : Stop b S) (i : F →+* K) : x.v.below i = (x.below i).v :=
  below_post ..

lemma lift (sky : ClearSky K S) (x : Stop b S)
    {i : F →+* K} {Q} (h : Cover i Q) :
    fly i (lay S (x.below i).pen) = tracks.sweep Q (lay S x.pen) := by
  rw [pen,← below_v]
  exact h.fly_split S (sky _ x.off) x.v x.prime
    ⟨x.v,rfl,by rw [below_v,degree sky,degree (sky.below i)]⟩
end Stop
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Refit -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)

def cyl (p : Nat.Primes) (n : ℕ) : GQ →* (ZMod ((p:ℕ)^n))ˣ :=
  (Units.map (PadicInt.toZModPow n).toMonoidHom).comp (cycl p)

lemma cyl_val (n g) : (cyl p n g).val = PadicInt.toZModPow n (cycl p g).val := rfl

lemma cyl_small (n) (g) : ∀ᶠ h in 𝓝 g, cyl p n h = cyl p n g :=
  ((((continuous_toZModPow n).comp (Units.continuous_val.comp (continuous_cycl p))).continuousAt
    (x := g)).eventually (show ∀ᶠ x in 𝓝 _, x = (cyl p n g).val from
      (isOpen_discrete {_}).mem_nhds rfl)).mono
    fun _ e ↦ Units.ext e

lemma cyl_kill (n g) (e : cycl₁ p g = 1) :
    cyl p n (g ^ ((p:ℕ)^n)) = 1 := by
  let x := (cycl p g).val
  have hx : PadicInt.toZMod x = (1 : ZMod p) := congrArg Units.val e
  have dvd : ((p:ℕ) : ℤ_[p]) ^ n ∣ x ^ ((p:ℕ)^n) - 1 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (p:ℕ),pow_mul,← geom_sum_mul,pow_succ']
      apply mul_dvd_mul _ ih
      rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod,RingHom.mem_ker]
      simp [hx]
  have w := map_dvd (PadicInt.toZModPow n) dvd
  rw [map_pow,map_natCast,← Nat.cast_pow,ZMod.natCast_self,zero_dvd_iff,
    map_sub,map_one,sub_eq_zero] at w
  exact Units.ext (by rw [cyl_val,map_pow,Units.val_pow_eq_pow_val]; exact w)

include d in
lemma distinct {q} (m : q ∉ S) : p ≠ q := fun e ↦ m (e ▸ d.hm)

lemma refit {g} (c : d.L.Crisp g) (n) :
    ∃ h, d.send h = g ∧ cyl p n h = 1 := by
  obtain ⟨h,rfl⟩ := d.onto g
  obtain ⟨k,x,y⟩ := Nat.chineseRemainder (c.cop.pow_right n) 1 0
  refine ⟨h^k,?_,?_⟩
  · rw [map_pow,← pow_mod_orderOf,x,pow_mod_orderOf,pow_one]
  · obtain ⟨j,rfl⟩ := Nat.modEq_zero_iff_dvd.mp y
    rw [pow_mul,map_pow,cyl_kill _ _ ((d.det _).symm.trans c.det),one_pow]

lemma gather [Chebot] {g} (c : d.L.Crisp g) (n)
    (T : Finset Nat.Primes) :
    ∃ q ∉ T, q ∉ S ∧ ∃ τ, d.send (τ⁻¹ * fr q * τ) = g ∧
      cyl p n (τ⁻¹ * fr q * τ) = 1 := by
  obtain ⟨h,rfl,e⟩ := d.refit c n
  obtain ⟨q,gt,t,u,v⟩ := Chebot.often h _ ((d.small h).and (cyl_small (p := p) n h))
    ((T ∪ S).sup Subtype.val)

  have m : q ∉ T ∪ S := fun a ↦ gt.not_ge (Finset.le_sup a)
  rw [Finset.mem_union,not_or] at m
  exact ⟨q,m.1,m.2,t⁻¹,by rw [inv_inv]; exact u,by rw [inv_inv]; exact v.trans e⟩

lemma cyl_conj (n) (t h) :
    cyl p n (t⁻¹ * h * t) = cyl p n h := by
  rw [map_mul,map_mul,mul_comm _ (cyl p n t),map_inv,mul_inv_cancel_left]

lemma receive {g} (c : d.L.Crisp g) {q} (m : q ∉ S)
    {n τ} (u : d.send (τ⁻¹ * fr q * τ) = g)
    (v : cyl p n (τ⁻¹ * fr q * τ) = 1) : d.Good n q := by
  refine ⟨m,?_,?_⟩
  · have e := congrArg Units.val v
    rw [cyl_conj,cyl_val,fr,cycl_frob (d.distinct m),map_natCast] at e
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]; exact e
  · simpa [← u,mul_assoc] using c.conj (d.send τ)

lemma another [Chebot] (n) (T : Finset Nat.Primes) : ∃ q ∉ T, d.Good n q := by
  obtain ⟨g,c⟩ := d.L.exists_crisp
  obtain ⟨q,o,m,τ,u,v⟩ := d.gather c n T
  exact ⟨q,o,d.receive c m u v⟩

lemma transfer [Ells] [Chebot] {g} (c : d.L.Crisp g)
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (i : F →+* K) (den : ∀ h, h ∈ (d.b.comp i).den ↔ d.send h ∈ Subgroup.zpowers g)
    {A : Type} [AddCommGroup A] {r : D F →+ A}
    (hr : Smooth (overP F S) r) (n)
    (zero : ∀ w : Stop (d.b.comp i) S, d.Good n w.q → r w.pen = 0)
    (y z : Stop d.b S) (e : y.q = z.q) :
    r (y.below i).pen = r (z.below i).pen := by
  let H := (d.b.comp i).den
  let Q := Subgroup.zpowers g
  let _ : CommGroup Q := IsCyclic.commGroup
  let α := ((d.send.comp H.subtype).codRestrict Q (fun h ↦ (den _).mp h.prop)).prod
    ((cyl p n).comp H.subtype)

  obtain ⟨q,-,m,τ,u,v⟩ := d.gather c n ∅
  let x : Stop (d.b.comp i) S :=
    ⟨q,τ,m,(den _).mpr (by rw [u]; exact Subgroup.mem_zpowers _)⟩

  have lc : ∀ᶠ h in 𝓝 (1:GQ), ∀ k, α ⟨h,k⟩ = 1 :=
    ((d.small 1).and (cyl_small (p := p) n 1)).mono fun h hh _ ↦
      Prod.ext (Subtype.ext (hh.1.trans (map_one _))) (hh.2.trans (map_one _))

  have quiet : ∀ l ∉ S, ∀ h ∈ inertia l, ∀ t : GQ, ∀ k, α ⟨t⁻¹*loc l h*t,k⟩ = 1 := by
    intro l ml h hh t _
    refine Prod.ext (Subtype.ext ?_) ?_
    · change d.send (t⁻¹*loc l h*t) = 1
      rw [map_mul,map_mul,map_inv,d.unram ml _ hh,mul_one,inv_mul_cancel]
    · change cyl p n (t⁻¹*loc l h*t) = 1
      rw [cyl_conj]
      exact Units.ext (by rw [cyl_val,cycl_unram (d.distinct ml) hh,Units.val_one,map_one,Units.val_one])

  have eq : α (y.below i).f = α (z.below i).f := by
    refine Prod.ext (Subtype.ext (((d.ker _).mpr y.route).trans
      ((d.ker _).mpr z.route).symm)) ?_
    exact (cyl_conj ..).trans ((congrArg (fun q ↦ cyl p n (fr q)) e).trans
      (cyl_conj ..).symm)

  obtain ⟨w,hw,t⟩ := Stop.triangle (d.sky.below i) ⟨_,d.hm⟩ α lc quiet x _ _ eq hr
  have good := d.receive c w.off (τ := w.τ) (n := n)
    ((congrArg (fun j ↦ j.1.val) hw).trans u)
    ((congrArg Prod.snd hw).trans v)
  rw [zero w good,zero x (d.receive c m u v),zero_add] at t
  exact sub_eq_zero.mp t.symm

lemma switcheroo (x : Stop d.b S) (t : Deck K) :
    ∃ y : Stop d.b S, y.q = x.q ∧ lay S y.pen = tracks t (lay S x.pen) := by
  obtain ⟨b,e⟩ := Seed.send ((ports_p t x.v).trans x.prime)
  obtain ⟨τ,rfl⟩ := d.b.trans b
  have m := ((d.sky _ x.off).fixed (τ • d.b)).mpr (by rw [e,ports_f,x.degree d.sky])
  refine ⟨⟨x.q,τ,x.off,(d.b.den_smul ..).mp m⟩,rfl,?_⟩
  change lay S (post x.q (τ • d.b)).atom = _
  rw [e,← tracks_atom]; rfl
end Dispatcher
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Pick -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)

private lemma allot [Chebot] (n) {C : Type} (P : C → Nat.Primes → Prop)
    (F : Finset C) :
    ∃ T : Finset Nat.Primes, T.card = F.card ∧
      (∀ q ∈ T, d.Good n q) ∧
      ∀ c ∈ F, (∃ q, d.Good n q ∧ P c q) → ∃ q ∈ T, P c q := by
  induction F using Finset.induction with
  | empty => exact ⟨∅,by simp⟩
  | @insert c F m ih =>
    obtain ⟨T,h,g,w⟩ := ih
    have : ∃ q ∉ T, d.Good n q ∧
        ((∃ r, d.Good n r ∧ P c r) → ∃ r ∈ insert q T, P c r) := by
      by_cases e : ∃ q ∉ T, d.Good n q ∧ P c q
      · obtain ⟨q,z,g,p⟩ := e
        exact ⟨q,z,g,fun _ ↦ ⟨q,Finset.mem_insert_self ..,p⟩⟩
      · obtain ⟨q,z,g⟩ := d.another n T
        exact ⟨q,z,g,fun ⟨r,h,p⟩ ↦
          ⟨r,Finset.mem_insert_of_mem (by by_contra m; exact e ⟨r,m,h,p⟩),p⟩⟩
    obtain ⟨q,z,hq,v⟩ := this
    refine ⟨insert q T,by simp [m,z,h],?_,?_⟩
    · intro r mr; rcases Finset.mem_insert.mp mr with rfl|m; exact hq; exact g _ m
    intro c m e; rcases Finset.mem_insert.mp m with rfl|m
    · exact v e
    obtain ⟨r,h,p⟩ := w c m e
    exact ⟨r,Finset.mem_insert_of_mem h,p⟩

variable (s : Salvo K S p)

def Settled (n : ℕ) (T : Finset Nat.Primes) :=
  ∀ q, d.Good n q → ∀ J : Track K S, (∀ v, v.p ≠ q → J.val v = 0) →
    s.erase T J = 0

lemma settle [Chebot] (n) :
    ∃ T : Finset Nat.Primes, T.card = Nat.card (s.new.Registry 1) ∧
      (∀ q ∈ T, d.Good n q) ∧ d.Settled s n T := by
  let _ := Fintype.ofFinite (s.new.Registry 1)
  obtain ⟨T,h,g,w⟩ := d.allot n (fun c q ↦
    ∃ J : Track K S, s.new.file 1 J = c ∧ (∀ v, v.p ≠ q → J.val v = 0)) Finset.univ
  refine ⟨T,by simp [h,Nat.card_eq_fintype_card],g,fun q g J z ↦ ?_⟩
  obtain ⟨r,m,I,e,hI⟩ := w _ (Finset.mem_univ _) ⟨q,g,J,rfl,z⟩
  change s.rub T (s.new.file 1 J) = 0
  rw [← e]
  exact s.rub_zone T (x := (I,0)) (fun v t ↦ by
    change (I.val v : ZMod p) = 0
    rw [hI v (by rintro rfl; contradiction),Int.cast_zero])

lemma void_stop {T} (x : s.Void T) :
    ∃ y : Stop d.b S, s.erase T (lay S y.pen) = x := by
  have := d.night
  have q := s.new.ink_quot (A := s.Void T) (s.erase T) (s.erase_onto T) (s.erase_ink T)
  obtain ⟨J,h,rfl⟩ := q.onto x
  exact Stop.make (A := s.Void T) d.b d.sky q.smooth h

include d in
lemma void_smooth {F : Type} [Field F] [NumberField F] (i : F →+* K) (T) :
    Smooth (A := s.Void T) (overP F S) ((s.erase T).comp ((fly i).comp (lay S))) := by
  obtain ⟨r,hr,a⟩ := s.new.open_ball
  refine (softSmooth (A := s.Void T) _).mpr ⟨r,hr,fun x hx ↦ ?_⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,div_token,d.sky.fly_div]
  exact s.erase_ink T ⟨x.lift i,a _ (by simpa [Token.lift_raw] using hx.map i)⟩

lemma dim [Chebot] [Ells] {n T} (h : d.Settled s n T) :
    d.L.Dimmed (s.fade T) := by
  intro g c t x
  obtain ⟨F,f,N,tc,i,hc,den⟩ := d.subcover (.zpowers g) (by
    rintro _ ⟨k,rfl⟩; rw [map_zpow,map_zpow,c.det,one_zpow])
  obtain ⟨z,rfl⟩ := d.void_stop s x
  obtain ⟨y,e,ey⟩ := d.switcheroo z t
  rw [← s.erase_sync,← ey,← (s.erase_sync T).map_sweep,← (s.erase_sync T).map_sweep,
    ← y.lift d.sky hc,← z.lift d.sky hc]
  refine d.transfer c i den (A := s.Void T) (d.void_smooth s i T) n ?_ y z e
  intro w good
  refine h _ good (fly i (lay S w.pen)) (fun v ne ↦ ?_)
  rw [fly_val,hoist_apply,w.away.lay,Stop.pen,V.atom_apply,ite_eq_right]
  intro e; exact ne (by rw [← w.prime,e,below_p])

lemma pick [Chebot] [Ells] (n) :
    ∃ T : Finset Nat.Primes, T.card = Nat.card (s.new.Registry 1) ∧ a.Aux S n T ∧
      Nat.card (d.L.sil (s.twirl T)) * Nat.card (sl p) ≤ (p:ℕ) ^ (T.card+2) := by
  obtain ⟨T,card,g,h⟩ := d.settle s n
  exact ⟨T,card,d.aux g,(d.meter g).budget s (d.aux g).1 d.poem (d.dim s h)⟩
end Dispatcher
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Patch -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S T : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)


lemma spin (g) : a.bar.adj g = slAdj p (d.L.R (d.send g)) :=
  congrArg (slAdj p) (Units.ext (d.bar g).symm)

open Spy

structure Panel (a : Gal.Anchor p) (S T : Finset Nat.Primes) where
  c : GQ → sl p
  b : S → sl p
  framed : a.bar.Framed S T c b

namespace Panel
variable (w : Panel a S T)

lemma mul (g h) : w.c (g*h) = w.c g + a.bar.adj g (w.c h) :=
  w.framed.1.2 g h

lemma one : w.c 1 = 0 := by
  have e := w.mul 1 1
  rw [map_one,Module.End.one_apply,one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

def shape (q : S) (g) := a.bar.adj g (w.b q) - w.c g

lemma init (q) : w.shape q 1 = w.b q := by
  rw [shape,map_one,Module.End.one_apply,one,sub_zero]

def goal (x : sl p) (q : S) (g) := flash (w.shape q g) x

lemma move (x q g t) :
    w.goal (d.L.beat (d.send t) x) q (t*g) = (cycl₁ p t).val * w.goal x q g -
      flash (w.c t) (d.L.beat (d.send t) x) := by
  have e : w.shape q (t*g) = a.bar.adj t (w.shape q g) - w.c t := by
    rw [shape,map_mul,mul_apply_eq_comp,mul,shape,map_sub]; abel
  rw [goal,e,d.spin,map_sub,AddMonoidHom.sub_apply,d.L.flash_map,d.det]
  rfl

def hook (x : sl p) : d.Hook T (w.goal x) where
  χ t := flash (w.c t) x
  start q g t m := by
    have e := w.move d x q g t
    rwa [(d.ker _).mpr m,Dance.one,d.den_cycl m,Units.val_one,one_mul] at e
  finish q g h := by
    have e : w.shape q (g * loc q.val h) = w.shape q g := by
      rw [shape,mul,w.framed.2.2 q h,map_mul,mul_apply_eq_comp,map_sub,shape]; abel
    rw [goal,e]; rfl
  quiet := by
    have e : ∀ᶠ t in 𝓝 1, w.c t = 0 :=
      w.framed.1.1.continuousAt ((isOpen_discrete {0}).mem_nhds w.one)
    exact e.mono fun t h ↦ by rw [h,map_zero]; rfl
  usual q m h n g := by
    have ms : q ∉ S := fun e ↦ m (Finset.mem_union_left _ e)
    rw [mul_assoc,mul,mul (g := loc q h),w.framed.2.1 q m h n,d.spin (loc q h),
      d.unram ms h n,map_one,map_one,Module.End.one_apply,zero_add,← mul,inv_mul_cancel,
      one,map_zero]
    rfl

variable {s : Salvo K S p}

lemma draw (u : Tuning s) :
    ∃ f : d.L.sil (s.twirl T), ∀ x, d.Match u (w.goal x) (f.val x) := by
  choose f h using fun x ↦ (w.hook d x).realize u
  refine ⟨⟨.ofMapSub f ?_,?_⟩,h⟩
  · intro x y
    have e : w.goal (x-y) = w.goal x - w.goal y := by
      funext q g
      rw [goal,map_sub]; rfl
    exact (h _).unique (by rw [e]; exact (h x).sub (h y))
  · refine Dance.duet_still.mpr (fun g x ↦ ?_)
    obtain ⟨t,rfl⟩ := d.onto g
    exact (h _).unique ((h x).move t _ (fun q g ↦ w.move d x q g t))

lemma readback (w' : Panel a S T) (u : Tuning s)
    (h : ∀ x, ∃ m : s.Circle T, d.Match u (w.goal x) m ∧ d.Match u (w'.goal x) m)
    (e : w.b d.station = w'.b d.station) :
    w.c = w'.c ∧ w.b = w'.b := by
  have goal_eq (x) : w.goal x = w'.goal x := by
    obtain ⟨m,y,z⟩ := h x
    exact y.inject z (by rw [goal,goal,init,init,e])
  have eq (q g) : w.shape q g = w'.shape q g :=
    d.L.flash_inj (DFunLike.ext _ _ fun x ↦ congrFun (congrFun (goal_eq x) q) g)
  refine ⟨funext fun g ↦ ?_,funext fun q ↦ by rw [← init,← init,eq]⟩
  have v := eq d.station g
  rw [shape,shape,e] at v
  exact sub_right_inj.mp v

end Panel

lemma encode (s : Salvo K S p) (dis : Disjoint T S)
    (t : Finset ((GQ → sl p) × (S → sl p)))
    (framed : ∀ z ∈ t, a.bar.Framed S T z.1 z.2) :
    t.card ≤ Nat.card (d.L.sil (s.twirl T)) * Nat.card (sl p) := by
  obtain ⟨u⟩ := tuning s
  let w (z : t) : Panel a S T := ⟨_,_,framed z.val z.prop⟩
  choose f h using fun z ↦ (w z).draw d u
  have := d.L.sil_finite s dis
  rw [← Nat.card_prod,← Fintype.card_coe,← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun z ↦ (f z,(w z).b d.station)) ?_
  intro z y e
  obtain ⟨c,b⟩ := (w z).readback d (w y) u (fun x ↦
    ⟨_,h z x,by rw [show f z = f y from congrArg Prod.fst e]; exact h y x⟩)
      (congrArg Prod.snd e)
  exact Subtype.ext (Prod.ext c b)
end Dispatcher
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Auxiliary -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

theorem auxiliary : Gal.TW := by
  obtain ⟨_,_,_⟩ := swoop
  constructor
  intro p hp a had S hm hur
  obtain ⟨K,f,n,⟨d⟩⟩ := dispatch hp had hm hur
  obtain ⟨s⟩ := salvo K hm
  refine ⟨Nat.card (s.new.Registry 1),fun n _ ↦ ?_⟩
  obtain ⟨T,card,aux,h⟩ := d.pick s n
  rw [← card]
  exact ⟨T,rfl,aux,fun t framed ↦ (d.encode s aux.1 t framed).trans h⟩

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Trio -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open North
open scoped Classical



def trio : Nat.Primes := ⟨3,by decide⟩

lemma tiny_units : ∀ x : ZMod trio, x ≠ 0 → x = 1 ∨ x = -1 := by decide

def tee : DirichletCharacter ℤ trio where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    
    decide
  map_nonunit' := by
    intro x hx; rw [isUnit_iff_ne_zero, not_not] at hx; simp [hx]

@[simp] lemma tee_neg : tee (-1) = -1 := by decide

lemma tee_sq {x : ZMod trio} (hx : x ≠ 0) : tee x ^ 2 = 1 := by
  rcases tiny_units x hx with rfl|rfl
  · simp
  rw [tee_neg]; simp

lemma tee_reduces : ∀ x : ZMod trio, (tee x : ZMod trio) = x := by decide

def ω : DirichletCharacter ℂ trio := tee.ringHomComp (Int.castRingHom ℂ)

lemma ω_apply (x : ZMod trio) : ω x = tee x := rfl

@[simp] lemma ω_neg : ω (-1) = -1 := by rw [ω_apply, tee_neg]; simp

lemma ω_sq {x : ZMod trio} (hx : x ≠ 0) : ω x ^ 2 = 1 := by
  rw [ω_apply, ← Int.cast_pow, tee_sq hx, Int.cast_one]

open PadicInt

lemma residue_ne_iff {p : Nat.Primes} {x : ℤ_[p]} :
    toZMod x ≠ 0 ↔ IsUnit x := by
  rw [ne_eq, ← RingHom.mem_ker, ker_toZMod]
  exact not_not

lemma residue_zero_iff {p : Nat.Primes} {x : ℤ_[p]} :
    toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← not_ne_iff, residue_ne_iff, isUnit_iff]
  exact ⟨lt_of_le_of_ne (norm_le_one _),ne_of_lt⟩

open Polynomial in
lemma trio_sqrt {x : ℤ_[trio]} (hx : toZMod x = 1) :
    ∃ y : ℤ_[trio], toZMod y = 1 ∧ y ^ 2 = x := by
  let P := X ^ 2 - C x
  have d : ‖aeval (1 : ℤ_[trio]) (derivative P)‖ = 1 := by
    rw [← PadicInt.isUnit_iff,← residue_ne_iff]
    norm_num [P]
    rw [map_ofNat]
    decide
  obtain ⟨y,hy,hy',_⟩ := hensels_lemma (F := P) (a := (1 : ℤ_[trio])) (by
    rw [d,one_pow,← residue_zero_iff]
    simp [P,hx])
  rw [d,← residue_zero_iff,map_sub,map_one,sub_eq_zero] at hy'
  exact ⟨y,hy',by simpa [P,sub_eq_zero] using hy⟩

lemma trio_norm {x y : ℤ_[trio]} (hx : toZMod x = 1) (hy : toZMod y = 1) :
    ‖x ^ 2 - y ^ 2‖ = ‖x - y‖ := by
  have : ‖x+y‖ = 1 := by
    rw [← isUnit_iff,← residue_ne_iff,map_add,hx,hy]
    decide
  rw [sq_sub_sq,norm_mul,this,one_mul]

lemma trio_sq_inj {x y : ℤ_[trio]} (hx : toZMod x = 1) (hy : toZMod y = 1)
    (h : x ^ 2 = y ^ 2) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← trio_norm hx hy,h]
  simp

lemma tiny_sq {x : ZMod trio} (hx : x ≠ 0) : x^2=1 := by
  rcases tiny_units x hx with rfl|rfl <;> simp

private lemma tri_mk (x : ℤ_[trio]) :
    ∃ y : ℤ_[trio], (if IsUnit x then toZMod y = 1 else y = 0) ∧
      y ^ 2 = tee (toZMod x) * x := by
  split_ifs with h
  · apply trio_sqrt; rw [map_mul,map_intCast,tee_reduces]
    simpa [sq] using tiny_sq (residue_ne_iff.mpr h)
  · rw [← residue_ne_iff,not_ne_iff] at h
    exact ⟨0,rfl,by rw [h,show tee 0 = 0 by decide]; simp⟩

private def half (x : ℤ_[trio]) := (tri_mk x).choose

private lemma half_good {x} (hx : IsUnit x) : toZMod (half x) = 1 :=
  by simpa only [half,ite_eq_left hx] using (tri_mk x).choose_spec.1

private lemma half_bad {x} (hx : ¬ IsUnit x) : half x = 0 :=
  by simpa only [half,ite_eq_right hx] using (tri_mk x).choose_spec.1

private lemma half_sq (x) : half x ^ 2 = tee (toZMod x) * x :=
  (tri_mk x).choose_spec.2

def uh : ℤ_[trio] →* ℤ_[trio] where
  toFun := half
  map_one' := trio_sq_inj (half_good isUnit_one) (map_one _) (by rw [half_sq]; simp)
  map_mul' x y := by
    by_cases h : IsUnit (x*y)
    · apply trio_sq_inj (half_good h)
      · rw [IsUnit.mul_iff] at h
        rw [map_mul,half_good h.1, half_good h.2,one_mul]
      rw [mul_pow,half_sq,half_sq,half_sq,map_mul,map_mul, Int.cast_mul]; ring
    · rw [half_bad h]
      rw [IsUnit.mul_iff,not_and_or] at h
      rcases h with h|h <;> simp [half_bad h]

lemma uh_red {x} (hx : IsUnit x) : toZMod (uh x) = 1 := half_good hx

lemma uh_bad {x} (hx : ¬ IsUnit x) : uh x = 0 := half_bad hx

lemma uh_sq (x) : uh x ^ 2 = tee (toZMod x) * x := half_sq x

lemma uh_lipschitz (x y) : dist (uh x) (uh y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  by_cases h : ‖x-y‖ < 1
  · rw [← residue_zero_iff,map_sub, sub_eq_zero] at h
    have e : IsUnit x ↔ IsUnit y := by rw [← residue_ne_iff,← residue_ne_iff,h]
    by_cases hx : IsUnit x
    · rw [← trio_norm (uh_red hx) (uh_red (e.mp hx)), uh_sq,uh_sq,h,← mul_sub,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)
    · rw [uh_bad hx,uh_bad (mt e.mpr hx)]
      simp
  · exact (norm_le_one _).trans (le_of_not_gt h)

lemma continuous_uh : Continuous uh :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y ↦ by simpa using uh_lipschitz x y)).continuous
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Might -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Gal Filter Topology DirSeries
open scoped Matrix

structure Tiara (r : GRes trio) (R : GQ →* Mat ℂ) : Prop where
  adequate : r.Adequate
  ker (g : GQ) : R g = 1 ↔ r.rho g = 1
  det (g : GQ) : (R g).det = ω ↑(cycl₁ trio g)
  unitarity (g : GQ) : R g * (R g)ᴴ = 1

def Plays (E : Echo) (R : GQ →* Mat ℂ) {m : ℕ} (ν : DirichletCharacter ℂ m) : Prop :=
  ∀ᶠ q : Nat.Primes in cofinite, ∀ k : ℕ+,
    E (q,k) = ν q ^ k.val * (R (loc q (frob q)) ^ k.val).trace

def Regular (A B : ℂ → ℂ) (s : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f s ∧ ∀ᶠ z in 𝓝 s, A z = f z * B z



class Might : Prop where
  extend {r R} (tiara : Tiara r R)
    {m : ℕ} (m_pos : 0 < m) {ν : DirichletCharacter ℂ m}
    {E : Echo} (nice : E ∈ Echo.organic) (plays : Plays E R ν)
    {N μ A B} (reflected : Reflect E 1 N μ A B)
    (s : ℂ) (right : 1/2 ≤ s.re) :
    Regular A B s
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Cottage -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane CongruenceSubgroup North Filter
open scoped ModularForm

def Doffs (f : ℍ → ℂ) (m : ℕ) : Prop :=
  ∀ γ ∈ Gamma0 m, f ∣[(1:ℤ)] γ = ω (γ 1 1) • f

def GoodDoff (a : ℕ → ℂ) (t : Nat.Primes → ℤ_[trio]) : Prop :=
  a 1 = 1 ∧
  (∀ n, ‖beam trio (a n)‖ ≤ 1) ∧
  ∀ᶠ q : Nat.Primes in cofinite, ∀ n : ℕ, 0 < n →
    a (q.val * n) + (if q.val ∣ n then ω q * a (n / q.val) else 0) =
      (beam trio).symm (algebraMap _ _ (t q)) * a n


class Cottage : Prop where
  raise {N m : ℕ} (hn : 0 < N) (hm : 3 ∣ m) (dvd : ∃ e : ℕ, m ∣ N * 3^e)
    (f : ModularForm (Gamma1 m) 1) (hf : Doffs f m)
    {t t' : Nat.Primes → ℤ_[trio]}
    (coeff : GoodDoff (fun n ↦ (qExpansion 1 f).coeff n) t)
    (twist : ∀ᶠ q : Nat.Primes in cofinite, t' q = uh q * t q) :
    Classic.Bud trio N t'
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Salve -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical


open North Filter
open scoped ComplexConjugate

variable {p : Nat.Primes}

private def polished (p : Nat.Primes) : ℚ_[p] →* ℤ_[p] where
  toFun x := ⟨x * p ^ (-x.valuation),by
    rcases eq_or_ne x 0 with rfl|h
    · simp
    change ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ ≤ 1
    rw [norm_mul,Padic.norm_p_zpow,Padic.norm_eq_zpow_neg_valuation h,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr p.prop.ne_zero)]
    simp⟩
  map_one' := PadicInt.ext (by change _* _ = (1:ℚ_[p]); simp)
  map_mul' x y := PadicInt.ext (by
    change x*y* _ = (x * _) * (y * _)
    rcases eq_or_ne x 0 with rfl|a; simp
    rcases eq_or_ne y 0 with rfl|b; simp
    rw [Padic.valuation_mul a b,neg_add,zpow_add₀ (Nat.cast_ne_zero.mpr p.prop.ne_zero)]
    ring)


def lacquer (p : Nat.Primes) : ℚ →* ZMod p :=
  PadicInt.toZMod.toMonoidHom.comp ((polished p).comp (algebraMap _ _).toMonoidHom)

lemma lacquer_ne {x : ℚ} (hx : x ≠ 0) : lacquer p x ≠ 0 :=
  ((isUnit_iff_ne_zero.mpr hx).map _).ne_zero

lemma lacquer_residue {x : ℚ} (z : ℤ_[p]) (hz : (x : ℚ_[p]) = z) (u : ‖z‖ = 1) :
    lacquer p x = PadicInt.toZMod z := by
  change PadicInt.toZMod (polished p (x : ℚ_[p])) = _
  congr 1
  rw [hz]
  apply PadicInt.ext
  have v : Padic.valuation (z : ℚ_[p]) = 0 := by
    have nz : (z : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 from u ▸ one_ne_zero)
    change ‖(z : ℚ_[p])‖ = 1 at u
    rw [Padic.norm_eq_zpow_neg_valuation nz] at u
    exact neg_eq_zero.mp ((zpow_right_strictMono₀ (by exact_mod_cast p.prop.one_lt : (1:ℝ) < p)).injective (u.trans (zpow_zero _).symm))
  change (z : ℚ_[p]) * _ = z
  rw [v,neg_zero,zpow_zero,mul_one]

lemma lacquer_int {x : ℤ} (u : (x : ZMod p) ≠ 0) : lacquer p x = x := by
  rw [lacquer_residue (x : ℤ_[p]) (by simp),map_intCast]
  rw [← PadicInt.isUnit_iff,← residue_ne_iff,map_intCast]
  exact u

lemma lacquer_nat {x : ℕ} (u : (x : ZMod p) ≠ 0) : lacquer p x = x := by
  simpa using lacquer_int (p := p) (x := x) (by simpa)

variable {m : ℕ}

lemma char_spark [NeZero m] (χ : DirichletCharacter ℂ m) {x : ZMod m}
    (hx : IsUnit x) : Spark (χ x) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨orderOf y, orderOf_pos _, by rw [← map_pow, ← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; simp⟩

lemma char_bounded [NeZero m] (χ : DirichletCharacter ℂ m) (x : ZMod m) : ‖χ x‖ ≤ 1 := by
  by_cases u : IsUnit x
  · exact (char_spark χ u).norm.le
  simp [MulChar.map_nonunit χ u]

lemma spark_pair_mul {z w : ℂ} (a : Spark z) (b : Spark w) : Spark (z*w) := by
  obtain ⟨m,mp,me⟩ := a; obtain ⟨n,np,ne⟩ := b
  exact ⟨m*n, Nat.mul_pos mp np, by rw [mul_pow,pow_mul,me,mul_comm m n,pow_mul,ne]; simp⟩


def scarf [NeZero m] (χ : DirichletCharacter ℂ m) : MultWt where
  hom := χ.toMonoidHom.comp (Nat.castRingHom _).toMonoidHom
  bound n := char_bounded χ n

lemma scarf_apply [NeZero m] (χ : DirichletCharacter ℂ m) (n : ℕ) : scarf χ n = χ n := rfl

open Echo in
lemma organic_scarf [NeZero m] (χ : DirichletCharacter ℂ m) {E : Echo} (h : E ∈ organic) :
    twist (scarf χ) E ∈ organic := by
  rw [mem_organic] at *
  intro p
  rw [show part p (twist (scarf χ) E) = twist (scarf χ) (part p E) by
    apply Echo.ext; intro _; simp [part_apply,twist_apply]]
  refine finite_ind (P := fun F ↦ twist (scarf χ) F ∈ finitePart) (h p) ?_
    (by simp) (fun _ _ _ _ x y ↦ by rw [map_add]; exact finitePart.add_mem x y)
    (fun _ _ x ↦ by rwa [map_neg,finitePart.neg_mem_iff])
  intro a s
  rw [← Leaf.echo_twisted]
  by_cases u : IsUnit (a.n : ZMod m)
  · exact leaf_finite _ (spark_pair_mul (char_spark χ u) s)
  rw [Leaf.echo_zero]
  · exact finitePart.zero_mem
  simp [Leaf.twisted,scarf_apply,MulChar.map_nonunit χ u]


def budSum (χ : DirichletCharacter ℂ p) : ℂ := gaussSum χ ZMod.stdAddChar

lemma budSum_mul {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    budSum χ * budSum χ⁻¹ = χ (-1) * p := by
  unfold budSum
  rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹, MulChar.inv_apply',
    mul_left_comm,gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar _)]
  simp

lemma budSum_ne {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    budSum χ ≠ 0 :=
  gaussSum_ne_zero_of_nontrivial (by simp [p.prop.ne_zero]) hχ (ZMod.isPrimitive_stdAddChar _)

lemma budSum_add {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (x : ZMod p) :
    ∑ y, χ y * ZMod.stdAddChar (x*y) = χ⁻¹ x * budSum χ := by
  rcases eq_or_ne x 0 with rfl|h
  · simp [MulChar.sum_eq_zero_of_ne_one hχ,MulChar.map_nonunit χ⁻¹ not_isUnit_zero]
  · simpa [gaussSum,AddChar.mulShift_apply,budSum,mul_comm x] using
      gaussSum_mulShift_eq χ ZMod.stdAddChar (Units.mk0 x h)


def Twirls (split : Nat.Primes → Prop) (E : Echo) (d : ℤ) (C : ℚ) (ε : ℂ) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, split p → ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
    Mirror (Echo.twist (scarf χ) E) d (C * ((p:ℚ)^2) ^ d)
      (ε * χ (lacquer p C) * (budSum χ ^ 2 / p) ^ d)

namespace Twirls
variable {split : Nat.Primes → Prop} {E F : Echo} {d d' : ℤ} {C D : ℚ} {ε ε' : ℂ}

lemma zero : Twirls split 0 0 1 1 :=
  Eventually.of_forall fun p _ χ _ ↦ by
    simp; exact Mirror.zero

lemma add (a : Twirls split E d C ε) (b : Twirls split F d' D ε') :
    Twirls split (E+F) (d+d') (C*D) (ε*ε') := by
  filter_upwards [a,b] with p h k sp χ ne
  have pn : p.val ≠ 0 := p.prop.ne_zero
  rw [map_add,zpow_add₀ (by simp [pn]),map_mul,map_mul,zpow_add₀ (by simp [pn,budSum_ne ne])]
  convert (h sp χ ne).add (k sp χ ne) using 1 <;> ring

lemma neg (a : Twirls split E d C ε) :
    Twirls split (-E) (-d) C⁻¹ ε⁻¹ := by
  filter_upwards [a] with p h sp χ ne
  specialize h sp χ ne
  have cn : C ≠ 0 := left_ne_zero_of_mul h.pos.ne'
  have eq := map_mul χ (lacquer p C⁻¹) (lacquer p C)
  rw [← map_mul,inv_mul_cancel₀ cn,map_one,map_one] at eq
  rw [map_neg,zpow_neg,← mul_inv,eq_inv_of_mul_eq_one_left eq.symm,zpow_neg,← mul_inv,← mul_inv]
  exact h.neg
end Twirls
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Couple -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Seed

open Gal

lemma Echo.pair_rec (E : Echo) (p : Nat.Primes) {α β : ℂ}
    (ha : ‖α‖ ≤ 1) (hb : ‖β‖ ≤ 1)
    (h : ∀ k : ℕ+, E (p,k) = α ^ k.val + β ^ k.val) (n : ℕ) :
    E.coeff (p.val * n) = (α+β) * E.coeff n - α*β * pushCoeff p.val E.coeff n := by
  let a : Leaf := ⟨p,1,one_pos,α,ha⟩
  let b : Leaf := ⟨p,1,one_pos,β,hb⟩
  have eq : (E - a.echo - b.echo).coeff (p.val * n) = 0 := by
    refine Echo.coeff_fade _ p ?_ (dvd_mul_right ..)
    rintro ⟨_,k⟩ rfl
    simp [Leaf.echo_apply,a,b,h]
  have an : a.n = p.val := pow_one _
  have bn : b.n = p.val := pow_one _
  rw [Leaf.coeff_sub, bn, push_mul p.prop.pos, Leaf.coeff_sub,
    Leaf.coeff_sub, an, push_mul p.prop.pos] at eq
  change _ - α * _ - β * (_ - α * _) = 0 at eq
  linear_combination eq

lemma trace_pair (A : Mat ℂ) (α β : ℂ)
    (sum : α+β = A.trace) (prod : α*β = A.det) (n : ℕ) :
    (A ^ n).trace = α ^ n + β ^ n := by
  have sq : A ^ 2 = A.trace • A - A.det • 1 := by
    ext i j
    rw [pow_two,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> ring
  induction n using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simp [sum]
  | more n h h' =>
    rw [pow_add,sq,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,← pow_succ,
      Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,h,h',← sum,← prod]
    simp only [smul_eq_mul,pow_add,pow_one]
    ring

lemma roundPair (A : Mat ℂ) (h : ∃ n : ℕ, 0 < n ∧ A ^ n = 1) :
    ∃ α β : ℂ, Spark α ∧ Spark β ∧ α+β = A.trace ∧ α*β = A.det ∧
      ∀ n : ℕ, (A ^ n).trace = α ^ n + β ^ n := by
  obtain ⟨α,β,s,p⟩ : ∃ α β : ℂ, α+β = A.trace ∧ α*β = A.det := by
    obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (A.trace ^ 2 - 4*A.det) two_pos
    exact ⟨(A.trace+d)/2,(A.trace-d)/2,by ring, by linear_combination -hd / 4⟩
  have tr := trace_pair A α β s p
  obtain ⟨n,hn,e⟩ := h
  have sum : α ^ n + β ^ n = 2 := by rw [← tr,e]; simp
  have prod : α ^ n * β ^ n = 1 := by rw [← mul_pow,p,← Matrix.det_pow,e,Matrix.det_one]
  have ha : α ^ n = 1 := by
    refine sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    linear_combination α^n * sum - prod
  exact ⟨α,β,⟨n,hn,ha⟩,⟨n,hn,by rw [ha,one_mul] at prod; exact prod⟩,s,p,tr⟩

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Frond -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Gal Filter
open scoped ComplexConjugate



def clearDay (r : GRes trio) (q : Nat.Primes) : Prop := r.rho (loc q (frob q)) = 1

structure Frond (r : GRes trio) where
  S : GQ →* Mat ℤ_[trio]
  det (g) : (S g).det = tee (cycl₁ trio g)
  ker (g) : S g = 1 ↔ r.rho g = 1
  red (g) : PadicInt.toZMod.mapMatrix (S g) = r.rho g
  R : GQ →* Mat ℂ
  tiara : Tiara r R
  trace (g) : beam trio (R g).trace = algebraMap _ _ (S g).trace
  E : Echo
  organic : E ∈ Echo.organic
  hears : ∀ᶠ q : Nat.Primes in cofinite, ∀ k : ℕ+,
    E (q,k) = (R ((loc q (frob q)) ^ k.val)).trace
  C : ℚ
  ε : ℂ
  mirror : Mirror E 1 C ε
  twirls : Twirls (clearDay r) E 1 C ε
  cost : ∀ q ≠ trio, (r.Ur q → padicValRat q C ≤ 0) ∧ (r.Tame q → padicValRat q C ≤ 2)

namespace Frond
variable {r : GRes trio} (w : Frond r)

open UpperHalfPlane CongruenceSubgroup

def lvl : ℕ := 3 * w.C.num.natAbs

def Realized : Prop :=
  ∃ f : ModularForm (Gamma1 w.lvl) 1, Doffs f w.lvl ∧
    ∀ n, (qExpansion 1 f).coeff n = w.E.coeff n

lemma num_pos : 0 < w.C.num := Rat.num_pos.mpr w.mirror.pos

lemma lvl_pos : 0 < w.lvl := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr w.num_pos.ne')

lemma lvl_dvd : trio.val ∣ w.lvl := dvd_mul_right ..

lemma lvl_rat : (w.lvl : ℚ) = w.C * (3 * w.C.den) := by
  rw [lvl,Nat.cast_mul,Nat.cast_ofNat,← Int.cast_natCast,Int.natAbs_of_nonneg w.num_pos.le,
    mul_left_comm w.C,Rat.mul_den_eq_num]

def note (q : Nat.Primes) := (w.R (loc q (frob q))).trace

lemma omega_day {q : Nat.Primes} (ne : q ≠ trio) (day : clearDay r q) :
    ω q = 1 := by
  rw [← cycl₁_frob ne.symm,← r.det_rho]
  rw [clearDay] at day
  rw [day,Matrix.det_one,map_one]

private lemma rpower (g : GQ) : ∃ n : ℕ, n > 0 ∧ w.R g ^ n = 1 := by
  obtain ⟨n,h,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_iff_isUnit.mpr
    ((Group.isUnit g).map r.rho))
  exact ⟨n,h,by rw [← map_pow,w.tiara.ker,map_pow,e]⟩

private lemma star_cancel {z} (h : Spark z) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.norm]
  simp

lemma solo :
    ∀ᶠ q : Nat.Primes in cofinite, w.note q = ω q * conj (w.note q) ∧
    ∀ n : ℕ, w.E.coeff (q.val * n) =
      w.note q * w.E.coeff n - ω q * pushCoeff q.val w.E.coeff n := by
  filter_upwards [w.hears,show ∀ᶠ q in cofinite, q ≠ trio by simp] with q p ne
  obtain ⟨x,y,hx,hy,a,b,h⟩ := roundPair _ (w.rpower (loc q (frob q)))
  rw [w.tiara.det,cycl₁_frob ne.symm] at b
  rw [note,← a,← b]
  constructor
  · rw [map_add]
    linear_combination - y * star_cancel hx - x * star_cancel hy
  exact w.E.pair_rec q hx.norm.le hy.norm.le (fun _ ↦ by rw [p,map_pow,h])

lemma good : GoodDoff w.E.coeff (fun q ↦ (w.S (loc q (frob q))).trace) := by
  refine ⟨w.E.coeff_one,?_,?_⟩
  · let subC : Subring ℂ :=
      { carrier := {x | ‖beam trio x‖ ≤ 1}
        zero_mem' := by simp
        one_mem' := by simp
  /- -/ add_mem' := fun hx hy ↦ by
          change ‖beam trio (_ + _)‖ ≤ 1; rw [map_add]
          exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
        mul_mem' := fun hx hy ↦ by
          change ‖beam trio (_ * _)‖ ≤ 1; rw [map_mul, norm_mul]
          exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
        neg_mem' := fun hx ↦ by
          change ‖beam trio (-_)‖ ≤ 1; rwa [map_neg, norm_neg] }
    intro n
    exact Echo.coeff_integral w.organic subC (by
      rintro z ⟨k,h,e⟩
      change ‖beam trio z‖ ≤ 1
      rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) h.ne', ← norm_pow,← map_pow,e]
      simp) n
  · filter_upwards [w.solo] with q h n _
    rw [h.2,note,← w.trace,AlgEquiv.symm_apply_apply,pushCoeff]
    split <;> simp

lemma plays_none : Plays w.E w.R (1 : DirichletCharacter ℂ 1) := by
  filter_upwards [w.hears] with q h k
  rw [h,map_pow]
  rw [show (q : ZMod 1) = 1 from Subsingleton.elim ..,map_one,one_pow,one_mul]

open Echo in
lemma plays_scarf {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    Plays (twist (scarf χ) w.E) w.R χ := by
  filter_upwards [w.hears] with q h k
  rw [twist_apply,h,map_pow,scarf_apply,
    show ppn (q,k) = q.val ^ k.val from rfl,Nat.cast_pow,map_pow]
end Frond
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Seedling -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical


open North Gal Filter Topology

namespace Frond
variable {r : GRes trio} (w : Frond r)

private lemma sprop : Continuous w.S ∧ (Set.range w.S).Finite := by
  have h {g g'} (e : r.rho g = r.rho g') : w.S g = w.S g' :=
    w.S.eq_iff.mpr ((w.ker _).mpr (r.rho.eq_iff.mp e))
  obtain ⟨f,e⟩ := (Function.factorsThrough_iff w.S).mp @h
  rw [e]
  exact ⟨continuous_of_discreteTopology.comp r.continuous,
    (Set.finite_range f).subset (Set.range_comp_subset_range ..)⟩

private def shoot : GRep trio where
  rho := {
    toFun g := uh (cycl trio g) • w.S g
    map_one' := by simp
    map_mul' x y := by rw [map_mul,map_mul,Units.val_mul,map_mul,mul_smul,
      smul_mul_assoc,mul_smul_comm] }
  continuous := (continuous_uh.comp (Units.continuous_val.comp (continuous_cycl trio))).smul
    w.sprop.1
  det g := by
    change (uh _ • w.S g).det = _
    rw [Matrix.det_smul,Fintype.card_fin,uh_sq,w.det,← cycl₁_val,mul_right_comm,
      ← sq,← Int.cast_pow,tee_sq (Units.ne_zero _),Int.cast_one,one_mul]

private lemma bars : w.shoot.bar = r := by
  refine Resid.ext fun g ↦ ?_
  rw [GRep.bar_rho,← w.red]
  ext i j
  change PadicInt.toZMod (uh _ * _) = _
  rw [map_mul,uh_red (Units.isUnit _),one_mul]
  rfl

private lemma wet {q : Nat.Primes} (ne : q ≠ trio) {g} (hg : g ∈ inertia q) :
    w.shoot.rho (loc q g) = w.S (loc q g) := by
  change uh (cycl trio _) • w.S _ = _
  rw [cycl_unram ne.symm hg,Units.val_one,map_one,one_smul]

private def rootLevel :=
  w.lvl / trio.val ^ w.lvl.factorization trio

private lemma low : 0 < w.rootLevel ∧ ¬ trio.val ∣ w.rootLevel :=
  ⟨Nat.ordCompl_pos _ w.lvl_pos.ne',Nat.not_dvd_ordCompl trio.prop w.lvl_pos.ne'⟩

private lemma expo {q : Nat.Primes} (ne : q ≠ trio) {n : ℕ}
    (h : padicValRat q w.C ≤ n) : w.rootLevel.factorization q ≤ n := by
  have n3 : ¬ q.val ∣ 3 := fun d ↦ ne (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.prop trio.prop).mp d))
  rw [rootLevel,Nat.factorization_ordCompl,Finsupp.erase_ne (fun h ↦ ne (Subtype.ext h)),
    lvl,Nat.factorization_mul (by decide) (Int.natAbs_pos.mpr w.num_pos.ne').ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd n3,zero_add]
  by_cases d : q.val ∣ w.C.num.natAbs
  · have u : ¬q.val ∣ w.C.den := by
      intro h
      have g := Nat.dvd_gcd d h
      rw [w.C.reduced.gcd_eq_one] at g
      exact q.prop.ne_one (Nat.eq_one_of_dvd_one g)
    rw [padicValRat_def,padicValInt,← Nat.factorization_def _ q.prop,
      ← Nat.factorization_def _ q.prop,Nat.factorization_eq_zero_of_not_dvd u,
      Nat.cast_zero,sub_zero] at h
    exact_mod_cast h
  rw [Nat.factorization_eq_zero_of_not_dvd d]; exact Nat.zero_le _

private lemma buds [Cottage] (h : w.Realized) :
    Classic.Bud trio w.rootLevel w.shoot.trFr := by
  obtain ⟨f,d,e⟩ := h
  refine Cottage.raise w.low.1 w.lvl_dvd ⟨w.lvl.factorization trio,?_⟩ f d
    (by rw [funext e]; exact w.good) ?_
  · rw [mul_comm]; exact dvd_of_eq (Nat.ordProj_mul_ordCompl_eq_self _ trio).symm
  filter_upwards [show ∀ᶠ q in cofinite, q ≠ trio by simp] with q ne
  change (uh (cycl trio _) • w.S _).trace = _
  rw [cycl_frob ne.symm,Matrix.trace_smul,smul_eq_mul]

theorem octagon_of [Cottage]
    (h : ∀ r : GRes trio, r.Adequate → ∃ w : Frond r, w.Realized) :
    Octagon where
  bloom p hp r adeq := by
    obtain rfl : p = trio := Subtype.ext hp
    obtain ⟨w,hw⟩ := h r adeq
    refine ⟨_,_,w.bars,w.low.1,w.low.2,w.buds hw,fun q ne ↦
      ⟨?_,?_,?_,fun t ↦ w.expo ne ((w.cost q ne).2 t)⟩⟩
    · exact w.sprop.2.subset (Set.range_subset_iff.mpr fun g ↦
        ⟨_,(w.wet ne g.prop).symm⟩)
    · intro g hg; rw [w.wet ne hg,w.ker]
    · intro u; have := Nat.eq_zero_of_le_zero (w.expo ne ((w.cost q ne).1 u))
      simpa only [Nat.factorization_eq_zero_iff,q.prop,not_true_eq_false,w.low.1.ne',
        or_false,false_or] using this
end Frond
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Facet -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical



namespace Facet
open Gal
open scoped Matrix
abbrev k := ZMod trio
abbrev G := (Mat k)ˣ

def u : G := ⟨!![0,-1; 1,-1], !![-1,1; -1,0], by decide, by decide⟩
def j : G := ⟨!![-1,0; 0,1], !![-1,0; 0,1], by decide, by decide⟩
def z : G := -1
def t := u * j
def b := j * t * u * t

lemma u_cube : u ^ 3 = 1 := by decide
lemma j_sq : j ^ 2 = 1 := by decide
lemma t_four : t ^ 4 = z := by decide

lemma bu : b * u * b⁻¹ = u ^ 2 := by decide
lemma bt : b * t * b⁻¹ = t ^ 3 := by decide

private def combine (a b : List G) := a.flatMap (fun x ↦ b.map (x * ·))
private def A := [1,u,u^2]
private def B := [1,t,t^2,t^3]
private def H := [1,b]
private def U := combine B H
private def T := combine A H
private def J := combine (combine A B) [u^2]

private def row (x : G) (l : List G) := l.map (fun h ↦ h * x * h⁻¹)

private def table := 1 :: z :: (row u U ++ row (z*u) U ++
    row t T ++ row (z*t) T ++ row (t^2) T ++ row j J)

private def tag (g : G) : ℕ :=
  let M := g.val
  ((M 0 0).val * 3 + (M 0 1).val) * 9 + ((M 1 0).val * 3 + (M 1 1).val)

private lemma nodup : (table.map tag).Nodup := by decide +kernel

private lemma table_nodup : table.Nodup := List.Nodup.of_map tag nodup

lemma card : Fintype.card G = 48 := by
  rw [← Nat.card_eq_fintype_card]
  refine (Matrix.card_GL_field (𝔽 := k) 2).trans ?_
  rw [show Fintype.card k = 3 from ZMod.card _, Fin.prod_univ_two]
  decide

private lemma table_univ : table.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup table_nodup,card]
  rfl

lemma tally (f : G → ℂ) (cf : ∀ h g, f (h * g * h⁻¹) = f g) :
    ∑ g, f g = f 1 + f z + 8*f u + 8*f (z*u) + 6*f t + 6*f (z*t) + 6*f (t^2) + 12*f j := by
  have e (x l) : ((row x l).map f).sum = l.length * f x := by
    rw [row,List.map_map,Function.comp_def,
      List.map_congr_left (g := Function.const G (f x)) (fun h _ ↦ cf h x),
      List.map_const,List.sum_replicate,nsmul_eq_mul]
  rw [← table_univ,List.sum_toFinset _ table_nodup,table]
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,e]
  rw [show U.length = 8 from rfl, show T.length = 6 from rfl,show J.length = 12 from rfl]
  push_cast; ring

private def Good (D : Subgroup G) (l : List G) : Prop := ∀ g ∈ l, g ∈ D

private lemma via_univ {α : Type} [DecidableEq α] [Fintype α] (l : List α)
    (h : l.toFinset = Finset.univ) (a : α) : a ∈ l := by
  rw [← List.mem_toFinset, h]; exact Finset.mem_univ a

lemma generated (D : Subgroup G) (hu : u ∈ D) (hj : j ∈ D) (g : G) : g ∈ D := by
  have one := D.one_mem
  have ht : t ∈ D := D.mul_mem hu hj
  have hz : z ∈ D := t_four ▸ D.pow_mem ht _
  have hb : b ∈ D := D.mul_mem (D.mul_mem (D.mul_mem hj ht) hu) ht
  have com {l m} (hl : Good D l) (hm : Good D m) : Good D (combine l m) := by
    simp only [Good,combine,List.mem_flatMap,List.mem_map]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact D.mul_mem (hl x hx) (hm y hy)
  have ha : Good D A := by simp [Good,A,hu,D.pow_mem hu]
  have hc : Good D B := by simp [Good,B,ht,D.pow_mem ht]
  have hh : Good D H := by simp [Good,H,hb]
  have row' {x l} (hx : x ∈ D) (hl : Good D l) : Good D (row x l) := by
    simp only [Good,row,List.mem_map]
    rintro _ ⟨a,h,rfl⟩
    exact D.mul_mem (D.mul_mem (hl a h) hx) (D.inv_mem (hl a h))
  have hg : g ∈ table := via_univ table table_univ g
  simp only [table,List.mem_cons,List.mem_append,or_assoc] at hg
  rcases hg with rfl|rfl|e|e|e|e|e|e
  · exact one
  · exact hz
  · exact row' hu (com hc hh) g e
  · exact row' (D.mul_mem hz hu) (com hc hh) g e
  · exact row' ht (com ha hh) g e
  · exact row' (D.mul_mem hz ht) (com ha hh) g e
  · exact row' (D.pow_mem ht 2) (com ha hh) g e
  · exact row' hj (com (com ha hc) (show Good D [u^2] by simp [Good,D.pow_mem hu])) g e

def Frost (a : G) : Prop := ∀ i : ℕ, i < orderOf a →
  (a^i)^2 = 1 → (a^i).val.det = 1

def v := z*u

lemma order_z : orderOf z = 2 := (orderOf_eq_iff (by decide : 0 < 2)).mpr (by decide)
lemma frost_z : Frost z := by
  simp only [Frost,order_z,Matrix.det_fin_two]
  decide

lemma order_u : orderOf u = 3 := (orderOf_eq_iff (by decide : 0 < 3)).mpr (by decide)
lemma frost_u : Frost u := by
  simp only [Frost,order_u,Matrix.det_fin_two]
  decide

lemma order_t : orderOf t = 8 := (orderOf_eq_iff (by decide : 0 < 8)).mpr (by decide)
lemma frost_t : Frost t := by
  simp only [Frost,order_t,Matrix.det_fin_two]
  decide

lemma order_v : orderOf v = 6 := (orderOf_eq_iff (by decide : 0 < 6)).mpr (by decide)
lemma frost_v : Frost v := by
  simp only [Frost,order_v,Matrix.det_fin_two]
  decide

lemma frost_one : Frost 1 := by simp [Frost]

lemma v_sq : v ^ 2 = u ^ 2 := by decide
lemma v_cube : v ^ 3 = z := by decide
lemma v_four : v ^ 4 = u := by decide
lemma bv : b * v * b⁻¹ = v ^ 5 := by decide
lemma t_five : t ^ 5 = z * t := by decide
lemma bt_two : b * t^2 * b⁻¹ = t ^ 6 := by decide
lemma bt_five : b * t^5 * b⁻¹ = t ^ 7 := by decide
end Facet
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Cubic -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace Facet



variable {M : Type} [Monoid M]

structure Law (U J : M) : Prop where
  cube : U ^ 3 = 1
  sq : J ^ 2 = 1
  eight : (U * J)^8 = 1
  braid : let T := U * J; let S := U * T * U; S * T = T^3 * S

lemma law : Law u j := ⟨u_cube, j_sq, by decide, by decide⟩

private abbrev Box := Fin 3 × Fin 8 × Fin 2

private lemma shorten {x : M} {n : ℕ} (hn : 0 < n) (h : x^n = 1) (m : ℕ) :
    ∃ i : Fin n, x^i.val = x^m :=
  ⟨⟨m % n,Nat.mod_lt _ hn⟩, (show x^(m % n) = x^(m % n+n*(m/n)) by
    rw [pow_add,pow_mul,h,one_pow,mul_one]).trans (by rw [Nat.mod_add_div])⟩

private lemma compact {U J : M} (h : Law U J) :
    ∃ f : (Submonoid.closure {U,J}) → Box, Function.Injective f := by
  let T := U * J
  let S := U * T * U
  have huit : T^8 = 1 := h.eight
  have eu : U^2 * U = 1 := by rw [← pow_succ,h.cube]
  have jj : J * J = 1 := by rw [← pow_two,h.sq]
  have ju2 : J * U^2 = T^7 := by
    have p : J * U^2 * T = 1 := by rw [show T = U * J from rfl,
      ← mul_assoc,mul_assoc J _ U,eu,mul_one,jj]
    rw [← mul_one (J * U^2),← huit,pow_succ' T,← mul_assoc,p,one_mul]
  have id : U^2 * T = J := by unfold T; rw [← mul_assoc,eu,one_mul]
  have ju : U * S = J * U := by unfold S; rw [← mul_assoc,← mul_assoc,← pow_two,id]
  have ss : S^2 = 1 := by
    have a : U * S^2 = U := by
      rw [pow_two,← mul_assoc,ju,mul_assoc,ju,← mul_assoc,jj,one_mul]
    rw [← one_mul (S^2),← eu,mul_assoc,a]
  have st (n : ℕ) : S * T^n = T^(3*n) * S := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,ih,mul_assoc,
        show S * T = T^3 * S from h.braid, Nat.mul_succ,pow_add,mul_assoc]
  let f : Box → M := fun r ↦ U^r.1.val * (T^r.2.1.val * S^r.2.2.val)
  have mem (i n m : ℕ) : U^i * (T^n * S^m) ∈ Set.range f := by
    obtain ⟨a,e⟩ := shorten (by decide) h.cube i
    obtain ⟨b,d⟩ := shorten (by decide) huit n
    obtain ⟨c,w⟩ := shorten (by decide) ss m
    exact ⟨(a,b,c),by rw [← e,← d,← w]⟩
  have contains (x) (hx : x ∈ Submonoid.closure {U,J}) : x ∈ Set.range f := by
    induction hx using Submonoid.closure_induction_left with
    | one => simpa using mem 0 0 0
    | mul_left x hx y _ ih =>
      obtain ⟨⟨i,n,m⟩,rfl⟩ := ih
      change x * (U^i.val * (T^n.val * S^m.val)) ∈ _
      rw [← mul_assoc]
      rcases hx with rfl|(h : x = J)
      · rw [← pow_succ']
        exact mem ..
      rw [h]
      rcases show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega with g|g|g
      · rw [g,pow_zero,mul_one,← id,mul_assoc,← mul_assoc T,← pow_succ']
        exact mem ..
      · rw [g,pow_one,← ju,mul_assoc,← mul_assoc S,st,mul_assoc _ S,← pow_succ']
        simpa only [pow_one] using mem 1 (3*n.val) (m.val+1)
      · rw [g,ju2,← mul_assoc,← pow_add]
        simpa only [pow_zero,one_mul] using mem 0 (7+n.val) m.val
  choose g e using show ∀ x : (Submonoid.closure {U,J}), ∃ r, f r = x.val from
    fun x ↦ contains x x.property
  exact ⟨g, fun a b p ↦ Subtype.ext (by rw [← e,← e,p])⟩

lemma walk {P : G → Prop} (one : P 1) (mul : ∀ x y, P x → P y → P (x*y))
    (U : P u) (J : P j) (g : G) : P g := by
  let D : Submonoid G := { carrier := {x | P x}, one_mem' := one, mul_mem' := mul _ _ }
  have inv {x} (h : x ∈ D) : x⁻¹ ∈ D := by
    have e : x^(orderOf x - 1) = x⁻¹ := by
      apply mul_right_cancel (b := x)
      rw [inv_mul_cancel, ← pow_succ,
        Nat.sub_add_cancel (orderOf_pos x),pow_orderOf_eq_one]
    rw [← e]
    exact D.pow_mem h _
  exact generated { D with inv_mem' := inv } U J g

lemma Law.produce {U J : M} (h : Law U J) : ∃ f : G →* M, f u = U ∧ f j = J := by
  have p : Law (u,U) (j,J) :=
    ⟨Prod.ext law.cube h.cube,Prod.ext law.sq h.sq,
      Prod.ext law.eight h.eight,Prod.ext law.braid h.braid⟩
  let D := Submonoid.closure {(u,U),(j,J)}
  obtain ⟨g,hg⟩ := compact p
  let f : D →* G := (MonoidHom.fst ..).comp D.subtype
  have du : (u,U) ∈ D := Submonoid.subset_closure (by simp)
  have dj : (j,J) ∈ D := Submonoid.subset_closure (by simp)
  have sur : Function.Surjective f :=
    walk (P := (· ∈ MonoidHom.mrange f)) (one_mem _) (fun _ _ ↦ mul_mem)
      ⟨⟨_,du⟩,rfl⟩ ⟨⟨_,dj⟩,rfl⟩
  have : Finite D := Finite.of_injective g hg
  have eq : Nat.card D = Nat.card G := le_antisymm
    ((Nat.card_le_card_of_injective g hg).trans (by
      rw [Nat.card_eq_fintype_card (α := G),card]
      simp [Box]))
    (Nat.card_le_card_of_surjective _ sur)
  have inj : Function.Injective f := (Finite.injective_iff_surjective_of_equiv
    (Finite.card_eq.mp eq).some).mpr sur
  let e := MulEquiv.ofBijective f ⟨inj,sur⟩
  let r := ((MonoidHom.snd ..).comp D.subtype).comp e.symm.toMonoidHom
  have value (x : D) : r (e x) = x.val.2 := by
    change (e.symm (e x)).val.2 = _
    rw [MulEquiv.symm_apply_apply]
  exact ⟨r,value ⟨_,du⟩,value ⟨_,dj⟩⟩

open Gal
open scoped Matrix
open PadicInt

private lemma r_ex : ∃ y : ℤ_[trio], toZMod y = 1 ∧ y^2 = -2 :=
  trio_sqrt (by rw [map_neg,map_ofNat]; decide)

def jaw := r_ex.choose
lemma jaw_sq : jaw^2 = -2 := r_ex.choose_spec.2

private def vu : Mat ℤ_[trio] := !![0,-1; 1,-1]
private def vj : Mat ℤ_[trio] := !![-1,1-jaw; 0,1]

private lemma vt : vu * vj = !![0,-1; -1,-jaw] := by
  rw [vu,vj,Matrix.mul_fin_two]; ring_nf

private lemma vt2 : (vu * vj)^2 = !![1,jaw; jaw,-1] := by
  rw [pow_two,vt,Matrix.mul_fin_two]
  ring_nf; rw [jaw_sq]; ring_nf

private lemma vt3 : (vu * vj)^3 = !![-jaw,1; 1,0] := by
  rw [pow_succ,vt2,vt,Matrix.mul_fin_two]
  ring_nf; rw [jaw_sq]; ring_nf

private lemma vt4 : (vu * vj)^4 = -1 := by
  rw [pow_succ,vt3,vt,Matrix.mul_fin_two,Matrix.one_fin_two]
  simp

private lemma law_lift : Law vu vj where
  cube := by
    rw [pow_succ,pow_two,vu,Matrix.mul_fin_two,Matrix.mul_fin_two,Matrix.one_fin_two]; ring_nf
  sq := by rw [pow_two,vj,Matrix.mul_fin_two,Matrix.one_fin_two]; simp
  eight := by rw [show 8 = 4 + 4 from rfl,pow_add,vt4]; simp
  braid := by
    dsimp only
    rw [vt3,vt,vu]
    simp only [Matrix.mul_fin_two]; ring_nf; rw [jaw_sq]; ring_nf

def satin : G →* Mat ℤ_[trio] := law_lift.produce.choose

lemma satin_u : satin u = !![0,-1; 1,-1] := law_lift.produce.choose_spec.1
lemma satin_j : satin j = !![-1,1-jaw; 0,1] := law_lift.produce.choose_spec.2

private lemma satin_t' : satin t = vu * vj := by rw [t,map_mul,satin_u,satin_j]; rfl

lemma satin_t : satin t = !![0,-1; -1,-jaw] := satin_t'.trans vt
lemma satin_t2 : satin (t^2) = !![1,jaw; jaw,-1] := by rw [map_pow,satin_t',vt2]
lemma satin_z : satin z = -1 := by rw [← t_four,map_pow,satin_t',vt4]

lemma map_small {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b c d) :
    f.mapMatrix !![a,b; c,d] = !![f a,f b; f c,f d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma satin_red (g) : toZMod.mapMatrix (satin g) = g.val := by
  induction g using walk with
  | one => simp
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy,Units.val_mul]
  | U => rw [satin_u,map_small,map_zero,map_neg,map_one]; rfl
  | J =>
    rw [satin_j,map_small,map_neg,map_sub,map_zero,map_one,
      show toZMod jaw = 1 from r_ex.choose_spec.1,sub_self]; rfl

lemma satin_inj : Function.Injective satin := fun x y e ↦
  Units.ext (by rw [← satin_red,e,satin_red])

lemma satin_det (g) : (satin g).det = tee g.val.det := by
  induction g using walk with
  | one => simp
  | mul x y hx hy =>
    rw [map_mul,Matrix.det_mul,hx,hy,Units.val_mul,Matrix.det_mul,map_mul,Int.cast_mul]
  | U =>
    rw [show u.val.det = 1 by rw [Matrix.det_fin_two]; decide,satin_u]
    simp
  | J =>
    rw [show j.val.det = -1 by rw [Matrix.det_fin_two]; decide,satin_j]
    simp
end Facet
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Silk -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace Facet
open North Gal
open scoped Matrix ComplexConjugate

private def plume : ℤ_[trio] →+* ℂ :=
  (beam trio).symm.toRingEquiv.toRingHom.comp (algebraMap ..)

def gem : ℂ := plume jaw

lemma gem_sq : gem^2 = -2 := by rw [gem,← map_pow,jaw_sq,map_neg,map_ofNat]

lemma gem_bar : conj gem = -gem := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (conj gem)^2 = gem^2 by
    rw [← map_pow,gem_sq,map_neg,map_ofNat]) with h|h
  · have e : (Complex.normSq gem : ℂ) = -2 := by
      rw [← Complex.mul_conj,h,← pow_two,gem_sq]
    have : Complex.normSq gem = -2 := Complex.ofReal_injective (by simpa using e)
    linarith [Complex.normSq_nonneg gem]
  exact h

private def coat : (Mat ℂ)ˣ := ⟨!![2,gem-1; 0,1], !![1/2,(1-gem)/2; 0,1],
  by rw [Matrix.mul_fin_two,Matrix.one_fin_two]; ring_nf,
  by rw [Matrix.mul_fin_two,Matrix.one_fin_two]; ring_nf⟩

def silk : G →* Mat ℂ where
  toFun g := coat.val * plume.mapMatrix (satin g) * coat⁻¹.val
  map_one' := by simp
  map_mul' x y := by rw [map_mul,map_mul]; simp [mul_assoc]

private lemma silk_eq (g) :
    silk g = coat.val * plume.mapMatrix (satin g) * coat⁻¹.val := rfl

lemma silk_det (g) : (silk g).det = ω g.val.det := by
  rw [silk_eq,Matrix.det_units_conj,← RingHom.map_det,satin_det,map_intCast,ω_apply]

def θ (g) := (silk g).trace

private lemma read_satin (g) : θ g = plume (satin g).trace := by
  rw [θ,silk_eq,Matrix.trace_units_conj,map_mat_trace]

lemma satin_agrees (g) : beam trio (θ g) = algebraMap _ _ (satin g).trace := by
  rw [read_satin]
  exact (beam trio).apply_symm_apply _

lemma silk_inj : Function.Injective silk := by
  have inj : Function.Injective plume :=
    (beam trio).symm.injective.comp (show Function.Injective (algebraMap ℤ_[trio] (QL trio)) from by
      rw [IsScalarTower.algebraMap_eq _ ℚ_[trio] _]
      exact (algebraMap ℚ_[trio] (QL trio)).injective.comp Subtype.val_injective)
  intro x y e
  rw [silk_eq,silk_eq,Units.mul_left_inj,Units.mul_right_inj] at e
  exact satin_inj (Matrix.ext (fun i j ↦ inj (congrArg (fun a : Mat ℂ ↦ a i j) e)))

private lemma silk_u :
    silk u = !![(gem-1)/2,-(1/2); 1/2,(-gem-1)/2] := by
  rw [silk_eq,satin_u,map_small,map_zero,map_neg,map_one]
  unfold coat
  rw [Units.inv_mk]
  dsimp only
  rw [Matrix.mul_fin_two,Matrix.mul_fin_two]
  ring_nf; rw [gem_sq]; ring_nf

private lemma silk_j : silk j = !![-1,0; 0,1] := by
  rw [silk_eq,satin_j,map_small,map_zero,map_neg,map_sub,map_one,
    show plume jaw = gem from rfl]
  unfold coat
  rw [Units.inv_mk]
  dsimp only
  rw [Matrix.mul_fin_two,Matrix.mul_fin_two]; ring_nf

lemma silk_unitary (g) : silk g * (silk g)ᴴ = 1 := by
  have star (a b c d : ℂ) :
      (!![a,b; c,d])ᴴ = !![conj a,conj c; conj b,conj d] := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
  induction g using walk with
  | one => simp
  | mul x y hx hy =>
    rw [map_mul,Matrix.conjTranspose_mul,← mul_assoc,mul_assoc (silk x),hy,mul_one,hx]
  | U =>
    rw [silk_u,star]
    simp only [map_sub,map_neg,map_div₀,map_ofNat,map_one,gem_bar]
    rw [Matrix.mul_fin_two,Matrix.one_fin_two]
    ring_nf; rw [gem_sq]; ring_nf
  | J =>
    rw [silk_j,star,Matrix.mul_fin_two,Matrix.one_fin_two]
    simp

lemma θ_one : θ 1 = 2 := by simp [θ]
lemma θ_z (g) : θ (z*g) = -θ g := by
  rw [read_satin,map_mul,satin_z,neg_one_mul,Matrix.trace_neg,map_neg,read_satin]
lemma θ_u : θ u = -1 := by simp [read_satin,satin_u,Matrix.trace_fin_two]
lemma θ_t : θ t = -gem := by simp [read_satin,satin_t,Matrix.trace_fin_two,gem]
lemma θ_t2 : θ (t^2) = 0 := by simp [read_satin,satin_t2,Matrix.trace_fin_two]
lemma θ_j : θ j = 0 := by simp [θ,silk_j,Matrix.trace_fin_two]

lemma θ_class (h g) : θ (h * g * h⁻¹) = θ g := by
  rw [θ,map_mul,Matrix.trace_mul_comm,← map_mul,inv_mul_cancel_left]
  rfl
end Facet
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Brooch -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace Facet
open scoped ComplexConjugate

section
variable {G : Type} [Group G] [Fintype G] (a : G)

abbrev song := Cant (Subgroup.zpowers a)

def Chant (ν : song a) (g : G) : ℂ :=
  (∑ y, ν.pulse glow (y⁻¹*g*y)) / (orderOf a : ℂ)

private def fog (g x : G) : ℂ := ∑ y : G, if y⁻¹*g*y = x then 1 else 0

private lemma turn (g : G) ( h x) : fog g (h*x*h⁻¹) = fog g x := by
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun y ↦ ?_)
  rw [Equiv.coe_mulRight]
  congr 1
  have : y⁻¹*g*y = h*x*h⁻¹ ↔ (y*h)⁻¹*g*(y*h) = x := by
    rw [eq_mul_inv_iff_mul_eq,← inv_mul_eq_iff_eq_mul]
    group
  exact propext this

private lemma read (g) (f : G → ℂ) :
    ∑ y, f (y⁻¹*g*y) = ∑ x, f x * fog g x := by
  simp_rw [fog,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

lemma shortPow {x} (hx : x ∈ Subgroup.zpowers a) :
    ∃ i < orderOf a, a^i = x := by
  obtain ⟨n,rfl⟩ := hx
  have p : 0 < (orderOf a : ℤ) := by exact_mod_cast orderOf_pos a
  have lt := Int.emod_lt_of_pos n p
  exact ⟨(n % (orderOf a : ℤ)).toNat,by omega,by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne'), zpow_mod_orderOf]⟩

private lemma tally_chant (ν : song a) (g) :
    Chant a ν g =
      (∑ i ∈ Finset.range (orderOf a), glow (ν.val (a^i)) * fog g (a^i)) / orderOf a := by
  rw [Chant,read]
  refine congrArg (· / (orderOf a : ℂ)) ?_
  simp_rw [Cant.pulse,ite_mul,zero_mul,← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ ↦ a^i)
  · exact fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subgroup.npow_mem_zpowers ..⟩
  · exact fun _ hi _ hj ↦ pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro x hx; obtain ⟨i,hi,e⟩ := shortPow a (Finset.mem_filter.mp hx).2
    exact ⟨i,Finset.mem_range.mpr hi,e⟩
  · exact fun _ _ ↦ rfl

private lemma bar_fog (g x : G) : conj (fog g x) = fog g x := by simp [fog]

end

private lemma theta (g) :
    θ g = (2*(fog g 1-fog g z) - 8*(fog g u-fog g v) -
      6*gem*(fog g t-fog g (z*t))) / 48 := by
  have lhs : ∑ y, θ (y⁻¹*g*y) = 48 * θ g := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ θ g) (fun y _ ↦ by simpa using θ_class y⁻¹ g),
      Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
    norm_num
  rw [read,tally _ (fun h x ↦ by rw [θ_class,turn]),
    show θ z = -θ 1 by simpa using θ_z 1,θ_one,θ_z,θ_z,θ_u,θ_t,θ_t2,θ_j] at lhs
  rw [v]
  linear_combination -lhs / 48

private lemma duo (g) :
    θ g + conj (θ g) =
      (4*(fog g 1-fog g z) - 16*(fog g u-fog g v))/48 := by
  rw [theta]
  simp only [map_div₀,map_sub,map_mul,bar_fog,map_ofNat,gem_bar]
  ring

theorem chant_pair (g : G) :
    Chant 1 0 g - Chant z 0 g - 2*(Chant u 0 g - Chant v 0 g) =
      2*(θ g + conj (θ g)) := by
  rw [duo,tally_chant,tally_chant,tally_chant,tally_chant,
    orderOf_one,order_z,order_u,order_v]
  simp only [Cant.zero_val,glow_zero,one_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add]
  norm_num only [pow_zero,pow_one]
  rw [v_sq,v_cube,v_four,← bv,← bu,turn,turn]
  ring

private lemma spin_chant {a : G} (p : Phase) (h : addOrderOf p = orderOf a) :
    ∃ ν : song a, ∀ g, Chant a ν g =
      (∑ i ∈ Finset.range (orderOf a), glow p ^ i * fog g (a^i)) / orderOf a := by
  obtain ⟨ν,_,e⟩ := Cant.spin a p h
  have w (i : ℕ) : glow (ν.val (a^i)) = glow p ^ i := by
    rw [← zpow_natCast,e,natCast_zsmul,glow_nsmul]
  exact ⟨ν,fun g ↦ by simp_rw [tally_chant,w]⟩

private lemma hex_chant :
    ∃ ν : song v, ∀ g, Chant v ν g =
      (fog g 1-fog g z-fog g u+fog g v)/6 := by
  obtain ⟨ν,e⟩ := spin_chant (a := v) (twine 6) (by rw [order_v,twine_order (by decide)])
  refine ⟨ν,fun g ↦ ?_⟩
  let x := glow (twine 6)
  have r : IsPrimitiveRoot x 6 := twine_root (by decide)
  have a : x^3 = -1 := (r.pow (by decide) (show 6 = 3*2 from rfl)).eq_neg_one_of_two_right
  have b : x^2-x = -1 := by
    have n : x+1 ≠ 0 := by
      intro o
      exact (by decide : ¬ (6:ℕ) ∣ 2) (r.dvd_of_pow_eq_one 2 (by
        rw [eq_neg_of_add_eq_zero_left o]; norm_num))
    apply mul_left_cancel₀ n
    linear_combination a
  rw [e, order_v]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  norm_num only [pow_zero,pow_one]
  rw [v_sq,v_cube,v_four,← bv,← bu,turn,turn,
    show x^5 = -x^2 by linear_combination x^2*a,
    show x^4 = -x by linear_combination x*a,a]
  linear_combination (fog g u-fog g v)*b/6

private lemma oct_root :
    ∃ p, addOrderOf p = 8 ∧ glow p ^ 4 = -1 ∧ glow p + glow p ^ 3 = gem := by
  let x := glow (twine 8)
  have a : x^4 = -1 := by
    have r : IsPrimitiveRoot x 8 := twine_root (by decide)
    exact (r.pow (by decide) (show 8 = 4*2 from rfl)).eq_neg_one_of_two_right
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (x+x^3)^2 = gem^2 by
    rw [gem_sq]; linear_combination (x^2+2)*a) with e|e
  · exact ⟨twine 8,twine_order (by decide),a,e⟩
  exact ⟨-twine 8,by rw [addOrderOf_neg,twine_order (by decide)], by
    rw [glow_neg,← map_pow,a,map_neg,map_one], by
    rw [glow_neg,← map_pow,← map_add,e,map_neg,gem_bar,neg_neg]⟩

private lemma oct_chant :
    ∃ ν : song t, ∀ g, Chant t ν g =
      (fog g 1-fog g z + gem*(fog g t-fog g (z*t)))/8 := by
  obtain ⟨p,h,a,r⟩ := oct_root
  obtain ⟨ν,e⟩ := spin_chant (a := t) p (by rw [order_t,h])
  refine ⟨ν,fun g ↦ ?_⟩
  rw [e, order_t]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  norm_num only [pow_zero,pow_one]
  let x := glow p
  rw [t_four,← bt,← bt_two,← bt_five,turn,turn,turn,t_five,
    show x^5 = -x by linear_combination x*a,
    show x^6 = -x^2 by linear_combination x^2*a,
    show x^7 = -x^3 by linear_combination x^3*a,a,← r]
  ring

theorem chant_main :
    ∃ (ν : song v) (μ : song t), ∀ g, Chant v ν g - Chant t μ g = θ g := by
  obtain ⟨ν,h⟩ := hex_chant
  obtain ⟨μ,e⟩ := oct_chant
  exact ⟨ν,μ,fun g ↦ by rw [h,e,theta]; ring⟩
end Facet
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

