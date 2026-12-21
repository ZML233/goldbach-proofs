import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part16
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part18
import Conjectures.Bsd.LfunctionRational.Part19
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Scores -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North


variable {p q : Primes} {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]

theorem over_tuned (c : G q → ℤ_[p]) (x : Tide p X) :
    x ∈ Wave.overSub (QL p) (tuned X c) ↔ x ∈ tuned _ (fun g => (algebraMap ℤ_[p] (QL p)) (c g)) := by
  simp_rw [Wave.mem_over,mem_tuned]
  rw [forall_comm]
  refine forall_congr' fun g => ?_
  rw [Wave.ink_smul]
  simp [bite,DFunLike.ext_iff]


namespace Harp

variable (A : Harp)


structure Live (p : Primes) (X : Type) [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X] : Prop where
  away : p ∉ A.slots
  pure' : A.Pure ℤ_[p] X
  spills : Spills (A.space ℤ_[p] X)
  torsion : ∀ x ∈ A.space ℤ_[p] X, Floats p x
  split : SplitDeck A.kernel (A.deck ℤ_[p] X)

abbrev StringsAll := ∀ q : A.slots, Strings q


abbrev score (X : Type) [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    (S : A.StringsAll) (t : A.slots → ℤ_[p]) :=
  A.chordSpace X fun q => (S q).paint (QL p) (t q)


def Heard (S : A.StringsAll) (t : A.slots → ℤ_[p]) : Prop :=
  ∀ q, (S q).Realized ((algebraMap ℤ_[p] (QL p)) (t q))

variable {A}
variable {S : A.StringsAll} {t u : A.slots → ℤ_[p]}

theorem Live.unit (h : A.Live p X) (q : A.slots) : IsUnit (q.val.val : ℤ_[p]) :=
  padic_isUnit_prime (ne_of_mem_of_not_mem q.prop h.away).symm


theorem Live.carries [AdSmooth X] (h : A.Live p X) (ht : A.Heard S t) :
    Spills (A.score X S t) := by
  have inj : Function.Injective ((algebraMap ℤ_[p] (QL p))) := by
    rw [IsScalarTower.algebraMap_eq _ ℚ_[p]]
    exact (algebraMap ℚ_[p] (QL p)).injective.comp Subtype.val_injective
  simpa only [Spills,Nat.cast_smul_eq_nsmul] using A.chord_divides h.pure' h.split h.unit
    (fun q => (ht q).echo_descend inj)
    p.val (fun _ hx => h.spills.by_nonzero (NeZero.ne _) hx)

theorem score_congr (S : A.StringsAll) (con : ∀ q, (p.val : ℤ_[p]) ∣ t q - u q)
    {x : X} (z : p.val • x = 0) :
    x ∈ A.score X S t ↔ x ∈ A.score X S u := by
  by_cases m : x ∈ A.space ℤ_[p] X
  · let y : A.space ℤ_[p] X := ⟨x,m⟩
    rw [A.mem_chord_iff (x := y),A.mem_chord_iff (x := y)]
    exact forall_congr' fun q => (S q).choir_congr _ (con q)
      (by rw [Nat.cast_smul_eq_nsmul]; exact Subtype.ext z)
  · rw [mem_chord,mem_chord]
    simp [m]



theorem Live.modulates [AdSmooth X] (h : A.Live p X)
    (ht : A.Heard S t) (hu : A.Heard S u) (con : ∀ q, (p.val : ℤ_[p]) ∣ t q - u q)
    (z : End ℤ_[p] X)
    (comm : ∀ (g : GA) x, z (g • x) = g • z x)
    (cubic : ∀ x ∈ A.score X S t, z (z (z x)) = p.val • z x)
    (quad : ∀ x ∈ A.score X S u, z (z x) = p.val • x) :
    ∀ x ∈ A.score X S t, z (z x) = p.val • x := by
  simp_rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at cubic quad ⊢
  have nz : (p.val : ℤ_[p]) ≠ 0 := NeZero.ne _
  exact modulate (fun x hx => by
      obtain ⟨n,e⟩ := h.torsion x (A.chord_le _ hx)
      exact ⟨n,by rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul,e]⟩)
    (fun _ => (h.carries ht).by_nonzero nz)
    (fun _ => (h.carries hu).by_nonzero nz)
    (fun _ => A.chord_map _ comm)
    (fun _ => A.chord_map _ comm)
    (fun _ e => score_congr S con (by rwa [Nat.cast_smul_eq_nsmul] at e))
    cubic quad




structure Plays (A : Harp) (S : A.StringsAll) (B : Submodule (QL p) (Tide p X))
    (r : A.slots → (QL p)) : Prop where
  overW : B ≤ Wave.overSub (QL p) (A.space ℤ_[p] X)
  principal (q : A.slots) : Principal q B
  accord (q : A.slots) : (S q).Accord (principal q).rep (r q)

namespace Plays

variable {B : Submodule (QL p) (Tide p X)} {r : A.slots → (QL p)}

theorem score_iff (b : A.Plays S B r) {x : B} :
    x.val ∈ Wave.overSub (QL p) (A.score X S t) ↔
      ∀ q, x ∈ choir (b.principal q).rep ((S q).paint (QL p) ((algebraMap ℤ_[p] (QL p)) (t q))) := by
  simp_rw [Wave.mem_over,score,mem_chord, and_iff_right (Wave.mem_over.mp (b.overW x.prop) _)]
  rw [forall_comm]
  refine forall_congr' fun q => ?_
  rw [← Wave.mem_over,over_tuned]
  simp_rw [Strings.map_paint]
  exact (b.principal q).tuned_iff x


theorem read_score (b : A.Plays S B r) (ht : A.Heard S t)
    {x : Tide p X} (hx : x ∈ B) (nx : x ≠ 0) (w : x ∈ Wave.overSub (QL p) (A.score X S t)) (q) :
    r q = (algebraMap ℤ_[p] (QL p)) (t q) :=
  (b.accord q).point_of_choir (ht q)
    (x := ⟨x,hx⟩) (fun e => nx (congrArg Subtype.val e))
    (b.score_iff.mp w q)


theorem detects (b : A.Plays S B r) (h : A.Live p X)
    (q : A.slots) (x : B) (f : Flat (b.principal q).rep x) : x = 0 := by
  apply Subtype.ext; apply Wave.ext; intro z
  have mem := Wave.mem_over.mp (b.overW x.prop) z
  have ff := ((b.principal q).flat x).mp f
  have e := h.pure' q ⟨_,mem⟩ (((A.stage _ _ q).flat _).mpr (fun k hk =>
    DFunLike.congr_fun (ff k hk) z))
  exact congrArg Subtype.val e

theorem realizes (b : A.Plays S B r) (h : A.Live p X)
    {x : Tide p X} (hx : x ∈ B) (nx : x ≠ 0) (q) :
    (S q).Realized (r q) :=
  (b.accord q).realized (x := ⟨x,hx⟩)
    (fun f => nx (congrArg Subtype.val (b.detects h _ _ f)))


theorem sounds (b : A.Plays S B r) (h : A.Live p X) (e : ∀ q, r q = (algebraMap ℤ_[p] (QL p)) (t q))
    {x : Tide p X} (hx : x ∈ B) (nx : x ≠ 0) :
    ∃ y ∈ B, y ≠ 0 ∧ y ∈ Wave.overSub (QL p) (A.score X S t) := by
  have : Nontrivial B := ⟨⟨x,hx⟩,0,fun w => nx (congrArg Subtype.val w)⟩
  obtain ⟨y,ne,w⟩ := Strings.joint_paints b.accord
    (fun i j d => Principal.pair _ _ (fun h => d (Subtype.ext h))) (b.detects h)
  exact ⟨y.val,y.prop,fun k => ne (Subtype.ext k),b.score_iff.mpr (fun q => by rw [← e]; exact w q)⟩

end Plays

end Harp
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Tempest -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber Gal


namespace Harp

variable {p : Primes} (b : Bay p)
variable (A : Harp)

private theorem normalizes : A.openL.Normalizes A.L := by
  intro q
  unfold openL
  split
  next h =>
    rw [A.principal _ h,@Subgroup.normalizer_eq_top _ _ _ (pool_normal _)]
  next => exact Subgroup.le_normalizer

theorem split [Current] [Cofree] (d : p ∉ A.slots) (h : Calm p A.L) :
    SplitDeck A.kernel (A.deck ℤ_[p] b.H) := by
  have laws := Cofree.laws
    (p.prop.odd_of_ne_two (Nat.ne_of_gt b.anchor.three_le)) b.flow.diagnostic
  have k := A.calm_openL h d
  obtain ⟨_,_,g,r⟩ := k.good.reps h.good
  obtain ⟨f,mem,e⟩ := laws.reynolds ⟨k.good,k.central,k.neat⟩ ⟨h.good,h.central,h.neat⟩
    A.le_openL A.normalizes r
  refine splitDeck_of_reynolds (b.flow.spills h).injective
    (A.deck_kernel _ _) (fun i => ⟨g i,r.mem i⟩) (fun j => ?_)
    (f.restrict (fun x _ => mem x)) (fun x => ?_)
  · obtain ⟨π,hπ⟩ := r.exists_equiv (r.left j.prop)
    refine ⟨π.symm,fun i => ?_⟩
    change (g (π.symm i))⁻¹ * (j.val * g i) ∈ A.L.ka
    simpa only [π.apply_symm_apply] using hπ (π.symm i)
  · apply Subtype.ext
    simp only [Submodule.coe_sum, val_deck, InvMemClass.coe_inv, map_inv]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (e _ x.prop)
    congr 1
    change f (((A.deck ℤ_[p] b.H) ⟨g i, r.mem i⟩⁻¹) x : b.H) = _
    rw [val_deck, InvMemClass.coe_inv, map_inv]

theorem live [Sea] [Current] [Cofree]
    (d : p ∉ A.slots) (h : Calm p A.L)
    (ns : ∀ q ∈ A.slots, ¬ b.anchor.bar.ScalarI q) :
    A.Live p b.H := by
  refine ⟨d,A.pure_of (fun q x hx => ?_),b.flow.spills h,
    fun y _ => b.flow.floats y,A.split b d h⟩
  have away := ne_of_mem_of_not_mem q.prop d
  have k := calm_evenPool h away
  refine (b.post_pier k.good).vanish (b.flow.spills k) (fun V occ => ns _ q.prop ?_) hx
  obtain ⟨y,hy,n,e⟩ := Bay.hears_iff.mp occ
  have s : Stable q (evenPool q) y := by simpa using hy q
  obtain ⟨C,hC⟩ := extract n e (stableSpace _ _ q (evenPool q)) s
    (fun g _ m => Stable.smul m g)
  exact C.scalar (snow b away)
    (fun v => Stable.mono (hC v).1 (fun _ => det_one_evenPool))


variable {b}


abbrev stageSea (V : b.packets) : Submodule (QL p) b.sea :=
  A.space (QL p) b.sea ⊓ b.deck V

theorem concert [Inertia] (d : p ∉ A.slots)
    {S : A.StringsAll} (keys : ∀ q, Keyed p b.H (S q)) (V : b.packets) :
    A.Plays S (A.stageSea V) (fun q => inertiaTone V q) where
  overW _ hx := Bay.pier_over.mpr hx.1
  principal q := ⟨fun _ hx => (A.stage _ _ q).poolFix hx.1,
    fun k _ hx => ⟨(A.stage _ _ q).here k hx.1,Bay.Eigen.ga hx.2 _⟩⟩
  accord q := by
    have away := ne_of_mem_of_not_mem q.prop d
    obtain ⟨_,r,t⟩ := tone_root V away
    exact (keys q).accord _ r t (fun _ hx => tone_trace away hx.2)

theorem post_score (h : A.L.Good) (S : A.StringsAll) (t : A.slots → ℤ_[p]) :
    b.Post (A.score b.H S t) :=
  ⟨⟨_,h,A.chord_le _⟩,fun g _ => A.chord_map _ (b.tr_ga g)⟩


variable {A}

private theorem cubic [Current] {D : Submodule ℤ_[p] b.H}
    (post : b.Post D) (sp : Spills D) (k : GQ)
    (test : ∀ W : b.packets, W.tr k ^ 3 = p.val * W.tr k) :
    ∀ x ∈ D, b.tr k (b.tr k (b.tr k x)) = p.val • b.tr k x := by
  refine fun x hx => post.detect sp
    (fun x => b.tr k (b.tr k (b.tr k x)) = p.val • b.tr k x)
    (by simp) (fun x y u v => by rw [map_add,map_add,map_add,u,v,smul_add])
    (fun W y _ _ e => ?_) hx
  have h : b.lap k (b.lap k (b.lap k y)) = p.val • b.lap k y := by
    rw [e,map_smul,e,smul_smul,map_smul,e,smul_smul,mul_assoc,← pow_three, test, mul_smul,
      Nat.cast_smul_eq_nsmul]
  exact DFunLike.congr_fun h 1


private theorem quadratic [Current] {D : Submodule ℤ_[p] b.H}
    (post : b.Post D) (sp : Spills D) (k : GQ) :
    (∀ x ∈ D, b.tr k (b.tr k x) = p.val • x) ↔
      ∀ W, b.Occurs D W → W.tr k ^ 2 = p.val := by
  constructor
  · rintro h W ⟨y,hy,n,e⟩
    have t : b.lap k (b.lap k y) = p.val • y :=
      Wave.ext fun z => h _ (hy z)
    rw [e,map_smul,e,smul_smul,← pow_two] at t
    apply smul_left_injective _ n
    dsimp only
    rwa [Nat.cast_smul_eq_nsmul]
  · refine fun test x hx => post.detect sp
      (fun x => b.tr k (b.tr k x) = p.val • x)
      (by simp) (fun x y u v => by rw [map_add,map_add,u,v,smul_add])
      (fun W y hy n e => ?_) hx
    have h : b.lap k (b.lap k y) = p.val • y := by
      rw [e,map_smul,e,smul_smul,← pow_two,test W ⟨y,hy,n,e⟩,Nat.cast_smul_eq_nsmul]
    exact DFunLike.congr_fun h 1



theorem echoes [Current] (h : A.Live p b.H) (good : A.L.Good)
    {S : A.StringsAll} {t u : A.slots → ℤ_[p]} (ht : A.Heard S t) (hu : A.Heard S u)
    (con : ∀ q, (p.val : ℤ_[p]) ∣ t q - u q)
    (k : GQ) (test : ∀ W : b.packets, W.tr k = 0 ∨ W.tr k ^ 2 = p.val)
    {V : b.packets} (o : b.Occurs (A.score b.H S t) V) (zero : V.tr k = 0) :
    ∃ W, b.Occurs (A.score b.H S u) W ∧ W.tr k = 0 := by
  by_contra! ex
  have cub := cubic (A.post_score good S t) (h.carries ht) k fun W => by
    rcases test W with e|e
    · simp [e]
    · rw [← e]
      exact pow_succ _ 2
  have quad := (quadratic (A.post_score good S u) (h.carries hu) k).mpr
    fun W w => (test W).resolve_left (ex W w)
  have back := (quadratic (A.post_score good S t) (h.carries ht) k).mp
    (h.modulates ht hu con _ (b.tr_ga k) cub quad) _ o
  rw [zero,zero_pow (by decide)] at back
  exact (NeZero.ne _) back.symm

private theorem pair {q : Primes} (S : Strings q)
    (hp : p.val = 3) {x y : QL p} (i : IsInk x) (r : S.Realized x)
    (change : x = y ∨ (x = -1 ∧ y = 2)) :
    ∃ t u : ℤ_[p], x = ink p t ∧ y = ink p u ∧ S.Realized (ink p u) ∧
      (p.val : ℤ_[p]) ∣ t - u := by
  rcases change with rfl | ⟨rfl,rfl⟩
  · obtain ⟨t,rfl⟩ := i
    exact ⟨t,t,rfl,rfl,r,by simp⟩
  · refine ⟨-1,2,by simp,by rw [map_ofNat],?_,?_⟩
    · rw [map_ofNat]
      exact S.realized_two
    · have g := congrArg (Nat.cast (R := ℤ_[p])) hp
      rw [g,Nat.cast_ofNat]
      exact ⟨-1, by ring⟩

variable (A)


theorem move [Sea] [Current] [Cofree] [Inertia]
    {f : Primes → QL p} {k : GQ} {V : b.packets}
    (h : Typhoon A.slots A.L f k V) (o : b.Hears A.L V) :
    ∃ W, b.Hears A.L W ∧ After A.slots f k W := by
  have d : p ∉ A.slots := fun m => h.away p m rfl
  have live := A.live b d h.calm h.nonscalar
  choose S keys using fun q : A.slots => keyed b (h.away _ q.prop)
  have plays := A.concert d keys V
  obtain ⟨x,hx,n,e⟩ := Bay.hears_iff.mp o
  have m : x ∈ A.stageSea V := ⟨hx,e⟩
  have r := plays.realizes live m n
  choose t u et eu hu con using fun q : A.slots =>
    pair (S q) h.three (h.ink _ q.prop) (r q) (h.change _ q.prop)
  obtain ⟨z,hz,nz,score⟩ := plays.sounds live et m n
  have ht : A.Heard S t := fun q => (et q) ▸ (r q)
  obtain ⟨W,⟨y,hy,ny,a⟩,zero⟩ := echoes live h.calm.good ht hu con k
    (fun W => by
      rw [congrArg (Nat.cast (R := QL p)) h.three,Nat.cast_ofNat]
      exact h.test W) ⟨z,score,nz,hz.2⟩ h.zero
  have l := Wave.over_mono (A.chord_le _) hy
  refine ⟨W,⟨y,l,ny,a⟩,fun q hq => ?_,zero⟩
  rw [show f q = _ from eu ⟨q,hq⟩]
  exact (A.concert d keys W).read_score hu ⟨Bay.pier_over.mp l,a⟩ ny hy ⟨q,hq⟩

end Harp


theorem typhoonLaw [Sea] [Current] [Cofree] [Inertia] : TyphoonLaw where
  crosswind := crosswind
  typhoon t h := Harp.move ⟨_,_,t.pool⟩ t h

end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Flint -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] {E D : WeierstrassCurve F}

scoped instance [E.IsShortNF] (f : F →+* K) : (E.map f).IsShortNF :=
  ⟨by simp, by simp, by simp⟩

scoped instance [E.IsCharNeTwoNF] (f : F →+* K) : (E.map f).IsCharNeTwoNF :=
  ⟨by simp, by simp⟩

theorem short_ext [E.IsShortNF] [D.IsShortNF] (ha : E.a₄ = D.a₄) (hb : E.a₆ = D.a₆) :
    E = D := by
  ext <;> simp [ha, hb]

def short (a b : F) : WeierstrassCurve F := ⟨0,0,0,a,b⟩

instance (a b : F) : (short a b).IsShortNF := ⟨rfl,rfl,rfl⟩

@[simp] theorem short_a (a b : F) : (short a b).a₄ = a := rfl
@[simp] theorem short_b (a b : F) : (short a b).a₆ = b := rfl

theorem edisc (E : WeierstrassCurve F) [E.IsElliptic] : E.Δ ≠ 0 :=
  E.Δ'.ne_zero

theorem short_nd (E : WeierstrassCurve F) [E.IsShortNF] [E.IsElliptic] :
    4 * E.a₄ ^ 3 + 27 * E.a₆ ^ 2 ≠ 0 :=
  right_ne_zero_of_mul (E.Δ_of_isShortNF ▸ edisc E)

theorem jmul (E : WeierstrassCurve F) [E.IsElliptic] : E.j * E.Δ = E.c₄ ^ 3 := by
  rw [j, Units.val_inv_eq_inv_val, coe_Δ']
  field_simp [edisc E]

theorem short_j (E : WeierstrassCurve F) [E.IsShortNF] [E.IsElliptic] :
    E.j * (4 * E.a₄ ^ 3 + 27 * E.a₆ ^ 2) = 6912 * E.a₄ ^ 3 :=
  (eq_div_iff (short_nd E)).mp E.j_of_isShortNF

theorem short_ja [CharZero F] [E.IsShortNF] [E.IsElliptic] :
    E.j = 0 ↔ E.a₄ = 0 := by
  constructor <;> intro h <;> (first | focus (rename_i _ri0 _ri1 _ri2 _ri3; exact (Classical.byContradiction fun deny ↦ have _d0 := Wind.neMul; let _d1 := Kron.interpret 3 (Kron.push F E.a₄ (Kron.push F E.j (Kron.push F E.a₆ (Kron.fallback F)))); have _d2 := _d1.add; have _d3 := _d1.mul; have _d4 := Kron.interpret_atom 3 (Kron.push F E.a₄ (Kron.push F E.j (Kron.push F E.a₆ (Kron.fallback F)))); have _d5 := _d4 0 (Eq.refl true); have _d6 := _d1.num; have _d7 := _d6 6912; have _d8 := Kron.Model.pow _d1; have _d9 := _d8 E.a₄ (Kron.atom 0); have _d10 := _d4 1 (Eq.refl true); have _d11 := _d6 4; have _d12 := _d9 Kron.Bin.one.plus _d5; have _d13 := _d6 27; have _d14 := _d8 E.a₆ (Kron.atom 2) Kron.Bin.one.twice (_d4 2 (Eq.refl true)); have _d15 := _d1.neg; Wind.boom (OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (-OfNat.ofNat 27 * E.a₆ ^ 2 + -OfNat.ofNat 4 * E.a₄ ^ 3) * E.j) (E.a₄ * (OfNat.ofNat 6912 * E.a₄ ^ 2)) (Wind.eqSum (OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) ((-OfNat.ofNat 27 * E.a₆ ^ 2 + -OfNat.ofNat 4 * E.a₄ ^ 3) * E.j) (Wind.eqScale (OfNat.ofNat 1) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Wind.eqDifference (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (short_j E))) (Wind.eqScale (-OfNat.ofNat 27 * E.a₆ ^ 2 + -OfNat.ofNat 4 * E.a₄ ^ 3) E.j h)) (_d0 E.a₄ (OfNat.ofNat 6912 * E.a₄ ^ 2) deny (_d0 (OfNat.ofNat 6912) (E.a₄ ^ 2) (Wind.neNat 6911) (Wind.nePow E.a₄ 2 deny))) (Kron.Model.finish _d1 (E.a₄ * (OfNat.ofNat 6912 * E.a₄ ^ 2) + (OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (-OfNat.ofNat 27 * E.a₆ ^ 2 + -OfNat.ofNat 4 * E.a₄ ^ 3) * E.j)) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.atom 1)))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d2 (E.a₄ * (OfNat.ofNat 6912 * E.a₄ ^ 2)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice))) (OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (-OfNat.ofNat 27 * E.a₆ ^ 2 + -OfNat.ofNat 4 * E.a₄ ^ 3) * E.j) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.atom 1))) (_d3 E.a₄ (Kron.atom 0) (OfNat.ofNat 6912 * E.a₄ ^ 2) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) _d5 (_d3 (OfNat.ofNat 6912) (Kron.basic.num 6912) (E.a₄ ^ 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) _d7 (_d9 Kron.Bin.one.twice _d5))) (_d2 (OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) ((-OfNat.ofNat 27 * E.a₆ ^ 2 + -OfNat.ofNat 4 * E.a₄ ^ 3) * E.j) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.atom 1)) (_d3 (OfNat.ofNat 1) (Kron.basic.num 1) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.diff (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.Model.one _d1) (Kron.Model.sub _d1 (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (_d3 E.j (Kron.atom 1) (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))) _d10 (_d2 (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (_d3 (OfNat.ofNat 4) (Kron.basic.num 4) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) _d11 _d12) (_d3 (OfNat.ofNat 27) (Kron.basic.num 27) (E.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) _d13 _d14))) (_d3 (OfNat.ofNat 6912) (Kron.basic.num 6912) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) _d7 _d12))) (_d3 (-OfNat.ofNat 27 * E.a₆ ^ 2 + -OfNat.ofNat 4 * E.a₄ ^ 3) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) E.j (Kron.atom 1) (_d2 (-OfNat.ofNat 27 * E.a₆ ^ 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (-OfNat.ofNat 4 * E.a₄ ^ 3) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (_d3 (-OfNat.ofNat 27) (Kron.basic.neg (Kron.basic.num 27)) (E.a₆ ^ 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (_d15 (OfNat.ofNat 27) (Kron.basic.num 27) _d13) _d14) (_d3 (-OfNat.ofNat 4) (Kron.basic.neg (Kron.basic.num 4)) (E.a₄ ^ 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (_d15 (OfNat.ofNat 4) (Kron.basic.num 4) _d11) _d12)) _d10))) (Kron.Model.zero _d1) (Eq.refl true)))) | focus (rename_i _ri0 _ _ri2 _ri3; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 3 (Kron.push F E.a₄ (Kron.push F E.a₆ (Kron.push F E.j (Kron.fallback F)))); have _d1 := _d0.add; have _d2 := _d0.mul; have _d3 := _d0.num; have _d4 := _d3 4; have _d5 := Kron.Model.pow _d0; have _d6 := _d5 E.a₄ (Kron.atom 0); have _d7 := Kron.interpret_atom 3 (Kron.push F E.a₄ (Kron.push F E.a₆ (Kron.push F E.j (Kron.fallback F)))); have _d8 := _d7 0 (Eq.refl true); have _d9 := _d6 Kron.Bin.one.plus _d8; have _d10 := _d1 (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (_d2 (OfNat.ofNat 4) (Kron.basic.num 4) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) _d4 _d9) (_d2 (OfNat.ofNat 27) (Kron.basic.num 27) (E.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d3 27) (_d5 E.a₆ (Kron.atom 1) Kron.Bin.one.twice (_d7 1 (Eq.refl true)))); have _d11 := _d7 2 (Eq.refl true); have _d12 := _d0.neg; have _d13 := _d3 6912; Wind.boom (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (-OfNat.ofNat 6912 + (-OfNat.ofNat 4 * E.j + OfNat.ofNat 4 * E.j)) * E.a₄ ^ 2 * E.a₄) ((OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) * E.j) (Wind.eqSum (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) ((-OfNat.ofNat 6912 + (-OfNat.ofNat 4 * E.j + OfNat.ofNat 4 * E.j)) * E.a₄ ^ 2 * E.a₄) (Wind.eqScale (-OfNat.ofNat 1) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Wind.eqDifference (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (short_j E))) (Wind.eqScale ((-OfNat.ofNat 6912 + (-OfNat.ofNat 4 * E.j + OfNat.ofNat 4 * E.j)) * E.a₄ ^ 2) E.a₄ h)) (Wind.neMul (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) E.j (short_nd E) deny) (Kron.Model.finish _d0 ((OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) * E.j + (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (-OfNat.ofNat 6912 + (-OfNat.ofNat 4 * E.j + OfNat.ofNat 4 * E.j)) * E.a₄ ^ 2 * E.a₄)) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) (Kron.atom 2)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 6912)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)))) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 0)))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 ((OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) * E.j) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) (Kron.atom 2)) (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (-OfNat.ofNat 6912 + (-OfNat.ofNat 4 * E.j + OfNat.ofNat 4 * E.j)) * E.a₄ ^ 2 * E.a₄) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 6912)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)))) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 0))) (_d2 (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) E.j (Kron.atom 2) _d10 _d11) (_d1 (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) ((-OfNat.ofNat 6912 + (-OfNat.ofNat 4 * E.j + OfNat.ofNat 4 * E.j)) * E.a₄ ^ 2 * E.a₄) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 6912)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)))) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 0)) (_d2 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (_d12 (OfNat.ofNat 1) (Kron.basic.num 1) (Kron.Model.one _d0)) (Kron.Model.sub _d0 (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (_d2 E.j (Kron.atom 2) (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) _d11 _d10) (_d2 (OfNat.ofNat 6912) (Kron.basic.num 6912) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) _d13 _d9))) (_d2 ((-OfNat.ofNat 6912 + (-OfNat.ofNat 4 * E.j + OfNat.ofNat 4 * E.j)) * E.a₄ ^ 2) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 6912)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)))) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) E.a₄ (Kron.atom 0) (_d2 (-OfNat.ofNat 6912 + (-OfNat.ofNat 4 * E.j + OfNat.ofNat 4 * E.j)) (Kron.basic.add (Kron.basic.neg (Kron.basic.num 6912)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)))) (E.a₄ ^ 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (_d1 (-OfNat.ofNat 6912) (Kron.basic.neg (Kron.basic.num 6912)) (-OfNat.ofNat 4 * E.j + OfNat.ofNat 4 * E.j) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2))) (_d12 (OfNat.ofNat 6912) (Kron.basic.num 6912) _d13) (_d1 (-OfNat.ofNat 4 * E.j) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.atom 2)) (OfNat.ofNat 4 * E.j) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 2)) (_d2 (-OfNat.ofNat 4) (Kron.basic.neg (Kron.basic.num 4)) E.j (Kron.atom 2) (_d12 (OfNat.ofNat 4) (Kron.basic.num 4) _d4) _d11) (_d2 (OfNat.ofNat 4) (Kron.basic.num 4) E.j (Kron.atom 2) _d4 _d11))) (_d6 Kron.Bin.one.twice _d8)) _d8))) (Kron.Model.zero _d0) (Eq.refl true)))))

theorem short_jb [CharZero F] [E.IsShortNF] [E.IsElliptic] :
    E.j = 1728 ↔ E.a₆ = 0 := by
  constructor <;> intro h <;> (first | focus (rename_i _ri0 _ri1 _ri2 _ri3; exact (Classical.byContradiction fun deny ↦ have _d0 := Wind.neMul; let _d1 := Kron.interpret 3 (Kron.push F E.a₆ (Kron.push F E.j (Kron.push F E.a₄ (Kron.fallback F)))); have _d2 := _d1.add; have _d3 := _d1.mul; have _d4 := Kron.interpret_atom 3 (Kron.push F E.a₆ (Kron.push F E.j (Kron.push F E.a₄ (Kron.fallback F)))); have _d5 := _d4 0 (Eq.refl true); have _d6 := _d1.num; have _d7 := Kron.Model.sub _d1; have _d8 := _d4 1 (Eq.refl true); have _d9 := _d6 4; have _d10 := Kron.Model.pow _d1; have _d11 := _d10 E.a₄ (Kron.atom 2) Kron.Bin.one.plus (_d4 2 (Eq.refl true)); have _d12 := _d6 27; have _d13 := _d10 E.a₆ (Kron.atom 0) Kron.Bin.one.twice _d5; Wind.boom (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (OfNat.ofNat 27 * E.a₆ ^ 2 + OfNat.ofNat 4 * E.a₄ ^ 3) * (E.j - OfNat.ofNat 1728)) (E.a₆ * (OfNat.ofNat 46656 * E.a₆)) (Wind.eqSum (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) ((OfNat.ofNat 27 * E.a₆ ^ 2 + OfNat.ofNat 4 * E.a₄ ^ 3) * (E.j - OfNat.ofNat 1728)) (Wind.eqScale (-OfNat.ofNat 1) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Wind.eqDifference (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (short_j E))) (Wind.eqScale (OfNat.ofNat 27 * E.a₆ ^ 2 + OfNat.ofNat 4 * E.a₄ ^ 3) (E.j - OfNat.ofNat 1728) (Wind.eqDifference E.j (OfNat.ofNat 1728) h))) (_d0 E.a₆ (OfNat.ofNat 46656 * E.a₆) deny (_d0 (OfNat.ofNat 46656) E.a₆ (Wind.neNat 46655) deny)) (Kron.Model.finish _d1 (E.a₆ * (OfNat.ofNat 46656 * E.a₆) + (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (OfNat.ofNat 27 * E.a₆ ^ 2 + OfNat.ofNat 4 * E.a₄ ^ 3) * (E.j - OfNat.ofNat 1728))) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 46656) (Kron.atom 0))) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.atom 1) (Kron.basic.num 1728))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d2 (E.a₆ * (OfNat.ofNat 46656 * E.a₆)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.num 46656) (Kron.atom 0))) (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (OfNat.ofNat 27 * E.a₆ ^ 2 + OfNat.ofNat 4 * E.a₄ ^ 3) * (E.j - OfNat.ofNat 1728)) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.atom 1) (Kron.basic.num 1728)))) (_d3 E.a₆ (Kron.atom 0) (OfNat.ofNat 46656 * E.a₆) (Kron.basic.mul (Kron.basic.num 46656) (Kron.atom 0)) _d5 (_d3 (OfNat.ofNat 46656) (Kron.basic.num 46656) E.a₆ (Kron.atom 0) (_d6 46656) _d5)) (_d2 (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)))) ((OfNat.ofNat 27 * E.a₆ ^ 2 + OfNat.ofNat 4 * E.a₄ ^ 3) * (E.j - OfNat.ofNat 1728)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.atom 1) (Kron.basic.num 1728))) (_d3 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.diff (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (_d1.neg (OfNat.ofNat 1) (Kron.basic.num 1) (Kron.Model.one _d1)) (_d7 (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)))) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (_d3 E.j (Kron.atom 1) (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice))) _d8 (_d2 (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (_d3 (OfNat.ofNat 4) (Kron.basic.num 4) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) _d9 _d11) (_d3 (OfNat.ofNat 27) (Kron.basic.num 27) (E.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) _d12 _d13))) (_d3 (OfNat.ofNat 6912) (Kron.basic.num 6912) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (_d6 6912) _d11))) (_d3 (OfNat.ofNat 27 * E.a₆ ^ 2 + OfNat.ofNat 4 * E.a₄ ^ 3) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (E.j - OfNat.ofNat 1728) (Kron.basic.diff (Kron.atom 1) (Kron.basic.num 1728)) (_d2 (OfNat.ofNat 27 * E.a₆ ^ 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (OfNat.ofNat 4 * E.a₄ ^ 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (_d3 (OfNat.ofNat 27) (Kron.basic.num 27) (E.a₆ ^ 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) _d12 _d13) (_d3 (OfNat.ofNat 4) (Kron.basic.num 4) (E.a₄ ^ 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) _d9 _d11)) (_d7 E.j (Kron.atom 1) (OfNat.ofNat 1728) (Kron.basic.num 1728) _d8 (_d6 1728))))) (Kron.Model.zero _d1) (Eq.refl true)))) | focus (rename_i _ri0 _ _ri2 _ri3; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 3 (Kron.push F E.a₄ (Kron.push F E.a₆ (Kron.push F E.j (Kron.fallback F)))); have _d1 := _d0.add; have _d2 := _d0.mul; have _d3 := _d0.num; have _d4 := Kron.Model.pow _d0; have _d5 := Kron.interpret_atom 3 (Kron.push F E.a₄ (Kron.push F E.a₆ (Kron.push F E.j (Kron.fallback F)))); have _d6 := _d4 E.a₄ (Kron.atom 0) Kron.Bin.one.plus (_d5 0 (Eq.refl true)); have _d7 := _d3 27; have _d8 := _d5 1 (Eq.refl true); have _d9 := _d1 (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (_d2 (OfNat.ofNat 4) (Kron.basic.num 4) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (_d3 4) _d6) (_d2 (OfNat.ofNat 27) (Kron.basic.num 27) (E.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) _d7 (_d4 E.a₆ (Kron.atom 1) Kron.Bin.one.twice _d8)); have _d10 := Kron.Model.sub _d0; have _d11 := _d5 2 (Eq.refl true); have _d12 := _d10 E.j (Kron.atom 2) (OfNat.ofNat 1728) (Kron.basic.num 1728) _d11 (_d3 1728); have _d13 := _d0.neg; Wind.boom (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (-OfNat.ofNat 27 * (E.j - OfNat.ofNat 1728) + OfNat.ofNat 27 * E.j) * E.a₆ * E.a₆) ((OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) * (E.j - OfNat.ofNat 1728)) (Wind.eqSum (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) ((-OfNat.ofNat 27 * (E.j - OfNat.ofNat 1728) + OfNat.ofNat 27 * E.j) * E.a₆ * E.a₆) (Wind.eqScale (-OfNat.ofNat 1) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Wind.eqDifference (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (short_j E))) (Wind.eqScale ((-OfNat.ofNat 27 * (E.j - OfNat.ofNat 1728) + OfNat.ofNat 27 * E.j) * E.a₆) E.a₆ h)) (Wind.neMul (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (E.j - OfNat.ofNat 1728) (short_nd E) (Wind.neDifference E.j (OfNat.ofNat 1728) deny)) (Kron.Model.finish _d0 ((OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) * (E.j - OfNat.ofNat 1728) + (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (-OfNat.ofNat 27 * (E.j - OfNat.ofNat 1728) + OfNat.ofNat 27 * E.j) * E.a₆ * E.a₆)) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728))) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728))) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) (Kron.atom 1)) (Kron.atom 1)))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 ((OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) * (E.j - OfNat.ofNat 1728)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728))) (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + (-OfNat.ofNat 27 * (E.j - OfNat.ofNat 1728) + OfNat.ofNat 27 * E.j) * E.a₆ * E.a₆) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728))) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) (Kron.atom 1)) (Kron.atom 1))) (_d2 (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) (E.j - OfNat.ofNat 1728) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728)) _d9 _d12) (_d1 (-OfNat.ofNat 1 * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) ((-OfNat.ofNat 27 * (E.j - OfNat.ofNat 1728) + OfNat.ofNat 27 * E.j) * E.a₆ * E.a₆) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728))) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) (Kron.atom 1)) (Kron.atom 1)) (_d2 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (_d13 (OfNat.ofNat 1) (Kron.basic.num 1) (Kron.Model.one _d0)) (_d10 (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (_d2 E.j (Kron.atom 2) (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) _d11 _d9) (_d2 (OfNat.ofNat 6912) (Kron.basic.num 6912) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (_d3 6912) _d6))) (_d2 ((-OfNat.ofNat 27 * (E.j - OfNat.ofNat 1728) + OfNat.ofNat 27 * E.j) * E.a₆) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728))) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) (Kron.atom 1)) E.a₆ (Kron.atom 1) (_d2 (-OfNat.ofNat 27 * (E.j - OfNat.ofNat 1728) + OfNat.ofNat 27 * E.j) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728))) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) E.a₆ (Kron.atom 1) (_d1 (-OfNat.ofNat 27 * (E.j - OfNat.ofNat 1728)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728))) (OfNat.ofNat 27 * E.j) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2)) (_d2 (-OfNat.ofNat 27) (Kron.basic.neg (Kron.basic.num 27)) (E.j - OfNat.ofNat 1728) (Kron.basic.diff (Kron.atom 2) (Kron.basic.num 1728)) (_d13 (OfNat.ofNat 27) (Kron.basic.num 27) _d7) _d12) (_d2 (OfNat.ofNat 27) (Kron.basic.num 27) E.j (Kron.atom 2) _d7 _d11)) _d8) _d8))) (Kron.Model.zero _d0) (Eq.refl true)))))

theorem short_ell [CharZero F] (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (short a b).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    rw [Δ_of_isShortNF]
    exact mul_ne_zero (by norm_num) h)⟩

theorem short_eq [E.IsShortNF] : E = short E.a₄ E.a₆ :=
  short_ext rfl rfl

variable [E.IsShortNF] [D.IsShortNF]

theorem seqn {P : Pt E} (hp : P ≠ 0) :
    P.y ^ 2 = P.x ^ 3 + E.a₄ * P.x + E.a₆ := by simpa using Pt.eqn hp

theorem sneg (P : Pt E) : (-P).y = -P.y := by
  by_cases hp : P = 0
  · simp [hp]
  rw [Pt.y_neg hp]; simp

variable [E.IsElliptic]


def scale (u : F) (ne : u ≠ 0)
    (ha : D.a₄ = u ^ 4 * E.a₄) (hb : D.a₆ = u ^ 6 * E.a₆) :
    Pt E ≃+ Pt D :=
  Pt.change ⟨(Units.mk0 u ne)⁻¹,0,0,0⟩ (by
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, ha, hb])

theorem x_scale (u : F) (ne : u ≠ 0)
    (ha : D.a₄ = u ^ 4 * E.a₄) (hb : D.a₆ = u ^ 6 * E.a₆)
    (P : Pt E) : (scale u ne ha hb P).x = u ^ 2 * P.x := by
  by_cases hp : P = 0
  · simp [hp]
  rw [scale, Pt.x_change _ _ hp]
  simp [mul_comm]

theorem y_scale (u : F) (ne : u ≠ 0)
    (ha : D.a₄ = u ^ 4 * E.a₄) (hb : D.a₆ = u ^ 6 * E.a₆)
    (P : Pt E) : (scale u ne ha hb P).y = u ^ 3 * P.y := by
  by_cases hp : P = 0
  · simp [hp]
  rw [scale, Pt.y_change _ _ hp]
  simp [mul_comm]
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Mirror -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

def Lights (F : Type*) [Field F] : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ z : F, IsPrimitiveRoot z n

namespace Lights

variable {F : Type*} [Field F] (h : Lights F)
include h

theorem neg_one : IsSquare (-1 : F) := by
  obtain ⟨z,hz⟩ := h 4 (by decide)
  have hr : IsPrimitiveRoot (z ^ 2) 2 := hz.pow_of_dvd (by decide) (by decide)
  exact ⟨z, by rw [← sq, hr.eq_neg_one_of_two_right]⟩

theorem two : IsSquare (2 : F) := by
  obtain ⟨z,hz⟩ := h 8 (by decide)
  have hr : IsPrimitiveRoot (z ^ 4) 2 := hz.pow_of_dvd (by decide) (by decide)
  refine ⟨z - z ^ 3, ?_⟩
  linear_combination (2-z^2)*hr.eq_neg_one_of_two_right

variable [CharZero F]

theorem prime (p : ℕ) (hp : p.Prime) : IsSquare (p : F) := by
  by_cases hp2 : p = 2
  · rw [hp2, Nat.cast_ofNat]
    exact h.two
  obtain ⟨z,hz⟩ := h p hp.ne_zero
  let : Fact p.Prime := ⟨hp⟩
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F)
  have hn : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
      (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))
  have hg := gaussSum_sq hn ((quadraticChar_isQuadratic _).comp _)
    (AddChar.zmodChar_primitive_of_primitive_root p hz)
  rw [ZMod.card] at hg
  have hs : IsSquare (χ (-1) * (p : F)) := ⟨_, hg.symm.trans (sq _)⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show χ (-1) ^ 2 = 1 ^ 2 from by rw [← map_pow, neg_one_sq, map_one, one_pow]) with e | e
  · rwa [e, one_mul] at hs
  · simpa [e] using h.neg_one.mul hs

theorem nat (n : ℕ) : IsSquare (n : F) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp => rw [Nat.cast_pow]; exact (h.prime p hp).pow n
  | coprime a b _ _ _ ha hb => rw [Nat.cast_mul]; exact ha.mul hb

theorem int (n : ℤ) : IsSquare (n : F) := by
  cases n with
  | ofNat n => simpa using h.nat n
  | negSucc n =>
    change IsSquare ((-(n.succ : ℤ) : ℤ) : F)
    simpa using h.neg_one.mul (h.nat n.succ)

theorem sqrt (d : ℚ) : ∃ x : F, x ^ 2 = d := by
  rw [Rat.cast_def]
  obtain ⟨x,hx⟩ := (h.int d.num).div (h.nat d.den)
  exact ⟨x, by rw [sq,hx]⟩

end Lights
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Beacon -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

def Spill (E : WeierstrassCurve ℚ) (F : Type*) [Field F] [CharZero F] : Prop :=
  ∃ P : Pt (spread E F), Transcendental ℚ P.x

def Full {F : Type*} [Field F] (D : WeierstrassCurve F) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ P : ZMod n × ZMod n →+ Pt D, Function.Injective P



def Beacon (E : WeierstrassCurve ℚ) : Prop :=
  ∀ {F : Type} [Field F] [CharZero F], Lights F →
    ∀ D : WeierstrassCurve F, ∀ [D.IsShortNF] [D.IsElliptic],
    Transcendental ℚ D.j → Full D → Spill E F
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Ledge -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
variable {p : Nat.Primes} {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {E E' : WeierstrassCurve ℚ} {V W : GRep p}

abbrev Vec (R : Type*) := Fin 2 → R
abbrev Lane (p : Nat.Primes) := Vec ℤ_[p]
abbrev Leaf (p : Nat.Primes) := Vec (ZMod p)


structure Mesh (p : Nat.Primes) (G : Type) [AddCommGroup G] where
  node : ℕ → Lane p →+ G
  compat (k v) : node k v = p.val • node (k+1) v
  kernel (k v) : node k v = 0 ↔ ∃ w, v = (p.val^k : ℕ) • w
  full (k P) : (p.val^k : ℕ) • P = 0 → ∃ v, node k v = P

namespace Mesh

variable (m : Mesh p G)

lemma kill (k v) : (p.val^k : ℕ) • m.node k v = 0 := by
  rw [← map_nsmul, m.kernel]
  exact ⟨_,rfl⟩

def transport (e : G ≃+ H) : Mesh p H where
  node k := e.toAddMonoidHom.comp (m.node k)
  compat k v := (congrArg e (m.compat k v)).trans (map_nsmul ..)
  kernel k v := by simp [m.kernel]
  full k P h := by
    obtain ⟨v,hv⟩ := m.full k (e.symm P) (by rw [← map_nsmul, h, map_zero])
    exact ⟨v,(congrArg e hv).trans (e.apply_symm_apply _)⟩

end Mesh


structure Realization (E : WeierstrassCurve ℚ) (V : GRep p)
    extends Mesh p (Pt (spread E QB)) where
  action (g : GQ) (k v) :
    Pt.act (g : QB →+* QB) (node k v) = node k (V.rho g *ᵥ v)

def Realizes (E : WeierstrassCurve ℚ) (V : GRep p) :=
  Nonempty (Realization E V)


def Matches (E : WeierstrassCurve ℚ) (A : Classic.Atlas) :=
  ∀ (p : Nat.Primes), 2 < p.val → ∀ (V : GRep p), Realizes E V → A.Everywhere V



def flush : Lane p →+ Leaf p where
  toFun v i := PadicInt.toZMod (v i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma flush_surjective : Function.Surjective (flush (p := p)) :=
  fun x => ⟨fun i => (x i).val, funext fun i =>
    (map_natCast PadicInt.toZMod _).trans (ZMod.natCast_zmod_val (x i))⟩

lemma flush_eq_zero (v : Lane p) : flush v = 0 ↔ ∃ w, v = p.val • w := by
  have hv (i) : flush v i = 0 ↔ ∃ a, v i = p.val • a := by
    change v i ∈ RingHom.ker PadicInt.toZMod ↔ _
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    simp only [nsmul_eq_mul]
    rfl
  constructor
  · intro h
    choose w hw using fun i => (hv i).mp (congrFun h i)
    exact ⟨w,funext hw⟩
  · rintro ⟨w,rfl⟩
    exact funext fun i => (hv i).mpr ⟨w i,rfl⟩

namespace Mesh
variable (m : Mesh p G)

lemma one_eq_zero (v) : m.node 1 v = 0 ↔ flush v = 0 := by
  rw [m.kernel, pow_one, flush_eq_zero]


def residue : Leaf p →+ G :=
  flush.liftOfSurjective flush_surjective ⟨m.node 1, fun v => (m.one_eq_zero v).mpr⟩

lemma residue_flush (v) : m.residue (flush v) = m.node 1 v := by simp [residue]

lemma residue_injective : Function.Injective m.residue := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨v,rfl⟩ := flush_surjective x
  rw [m.residue_flush,m.one_eq_zero]
  exact id

lemma residue_kill (x) : p.val • m.residue x = 0 := by
  obtain ⟨v,rfl⟩ := flush_surjective x
  rw [m.residue_flush]
  simpa using m.kill 1 v

lemma residue_full (P) (h : p.val • P = 0) : ∃ x, m.residue x = P := by
  obtain ⟨v,rfl⟩ := m.full 1 P (by simpa)
  exact ⟨_, m.residue_flush v⟩

end Mesh

lemma Realization.residue_action (r : Realization E V) (g : GQ) (x) :
    Pt.act (g : QB →+* QB) (r.residue x) = r.residue (V.bar.rho g *ᵥ x) := by
  obtain ⟨v,rfl⟩ := flush_surjective x
  rw [r.residue_flush,r.action,← r.residue_flush]
  exact congrArg r.residue (funext fun i => PadicInt.toZMod.map_mulVec (V.rho g) v i)



lemma Realizes.twist (h : Realizes E V)
    (e : Pt (spread E QB) ≃+ Pt (spread E' QB))
    (he : ∀ g : GQ,
      (W.rho g = V.rho g ∧ ∀ P, Pt.act (g : QB →+* QB) (e P) = e (Pt.act g P)) ∨
      (W.rho g = -V.rho g ∧ ∀ P, Pt.act (g : QB →+* QB) (e P) = -e (Pt.act g P))) :
    Realizes E' W := by
  obtain ⟨r⟩ := h
  refine ⟨⟨r.toMesh.transport e, fun g k v => ?_⟩⟩
  change Pt.act (g : QB →+* QB) (e (r.node k v)) = e (r.node k (W.rho g *ᵥ v))
  rcases he g with ⟨hg,hg'⟩ | ⟨hg,hg'⟩
  · rw [hg',r.action,hg]
  · rw [hg',r.action,hg,Matrix.neg_mulVec,map_neg,map_neg]

lemma Realizes.change [E.IsElliptic] (h : Realizes E V)
    (c : WeierstrassCurve.VariableChange ℚ) (hc : c • E = E') : Realizes E' V :=
  h.twist (Pt.spreadChange c hc) (fun _ => .inl ⟨rfl,fun _ => (Pt.spreadChange_act ..).symm⟩)

lemma Matches.change [E.IsElliptic] {A} (h : Matches E A)
    (c : WeierstrassCurve.VariableChange ℚ) (hc : c • E = E') : Matches E' A := by
  subst E'
  intro p hp V hv
  exact h p hp V (hv.change c⁻¹ (inv_smul_smul ..))





class Ledge : Prop where
  tate (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    ∃ V : GRep p, Realizes E V
  based {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    (b : Leaf p →+ Pt (spread E QB)) (hb : Function.Injective b) :
    ∃ (V : GRep p) (r : Realization E V), r.residue = b
  matchPoly (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ A, Matches E A ∧
      ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Spinnaker -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef Gal
open Nat (Primes)

def Clear (p : Primes) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ V : GRep p, Realizes E V ∧ V.Adequate

abbrev p3 : Primes := ⟨3,by decide⟩
abbrev p5 : Primes := ⟨5,by decide⟩

class Spinnaker : Prop where
  
  turn {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic] {V : GRep p5} :
    Realizes E V → ∃ D : WeierstrassCurve ℚ,
      D.IsShortNF ∧ D.IsElliptic ∧ Clear p3 D ∧
        ∃ W : GRep p5, Realizes D W ∧ W.bar = V.bar
  
  light {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic] :
    ¬ Clear p3 E → ¬ Clear p5 E → Beacon E
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Cardinal -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal Gal.Frames
open Nat (Primes)

variable {p : Primes} {r : GRes p}

def Framed (r : GRes p) : Prop := r.rho conjInf = sign (ZMod p)

theorem framedTilt (hp : 3 ≤ p.val) (r : GRes p) :
    ∃ u, Framed (r.tilt u) :=
  invol_sign (two_ne hp)
    (by rw [← map_pow, conjInf_sq, map_one])
    (by rw [r.det_rho, cycl₁_conjInf]; rfl)

def tone {R : Type*} [CommRing R] (i : Fin 2) : R := if i=0 then 1 else -1

theorem cross {R : Type*} [CommRing R] (i j : Fin 2) :
    1 + tone i * tone j = if i = j then (2:R) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [tone,one_add_one_eq_two]

theorem Framed.eqn (hr : Framed r) : r.rho conjInf = Matrix.diagonal tone := by
  rw [hr]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem isolate (hr : Framed r) (i j : Fin 2) (g : GQ) :
    Matrix.single i j (2*2*r.rho g i j) ∈ Submodule.span (ZMod p) (Set.range r.rho) := by
  let a : ZMod p := tone i
  let b : ZMod p := tone j
  let S := Submodule.span (ZMod p) (Set.range r.rho)
  have m (h) : r.rho h ∈ S := Submodule.subset_span ⟨_,rfl⟩
  have mem := S.add_mem (S.add_mem (m g) (S.smul_mem a (m (conjInf*g))))
    (S.add_mem (S.smul_mem b (m (g*conjInf))) (S.smul_mem (a*b) (m (conjInf*g*conjInf))))
  refine (congrArg (· ∈ S) ?_).mpr mem
  rw [map_mul,map_mul,map_mul,map_mul,hr.eqn]
  apply Matrix.ext
  intro k l
  simp only [Matrix.single_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, smul_eq_mul, a, b]
  trans (1+tone i*tone k)*(1+tone j*tone l)*r.rho g k l
  · rw [cross,cross]
    split_ifs with e <;> simp_all
  ring

theorem Framed.irred (hr : Framed r) (hp : 3 ≤ p.val)
    (b : ∃ g, r.rho g 0 1 ≠ 0) (c : ∃ g, r.rho g 1 0 ≠ 0) : r.Irred := by
  have filled (i j) : ∃ g, r.rho g i j ≠ 0 := by
    fin_cases i <;> fin_cases j
    · exact ⟨1,by simp⟩
    · exact b
    · exact c
    · exact ⟨1,by simp⟩
  refine top_unique ?_
  intro M hM
  clear hM
  induction M using Matrix.induction_on with
  | h_add M N h k => exact Submodule.add_mem _ h k
  | h_std_basis i j x =>
    obtain ⟨g,hg⟩ := filled i j
    have ne := mul_ne_zero (mul_ne_zero (two_ne hp) (two_ne hp)) hg
    have s := Submodule.smul_mem _ (x / (2*2*r.rho g i j)) (isolate hr i j g)
    rwa [Matrix.smul_single, smul_eq_mul, div_mul_cancel₀ _ ne] at s

theorem dark {K : Type*} [Field K] (M : Mat K)
    (h : ¬ IsSquare (M.trace ^ 2 - 4 * M.det)) : M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 := by
  apply mul_ne_zero_iff.mp
  intro e
  apply h
  rw [Matrix.trace_fin_two,Matrix.det_fin_two,e]
  exact ⟨M 0 0 - M 1 1, by ring⟩


theorem irred_of_dark (hp : 3 ≤ p.val) (g : GQ)
    (h : ¬ IsSquare ((r.tr g) ^ 2 - 4 * (cycl₁ p g : ZMod p))) : r.Irred := by
  obtain ⟨u,hu⟩ := framedTilt hp r
  rw [← r.tilt_tr u g, ← (show GRes p from r.tilt u).det_rho] at h
  have both := dark ((r.tilt u).rho g) h
  exact (r.tilt_irred u).mp (hu.irred hp ⟨g,both.1⟩ ⟨g,both.2⟩)
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.NorthStar -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal Reef Filter
open Nat (Primes)

lemma three_mod_four {n : ℕ} (hn : n % 4 = 3) : ∃ p : Primes, p.val ∣ n ∧ p.val % 4 = 3 := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p a hp h =>
    by_cases e : p % 4 = 3
    · exact ⟨⟨p,hp⟩,dvd_mul_right p _,e⟩
    rw [Nat.mul_mod] at hn
    have ha : a % 4 = 3 := by
      have : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 := by omega
      rcases this with u|u|u <;> rw [u] at hn <;> omega
    obtain ⟨q,hq,g⟩ := h ha
    exact ⟨q,hq.trans (dvd_mul_left _ _),g⟩

lemma dark_prime {D : ℤ} (hD : D < 0) (b : ℕ) :
    ∃ p : Primes, b < p.val ∧ ¬ IsSquare (D : ZMod p) := by
  let k := D.natAbs * b.factorial ^ 2
  have kp : 0 < k := mul_pos (by omega) (pow_pos (Nat.factorial_pos _) _)
  obtain ⟨p,v,hp⟩ := three_mod_four (n := k*4 - 1) (by omega)
  have eq : (D : ZMod p) * (2 * (b.factorial : ZMod p)) ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff ..).mpr v
    rw [Nat.cast_sub (by omega)] at h
    dsimp [k] at h
    rw [show D = -(D.natAbs : ℤ) from by omega]
    rw [Int.cast_neg, Int.cast_natCast]
    push_cast at h
    linear_combination -h
  refine ⟨p, ?_, fun s => ?_⟩
  · by_contra! le
    have h := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_factorial p.2.pos le)
    simp [h] at eq
  · have : IsSquare (-1 : ZMod p) := eq ▸ s.mul ⟨_,sq _⟩
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card] at this
    exact this hp

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {A : Classic.Atlas}

lemma strictHasse (A : Classic.Atlas) (q : Primes) (hq : 4 < q.val) :
    A.trace q ^ 2 < 4 * (q : ℤ) := by
  apply lt_of_le_of_ne (A.hasse q)
  intro h
  let n := (A.trace q).natAbs
  have u : n ^ 2 = 4 * q.val := by
    have : (n : ℤ) ^ 2 = 4 * (q : ℤ) := by simpa [n] using h
    exact_mod_cast this
  have : q.val ∣ n ^ 2 := u.symm ▸ dvd_mul_left _ _
  have := Nat.le_of_dvd (show 0 < n by nlinarith) (q.prop.dvd_of_dvd_pow this)
  nlinarith

theorem dark_tate [Ledge] (m : Matches E A) (b : ℕ) :
    ∃ p : Primes, 2 < p.val ∧ b < p.val ∧
      ∃ V : GRep p, Realizes E V ∧ V.Irred := by
  obtain ⟨q,g,hq⟩ := (A.often.and (large_val 4)).exists
  obtain ⟨p,hp,d⟩ := dark_prime (sub_neg.mpr (strictHasse A q hq)) (b+q.val)
  have neq : p ≠ q := by rintro rfl; omega
  have h : 2 < p.val := by omega
  obtain ⟨V,v⟩ := Ledge.tate E p
  refine ⟨p,h,by omega,V,v,irred_of_dark h (loc q (frob q)) ?_⟩
  rw [cycl₁_frob neq, V.bar_tr]
  have e := (m p h V v q (Ne.symm neq)).good g
  rw [GRep.trFr] at e
  rw [e,map_intCast]
  push_cast at d
  exact d

theorem pervasive [Ledge] (m : Matches E A) : A.Pervasive := by
  intro q
  obtain ⟨p,h,hq,V,v,i⟩ := dark_tate m q.val
  exact ⟨p,by rintro rfl; omega,h,V,i,m p h V v⟩
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Vane -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Auto Filter

def Wheel (n : ℕ) [NeZero n] := (UnitHat.res n).comp cyclHat

namespace Prism

def Colored (x : QB) : Prop :=
  ∃ n : ℕ, ∃ _ : NeZero n, ∀ g : GQ, Wheel n g = 1 → g x = x

variable {x y : QB}

theorem dim {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n)
    {g : GQ} (h : Wheel n g = 1) : Wheel m g = 1 := by
  change UnitHat.res n (cyclHat g) = 1 at h
  change UnitHat.res m (cyclHat g) = 1
  rw [← UnitHat.cast_res d,h,map_one]

theorem blend {z : QB} (hx : Colored x) (hy : Colored y)
    (h : ∀ g : GQ, g x = x → g y = y → g z = z) : Colored z := by
  obtain ⟨m,_,u⟩ := hx
  obtain ⟨n,_,v⟩ := hy
  exact ⟨m*n, inferInstance, fun g hg =>
    h g (u g (dim (dvd_mul_right m n) hg)) (v g (dim (dvd_mul_left n m) hg))⟩

def rainbow : Subfield QB where
        carrier := {x | Colored x}
        zero_mem' := ⟨1, inferInstance, fun _ _ => map_zero _⟩
        one_mem' := ⟨1, inferInstance, fun _ _ => map_one _⟩
  /- -/ add_mem' hx hy := blend hx hy fun g i j => by rw [map_add,i,j]
        mul_mem' hx hy := blend hx hy fun g i j => by rw [map_mul,i,j]
        neg_mem' hx := blend hx hx fun g i _ => by rw [map_neg,i]
        inv_mem' _ hx := blend hx hx fun g i _ => by rw [map_inv₀,i]

theorem lights : Lights rainbow := by
  intro n hn
  have hz : Colored (zeta n) := by
    let : NeZero n := ⟨hn⟩
    refine ⟨n, inferInstance, fun g (hg : UnitHat.res n (cyclHat g) = 1) => ?_⟩
    rw [cyclHat_zeta,hg,Units.val_one,root_one (primitive_zeta hn).pow_eq_one]
  exact ⟨⟨_, hz⟩, IsPrimitiveRoot.of_map_of_injective (f := rainbow.subtype)
    (primitive_zeta hn) rainbow.subtype.injective⟩

theorem frobWheel (n : ℕ) [NeZero n] (q : Nat.Primes) (hq : n < q.val) :
    (Wheel n (loc q (frob q)) : ZMod n) = q.val := by
  have hn := NeZero.ne n
  apply cyclHat_exponent
  rw [root_nat (primitive_zeta hn).pow_eq_one]
  apply (via q).injective
  rw [via_loc,map_pow]
  exact (froben_frob q).root_action (via_primitive q hn).pow_eq_one
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hq)

end Prism

theorem turnVane (d : ℚ) (hd : d ≠ 0) :
    ∃ z : QB, z ^ 2 = d ∧ ∃ (n : ℕ) (_ : NeZero n) (χ : MulChar (ZMod n) ℤ),
      ∀ᶠ q : Nat.Primes in cofinite, loc q (frob q) z = χ q.val * z := by
  obtain ⟨u,hu⟩ := Prism.lights.sqrt d
  let z : QB := Prism.rainbow.subtype u
  have hz : z ^ 2 = d := by rw [← map_pow,hu,map_ratCast]
  have hnz : z ≠ 0 := fun eq => hd <| Rat.cast_eq_zero.mp <| hz.symm.trans (by rw [eq]; simp)
  have aux (g : GQ) : ∃ a : ℤˣ, g z = a.val * z := by
    have : g z ^ 2 = z ^ 2 := by rw [← map_pow,hz,map_ratCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h|h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose a ha using aux
  have inj : Function.Injective (fun i : ℤˣ => i.val * z) := fun _ _ eq =>
    Units.ext (Int.cast_injective (mul_right_cancel₀ hnz eq))
  let s : GQ →* ℤˣ :=
    { toFun := a
      map_one' := inj (by dsimp; rw [← ha]; simp)
      map_mul' := fun g h => inj (by
        dsimp
        rw [← ha, AlgEquiv.mul_apply, ha, map_mul, map_intCast, ha, Int.cast_mul]
        ring) }
  obtain ⟨n,_,f⟩ : Prism.Colored z := u.prop
  have ker : (Wheel n).ker ≤ s.ker := by
    intro g hg
    change a g = 1
    apply inj
    dsimp
    rw [← ha,f g hg]; simp
  let e := (Wheel n).liftOfSurjective (G₃ := ℤˣ) surjective_cyclHat_res
  obtain ⟨ψ,hψ⟩ := e.symm.surjective ⟨s,ker⟩
  have lift (g : GQ) : ψ (Wheel n g) = a g :=
    congrArg (fun t => t.val g) hψ
  refine ⟨z,hz,n,inferInstance,MulChar.ofUnitHom ψ,?_⟩
  filter_upwards [large_val n] with q hq
  rw [← Prism.frobWheel n q hq, MulChar.ofUnitHom_coe,lift]
  exact ha _
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Launch -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Gal Filter


structure Launch {p : Primes} (seed goal : GRep p) (N : ℕ) : Prop where
  prime : p.val = 3 ∨ p.val = 5
  same : seed.bar = goal.bar
  adequate : goal.Adequate
  mild : goal.Mild
  good : ∀ᶠ q in cofinite, goal.Ur q
  level : 0 < N
  good_bound : ∀ q ≠ p, seed.Ur q → N.factorization q.val = 0
  inv_bound : p.val = 5 → ∀ q ≠ p, seed.HasInv q → N.factorization q.val ≤ 1
  finite : p.val = 3 → ∀ q ≠ p, seed.FiniteAt q
  tame_bound : p.val = 3 → ∀ q ≠ p, seed.Tame q → N.factorization q.val ≤ 2

lemma Launch.three_le {p : Primes} {seed goal : GRep p} {N}
    (h : Launch seed goal N) : 3 ≤ p.val := by
  have := h.prime
  omega
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Jump -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

class Jump : Prop where
  signal {p : Primes} {seed goal : GRep p} {N : ℕ} (h : Launch seed goal N)
    (bud : Classic.Bud p N seed.trFr) : Classic.Signal p goal.trFr
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Jetty -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Analytic Gal

class Jetty : Prop where
  signal {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (P : Pt (spread E Xcyc)) (hP : Transcendental ℚ P.x)
    {p : Nat.Primes} (hp : 2 < p.val) (W : GRep p)
    (hr : Realizes E W) (hi : W.Irred) :
    Classic.Signal p W.trFr
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Twist -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North Filter
open scoped Matrix



class Twist : Prop where
  find {p : Nat.Primes} (hp : 3 ≤ p.val) (V : GRep p) (hu : ∀ᶠ q in cofinite, V.Ur q) :
    ∃ (W : GRep p) (d : ℚ), d ≠ 0 ∧ W.Mild ∧ (V.Adequate → W.Adequate) ∧
      ∀ z : QB, z ^ 2 = d → ∀ g : GQ,
        (g z = z → W.rho g = V.rho g) ∧
        (g z = -z → W.rho g = -V.rho g)
end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Arithmetic -/
section
section

namespace OAI.NumberTheory.RankCircuits

open Filter
open scoped Topology

namespace HW

variable (E : WeierstrassCurve ℚ)



noncomputable def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point





noncomputable def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹


def Euler (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)


def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ Euler E L




def IsCompletion (L Λ : ℂ → ℂ) : Prop :=
  IsLFunction E L ∧
  Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)


def RankBound : Prop :=
  ∀ L : ℂ → ℂ, IsLFunction E L →
    ∃ a : ℕ, analyticOrderAt L 1 = a ∧ pointRank E ≤ a


def EllipticRH : Prop :=
  ∀ L Λ : ℂ → ℂ, IsCompletion E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1


def Radial : Prop :=
  ∃ L : ℂ → ℂ, Euler E L ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
    ∀ r : ℕ, (r : Cardinal) ≤ pointRank E →
      ∀ c : ℝ, c < r →
        ∀ᶠ x : ℝ in 𝓝[>] 0,
          c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re

end HW


def Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    HW.RankBound E ∧ HW.EllipticRH E ∧ HW.Radial E

def CompletionExistence : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ L Λ : ℂ → ℂ, HW.IsCompletion E L Λ

end OAI.NumberTheory.RankCircuits
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Song -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open LSeries
namespace Atlas
variable (A : Atlas) {s : ℂ}

def tune (n : ℕ) : ℂ := A.coeff n
@[simp] theorem tune_zero : A.tune 0 = 0 := by simp [tune]

theorem tune_summable (hs : 3/2 < s.re) : Summable (term A.tune s) := by
  have hz : LSeriesSummable (fun _ => 1) ((s.re - 1/2 : ℝ) : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (by simp)
      (by rw [Complex.ofReal_re]; linarith)
  have h := hz.convolution hz
  rw [convolution_def, LSeriesSummable] at h
  refine h.norm.of_norm_bounded fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hp : 0 < (n:ℝ) := by positivity
  rw [norm_term_eq, norm_term_eq, ite_eq_right hn, ite_eq_right hn, tune, Complex.norm_intCast,
    Complex.ofReal_re, Real.rpow_sub hp, ← Real.sqrt_eq_rpow, div_div_eq_mul_div,
    ← Nat.map_div_right_divisors]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa using A.coeff_bound n

theorem tune_product (hs : 3/2 < s.re) :
    HasProd (fun q : Nat.Primes => ∑' k : ℕ, term A.tune s (q.val ^ k)) (LSeries A.tune s) := by
  refine EulerProduct.eulerProduct_hasProd ?_ ?_ (A.tune_summable hs).norm (term_zero ..)
  · simp [tune]
  intro m n h
  simp only [term_def₀ A.tune_zero, tune, A.coeff_mul h, Int.cast_mul, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  rw [mul_mul_mul_comm]

private theorem sum_rec {f : ℕ → ℂ} {t d : ℂ} (hf : Summable f)
    (h0 : f 0 = 1) (h1 : f 1 = t)
    (hr : ∀ k, f (k+2) = t * f (k+1) - d * f k) :
    (1 - t + d)⁻¹ = ∑' k, f k := by
  have hu := hf.tsum_eq_zero_add
  have hs := (summable_nat_add_iff 1).2 hf
  have hv : ∑' k, f (k+1) = f 1 + ∑' k, f (k+2) := hs.tsum_eq_zero_add
  rw [h0] at hu
  rw [h1, tsum_congr hr, (hs.mul_left t).tsum_sub (hf.mul_left d),
    hs.tsum_mul_left, hf.tsum_mul_left] at hv
  apply inv_eq_of_mul_eq_one_right
  linear_combination (1 - t) * hu + hv

theorem factor (hs : 3/2 < s.re) (q : Nat.Primes) :
    ((A.poly q).eval₂ (Int.castRingHom ℂ) ((q : ℂ)^(-s)))⁻¹ =
      ∑' k : ℕ, term A.tune s (q.val ^ k) := by
  have hi : Function.Injective (fun k : ℕ => q.val ^ k) :=
    (pow_right_strictMono₀ q.2.one_lt).injective
  simp only [poly, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Int.coe_castRingHom]
  refine sum_rec ((A.tune_summable hs).comp_injective hi) ?_ ?_ ?_
  · simp [tune]
  · rw [pow_one, term_def₀ A.tune_zero, tune, coeff_prime]
  · intro k
    simp only [term_def₀ A.tune_zero, tune, coeff_pp]
    rw [pp]
    have h j : ((q.val ^ (j+1) : ℕ) : ℂ) ^ (-s) =
        ((q.val ^ j : ℕ) : ℂ) ^ (-s) * (q : ℂ)^(-s) := by
      rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, h (k+1), h k]
    ring

theorem euler (hs : 3/2 < s.re) :
    HasProd (fun q : Nat.Primes =>
      ((A.poly q).eval₂ (Int.castRingHom ℂ) ((q : ℂ)^(-s)))⁻¹) (LSeries A.tune s) := by
  simp_rw [A.factor hs]
  exact A.tune_product hs

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Cadence -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

namespace Cadence
open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter
open scoped Real Asymptotics
open OAI.NumberTheory.Transcendence.MixedTate.Modular

def ray (d x : ℝ) : ℍ := ofComplex (Complex.I * (x/d : ℝ))

variable {d x : ℝ}

theorem ray_val (hd : 0 < d) (hx : 0 < x) :
    (ray d x : ℂ) = Complex.I * (x/d : ℝ) := by
  have hi : 0 < (Complex.I * (x/d : ℝ)).im := by
    simpa only [Complex.I_mul_im, Complex.ofReal_re] using div_pos hx hd
  rw [ray, ofComplex_apply_of_im_pos hi]

theorem ray_im (hd : 0 < d) (hx : 0 < x) : (ray d x).im = x/d := by
  change ((ray d x : ℂ)).im = _
  rw [ray_val hd hx, Complex.I_mul_im, Complex.ofReal_re]

theorem ray_cont (hd : 0 < d) : ContinuousOn (ray d) (Set.Ioi 0) := by
  rw [isEmbedding_coe.continuousOn_iff]
  have hc : Continuous (fun x : ℝ => Complex.I * (x/d : ℝ)) := by fun_prop
  exact hc.continuousOn.congr fun _ hx => ray_val hd hx

theorem ray_top (hd : 0 < d) : Tendsto (ray d) atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  exact (tendsto_id.atTop_div_const hd).congr'
    ((eventually_gt_atTop (0:ℝ)).mono fun x hx => (ray_im hd hx).symm)

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

theorem rapid (hd : 0 < d) (f : CuspForm (Gamma0 N) 2) (r : ℝ) :
    (fun x => f (ray d x) - 0) =O[atTop] (· ^ r) := by
  obtain ⟨c, hc, ho⟩ := CuspFormClass.exp_decay_atImInfty' f
  simp only [sub_zero]
  apply (ho.comp_tendsto (ray_top hd)).trans
  apply Asymptotics.IsBigO.trans _ (isLittleO_exp_neg_mul_rpow_atTop (div_pos hc hd) r).isBigO
  apply EventuallyEq.isBigO
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Function.comp_apply, ray_im hd hx]
  congr 1
  ring

theorem ray_invert {w : ℂ} (he : fricke N f = -w • (f : ℍ → ℂ)) (x : ℝ) (hx : 0 < x) :
    f (ray (√N) (1/x)) = (w * (x ^ (2:ℝ) : ℝ)) • f (ray (√N) x) := by
  have hn := NeZero.pos N
  have hd : 0 < √N := by positivity
  have hd' : (√N : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : (√N : ℂ) ^ 2 = N := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)
  have hz : toReal (W N) • ray (√N) x = ray (√N) (1/x) := by
    apply UpperHalfPlane.ext
    rw [smul_W hn, ray_val hd hx, ray_val hd (one_div_pos.2 hx)]
    push_cast
    field_simp
    rw [hs, Complex.I_sq]
    ring
  have hf := congrFun he (ray (√N) x)
  rw [fricke, ← slash_rat, rat_slash_apply (pos_W hn), hz, det_W hn,
    denom_toReal, val_W hn, Pi.smul_apply, ray_val hd hx] at hf
  norm_num [smul_eq_mul] at hf ⊢
  rw [mul_pow, mul_pow, Complex.I_sq, div_pow, hs] at hf
  field_simp at hf ⊢
  linear_combination -hf

def completed (f : CuspForm (Gamma0 N) 2) : ℂ → ℂ :=
  mellin (fun x => f (ray (√N) x))

theorem fe {w : ℂ} (hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ)) :
    Differentiable ℂ (completed f) ∧
      ∀ s, completed f (2 - s) = w * completed f s := by
  have hn := NeZero.pos N
  have hd : 0 < √N := by positivity
  have hi := (f.holo'.continuous.comp_continuousOn (ray_cont hd)).locallyIntegrableOn
    (μ := volume) measurableSet_Ioi
  let P : WeakFEPair ℂ := {
    f := fun x => f (ray (√N) x)
    g := fun x => f (ray (√N) x)
    k := 2
    ε := w
    f₀ := 0
    g₀ := 0
    hf_int := hi
    hg_int := hi
    hk := by norm_num
    hε := hw
    h_feq := ray_invert he
    hf_top := rapid hd f
    hg_top := rapid hd f }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨?_, fun s => ?_⟩
  · change Differentiable ℂ (mellin P.f)
    rw [← hP.Λ_eq]
    exact hP.differentiable_Λ
  · have h := P.functional_equation s
    rw [hP.Λ_eq, hP.symm_Λ_eq, show (P.k : ℂ) = 2 from Complex.ofReal_ofNat _] at h
    exact h

def scale (N : ℕ) (s : ℂ) := (((2 * π / √N : ℝ) : ℂ))^(-s)

theorem completed_scale (s : ℂ) (f : CuspForm (Gamma0 N) 2) :
    completed f s = scale N s * mellin (fun x => f (ray (2*π) x)) s := by
  have hn := NeZero.pos N
  rw [scale, ← smul_eq_mul, ← mellin_comp_mul_left _ _ (by positivity), completed]
  congr 2
  ext x
  dsimp only [ray]
  rw [show (2*π / √N) * x / (2*π) = x / √N by field_simp]

theorem score_ray {g : ℍ → ℂ} {a} (ha : Score g a) (hx : 0 < x) :
    HasSum (fun n => a n * Real.exp (-(n : ℝ) * x)) (g (ray (2*π) x)) := by
  refine (ha _).congr_fun fun n => ?_
  rw [Function.Periodic.qParam, ray_val (by positivity) hx, ← Complex.exp_nat_mul,
    Complex.ofReal_exp]
  congr 2
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

variable {A : Atlas}

theorem equals_L (ha : Score f A.tune) {s : ℂ} (hs : 3/2 < s.re) :
    completed f s = scale N s * Complex.Gamma s * LSeries A.tune s := by
  rw [mul_assoc, completed_scale]
  congr 1
  have hm := hasSum_mellin (a := A.tune) (p := fun n => (n : ℝ)) (s := s)
    ?_ (by linarith) (fun _ hx => score_ray ha hx) ?_
  · apply hm.unique
    refine ((A.tune_summable hs).hasSum.mul_left _).congr_fun fun n => ?_
    rw [LSeries.term_def₀ A.tune_zero, Complex.cpow_neg, div_eq_mul_inv,
      Complex.ofReal_natCast, mul_assoc]
  · rintro (_|n)
    · exact Or.inl A.tune_zero
    · right; positivity
  · refine (A.tune_summable hs).norm.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split
    · next h => simp [h]
    · rfl

omit [NeZero N] in
theorem scale_eq (s) :
    scale N s = (N : ℂ) ^ (s/2) * (2*(π:ℂ))^(-s) := by
  have hn : (0:ℝ) ≤ N := by positivity
  have hx : 2*π / √N = (N : ℝ) ^ (-(1/2:ℝ)) * (2*π) := by
    rw [Real.rpow_neg hn, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    exact mul_comm ..
  rw [scale, hx, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity)
    (by positivity), ← Complex.cpow_mul_ofReal_nonneg hn]
  push_cast
  rw [show -(1/2) * -s = s/2 by ring]

private theorem nz (N : ℕ) [NeZero N] : ((2 * π / √N : ℝ) : ℂ) ≠ 0 := by
  have hn := NeZero.pos N
  exact_mod_cast (show (2*π / √N : ℝ) ≠ 0 by positivity)

theorem scale_ne (s) : scale N s ≠ 0 := by
  rw [scale, Complex.cpow_def_of_ne_zero (nz N)]
  exact Complex.exp_ne_zero _

def plain (f : CuspForm (Gamma0 N) 2) (s : ℂ) :=
  completed f s * (scale N s)⁻¹ * (Complex.Gamma s)⁻¹

theorem plain_diff (hd : Differentiable ℂ (completed f)) : Differentiable ℂ (plain f) := by
  have ds : Differentiable ℂ (scale N) :=
    differentiable_id.neg.const_cpow (Or.inl (nz N))
  exact (hd.mul (ds.inv (fun s => scale_ne s))).mul Complex.differentiable_one_div_Gamma

theorem plain_complete {s : ℂ} (hs : 0 < s.re) :
    completed f s = scale N s * Complex.Gamma s * plain f s := by
  have hg := Complex.Gamma_ne_zero_of_re_pos hs
  have hn : scale N s ≠ 0 := scale_ne s
  rw [plain]
  field_simp

theorem plain_eq (ha : Score f A.tune) {s : ℂ} (hs : 3/2 < s.re) :
    plain f s = LSeries A.tune s := by
  have hp : 0 < s.re := by linarith
  apply mul_left_cancel₀ (mul_ne_zero (scale_ne (N := N) s)
    (Complex.Gamma_ne_zero_of_re_pos hp))
  rw [← plain_complete hp, equals_L ha hs]

end Cadence
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Completion -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Cadence
open UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)

theorem Atlas.Strong.complete {A : Atlas} (ha : A.Strong) (E : WeierstrassCurve ℚ)
    (h : ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) =
      A.poly q) :
    ∃ L Λ, HW.IsCompletion E L Λ := by
  obtain ⟨N, hn⟩ := ha
  let : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, he⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨w, hw, he'⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases he with he | he
    · exact ⟨-1, Or.inr rfl, by simpa using he⟩
    · exact ⟨1, Or.inl rfl, by simpa using he⟩
  obtain ⟨hd, hf⟩ := fe (by rcases hw with rfl | rfl <;> simp) he'
  refine ⟨plain f, completed f, ⟨plain_diff hd, ?_⟩, hd, ⟨N, hn.pos, ?_⟩, w, hw, hf⟩
  · intro s hσ
    rw [plain_eq hs hσ]
    unfold HW.localFactor
    simp_rw [h]
    exact A.euler hσ
  · intro s hσ
    rw [← scale_eq]
    exact plain_complete hσ

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Flower -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Filter North UpperHalfPlane CongruenceSubgroup
variable {p : Nat.Primes} {M N r : ℕ} {t : Nat.Primes → ℤ_[p]}

theorem Step.level (hs : Step p N r t) (d : N ∣ M) : Step p M r t := by
  obtain ⟨f, hf⟩ := hs
  have hΓ : (Gamma0 M : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) ≤ Gamma0 N :=
    Subgroup.map_mono (OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma0_le d)
  exact ⟨{ toFun := f
           slash_action_eq' := fun γ h => f.slash_action_eq' γ (hΓ h)
           holo' := f.holo'
           bdd_at_cusps' := fun h => f.bdd_at_cusps' (h.mono hΓ) }, hf⟩

theorem Bud.level (h : Bud p N t) {k : ℕ} (d : N ∣ M * p.val^k) : Bud p M t := by
  intro r
  obtain ⟨e,h⟩ := h r
  refine ⟨k + e, h.level ?_⟩
  rw [pow_add, ← mul_assoc]
  exact mul_dvd_mul_right d _

theorem Bud.step (h : Bud p N t) (r k : ℕ) :
    ∃ e, k ≤ e ∧ Step p (N * p.val^e) r t := by
  obtain ⟨e,h⟩ := h r
  refine ⟨e+k, Nat.le_add_left .., h.level ?_⟩
  rw [pow_add, ← mul_assoc]
  exact dvd_mul_right ..

theorem Atlas.StrongAt.step {A : Atlas} (h : A.StrongAt N)
    (ht : ∀ᶠ q in cofinite, t q = A.trace q) (r : ℕ) :
    Step p N r t := by
  obtain ⟨f,hs,_⟩ := h.cusp
  let g : ModularForm (Gamma0 N) 2 := f
  let : NeZero N := ⟨h.pos.ne'⟩
  obtain ⟨u, hu, _⟩ := Tone.ofForm
    ((OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le_gamma1 N).trans (Gamma1_in_Gamma0 N)) g
  have hn (n : ℕ) : heard p g n = A.coeff n := by
    have hs' : Score u.val _ := hu.symm ▸ hs
    rw [heard, ← hu, congrFun (Tone.unique_notes hs') n, map_intCast]
  have hp : 0 ≤ (p : ℝ)⁻¹ ^ r := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  refine ⟨g, ?_, ?_⟩
  · rw [hn, coeff_one, Int.cast_one, sub_self, norm_zero]; exact hp
  obtain ⟨B, hb⟩ := large_iff.mp (A.often.and ht)
  refine ⟨B, fun q hq n _ _ => ?_⟩
  suffices heard p g (q.val*n) + (if q.val ∣ n then (q : QL p) * heard p g (n/q.val) else 0)
      = t q • heard p g n by rw [this, sub_self, norm_zero]; exact hp
  obtain ⟨hg,he⟩ := hb q hq
  rw [he, Algebra.smul_def, map_intCast, hn, hn, hn, coeff_rec, det, ite_eq_left hg]
  split <;> push_cast <;> ring

theorem Atlas.StrongAt.bud {A : Atlas} (h : A.StrongAt N)
    (ht : ∀ᶠ q in cofinite, t q = A.trace q) :
    Bud p N t :=
  fun r => ⟨0, by simpa using h.step ht r⟩

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Twist -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open OAI.NumberTheory.Transcendence.MixedTate.Modular Filter
open scoped Real

variable {M : ℕ} [NeZero M] {a : ℕ → ℂ}

theorem ripple (ha : a ∈ repertoire) (j : ZMod M) :
    (fun n : ℕ => a n * ZMod.stdAddChar (j * (n : ZMod M))) ∈ repertoire := by
  obtain ⟨f, hs⟩ := ha
  refine ⟨f.slash (Umat (j.val/M)), ?_⟩
  rw [Tone.val_slash]
  convert hs.shift (j.val/M) using 1
  funext n
  have hj := ZMod.stdAddChar_coe (N := M) ((j.val : ℤ) * n)
  push_cast at hj ⊢
  rw [ZMod.natCast_zmod_val] at hj
  rw [hj, ← Complex.exp_nat_mul]
  ring_nf

theorem filter_notes (ha : a ∈ repertoire) (c : ZMod M → ℂ) :
    (fun n : ℕ => c n * a n) ∈ repertoire := by
  obtain ⟨d,rfl⟩ := ZMod.dft.surjective c
  convert repertoire.sum_mem (t := Finset.univ)
    (fun j _ => repertoire.smul_mem (d j) (ripple ha (-j))) using 1
  funext n
  rw [ZMod.dft_apply, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul, Pi.smul_apply, neg_mul]
  ring

theorem rough_factorial (B n : ℕ) : Rough B n ↔ n.Coprime B.factorial := by
  constructor
  · exact fun h => Nat.coprime_of_dvd' fun q hp hd hd' =>
      (not_le_of_gt (h ⟨q,hp⟩ hd) (hp.dvd_factorial.mp hd')).elim
  · intro h q hd
    by_contra! hle
    exact q.2.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd (q.2.dvd_factorial.mpr hle))

namespace Atlas

variable {A D : Atlas} {B : ℕ}

theorem WeakMod.eventually_cut (ha : A.WeakMod) :
    ∀ᶠ B : ℕ in atTop, (fun n => (A.cut B n : ℂ)) ∈ repertoire := by
  obtain ⟨B, hB⟩ := A.weakMod_iff.mp ha
  filter_upwards [eventually_ge_atTop B] with b hb
  classical
  let : NeZero b.factorial := ⟨Nat.factorial_ne_zero b⟩
  convert filter_notes hB (fun j : ZMod b.factorial => if IsUnit j then 1 else 0) using 1
  funext n
  simp only [cut, ZMod.isUnit_iff_coprime, ← rough_factorial]
  by_cases h : Rough b n
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (h.mono hb), one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, Int.cast_zero]

theorem WeakMod.twist (ha : A.WeakMod)
    {F : Type*} [FunLike F (ZMod M) ℤ] [MonoidHomClass F (ZMod M) ℤ] (χ : F)
    (h : ∀ᶠ q in cofinite, D.trace q = χ q.val * A.trace q) : D.WeakMod := by
  have hu : ∀ᶠ q : Nat.Primes in cofinite, χ q.val ^ 2 = 1 := by
    filter_upwards [large_val M] with q hq
    have hc : IsUnit (q.val : ZMod M) := (ZMod.isUnit_iff_coprime ..).mpr <|
      q.2.coprime_iff_not_dvd.mpr fun hd => not_le_of_gt hq (Nat.le_of_dvd (NeZero.pos M) hd)
    rcases Int.isUnit_iff.mp (hc.map χ) with hp|hp <;> simp [hp]
  obtain ⟨b,hb⟩ := large_iff.mp <| h.and (hu.and (A.often.and D.often))
  obtain ⟨B,hA,hB⟩ := (ha.eventually_cut.and (eventually_ge_atTop b)).exists
  refine D.weakMod_iff.mpr ⟨B, ?_⟩
  convert filter_notes hA (fun j : ZMod M => (χ j : ℂ)) using 1
  funext n
  suffices D.cut B n = χ n * A.cut B n by rw [this, Int.cast_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [cut]
  split
  case isFalse => rw [mul_zero]
  next hr =>
    have hh := D.hear (fun n => χ n * A.coeff n) ?_ (Nat.pos_of_ne_zero hn) hr
    · simpa using hh.symm
    intro q hq m _ _
    obtain ⟨ht,hχ,hg,hg'⟩ := hb q (hB.trans_lt hq)
    rw [Nat.cast_mul, map_mul, coeff_rec, mul_sub, ht]
    simp only [smul_eq_mul]
    congr 1
    · ring
    split
    · next hd =>
        have he : χ m = χ q.val * χ ((m/q.val : ℕ) : ZMod M) := by
          rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
        rw [det, det, ite_eq_left hg, ite_eq_left hg', he, ← mul_assoc (χ q.val), ← sq, hχ]
        ring
    · rw [mul_zero]

theorem WeakMod.agree (ha : A.WeakMod)
    (h : ∀ᶠ q in cofinite, A.trace q = D.trace q) : D.WeakMod :=
  ha.twist (1 : ZMod 1 →* ℤ) (h.mono fun q hq => by simp [hq])

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Octagon -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open Gal North



class Octagon : Prop where
  bloom (p : Nat.Primes) (hp : p.val = 3) (r : GRes p) (adequate : r.Adequate) :
    ∃ (V : GRep p) (N : ℕ),
      V.bar = r ∧
      0 < N ∧ ¬ p.val ∣ N ∧
      Classic.Bud p N V.trFr ∧
      ∀ q ≠ p,
        V.FiniteAt q ∧
        (∀ g ∈ inertia q, V.rho (loc q g) = 1 ↔ r.rho (loc q g) = 1) ∧
        (r.Ur q → ¬ q.val ∣ N) ∧
        (r.Tame q → N.factorization q.val ≤ 2)

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Endgame -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal Reef Classic Filter
open Nat (Primes)

variable {p : Primes} {V : GRep p} {E : WeierstrassCurve ℚ} {A : Atlas}

theorem often_ur (e : A.Everywhere V) : ∀ᶠ q in cofinite, V.Ur q := by
  filter_upwards [A.often, eventually_cofinite_ne p] with q h n
  exact (e q n).ur.mp h



structure Spot (E : WeierstrassCurve ℚ) (V : GRep p) : Prop where
  realizes : Realizes E V
  adequate : V.Adequate
  mild : V.Mild
  often : ∀ᶠ q in cofinite, V.Ur q

def Ready (p : Primes) : Prop :=
  ∀ {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic] {V : GRep p},
    Spot E V → Signal p V.trFr

variable [E.IsElliptic] [E.IsShortNF]

theorem Ready.strong [Ledge] [Twist] [Concert] [Reverie] (r : Ready p) (hp : 2 < p.val)
    (m : Matches E A) (h : Clear p E) : A.Strong := by
  obtain ⟨V,v,a⟩ := h
  have ea := m p hp V v
  obtain ⟨W,d,nd,mi,ad,h⟩ := Twist.find hp V (often_ur ea)
  obtain ⟨z,hz,n,_,χ,hχ⟩ := turnVane d nd
  have nz : z ≠ 0 := fun eq => nd (Rat.cast_eq_zero.mp (hz.symm.trans (by rw [eq]; simp)))
  have split (g : GQ) : g z = z ∨ g z = -z :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,hz,map_ratCast])
  let D := short (d^2*E.a₄) (d^3*E.a₆)
  have : D.IsElliptic := short_ell _ _ (by focus (rename_i _ri0 _ri1 _ _ _ _ _; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 3 (Kron.push ℚ d (Kron.push ℚ E.a₄ (Kron.push ℚ E.a₆ (Kron.fallback ℚ)))); have _d1 := _d0.add; have _d2 := _d0.mul; have _d3 := Kron.interpret_atom 3 (Kron.push ℚ d (Kron.push ℚ E.a₄ (Kron.push ℚ E.a₆ (Kron.fallback ℚ)))); have _d4 := _d3 0 (Eq.refl true); have _d5 := Kron.Model.pow _d0; have _d6 := _d5 d (Kron.atom 0); have _d7 := _d2 (OfNat.ofNat 4) (Kron.basic.num 4); have _d8 := _d0.num; have _d9 := _d8 4; have _d10 := _d3 1 (Eq.refl true); have _d11 := _d2 (OfNat.ofNat 27) (Kron.basic.num 27); have _d12 := _d8 27; have _d13 := _d3 2 (Eq.refl true); Wind.boom (-OfNat.ofNat 1 * (OfNat.ofNat 4 * (d ^ OfNat.ofNat 2 * E.a₄) ^ OfNat.ofNat 3 + OfNat.ofNat 27 * (d ^ OfNat.ofNat 3 * E.a₆) ^ OfNat.ofNat 2)) (d * (d ^ 5 * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2))) (Wind.eqScale (-OfNat.ofNat 1) (OfNat.ofNat 4 * (d ^ OfNat.ofNat 2 * E.a₄) ^ OfNat.ofNat 3 + OfNat.ofNat 27 * (d ^ OfNat.ofNat 3 * E.a₆) ^ OfNat.ofNat 2) (Classical.byContradiction deny)) (Wind.neMul d (d ^ 5 * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) nd (Wind.neMul (d ^ 5) (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Wind.nePow d 5 nd) (short_nd E))) (Kron.Model.finish _d0 (d * (d ^ 5 * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) + -OfNat.ofNat 1 * (OfNat.ofNat 4 * (d ^ OfNat.ofNat 2 * E.a₄) ^ OfNat.ofNat 3 + OfNat.ofNat 27 * (d ^ OfNat.ofNat 3 * E.a₆) ^ OfNat.ofNat 2)) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice.plus) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 2)) Kron.Bin.one.twice))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 (d * (d ^ 5 * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2))) (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice.plus) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))))) (-OfNat.ofNat 1 * (OfNat.ofNat 4 * (d ^ OfNat.ofNat 2 * E.a₄) ^ OfNat.ofNat 3 + OfNat.ofNat 27 * (d ^ OfNat.ofNat 3 * E.a₆) ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 2)) Kron.Bin.one.twice)))) (_d2 d (Kron.atom 0) (d ^ 5 * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice.plus) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) _d4 (_d2 (d ^ 5) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice.plus) (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))) (_d6 Kron.Bin.one.twice.plus _d4) (_d1 (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (_d7 (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) _d9 (_d5 E.a₄ (Kron.atom 1) Kron.Bin.one.plus _d10)) (_d11 (E.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) _d12 (_d5 E.a₆ (Kron.atom 2) Kron.Bin.one.twice _d13))))) (_d2 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (OfNat.ofNat 4 * (d ^ OfNat.ofNat 2 * E.a₄) ^ OfNat.ofNat 3 + OfNat.ofNat 27 * (d ^ OfNat.ofNat 3 * E.a₆) ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 2)) Kron.Bin.one.twice))) (_d0.neg (OfNat.ofNat 1) (Kron.basic.num 1) (Kron.Model.one _d0)) (_d1 (OfNat.ofNat 4 * (d ^ OfNat.ofNat 2 * E.a₄) ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.plus)) (OfNat.ofNat 27 * (d ^ OfNat.ofNat 3 * E.a₆) ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 2)) Kron.Bin.one.twice)) (_d7 ((d ^ OfNat.ofNat 2 * E.a₄) ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.plus) _d9 (_d5 (d ^ OfNat.ofNat 2 * E.a₄) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.plus (_d2 (d ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) E.a₄ (Kron.atom 1) (_d6 Kron.Bin.one.twice _d4) _d10))) (_d11 ((d ^ OfNat.ofNat 3 * E.a₆) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 2)) Kron.Bin.one.twice) _d12 (_d5 (d ^ OfNat.ofNat 3 * E.a₆) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 2)) Kron.Bin.one.twice (_d2 (d ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) E.a₆ (Kron.atom 2) (_d6 Kron.Bin.one.plus _d4) _d13)))))) (Kron.Model.zero _d0) (Eq.refl true)))))
  have ha : (spread D QB).a₄ = z ^ 4 * (spread E QB).a₄ := by
    simp [spread,D,←hz,show (z ^ 2)^2 = z^4 by ring]
  have hb : (spread D QB).a₆ = z ^ 6 * (spread E QB).a₆ := by
    simp [spread,D,←hz,show (z ^ 2)^3 = z^6 by ring]
  have w : Realizes D W := by
    apply v.twist (scale z nz ha hb)
    intro g
    rcases split g with e | e
    · refine .inl ⟨(h z hz g).1 e, fun P => Pt.ext ?_ ?_ ?_⟩
      all_goals simp [x_scale,y_scale,e]
    · refine .inr ⟨(h z hz g).2 e, fun P => Pt.ext ?_ ?_ ?_⟩
      all_goals simp [x_scale,y_scale,sneg,e,show (-z)^3 = -(z^3) by ring]
  obtain ⟨B,mB,-⟩ := Ledge.matchPoly D
  have eb := mB p hp W w
  have spot : Spot D W := ⟨w, ad a, mi, often_ur eb⟩
  have weak := Reverie.weak hp (r spot) eb.traces
  apply Concert.upgrade (pervasive m)
  apply weak.twist χ
  filter_upwards [hχ,ea.traces,eb.traces] with q hq hx hy
  apply Int.cast_injective (α := ℤ_[p])
  rw [Int.cast_mul, ← hx, ← hy]
  unfold GRep.trFr GRep.tr
  rcases split (loc q (frob q)) with u|u
  · have e : χ q.val = 1 := by
      apply Int.cast_injective (α := QB)
      exact mul_right_cancel₀ nz (by rw [← hq,u,Int.cast_one,one_mul])
    rw [(h z hz _).1 u,e,Int.cast_one,one_mul]
  · have e : χ q.val = -1 := by
      apply Int.cast_injective (α := QB)
      exact mul_right_cancel₀ nz (by rw [← hq,u]; simp)
    rw [(h z hz _).2 u,e]
    simp

section Jump
variable [Seed.Octagon] [Sys.Jump]


theorem ready3 : Ready p3 := by
  intro E _ _ V s
  obtain ⟨W,N,he,pos,-,bud,away⟩ := Seed.Octagon.bloom p3 rfl V.bar s.adequate
  refine Sys.Jump.signal ?_ bud
  exact
    { prime := .inl rfl
      same := he
      adequate := s.adequate
      mild := s.mild
      good := s.often
      level := pos
      good_bound := fun q h u => Nat.factorization_eq_zero_of_not_dvd
        ((away q h).2.2.1 (he ▸ u.bar))
      inv_bound := fun e => absurd e (by decide)
      finite := fun _ q h => (away q h).1
      tame_bound := fun _ q h t => (away q h).2.2.2 (he ▸ t.bar) }

variable [Ledge] [Twist] [Concert] [Reverie] [Spinnaker]


theorem ready5 : Ready p5 := by
  intro E _ _ V s
  obtain ⟨D,_,_,c,W,w,e⟩ := Spinnaker.turn s.realizes
  obtain ⟨B,m,-⟩ := Ledge.matchPoly D
  have g := m p5 (by decide) W w
  obtain ⟨N,h⟩ := Ready.strong ready3 (by decide) m c
  refine Sys.Jump.signal ?_ (h.bud g.traces)
  exact
    { prime := .inr rfl
      same := e
      adequate := s.adequate
      mild := s.mild
      good := s.often
      level := h.pos
      good_bound := fun q n u => (h.good q).mp ((g q n).ur.mpr u)
      inv_bound := fun _ q n i => by
        by_cases hg : B.good q
        · rw [(h.good q).mp hg]; exact Nat.zero_le _
        · rw [(h.bad q hg).mp (((g q n).inv.mp i).resolve_left hg)]
      finite := fun u => absurd u (by decide)
      tame_bound := fun u => absurd u (by decide) }

end Jump

open Analytic

omit [E.IsShortNF] [E.IsElliptic] in
theorem Beacon.spill [Generic] (light : Beacon E) : Spill E Xcyc := by
  obtain ⟨D,_,_,hj,f⟩ := @Generic.curve _ (Classical.typeDecidableEq _)
  exact light Xcyc_root D hj f

variable [Ledge] [Concert] [Reverie] [Generic] [Jetty]

omit [E.IsShortNF] in
theorem Beacon.strong (light : Beacon E) (m : Matches E A) : A.Strong := by
  obtain ⟨P,h⟩ := light.spill
  obtain ⟨p,hp,-,V,v,i⟩ := dark_tate m 0
  exact Concert.upgrade (pervasive m) (Reverie.weak hp (Jetty.signal P h hp V v i)
    (m p hp V v).traces)

variable [Seed.Octagon] [Sys.Jump] [Twist] [Spinnaker]

theorem strongShort (m : Matches E A) : A.Strong := by
  by_cases h : Clear p3 E
  · exact Ready.strong ready3 (by decide) m h
  by_cases h' : Clear p5 E
  · exact Ready.strong ready5 (by decide) m h'
  exact Beacon.strong (Spinnaker.light h h') m

omit [E.IsShortNF] in
theorem strong (m : Matches E A) : A.Strong := by
  obtain ⟨c,_⟩ := E.exists_variableChange_isShortNF
  exact strongShort (m.change c rfl)





theorem modular (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ A : Atlas, A.Strong ∧ ∀ q : Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q := by
  obtain ⟨A,m,h⟩ := Ledge.matchPoly E
  exact ⟨A,strong m,h⟩

theorem completionExistence : CompletionExistence := by
  intro E hE
  obtain ⟨A,s,h⟩ := modular E
  exact s.complete E h
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Drift -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology



lemma inertia_cyclHat {q : Primes} {t} (ht : t ∈ inertia q) :
    cyclHat (loc q t) = Pi.mulSingle q (cycl q (loc q t)) := by
  funext r
  rw [cyclHat_apply]
  rcases eq_or_ne r q with rfl|ne
  · simp
  · simp [ne, cycl_unram ne ht]

variable (q : Primes)

lemma exists_glide : ∃ t : GLoc q,
    t * (frob q)⁻¹ ∈ inertia q ∧ cyclHat (loc q t) = primeHat q := by
  obtain ⟨t, ht, e⟩ := cycl_onto_inertia q (cycl q (loc q (frob q)))⁻¹
  refine ⟨t * frob q, by simpa using ht, ?_⟩
  funext r
  rw [cyclHat_apply, map_mul, map_mul]
  rcases eq_or_ne r q with rfl|ne
  · rw [e, inv_mul_cancel, primeHat_self]
  · rw [cycl_unram ne ht, one_mul]
    exact Units.ext ((cycl_frob ne).trans (primeHat_ne ne).symm)

def glide : GLoc q := (exists_glide q).choose

lemma glide_adjust :
    glide q * (frob q)⁻¹ ∈ inertia q := (exists_glide q).choose_spec.1

lemma glide_cyclHat :
    cyclHat (loc q (glide q)) = primeHat q := (exists_glide q).choose_spec.2

lemma glide_froben : Froben q (glide q) := by
  have e := (air_eq_one q).mpr (glide_adjust q)
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  rw [← air_eq_drift, e, air_eq_drift]
  exact froben_frob q

lemma glide_cycl : cycl q (loc q (glide q)) = 1 := by
  rw [← cyclHat_apply, glide_cyclHat, primeHat_self]

lemma glide_dpos :
    dpos ((hereG q (GL2.diagA (uniformizer q)))⁻¹) = cyclHat (loc q (glide q)) := by
  simp [glide_cyclHat]

lemma inertia_dpos {t} (ht : t ∈ inertia q) (k : Kq q)
    (e : k.det = cycl q (loc q t)) :
    dpos (hereK q k) = cyclHat (loc q t) := by
  rw [inertia_cyclHat ht, dpos_hereK, e]

lemma dpos_one {g : GA} (det : ∀ r, (evG r g).det = 1) : dpos g = 1 := by
  simpa using (drat_dpos_congr (g:=g) (h:=1) (by simp [det])).2

lemma dpos_local {x : Gq q} (hx : x.det = 1) : dpos (hereG q x) = 1 := by
  refine dpos_one (fun r => ?_)
  rcases eq_or_ne r q with rfl|ne <;> simp [*]
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Branches -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology



variable {q : Primes}


def Agree (x y : Gq q) : Prop := (x⁻¹ * y).c = 0

lemma agree_iff {x y : Gq q} : Agree x y ↔ x.a * y.c = x.c * y.a := by
  have h : (x⁻¹ * y).c = ((x.det⁻¹ : ℚ_[q]ˣ) : ℚ_[q]) * (x.a * y.c - x.c * y.a) := by
    rw [mul_c, inv_c, inv_d]; ring
  rw [Agree, h, mul_eq_zero, or_iff_right (Units.ne_zero _), sub_eq_zero]

lemma Agree.refl (x : Gq q) : Agree x x := by simp [Agree]

lemma Agree.symm {x y : Gq q} (h : Agree x y) : Agree y x := by
  rw [agree_iff] at *
  rw [mul_comm, ← h, mul_comm]

lemma kin_chart (x : Gq q) : ∃ (k : Kq q), Agree (kin q k) x ∧
    (∃ t, k = lower t ∨ k = turn * lower t) := by
  by_cases h : ‖x.c‖ ≤ ‖x.a‖
  · let t : ℤ_[q] := ⟨x.c / x.a, by change ‖x.c / x.a‖ ≤ 1; rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩
    refine ⟨lower t, agree_iff.mpr ?_, t, Or.inl rfl⟩
    by_cases z : x.a = 0
    · simpa [z] using h
    simp [GL2.lower, GL2.turn, t, z, div_mul_cancel₀]
  · have hc := lt_of_not_ge h
    have z := norm_pos_iff.mp ((norm_nonneg _).trans_lt hc)
    let t : ℤ_[q] := ⟨-(x.a / x.c), by change ‖-(x.a / x.c)‖ ≤ 1; rw [norm_neg, norm_div]; exact div_le_one_of_le₀ hc.le (norm_nonneg _)⟩
    refine ⟨turn * lower t, agree_iff.mpr ?_, t, Or.inr rfl⟩
    simp [GL2.lower, GL2.turn, t, z, div_mul_cancel₀]

lemma kin_cover (x : Gq q) :
    ∃ (k : Kq q), k.det = 1 ∧ ((kin q k)⁻¹ * x).c = 0 := by
  obtain ⟨k, e, t, h⟩ := kin_chart x
  exact ⟨k, by rcases h with rfl|rfl <;> simp, e⟩

lemma agree_kin {k h : Kq q} :
    Agree (kin q k) (kin q h) ↔ (k⁻¹ * h).c = 0 := by
  rw [Agree, ← map_inv, ← map_mul, kin_c]
  exact PadicInt.coe_eq_zero

lemma agree_flag {k h : Kq q} (e : Agree (kin q k) (kin q h)) (n : ℕ) :
    k⁻¹ * h ∈ flag q n := by rw [mem_flag, agree_kin.mp e, map_zero]



lemma edge_detect {A : Type*} [AddCommGroup A] (D : Gq q → Gq q → A)
    (chain : ∀ x y z, D x y + D y z = D x z)
    (line : ∀ x y, Agree x y → D x y = 0)
    (test : ∀ k : Kq q, k.det = 1 → D (kin q k) (kin q k * turn) = 0)
    (x y : Gq q) :
    D x y = 0 := by
  let S := fun z => D z (1 : Gq q)
  have same (x y) (h : Agree x y) : S x = S y :=
    (chain _ _ _).symm.trans (by rw [line x y h, zero_add])
  have rot (k : Kq q) (h : k.det = 1) : S (kin q k) = S (kin q k * turn) :=
    (chain _ _ _).symm.trans (by rw [test k h, zero_add])
  have turn1 : S (turn : Gq q) = S 1 := by simpa using (rot 1 (map_one _)).symm
  have all_zero (x) : S x = S 1 := by
    obtain ⟨k, e, t, r⟩ := kin_chart x
    refine (same _ _ e).symm.trans ((rot k (by rcases r with rfl|rfl <;> simp)).trans ?_)
    rcases r with rfl|rfl
    · exact (same _ _ (by rw [agree_iff]; simp)).trans turn1
    · exact same _ _ (by rw [agree_iff]; simp)
  exact (add_eq_right.mp ((chain x y 1).trans ((all_zero _).trans (all_zero _).symm)))
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Delta -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology










variable {q : Primes}
variable {W A : Type*} [AddCommGroup W] [AddCommGroup A]

structure Rectangle (J : AddSubgroup W) (D : W → Gq q → Gq q → A) : Prop where
  add {v w} : v ∈ J → w ∈ J → ∀ x y, D (v+w) x y = D v x y + D w x y
  chain {w} : w ∈ J → ∀ x y z, D w x y + D w y z = D w x z
  line {w} : w ∈ J → ∀ x y, (x⁻¹ * y).c = 0 → D w x y = 0

namespace Rectangle

variable {J : AddSubgroup W} {D : W → Gq q → Gq q → A}
variable (h : Rectangle J D) {v w : W}
include h

lemma zero (x y) : D 0 x y = 0 :=
  by simpa using (h.add J.zero_mem J.zero_mem x y).symm

lemma neg (hw : w ∈ J) (x y) : D (-w) x y = -D w x y := by
  rw [eq_neg_iff_add_eq_zero, ← h.add (J.neg_mem hw) hw, neg_add_cancel, h.zero]

lemma sub (hv : v ∈ J) (hw : w ∈ J) (x y) :
    D (v-w) x y = D v x y - D w x y := by
  rw [sub_eq_add_neg, h.add hv (J.neg_mem hw), h.neg hw, ← sub_eq_add_neg]

lemma nsmul (hw : w ∈ J) (n : ℕ) (x y) :
    D (n • w) x y = n • D w x y := by
  induction n with
  | zero => rw [zero_smul, zero_smul, h.zero]
  | succ n ih => rw [succ_nsmul, h.add (J.nsmul_mem hw _) hw, ih, ← succ_nsmul]

lemma rewrite_edge (hw : w ∈ J) {x y x' y'}
    (hx : Agree x x') (hy : Agree y y') :
    D w x y = D w x' y' := by
  have e := h.chain hw x y y'
  rw [h.line hw _ _ hy, add_zero] at e
  rw [e, ← h.chain hw x x' y', h.line hw _ _ hx, zero_add]

lemma diagonal (hw : w ∈ J) (t : ℚ_[q]ˣ) :
    D w (diagA t * 1) (diagA t * turn) = D w 1 turn :=
  h.rewrite_edge hw (by rw [agree_iff]; simp) (by rw [agree_iff]; simp)

lemma reverse (hw : w ∈ J) :
    D w (turn⁻¹ * 1) (turn⁻¹ * turn) = -D w 1 turn := by
  rw [mul_one, inv_mul_cancel, eq_neg_iff_add_eq_zero, h.chain hw]
  exact h.line hw _ _ (by simp)

lemma subdivide (hw : w ∈ J) (x y : ℚ_[q]) (e : x * y = 1) :
    D w ((upper x)⁻¹ * 1) ((upper x)⁻¹ * turn) +
    D w ((lower y)⁻¹ * 1) ((lower y)⁻¹ * turn) = D w 1 turn := by
  let k := (lower y)⁻¹ * 1
  rw [← h.chain hw 1 k turn]
  refine congrArg₂ _ (h.rewrite_edge hw ?_ ?_) (h.rewrite_edge hw (Agree.refl _) ?_)
  all_goals rw [agree_iff]; simp [k, inv_a, inv_b, inv_c, inv_d, e]

lemma detect (hw : w ∈ J)
    (test : ∀ k : Kq q, k.det = 1 →
      D w ((kin q k)⁻¹ * 1) ((kin q k)⁻¹ * turn) = 0)
    (x y) :
    D w x y = 0 :=
  edge_detect (D w) (h.chain hw) (h.line hw)
    (fun k hk => by simpa using test k⁻¹ (by simp [hk])) x y
end Rectangle
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

