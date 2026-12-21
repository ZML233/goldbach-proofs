import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part10
import Conjectures.Bsd.LfunctionRational.Part11
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Symbol -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


abbrev Symb (W : Type*) [AddCommGroup W] := Sect (Paths W)

namespace Symb

open scoped OnePoint

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V]

lemma ext {s t : Symb W} (h : ∀ g x y, s g x y = t g x y) : s = t :=
  Sect.ext fun g => Paths.ext (h g)

lemma eqv (s : Symb W) (γ : QG) (g : GA) (x y : P) :
    s (irat γ * g) (γ • x) (γ • y) = s g x y := by
  rw [Sect.equiv, Paths.shift_smul]

lemma rational (s : Symb W) (γ : QG) (g : GA) (x y : P) :
    s (irat γ * g) x y = s g (γ⁻¹ • x) (γ⁻¹ • y) := by
  rw [Sect.equiv, Paths.shift_apply]


def of (f : GA → P → P → W)
    (chain : ∀ g x y z, f g x y + f g y z = f g x z)
    (eqv : ∀ γ g x y, f (irat γ * g) (γ • x) (γ • y) = f g x y)
    (smooth : ∀ᶠ u in 𝓝 1, ∀ g x y, f (g * u) x y = f g x y) :
    Symb W where
  toFun g := ⟨_, chain g⟩
  equivariance γ g := Paths.ext fun x y => by
    rw [Paths.shift_apply]
    simpa using eqv γ g (γ⁻¹ • x) (γ⁻¹ • y)
  smooth := smooth.mono fun _ h g => Paths.ext (h g)


@[simp] lemma of_apply (f : GA → P → P → W) (c e h) (g x y) :
    of f c e h g x y = f g x y := rfl

def push (u : W →+ V) : Symb W →+ Symb V where
  toFun := Sect.map (Paths.map u) (by intros; rfl)
  map_zero' := Sect.ext fun _ => map_zero (Paths.map u)
  map_add' _ _ := Sect.ext fun _ => map_add (Paths.map u) _ _

@[simp] lemma push_apply (u : W →+ V) (s : Symb W) (g x y) :
    push u s g x y = u (s g x y) := rfl

lemma push_shift (u : W →+ V) (a : GA) (s : Symb W) :
    push u (a • s) = a • push u s := rfl

variable {R : Type*} [Semiring R] [Module R W] [Module R V]

def pushL (u : W →ₗ[R] V) : Symb W →ₗ[R] Symb V :=
  Sect.mapL (Paths.mapL u) (by intros; rfl)

@[simp] lemma pushL_apply (u : W →ₗ[R] V) (s : Symb W) (g x y) :
    pushL u s g x y = u (s g x y) := rfl

lemma pushL_shift (u : W →ₗ[R] V) (a : GA) (s : Symb W) :
    pushL u (a • s) = a • pushL u s := rfl

variable (R) in
def value (g : GA) (x y : P) : Symb W →ₗ[R] W where
  toFun s := s g x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma value_apply (g x y) (s : Symb W) : value R g x y s = s g x y := rfl

end Symb

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.SymH -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable (p : Primes) (t : Primes → ℤ_[p])



structure SymModel where
  carrier : Type
  [group : AddCommGroup carrier]
  [modl : Module ℤ_[p] carrier]
  [action : DistribMulAction GA carrier]
  val : carrier →ₗ[ℤ_[p]] Symb (Divs p)
  shift : ∀ (g : GA) x, val (g • x) = g • val x
  inj : Function.Injective val
  image : ∀ s, (∃ x, val x = s) ↔ Centered s ∧ Localized p t s

lemma exists_symModel : Nonempty (SymModel p t) := by
  let U := centeredSpace ℤ_[p] (Symb (Divs p)) ⊓ localSpace p t _
  have mem (s) : s ∈ U ↔ Centered s ∧ Localized p t s := Iff.rfl
  let : DistribMulAction GA U := {
    smul := fun g s =>
      ⟨g • s.val, (mem _).mpr (by
        obtain ⟨c,l⟩ := (mem _).mp s.property
        exact ⟨c.shift g,l.shift g⟩)⟩
    one_smul _ := Subtype.ext (one_smul _ _)
    mul_smul _ _ _ := Subtype.ext (mul_smul ..)
    smul_zero _ := Subtype.ext (smul_zero _)
    smul_add _ _ _ := Subtype.ext (smul_add ..)
  }
  exact ⟨{
    carrier := U
    val := U.subtype
    shift := fun _ _ => rfl
    inj := Subtype.val_injective
    image := fun _ => ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩
  }⟩


def symModel : SymModel p t :=
  Classical.choice (exists_symModel p t)


def SymH := (symModel p t).carrier

namespace SymH

instance : AddCommGroup (SymH p t) := (symModel p t).group
instance : Module ℤ_[p] (SymH p t) := (symModel p t).modl
instance : DistribMulAction GA (SymH p t) := (symModel p t).action

variable {p t}

def val : SymH p t →ₗ[ℤ_[p]] Symb (Divs p) := (symModel p t).val

lemma val_injective : Function.Injective (val (t := t)) := (symModel p t).inj

@[simp] lemma val_shift (g : GA) (x : SymH p t) : val (g • x) = g • x.val :=
  (symModel p t).shift _ _

lemma ext {x y : SymH p t} (h : val x = val y) : x = y :=
  val_injective h

instance : SMulCommClass GA ℤ_[p] (SymH p t) where
  smul_comm g r x := val_injective (by
    rw [val_shift, map_smul, map_smul, val_shift, smul_comm g r])

instance : AdSmooth (SymH p t) :=
  AdSmooth.of_injective val val_shift val_injective

lemma exists_val (s : Symb (Divs p)) :
    (∃ x : SymH p t, val x = s) ↔ Centered s ∧ Localized p t s :=
  (symModel p t).image s

def of (s : Symb (Divs p)) (c : Centered s) (l : Localized p t s) : SymH p t :=
  ((exists_val s).mpr ⟨c,l⟩).choose

@[simp] lemma val_of (s : Symb (Divs p)) (c : Centered s) (l : Localized p t s) :
    val (of s c l) = s :=
  ((exists_val s).mpr ⟨c,l⟩).choose_spec

variable (x : SymH p t)

lemma centered_val : Centered x.val :=
  ((exists_val _).mp ⟨x,rfl⟩).1

lemma localized_val : Localized p t x.val :=
  ((exists_val _).mp ⟨x,rfl⟩).2

lemma centered : Centered x :=
  (centered_map_iff val val_shift val_injective).mp x.centered_val

lemma localized : Localized p t x :=
  (localized_map_iff val val_shift val_injective).mp x.localized_val

@[simp] lemma stable_val (q : Primes) (U) :
    Stable q U x.val ↔ Stable q U x :=
  stable_map_iff _ val_shift val_injective

@[simp] lemma sph_val (q : Primes) :
    Sph q x.val ↔ Sph q x := x.stable_val _ _

@[simp] lemma fixed_val (L : Level) :
    Fixed L x.val ↔ Fixed L x :=
  fixed_map_iff _ val_shift val_injective

@[simp] lemma new_val (q : Primes) (n : ℕ) :
    New q n x.val ↔ New q n x :=
  new_map_iff _ val_shift val_injective

@[simp] lemma val_Hec (q : Primes) : val (Hec q x) = Hec q x.val :=
  map_Hec _ val val_shift x

@[simp] lemma val_Up (q : Primes) : val (Up q x) = Up q x.val :=
  map_Up _ val val_shift x

@[simp] lemma val_Lower (q : Primes) (n : ℕ) : val (Lower q n x) = Lower q n x.val :=
  map_Lower _ _ val val_shift x

end SymH

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Transport -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

variable (p : Primes) (t : Primes → ℤ_[p])
  {V : Type*} [AddCommGroup V] [DistribMulAction QG V]
  [Module ℤ_[p] V] [SMulCommClass QG ℤ_[p] V]
  (loop : V → (QG → Divs p) → Prop)

namespace SymH


structure IsBridge (f : SymH p t →ₗ[ℤ_[p]] Sect V) : Prop where
  shift : ∀ (g : GA) x, f (g • x) = g • f x
  injective : Function.Injective f
  image : ∀ s, (∃ x, f x = s) ↔ Centered s ∧ Localized p t s
  loops : ∀ x g, loop (f x g) (fun γ => x.val g ∞ (γ • ∞))

open scoped Classical in

def bridge : SymH p t →ₗ[ℤ_[p]] Sect V :=
  if h : ∃ f, IsBridge p t loop f then h.choose else 0

lemma bridge_shift (g : GA) (x : SymH p t) :
    bridge p t loop (g • x) = g • bridge p t loop x := by
  unfold bridge
  split
  · next h => exact h.choose_spec.shift g x
  · simp


lemma isBridge_bridge (h : ∃ f, IsBridge p t loop f) :
    IsBridge p t loop (bridge p t loop) := by
  rw [bridge, dite_eq_left h]
  exact h.choose_spec

variable (B : Type*) [Monoid B] [DistribMulAction B (Sect V)]

structure Compatible (ρ : B →* Module.End ℤ_[p] (SymH p t)) : Prop where
  shift : ∀ b (g : GA) x, ρ b (g • x) = g • ρ b x
  intertwine : ∀ b x, bridge p t loop (ρ b x) = b • bridge p t loop x

open scoped Classical in

def transport : B →* Module.End ℤ_[p] (SymH p t) :=
  if h : ∃ ρ, Compatible p t loop B ρ then h.choose else 1

lemma transport_shift (b : B) (g : GA) (x : SymH p t) :
    transport p t loop B b (g • x) = g • transport p t loop B b x := by
  unfold transport
  split
  · next h => exact h.choose_spec.shift ..
  · rfl

variable {p t loop}
variable [SMulCommClass B GA (Sect V)] [SMulCommClass B ℤ_[p] (Sect V)]

lemma exists_compatible (h : IsBridge p t loop (bridge p t loop)) :
    ∃ ρ, Compatible p t loop B ρ := by
  have e (b : B) (x : SymH p t) : ∃ y, bridge p t loop y = b • bridge p t loop x := by
    let f := DistribSMul.toLinearMap ℤ_[p] (Sect V) b
    have hf (g : GA) z : f (g • z) = g • f z := smul_comm b g z
    obtain ⟨c,l⟩ := (h.image _).mp ⟨x,rfl⟩
    exact (h.image _).mpr ⟨c.map f hf,l.map f hf⟩
  choose a ha using e
  let r (b : B) : Module.End ℤ_[p] (SymH p t) := {
    toFun := a b
    map_add' := fun _ _ => h.injective (by simp [ha])
    map_smul' := fun c x => h.injective (by simp [ha, smul_comm b c])
  }
  let m : B →* Module.End ℤ_[p] (SymH p t) := {
    toFun := r
    map_one' := LinearMap.ext fun x => h.injective (by simp [r,ha])
    map_mul' := fun _ _ => LinearMap.ext fun x => h.injective (by simp [r,ha,mul_smul])
  }
  exact ⟨m,
    fun b g x => h.injective (by simp [m,r,ha,h.shift,smul_comm b g]),
    ha⟩

variable {B}

lemma bridge_transport (h : IsBridge p t loop (bridge p t loop)) (b : B) (x : SymH p t) :
    bridge p t loop (transport p t loop B b x) = b • bridge p t loop x := by
  rw [transport, dite_eq_left (exists_compatible B h)]
  exact (exists_compatible B h).choose_spec.intertwine ..

end SymH

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.GermAPI -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint


class Germs : Prop where
  par_ext (p : Primes) {N : ℕ} (h : N ≠ 0)
    {f g : QG → Divs p} (hf : Par N f) (hg : Par N g) (e : GermEq f g) :
    ∀ x ∈ GammaQ N, f x = g x
  par_finite (p : Primes) {N : ℕ} (h : N ≠ 0)
    {f : QG → Divs p} (hf : Par N f) :
    ∃ n : ℕ, ∀ x ∈ GammaQ N, (p.val ^ n : ℕ) • f x = 0
  symbol_par {W : Type} [AddCommGroup W] {N : ℕ} {s : Symb W}
    (h : Fixed (Level.full N) s) (k : KA) :
    Par N (fun γ => s (ig k) ∞ (γ • ∞))
  bridge {p : Primes} {t : Primes → ℤ_[p]} (d : Diagnostic p t)
    {V : Type} [AddCommGroup V] [DistribMulAction QG V]
    [Module ℤ_[p] V] [SMulCommClass QG ℤ_[p] V]
    {loop : V → (QG → Divs p) → Prop} (h : LoopLaw p loop) :
    SymH.IsBridge p t loop (SymH.bridge p t loop)


end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Pattern -/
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

namespace FieldChart


def Pattern (N : ℕ) (f : QG → Divs p) (F : ℍ → ℂ) : Prop :=
  ∀ γ ∈ GammaQ N, ∀ τ : ℍ, F (γ • τ) = chime (f γ) * F τ

def Low (N k : ℕ) (f : QG → Divs p) : Prop :=
  ∀ γ ∈ GammaQ N, (p.val^k : ℕ) • f γ = 0

lemma Pattern.sub (h : Pattern N f F) (h' : Pattern N f G) :
    Pattern N f (F-G) := by
  intro γ hg τ
  rw [Pi.sub_apply,Pi.sub_apply,h γ hg,h' γ hg,mul_sub]

lemma Pattern.smul (h : Pattern N f F) (c : ℂ) : Pattern N f (c • F) := by
  intro γ hg τ
  rw [Pi.smul_apply,Pi.smul_apply,h γ hg,smul_eq_mul,smul_eq_mul,mul_left_comm]

lemma Pattern.loop (h : Pattern N f F) (r : Rooted N (p.val^k) x F)
    (rep : Rep (p.val^k) w x) : Loop w f :=
  loop_iff.mpr ⟨k,x,F,rep,r.light,r.holo,r.root,(eventually_GammaQ N).mono h⟩

variable [NeZero N] [Weighted]

lemma Rooted.pattern (r : Rooted N (p.val^k) x F) :
    ∃ f : QG → Divs p, Par N f ∧ Low N k f ∧ Pattern N f F := by
  have h (γ) (hg : γ ∈ GammaQ N) :
      ∃ d : Divs p, (p.val^k : ℕ) • d = 0 ∧ ∀ τ, F (γ • τ) = chime d * F τ := by
    obtain ⟨c,hc,e⟩ := r.dance hg
    obtain ⟨d,rfl⟩ := chime_root hc
    exact ⟨d,chime_injective (by rw [chime_nsmul,hc,chime_zero]),e⟩
  choose! f l d using h
  refine ⟨f,⟨?_,?_⟩,l,d⟩
  · intro γ hg δ hd
    obtain ⟨τ,ht⟩ := function_ne r.nonzero
    apply chime_injective
    apply mul_right_cancel₀ ht
    rw [← d _ (mul_mem hg hd),mul_smul,d γ hg,d δ hd,chime_add,mul_assoc]
  · intro γ hg z e
    obtain ⟨τ,ht⟩ := function_ne r.nonzero
    apply chime_injective
    apply mul_right_cancel₀ ht
    rw [← d γ hg,chime_zero,one_mul,r.parabolic hg e]

lemma Pattern.growth (h : Pattern N f F) (l : Low N k f) (hN : 3 ≤ N)
    (a : Lace N F) (ne : F ≠ 0) :
    ∃ w : V p, Rep (p.val^k) w (shape (F ^ (p.val ^ k))) ∧
      Rooted N (p.val^k) (shape (F ^ (p.val ^ k))) F ∧ Loop w f := by
  have r := a.grow hN (pp_nz p k) ne (fun γ hg τ => by
    rw [h γ hg,mul_pow,← chime_nsmul,l γ hg,chime_zero,one_mul])
  obtain ⟨w,rep⟩ := r.horiz.exists_rep p (NeZero.pos N)
  exact ⟨w,rep,r,h.loop r rep⟩

lemma Pattern.growth_at (h : Pattern N f F) (l : Low N k f) (hN : 3 ≤ N)
    (a : Lace N F) (ne : F ≠ 0) (loop : Loop w f) :
    Rep (p.val^k) w (shape (F ^ (p.val ^ k))) ∧
      Rooted N (p.val^k) (shape (F ^ (p.val ^ k))) F := by
  obtain ⟨v,rep,r,lv⟩ := h.growth l hN a ne
  obtain rfl := (loop.unique lv).mpr .rfl
  exact ⟨rep,r⟩

variable [Germs]

lemma Rooted.tight (r : Rooted N (p.val^k) x F)
    (rep : Rep (p.val^k) w x) (par : Par N f) (loop : Loop w f) :
    Low N k f ∧ Pattern N f F := by
  obtain ⟨g,pg,l,d⟩ := r.pattern
  have e := Germs.par_ext p (NeZero.ne N) par pg
    ((loop.unique (d.loop r rep)).mp rfl)
  exact ⟨fun γ hg => by rw [e γ hg,l γ hg],
    fun γ hg τ => by rw [e γ hg,d γ hg]⟩

lemma descent_light (p : Primes)
    (hx : Horiz (full N) (p.val^k) (x ^ (p.val^k))) (hl : Light x) :
    x ∈ full N := by
  have ne := pp_nz p k
  have r : Rooted N (p.val^k) (x ^ (p.val^k)) (face x) :=
    ⟨ne,hx,hl.pow _,hl.holo,(hl.face_pow _).symm⟩
  have par : Par N (0 : QG → Divs p) :=
    ⟨by simp, fun _ _ _ _ => rfl⟩
  have d := (r.tight (Rep.nth _ (by
    rintro rfl; exact hx.ne (zero_pow ne))) par Loop.zero).2
  rw [← hl.shape_face]
  exact shape_full (r.lace.weak (fun γ hg τ => by
    rw [d γ hg,Pi.zero_apply,chime_zero,one_mul]))

lemma descent (p : Primes)
    (hx : Horiz (full N) (p.val^k) (x ^ (p.val^k))) :
    x ∈ full N := by
  obtain ⟨d,md,_,dn,l⟩ := denominator_one x
  have m := full_mono (one_dvd N) md
  rw [← mul_div_cancel_right₀ x dn]
  exact div_mem (descent_light (k := k) p
    (by rw [mul_pow]; exact hx.mul (.nth m dn)) l) m

end FieldChart

theorem returnLaw [Weighted] [Germs] : ReturnLaw where
  descent := by
    intro p k N hN z hz
    have : NeZero N := ⟨by omega⟩
    exact descent p hz

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Cascade -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace Rain

open Auto Filter Topology UpperHalfPlane EisensteinSeries ModularForm
open scoped Matrix Manifold
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

abbrev Row := Fin 2 → ℤ
def Seed (b : Row → ℂ) := ∀ i, ‖b i‖ ≤ 1

variable (b : Row → ℂ)

def rain (τ : ℍ) : ℂ := ∑' i, b i * eisSummand 12 i τ

def stream := rain b * discriminant⁻¹

lemma strip (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ u, Summable u ∧ ∀ b, Seed b → ∀ τ ∈ verticalStrip A B,
      ∀ i, ‖b i * eisSummand 12 i τ‖ ≤ u i := by
  let z : ℍ := ⟨⟨A,B⟩,hB⟩
  refine ⟨_,(summable_one_div_norm_rpow (show (2:ℝ) < 12 by norm_num)).mul_left
    (r z ^ (-(12 : ℝ))), fun b hb τ ht i => ?_⟩
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans ?_
  rw [eisSummand,norm_zpow,← Real.rpow_intCast]
  simpa using summand_bound_of_mem_verticalStrip (show (0:ℝ) ≤ 12 by norm_num) i hB ht

variable {b} in
lemma rain_holo (h : Seed b) : MDiff (rain b) := by
  have hi : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  apply mdifferentiable_iff.mpr
  apply SummableLocallyUniformlyOn.differentiableOn
      (f := fun i z => b i * eisSummand 12 i (ofComplex z)) hi
  · apply SummableLocallyUniformlyOn_of_locally_bounded hi
    intro K hK hk
    obtain ⟨A,B,hB,p⟩ := subset_verticalStrip_of_isCompact
      (hk.image_of_continuousOn (fun _ hz =>
        (mdifferentiableAt_ofComplex (hK hz)).continuousAt.continuousWithinAt))
    obtain ⟨u,hu,q⟩ := strip A hB
    exact ⟨u,hu,fun i z hz => q b h _ (p ⟨z,hz,rfl⟩) i⟩
  · exact fun i z hz => ((eisSummand_extension_differentiableOn 12 i).differentiableAt
      (hi.mem_nhds hz)).const_mul _

def pushRow (i : Row) (γ : SG) : Row := i ᵥ* γ

lemma row_mul (i : Row) (γ δ : SG) : pushRow i (γ * δ) = pushRow (pushRow i γ) δ := by
  unfold pushRow; rw [Matrix.vecMul_vecMul]; rfl

lemma row_one (i : Row) : pushRow i 1 = i := by simp [pushRow]

def reindex (γ : SG) : Row ≃ Row where
  toFun i := pushRow i γ
  invFun i := pushRow i γ⁻¹
  left_inv i := by dsimp; rw [← row_mul,mul_inv_cancel,row_one]
  right_inv i := by dsimp; rw [← row_mul,inv_mul_cancel,row_one]

def chute (γ : SG) (i : Row) := b (pushRow i γ⁻¹)


lemma chute_adj (γ : SG) (i : Row) : chute b γ (pushRow i γ) = b i := by
  rw [chute,← row_mul,mul_inv_cancel,row_one]

lemma rain_action (γ : SG) (τ : ℍ) :
    rain b (γ • τ) = denom γ τ ^ (12:ℤ) * rain (chute b γ) τ := by
  rw [rain,rain,← tsum_mul_left,← (reindex γ).tsum_eq (fun i => _ * (chute b γ i * _))]
  apply tsum_congr
  intro i
  rw [eisSummand_SL2_apply,show reindex γ i = pushRow i γ from rfl,chute_adj]
  exact mul_left_comm ..

lemma stream_action (γ : SG) (τ : ℍ) :
    stream b (γ • τ) = stream (chute b γ) τ := by
  have e : discriminant (γ • τ) = denom γ τ ^ (12:ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn' CuspForm.discriminant (γ := γ) (by exact ⟨γ,rfl⟩) τ
  simp only [stream,Pi.mul_apply,Pi.inv_apply,e,rain_action,mul_inv_rev]
  have ne := denom_ne_zero γ τ
  field_simp

lemma stream_scalar {γ : SG} {c : ℂ} (h : ∀ i, chute b γ i = c * b i) (τ : ℍ) :
    stream b (γ • τ) = c * stream b τ := by
  have e : rain (chute b γ) τ = c * rain b τ := by
    simp only [rain,h,mul_assoc,tsum_mul_left]
  rw [stream_action,stream,stream,Pi.mul_apply,Pi.mul_apply,e,mul_assoc]

variable {b} (h : Seed b)
include h

lemma Seed.chute (γ : SG) : Seed (chute b γ) := fun _ => h _

lemma stream_holo : MDiff (stream b) := (rain_holo h).mul weakDinv.holo

open ModularGroup

lemma rain_bounded : IsBoundedAtImInfty (rain b) := by
  obtain ⟨u,hu,q⟩ := strip 1 one_pos
  refine isBoundedAtImInfty_iff.mpr ⟨∑' i, u i,1,fun τ ht => ?_⟩
  obtain ⟨n,hn⟩ := ModularGroup_T_zpow_mem_verticalStrip τ Nat.zero_lt_one
  rw [Nat.cast_one,Nat.cast_one,one_mul] at hn
  have d (k : ℤ) (z : ℍ) : denom (show SG from T ^ k) z = 1 := by simp [denom, -map_zpow, coe_T_zpow]
  rw [← inv_smul_smul (T^n) τ,← zpow_neg,rain_action,d,one_zpow,one_mul]
  exact tsum_of_norm_bounded hu.hasSum (q _ (h.chute _) _ (verticalStrip_anti_right _ ht hn))

lemma stream_slow : Slow (stream b) := by
  obtain ⟨n,hn⟩ := weakDinv.expands.slow
  exact ⟨n,by rw [stream,mul_assoc]; exact (rain_bounded h).mul hn⟩

lemma stream_tilt (γ : SG) : Slow (FieldChart.tilt (stream b) γ) := by
  have e : FieldChart.tilt (stream b) γ = stream (chute b γ⁻¹) := by
    funext τ; rw [FieldChart.tilt,← map_inv,sgQ_smul,stream_action]
  rw [e]
  exact stream_slow (h.chute _)

omit h

def south : Row := ![0,1]

private def high (n : ℕ) : ℍ := ⟨⟨0,n+1⟩,by simp; positivity⟩

private lemma drop (i : Row) (hi : i 0 ≠ 0) :
    Tendsto (fun n => eisSummand 12 i (high n)) atTop (𝓝 0) := by
  let L (n : ℕ) : ℂ := i 0 * (high n : ℂ) + i 1
  have g : Tendsto (fun n => |(L n).im|) atTop atTop := by
    have p : (0 : ℝ) < |(i 0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
    have a (n : ℕ) := abs_of_nonneg (show (0 : ℝ) ≤ n+1 by positivity)
    simpa [L,high,UpperHalfPlane.im,abs_mul,a] using
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop p
  have t := tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp
      (tendsto_atTop_mono (fun n => Complex.abs_im_le_norm (L n)) g))
  change Tendsto (fun n => L n ^ (-↑(12 : ℕ) : ℤ)) _ _
  simp only [zpow_neg,zpow_natCast]
  simpa using t.pow 12

private lemma tail (i : Row) (h : i 0 = 0 → b i = 0 ∨ b i = 1)
    (hs : i = south → b i = 1) :
    ∃ c : ℂ, 0 ≤ c.re ∧ (i = south → c = 1) ∧
      Tendsto (fun n => b i * eisSummand 12 i (high n)) atTop (𝓝 c) := by
  by_cases e : i = south
  · exact ⟨1,by simp,fun _ => rfl,by rw [hs e]; simp [e,south,eisSummand]⟩
  by_cases hi : i 0 = 0
  · rcases h hi with t|t
    · exact ⟨0,by simp,by simp [e],by simp [t]⟩
    · refine ⟨↑((i 1 : ℝ) ^ (-(12:ℤ))),?_,by simp [e],?_⟩
      · rw [Complex.ofReal_re,zpow_neg,inv_nonneg]
        exact Even.zpow_nonneg (by decide) _
      · simp [t,eisSummand,hi]
  · exact ⟨0,by simp,by simp [e],by simpa using (drop i hi).const_mul (b i)⟩

include h

lemma stream_ne (hp : ∀ i, i 0 = 0 → b i = 0 ∨ b i = 1)
    (hs : b south = 1) :
    stream b ≠ 0 := by
  intro he
  choose c hc hs' t using (fun i => tail i (hp i) (by rintro rfl; exact hs))
  obtain ⟨u,hu,g⟩ := strip 1 one_pos
  have m n := g b h (high n) (by
    change |(0 : ℝ)| ≤ 1 ∧ 1 ≤ (n : ℝ) + 1
    simp)
  have s : Summable c := hu.of_norm_bounded (fun i =>
    le_of_tendsto' (t i).norm (fun n => m n i))
  have e (τ) : rain b τ = 0 := by
    simpa [stream,discriminant_ne_zero] using congrFun he τ
  have l : Tendsto (fun n => rain b (high n)) atTop (𝓝 (∑' i, c i)) :=
    tendsto_tsum_of_dominated_convergence hu t (Eventually.of_forall m)
  simp only [e] at l
  have z := tendsto_nhds_unique l tendsto_const_nhds
  have r := Complex.hasSum_re s.hasSum
  have p := r.summable.le_tsum south (fun j _ => hc j)
  rw [hs' _ rfl,r.tsum_eq,z] at p
  norm_num at p

end Rain
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.FG -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma sg_fg : Group.FG SG :=
  Group.fg_iff.mpr ⟨_,SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩

instance (N : ℕ) [NeZero N] : Group.FG (GammaQ N) := by
  have := sg_fg
  let u : CongruenceSubgroup.Gamma N →* GammaQ N :=
    (sgQ.comp (Subgroup.subtype _)).codRestrict _ fun γ => (GammaQ_compat ..).mpr γ.property
  apply Group.fg_of_surjective (f := u)
  rintro ⟨x,h⟩
  obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ h
  exact ⟨⟨γ,(GammaQ_compat ..).mp h⟩,rfl⟩

lemma GammaQ_fg (N : ℕ) [NeZero N] : (GammaQ N).FG :=
  (Group.fg_iff_subgroup_fg _).mp inferInstance

lemma gamma_bound (p : Primes) {N : ℕ} (hN : N ≠ 0)
    (f : QG → Divs p)
    (h : ∀ γ ∈ GammaQ N, ∀ δ ∈ GammaQ N, f (γ * δ) = f γ + f δ) :
    ∃ n : ℕ, ∀ x ∈ GammaQ N, (p.val ^ n : ℕ) • f x = 0 := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨s,e,hs⟩ := (Submonoid.fg_iff _).mp ((Subgroup.fg_iff_submonoid_fg _).mp (GammaQ_fg N))
  have m {x : QG} : x ∈ Submonoid.closure s ↔ x ∈ GammaQ N := by rw [e]; rfl
  have t : ∀ᶠ n : ℕ in atTop, ∀ x ∈ s, (p.val ^ n : ℕ) • f x = 0 := by
    rw [hs.eventually_all]
    intro x _
    obtain ⟨n,hn⟩ := Divs.torsion p (f x)
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [← Nat.sub_add_cancel hk, pow_add, mul_smul, hn, smul_zero]
  obtain ⟨n,hn⟩ := t.exists
  use n
  intro x hx
  rw [← m] at hx
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact hn x hx
  | one =>
    have e : f 1 = 0 := by
      simpa using (h _ (Subgroup.one_mem _) _ (Subgroup.one_mem _)).symm
    rw [e, smul_zero]
  | mul x y hx hy a b => rw [h _ (m.mp hx) _ (m.mp hy), smul_add, a, b, add_zero]

lemma par_finite (p : Primes) {N : ℕ} (h : N ≠ 0)
    {f : QG → Divs p} (hf : Par N f) :
    ∃ n : ℕ, ∀ x ∈ GammaQ N, (p.val ^ n : ℕ) • f x = 0 :=
  gamma_bound p h _ hf.mul

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Shield -/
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

namespace FieldChart

structure Shield (N k : ℕ) (w : V p) (x : X) : Prop where
  rep : Rep (p.val^k) w x
  horiz : Horiz (full N) (p.val^k) x
  light : Light x

lemma shield_of (rep : Rep (p.val^k) w x)
    (hx : Horiz (full N) (p.val^k) x) :
    ∃ y, Shield N k w y := by
  obtain ⟨d,md,l,dn,l'⟩ := denominator_one x
  refine ⟨_,rep.shift dn,hx.mul (.nth (full_mono (one_dvd N) md) dn),?_⟩
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (pp_nz p k)
  rw [e,pow_succ',← mul_assoc]
  exact l'.mul (l.pow i)

lemma shield_for [ReturnLaw] (hN : 3 ≤ N) (h : At N w)
    (hk : (p.val^k : ℕ) • w = 0) :
    ∃ y, Shield N k w y := by
  obtain ⟨_,rep,hx⟩ := h.rep hN hk
  exact shield_of rep hx

lemma Shield.root (s : Shield N k w x) : ∃ F, Rooted N (p.val^k) x F :=
  Rooted.make (pp_nz p k) s.horiz s.light

variable [NeZero N]


lemma Shield.character [Weighted] (s : Shield N k w x) :
    ∃ f, Par N f ∧ Low N k f ∧ Loop w f := by
  obtain ⟨F,r⟩ := s.root
  obtain ⟨f,pf,l,d⟩ := r.pattern
  exact ⟨f,pf,l,d.loop r s.rep⟩

lemma loop_total [Weighted] (w : V p) :
    ∃ M, M ≠ 0 ∧ ∃ f, Par M f ∧ Loop w f := by
  obtain ⟨M,hM,k,x,rep,h⟩ := at_cover w
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨_,s⟩ := shield_of rep h
  obtain ⟨f,pf,_,d⟩ := s.character
  exact ⟨M,hM.ne',f,pf,d⟩

variable (p N)


lemma finite_shield [Weighted] (k : ℕ) :
    Set.Finite {w : V p | ∃ x, Shield N k w x} := by
  obtain ⟨s,e,hs⟩ := (Submonoid.fg_iff _).mp
    ((Subgroup.fg_iff_submonoid_fg _).mp (GammaQ_fg N))
  have m {γ} : γ ∈ Submonoid.closure s ↔ γ ∈ GammaQ N := by rw [e]; rfl
  let W := {w : V p | ∃ x, Shield N k w x}
  choose f hf lf l using (fun i : W => i.property.choose_spec.character)
  let cod := {x : Divs p | (p.val^k : ℕ) • x = 0}
  have : Finite s := hs
  have : Finite cod := Divs.finite_torsion p k
  let g (i : W) (a : s) : cod := ⟨f i a,lf i _ (m.mp (Submonoid.subset_closure a.prop))⟩
  change Finite W
  apply Finite.of_injective g
  intro i j eq
  apply Subtype.ext
  apply ((l i).unique (l j)).mpr
  filter_upwards [eventually_GammaQ N] with γ hg
  rw [← m] at hg
  induction hg using Submonoid.closure_induction with
  | mem a ha => exact congrArg Subtype.val (congrFun eq ⟨a,ha⟩)
  | one =>
      have h (i : W) : f i 1 = 0 := (hf i).vanishes _ (one_mem _) (↑(0:ℚ)) (one_smul ..)
      exact (h i).trans (h j).symm
  | mul a b ha hb ea eb =>
      rw [(hf i).mul a (m.mp ha) b (m.mp hb),(hf j).mul a (m.mp ha) b (m.mp hb),ea,eb]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Bottom -/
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

namespace FieldChart

def Cover (x : X) (B : ℝ) : Prop :=
  ∀ γ, far (sgAct γ x) ≤ B

lemma cover_exists (x : X) : ∃ B, 1 ≤ B ∧ Cover x B := by
  obtain ⟨B,hB⟩ := ((finite_sg_orbit x).image far).bddAbove
  exact ⟨max 1 B,le_max_left .., fun γ =>
    (hB (Set.mem_image_of_mem far ⟨γ,rfl⟩)).trans (le_max_right ..)⟩

variable [NeZero N] {B : ℝ}

lemma shell_large (hl : Light x) (hn : x ≠ 0) :
    1 ≤ far (∏ y ∈ shell x, y) := by
  by_contra! h
  have l : Light (∏ y ∈ shell x, y) := lightAlg.prod_mem (by
    intro y hy
    obtain ⟨γ,rfl⟩ := mem_shell.mp hy
    exact hl.rat _)
  have ne : ∏ y ∈ shell x, y ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro y hy
    obtain ⟨γ,rfl⟩ := mem_shell.mp hy
    exact (map_ne_zero _).mpr hn)
  obtain ⟨c,hc⟩ := l.constant_level_one (full_one_iff.mpr <| by
    intro γ; rw [map_prod]; exact prod_shell id _ γ) h.le
  rw [← hc] at ne h
  exact h.ne (far_const ((map_ne_zero _).mp ne))

lemma cover_lower (N : ℕ) [NeZero N] (hb : 1 ≤ B) :
    ∃ i : ℤ, ∀ x ∈ full N, Light x → x ≠ 0 → Cover x B → notch N ^ i ≤ far x := by
  classical
  obtain ⟨s,hs⟩ := finite_sg N
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B ^ s.card) (notch_gt N)
  refine ⟨-(k:ℤ),fun x hx hl hn c => ?_⟩
  have size : ((shell x).erase x).card ≤ s.card := by
    refine (Finset.card_le_card (Finset.erase_subset ..)).trans ?_
    have sub := shell_subset hx hs
    rw [← Finset.coe_image,Finset.coe_subset] at sub
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  rw [zpow_neg,zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos (one_pos.trans (notch_gt N)) k)]
  apply (shell_large hl hn).trans
  rw [map_prod, ← Finset.mul_prod_erase _ _ (mem_shell_self _)]
  apply mul_le_mul_of_nonneg_left _ (far.nonneg _)
  refine le_trans ?_ ((pow_le_pow_right₀ hb size).trans hk.le)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun y _ => far.nonneg y)
  intro y hy
  obtain ⟨γ,rfl⟩ := mem_shell.mp (Finset.mem_of_mem_erase hy)
  exact c γ

structure Bottom (N k : ℕ) (w : V p) (x : X) (B : ℝ) : Prop extends Shield N k w x where
  cover : Cover x B
  clean : shine x = 1
  minimal {y : X} : Shield N k w y → Cover y B → far x ≤ far y

omit [NeZero N] in
lemma Shield.clean (s : Shield N k w x) (cx : Cover x B) :
    ∃ y, Shield N k w y ∧ Cover y B ∧ shine y = 1 ∧ far y = far x := by
  let d := (shine x)⁻¹
  have xn := (map_ne_zero shine).mpr s.rep.ne
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq d (Nat.pos_of_ne_zero (pp_nz p k))
  have dn : d ≠ 0 := inv_ne_zero xn
  have cn : constX c ≠ 0 := (map_ne_zero _).mpr (fun h => dn (by rw [← hc,h,zero_pow (pp_nz p k)]))
  refine ⟨x * constX d, ?_,?_,?_,by rw [map_mul,far_const dn,mul_one]⟩
  · rw [← hc,map_pow]
    exact ⟨s.rep.shift cn,s.horiz.mul (.nth (constX_mem_full ..) cn),
      s.light.mul ((Light.const _).pow _)⟩
  · intro γ
    rw [sgAct,map_mul,ratAct_const,map_mul,far_const dn,mul_one]
    exact cx γ
  · rw [map_mul,shine_const]
    exact mul_inv_cancel₀ xn

lemma Shield.bottom (s : Shield N k w x) :
    ∃ y B, Bottom N k w y B := by
  obtain ⟨B,hb,cx⟩ := cover_exists x
  let P := fun i : ℤ => ∃ y, Shield N k w y ∧ Cover y B ∧ far y = notch N ^ i
  obtain ⟨low,b⟩ := cover_lower N hb
  have bd (i) : P i → low ≤ i := by
    rintro ⟨y,sy,cy,e⟩
    rw [← (zpow_right_strictMono₀ (notch_gt N)).le_iff_le, ← e]
    exact b y sy.horiz.mem sy.light sy.rep.ne cy
  obtain ⟨j,hj⟩ := far_range s.horiz.mem s.rep.ne
  obtain ⟨i,⟨y,sy,cy,ey⟩,m⟩ := Int.exists_least_of_bdd ⟨low,bd⟩ ⟨j,x,s,cx,hj⟩
  obtain ⟨z,sz,cz,nz,ez⟩ := sy.clean cy
  refine ⟨z,B,sz,cz,nz,fun {u} su cu => ?_⟩
  obtain ⟨a,ea⟩ := far_range su.horiz.mem su.rep.ne
  rw [ez,ey,ea]
  exact (zpow_right_strictMono₀ (notch_gt N)).monotone (m a ⟨u,su,cu,ea⟩)

open HahnSeries

private def mass (a : Series) := mag a.orderTop

private lemma mass_pos (a) : 0 ≤ mass a := mag_nonneg _

private lemma mass_mul (a b) : mass (a*b) = mass a * mass b := by
  rw [mass,orderTop_mul,mag_add]; rfl

private lemma mass_pow (a) (n : ℕ) : mass (a^n) = mass a ^ n := by
  induction n with
  | zero => simp [mass,mag_zero]
  | succ n ih => rw [pow_succ,pow_succ,mass_mul,ih]

private lemma mass_C {c : ℂ} (hc : c ≠ 0) : mass (C c) = 1 := by
  rw [mass,C_apply,orderTop_single hc,WithTop.coe_zero,mag_zero]

private lemma mass_sub (a b) : mass (a-b) ≤ max (mass a) (mass b) := by
  unfold mass
  rw [← mag_strictAnti.antitone.map_min]
  exact mag_strictAnti.antitone min_orderTop_le_orderTop_sub

private lemma mass_ne {a} (h : 0 < mass a) : a ≠ 0 := by
  rintro rfl
  simp [mass,mag_top] at h

private lemma mass_order {a b} (ha : 0 < mass a) (h : mass a = mass b) :
    a.order = b.order := by
  have e := mag_strictAnti.injective h
  rwa [← order_eq_orderTop_of_ne_zero (mass_ne ha),
    ← order_eq_orderTop_of_ne_zero (mass_ne (ha.trans_eq h)), WithTop.coe_eq_coe] at e

private lemma mass_cancel {a b} (ha : 0 < mass a) (h : mass a = mass b) :
    ∃ c : ℂ, c ≠ 0 ∧ mass (a-C c*b) < mass a := by
  have an := leadingCoeff_eq_zero.not.mpr (mass_ne ha)
  have bn := leadingCoeff_eq_zero.not.mpr (mass_ne (ha.trans_eq h))
  let c := a.leadingCoeff / b.leadingCoeff
  have cn : c ≠ 0 := div_ne_zero an bn
  have m : mass a = mass (C c*b) := by rw [mass_mul,mass_C cn,one_mul,h]
  have e : a.leadingCoeff = (C c*b).leadingCoeff := by
    rw [leadingCoeff_mul]
    simp [c,bn]
  refine ⟨c,cn,lt_of_le_of_ne ((mass_sub _ _).trans (max_le le_rfl m.symm.le)) (fun t => ?_)⟩
  rw [leadingCoeff_eq,leadingCoeff_eq,← mass_order ha m] at e
  exact leadingCoeff_eq_zero.not.mpr (mass_ne (ha.trans_eq t.symm))
    (by rw [leadingCoeff_eq,← mass_order ha t.symm,coeff_sub,e,sub_self])

private def toneSeries (N : ℕ) [NeZero N] (F : ℍ → ℂ) : Series :=
  widen N (expansion N F)

private def burden (N : ℕ) [NeZero N] (F : ℍ → ℂ) : ℝ :=
  mass (toneSeries N F)

private lemma Lace.series_sub (h : Lace N F) (g : Lace N G) (c : ℂ) :
    toneSeries N (F - c • G) = toneSeries N F - C c * toneSeries N G := by
  have e : c • G = (fun _ => c) * G := rfl
  unfold toneSeries
  rw [e,(h.expands.has.sub ((HasExpansion.C c).mul g.expands.has)).eq,
    map_sub,map_mul,widen_C]

private lemma Lace.burden_sub (h : Lace N F) (g : Lace N G) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    burden N (F - c • G) ^ n ≤ max (burden N F ^ n) (burden N G ^ n) := by
  unfold burden
  have m := mass_sub (toneSeries N F) (C c * toneSeries N G)
  rw [← h.series_sub g c,mass_mul,mass_C hc,one_mul] at m
  refine (pow_le_pow_left₀ (mass_pos _) m n).trans ?_
  rcases max_choice (mass (toneSeries N F)) (mass (toneSeries N G)) with e|e
  · rw [e]; exact le_max_left ..
  · rw [e]; exact le_max_right ..

variable [Weighted]

private lemma Rooted.burden_pow {n} (r : Rooted N n x F) :
    burden N F ^ n = far x := by
  rw [far_def,r.lace.read r.horiz.mem r.light r.root,map_pow,burden,← mass_pow]; rfl

omit [NeZero N] [Weighted] in
private lemma Rooted.prop_eq {n} (r : Rooted N n x F) (t : Rooted N n y G)
    (hx : shine x = 1) (hy : shine y = 1) (c : ℂ) (e : F = c • G) : x = y := by
  have l := (Light.const (c^n)).mul t.light
  have he : x = constX (c^n) * y := by
    rw [← r.light.shape_face,← l.shape_face,
      (Light.const _).face_mul t.light,face_const,← r.root,← t.root,e]
    congr 1
    funext z
    exact mul_pow ..
  rw [he,map_mul,shine_const,hy,mul_one] at hx
  rw [he,hx,map_one,one_mul]

lemma Bottom.rigid [Germs] (hN : 3 ≤ N) (b : Bottom N k w x B)
    (s : Shield N k w y) (c : Cover y B) (hy : shine y = 1)
    (e : far x = far y) : x = y := by
  obtain ⟨F,r⟩ := b.toShield.root
  obtain ⟨G,t⟩ := s.root
  obtain ⟨f,pf,l,d⟩ := r.pattern
  have loop := d.loop r b.rep
  have d' := (t.tight s.rep pf loop).2
  have xp := far.pos b.rep.ne
  rw [← r.burden_pow] at xp e
  rw [← t.burden_pow] at e
  have hb : burden N F = burden N G :=
    (pow_left_inj₀ (mass_pos _) (mass_pos _) (pp_nz p k)).mp e
  have hp : 0 < burden N F := lt_of_not_ge fun h =>
    xp.ne' (by rw [h.antisymm (mass_pos _),zero_pow (pp_nz p k)])
  obtain ⟨z,zn,ez⟩ := mass_cancel hp hb
  apply r.prop_eq t b.clean hy z
  rw [← sub_eq_zero]
  by_contra hn
  obtain ⟨rep,q⟩ := (d.sub (d'.smul z)).growth_at l hN
    (r.lace.sub (t.lace.smul z)) hn loop
  have m := b.minimal (y := _) ⟨rep,q.horiz,q.light⟩ (by
    intro γ
    rw [← (q.rotate γ).burden_pow]
    have a := (r.rotate γ).lace.burden_sub (t.rotate γ).lace zn (p.val^k)
    rw [(r.rotate γ).burden_pow,(t.rotate γ).burden_pow] at a
    exact a.trans (max_le (b.cover γ) (c γ)))
  rw [← q.burden_pow,← r.burden_pow] at m
  rw [← r.lace.series_sub t.lace z] at ez
  exact (pow_lt_pow_left₀ ez (mass_pos _) (pp_nz p k)).not_ge m

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Furl -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {p : Primes} {n : ℕ} {w : V p} {x : X}

namespace Radicals

variable {a : CX}

structure Extend (a : CX) (f : Ω →+* Ω) : Prop where
  lift (x : X) : f (liftX x) = liftX (a • x)

private lemma extend_aux {L : Type} [Field L] [IsAlgClosed L] (i : X →+* L) :
    ∃ f : Ω →+* L, ∀ x, f (liftX x) = i x := by
  let := i.toAlgebra
  let g : Ω →ₐ[X] L := IsAlgClosed.lift
  exact ⟨g.toRingHom,g.commutes⟩

lemma extend (a : CX) : ∃ f, Extend a f := by
  obtain ⟨f,h⟩ := extend_aux (liftX.comp (companion a))
  exact ⟨f,⟨h⟩⟩

variable {f : Ω →+* Ω}

def Extend.bulk (h : Extend a f) : Bulk →+ Bulk :=
  MonoidHom.toAdditive <| QuotientGroup.map _ _ (Units.map f.toMonoidHom) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨Units.map (companion a).toMonoidHom x, Units.ext (h.lift x).symm⟩)

lemma Extend.has (h : Extend a f) {u} (hu : Has n u x) :
    Has n (h.bulk u) (a • x) := by
  obtain ⟨z,rfl,e⟩ := hu
  refine ⟨Units.map f.toMonoidHom z, rfl, ?_⟩
  change (f z)^n = _
  rw [← map_pow,e,h.lift]

lemma extendV [Weighted] (p : Primes) (a : CX) :
    ∃ f : V p →+ V p, ∀ {n w x}, Rep n w x → Rep n (f w) (a • x) := by
  obtain ⟨g,h⟩ := extend a
  have lift (w : V p) : h.bulk (forget w) ∈ Set.range (forget (p := p)) := by
    obtain ⟨N,hN,k,x,r,t⟩ := at_cover w
    have : NeZero N := ⟨hN.ne'⟩
    obtain ⟨M,hM,e⟩ := smul_level a N
    exact (forget_range _).mpr ⟨M,hM,k,a • x,h.has (rep_iff.mp r),t.smul e⟩
  choose f hf using lift
  let F : V p →+ V p :=
    { toFun := f
      map_zero' := forget_injective (by rw [hf,map_zero,map_zero])
      map_add' := fun _ _ => forget_injective (by rw [hf,map_add,map_add,map_add,hf,hf]) }
  refine ⟨F, fun {n w x} r => ?_⟩
  rw [rep_iff]
  exact (hf w).symm ▸ h.has (rep_iff.mp r)

end Radicals

namespace FieldChart

variable [Weighted]

def furl (a : CX) : V p →+ V p := (Radicals.extendV p a).choose

end FieldChart

lemma Rep.furl [Weighted] (h : Rep n w x) (a : CX) :
    Rep n (furl a w) (a • x) := (Radicals.extendV p a).choose_spec h

namespace FieldChart

variable [Weighted]

lemma furl_one (w : V p) : furl 1 w = w := by
  obtain ⟨_,_,k,_,r,_⟩ := at_cover w
  have h := r.furl 1
  rw [one_smul] at h
  exact h.unique r (pow_ne_zero k p.2.ne_zero)

lemma furl_mul (a b : CX) (w : V p) : furl (a*b) w = furl a (furl b w) := by
  obtain ⟨_,_,k,_,r,_⟩ := at_cover w
  have h := r.furl (a*b)
  rw [mul_smul] at h
  exact h.unique ((r.furl b).furl a) (pow_ne_zero k p.2.ne_zero)

lemma respects_of_ker (p : Primes)
    (ker : ∀ a, cxCV a = 1 → ∀ w : V p, furl a w = w) :
    Respects (companionV p) := by
  apply Classical.epsilon_spec
  choose u hu using surjective_cxCV
  have cong (a b : CX) (e : cxCV a = cxCV b) : furl a = (furl b : AddMonoid.End (V p)) := by
    apply AddMonoidHom.ext
    intro w
    rw [← ker (a*b⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel]) (furl b w),
      ← furl_mul,inv_mul_cancel_right]
  let f : CV →* AddMonoid.End (V p) :=
    { toFun := fun a => furl (u a)
      map_one' := AddMonoidHom.ext (ker _ (hu 1))
      map_mul' := fun a b =>
        (cong _ (u a * u b) (by rw [hu,map_mul,hu,hu])).trans
          (AddMonoidHom.ext (furl_mul _ _)) }
  refine ⟨f, fun {_ w} {_} r a => ?_⟩
  change Rep _ (furl (u _) w) _
  rw [cong _ a (hu _)]
  exact r.furl a

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Spool -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart North
open Nat (Primes)
open Filter Topology
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {p : Primes} {w v : V p} {B : ℝ} {σ : Gal(ℂ/ℚ)}
variable {N k : ℕ} {x y : X}

namespace FieldChart

variable [Weighted]

lemma Shield.diag (s : Shield N k w x) (σ : Gal(ℂ/ℚ)) :
    Shield N k (furl (Duo.diag cyclC σ) w) (diagAct σ x) where
  rep := companion_diag σ x ▸ s.rep.furl (Duo.diag cyclC σ)
  horiz := by rw [← companion_diag]; exact s.horiz.smul_full ⟨_,rfl⟩
  light := s.light.diagonal σ

lemma Cover.diag (c : Cover x B) (σ : Gal(ℂ/ℚ)) :
    Cover (diagAct σ x) B := by
  obtain ⟨m,hm,hx⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  intro γ
  have h : (Duo.rat cyclC (sgQ γ) * Duo.diag cyclC σ).ga =
      ig (sgK γ * KA.diagA (cyclC σ)) := by simp
  obtain ⟨δ,_,e⟩ := opposite_model m h
  rw [sgAct,← companion_diag,← companion_rat,← mul_smul,e x hx,far_diag]
  exact c δ

lemma Bottom.diag (b : Bottom N k w x B) (σ : Gal(ℂ/ℚ)) :
    Bottom N k (furl (Duo.diag cyclC σ) w) (diagAct σ x) B where
  toShield := b.toShield.diag σ
  cover := b.cover.diag σ
  clean := by rw [shine_diag,b.clean,map_one]
  minimal sy cy := by
    have s := sy.diag σ⁻¹
    rw [← furl_mul,map_inv,inv_mul_cancel,furl_one] at s
    simpa [far_diag] using b.minimal s (cy.diag σ⁻¹)

variable [Germs]

lemma Bottom.unique (hN : 3 ≤ N) (b : Bottom N k w x B) (d : Bottom N k w y B) :
    x = y := by
  have : NeZero N := ⟨by omega⟩
  exact b.rigid hN d.toShield d.cover d.clean
    ((b.minimal d.toShield d.cover).antisymm (d.minimal b.toShield b.cover))

lemma finite_bottom (p : Primes) (hN : 3 ≤ N) (k B) :
    Set.Finite {x | ∃ w : V p, Bottom N k w x B} := by
  have : NeZero N := ⟨by omega⟩
  let f (w : V p) := Classical.epsilon (fun x => Bottom N k w x B)
  apply ((finite_shield p N k).image f).subset
  rintro x ⟨w,b⟩
  exact ⟨w,⟨x,b.toShield⟩,
    Bottom.unique hN (Classical.epsilon_spec (show ∃ y, Bottom N k w y B from ⟨x,b⟩)) b⟩

lemma Bottom.based (hN : 3 ≤ N) (b : Bottom N k w x B) :
    x ∈ based (algebraicClosure ℚ ℂ).toSubfield := by
  refine mem_based.mpr fun i => mem_algebraicClosure_iff.mpr (algebraic_of_finite_orbit _ ?_)
  apply ((finite_bottom p hN k B).image (fun x => (qxp x).coeff i)).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,⟨_,b.diag σ⟩,diagAct_coeff ..⟩

omit [Weighted] [Germs] in
lemma cxCV_eval {c : ℂ} (hc : IsAlgebraic ℚ c) :
    ∀ᶠ a in comap cxCV (𝓝 1), a.base c = c := by
  obtain ⟨z,rfl⟩ := descends QB (hc.tower_top QB)
  have h : Tendsto (fun a => resC a.base) (comap cxCV (𝓝 1)) (𝓝 1) :=
    (Duo.continuous_base.tendsto (1 : CV)).comp tendsto_comap
  filter_upwards [h.eventually (eventually_eval _ 1 z)] with a e
  rw [← arch_resC,e,AlgEquiv.one_apply]

lemma Bottom.smooth (hN : 3 ≤ N) (b : Bottom N k w x B) :
    ∀ᶠ a in comap cxCV (𝓝 1), a • x = x := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨s,hs,hc,hx⟩ := based_fin (b.based hN)
  have h : Tendsto Duo.ga (comap cxCV (𝓝 1)) (𝓝 1) :=
    (Duo.continuous_ga.tendsto (1 : CV)).comp tendsto_comap
  have f : ∀ᶠ a in comap cxCV (𝓝 1), ∀ c ∈ s, a.base c = c :=
    (eventually_all_finite hs).mpr fun _ hm =>
      cxCV_eval (mem_algebraicClosure_iff.mp (hc hm))
  filter_upwards [h.eventually ((Level.good_full N).isOpen_ga.mem_nhds (one_mem _)),f] with a ha e
  exact fiber_fixed ⟨b.horiz.mem,hx⟩ ha (fixed_closure e)

lemma furl_smooth (w : V p) :
    ∀ᶠ a in 𝓝 (1 : CV), ∀ b, cxCV b = a → furl b w = w := by
  obtain ⟨M,hM,r⟩ := at_cover w
  obtain ⟨k,x,hx,h⟩ := r.mono (dvd_mul_right M 3)
  obtain ⟨y,s⟩ := shield_of hx h
  have : NeZero (M*3) := ⟨by omega⟩
  obtain ⟨z,B,d⟩ := s.bottom
  rw [← eventually_comap]
  filter_upwards [d.smooth (by omega)] with b e
  have t := d.rep.furl b
  rw [e] at t
  exact t.unique d.rep (pp_nz p k)

lemma companionV_respects (p : Primes) : Respects (companionV p) :=
  respects_of_ker p fun a e w => (furl_smooth w).self_of_nhds a e

lemma furl_eq (a : CX) (w : V p) : furl a w = cxCV a • w := by
  obtain ⟨_,_,k,_,r,_⟩ := at_cover w
  exact (r.furl a).unique (companionV_respects p r a) (pp_nz p k)

end FieldChart

theorem globe [Weighted] [Germs] : Globe where
  toReturnLaw := returnLaw
  respects := companionV_respects
  smooth w := by
    filter_upwards [furl_smooth w] with b h
    obtain ⟨a,rfl⟩ := surjective_cxCV b
    rw [← furl_eq,h a rfl]

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Flare -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Nat (Primes)
open scoped OnePoint

variable {p : Primes} {f : QG → Divs p} {N : ℕ}

namespace Rain

def ReadsRow (N : ℕ) (i : Row) (γ : SG) :=
  sgQ γ ∈ GammaQ N ∧ pushRow i γ = south

variable {i : Row} {γ δ : SG} (h : Par N f)

lemma reads_south (N) : ReadsRow N south 1 :=
  ⟨by simp,row_one _⟩

lemma ReadsRow.move (r : ReadsRow N i γ) (d : sgQ δ ∈ GammaQ N) :
    ReadsRow N (pushRow i δ⁻¹) (δ*γ) :=
  ⟨by rw [map_mul]; exact mul_mem d r.1,
   by rw [← row_mul,inv_mul_cancel_left,r.2]⟩

include h

lemma ReadsRow.null (r : ReadsRow N i γ) (hi : i 0 = 0) :
    f (sgQ γ) = 0 := by
  have e : pushRow south γ⁻¹ 0 = 0 := by
    rw [← r.2,← row_mul,mul_inv_cancel,row_one,hi]
  generalize hd : γ⁻¹ = δ at e
  simp [south,pushRow,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at e
  exact h.vanishes _ r.1 ∞ (by rw [← eq_inv_smul_iff,← map_inv,hd]; symm; simp [e])

lemma ReadsRow.consistent (r : ReadsRow N i γ) (s : ReadsRow N i δ) :
    f (sgQ γ) = f (sgQ δ) := by
  have t := s.move (δ := γ⁻¹) (by rw [map_inv]; exact inv_mem r.1)
  rw [inv_inv,r.2] at t
  have e := h.mul _ r.1 _ t.1
  rwa [t.null h rfl, add_zero,← map_mul,mul_inv_cancel_left,eq_comm] at e

lemma coefficients :
    ∃ b, Seed b ∧
      (∀ i, i 0 = 0 → b i = 0 ∨ b i = 1) ∧ b south = 1 ∧
      ∀ δ, sgQ δ ∈ GammaQ N → ∀ i, chute b δ i = chime (f (sgQ δ)) * b i := by
  have each (i) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧
      (∀ γ, ReadsRow N i γ → c = chime (f (sgQ γ))) ∧
      ((¬ ∃ γ, ReadsRow N i γ) → c = 0) := by
    by_cases e : ∃ γ, ReadsRow N i γ
    · obtain ⟨γ,r⟩ := e
      exact ⟨_,(norm_chime _).le,fun δ s => congrArg chime (r.consistent h s),
        fun e => (e ⟨γ,r⟩).elim⟩
    · exact ⟨0,by simp,fun γ r => (e ⟨γ,r⟩).elim,fun _ => rfl⟩
  choose b hb val van using each
  refine ⟨b,hb,?_,by rw [val _ _ (reads_south N),(reads_south N).null h rfl,chime_zero],?_⟩
  · intro i hi
    by_cases e : ∃ γ, ReadsRow N i γ
    · obtain ⟨γ,r⟩ := e
      right; rw [val _ _ r,r.null h hi,chime_zero]
    · exact Or.inl (van i e)
  · intro δ hd i
    by_cases e : ∃ γ, ReadsRow N i γ
    · obtain ⟨γ,r⟩ := e
      rw [chute,val _ _ (r.move hd),map_mul,h.mul _ hd _ r.1,chime_add,val _ _ r]
    · rw [van i e,mul_zero]
      apply van
      rintro ⟨γ,r⟩
      have s := r.move (δ := δ⁻¹) (by rw [map_inv]; exact inv_mem hd)
      rw [← row_mul,mul_inv_cancel,row_one] at s
      exact e ⟨_,s⟩

lemma scored [NeZero N] :
    ∃ F, Lace N F ∧ F ≠ 0 ∧ Pattern N f F := by
  obtain ⟨b,hb,hp,hs,e⟩ := coefficients h
  have d : Pattern N f (stream b) := by
    intro g hg τ
    obtain ⟨δ,rfl⟩ := GammaQ.exists_sgQ hg
    rw [sgQ_smul]
    exact stream_scalar b (e δ hg) τ
  refine ⟨_,lace_of_parabolic (stream_holo hb) (stream_tilt hb) ?_,stream_ne hb hp hs,d⟩
  intro g hg z he τ
  rw [d g hg,h.vanishes g hg z he,chime_zero,one_mul]

end Rain

namespace FieldChart

variable [Weighted] [Germs]

lemma par_hit (hN : 3 ≤ N) (h : Par N f) :
    ∃ w : V p, Loop w f ∧ At N w := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨F,a,ne,d⟩ := Rain.scored h
  obtain ⟨k,l⟩ := Germs.par_finite p (NeZero.ne N) h
  obtain ⟨w,rep,r,loop⟩ := d.growth l hN a ne
  exact ⟨w,loop,k,_,rep,r.horiz⟩

lemma par_surj (hN : N ≠ 0) (h : Par N f) :
    ∃ w : V p, Loop w f := by
  have sub := GammaQ_anti (by omega) (dvd_mul_right N 3)
  have h' : Par (N*3) f :=
    ⟨fun _ hg _ hd => h.mul _ (sub hg) _ (sub hd),fun _ hg => h.vanishes _ (sub hg)⟩
  obtain ⟨w,l,_⟩ := par_hit (by omega) h'
  exact ⟨w,l⟩

end FieldChart

theorem sparks [Weighted] [Germs] : Sparks where
  toGlobe := globe
  law p := {
    total := loop_total
    surj := fun hN _ => par_surj hN
    congr := Loop.congr
    unique := Loop.unique
    add := Loop.add
    smul := Loop.smul
    shift := by have := globe; intro v f; exact Loop.shift
  }
  stage hN l h := by
    obtain ⟨w,l',s⟩ := par_hit hN h
    obtain rfl := (l.unique l').mpr .rfl
    exact s

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Pt -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}


def Pt (E : WeierstrassCurve F) := E.toAffine.Point

namespace Pt
open Affine

open scoped Classical in
instance : AddCommGroup (Pt E) := inferInstanceAs (AddCommGroup E.toAffine.Point)

def x : Pt E → F
  | Point.zero => 0
  | Point.some u _ _ => u

def y : Pt E → F
  | Point.zero => 0
  | Point.some _ v _ => v

@[simp] lemma x_zero : (0 : Pt E).x = 0 := rfl
@[simp] lemma y_zero : (0 : Pt E).y = 0 := rfl

variable {u v : F} {P Q : Pt E}


def ofNS (h : E.toAffine.Nonsingular u v) : Pt E :=
  Point.some u v h

@[simp] lemma x_ofNS (h : E.toAffine.Nonsingular u v) : (ofNS h).x = u := rfl
@[simp] lemma y_ofNS (h : E.toAffine.Nonsingular u v) : (ofNS h).y = v := rfl
@[simp] lemma ofNS_ne (h : E.toAffine.Nonsingular u v) : ofNS h ≠ 0 := Point.some_ne_zero h

lemma ns (hp : P ≠ 0) : E.toAffine.Nonsingular P.x P.y := by
  rcases P with _ | ⟨_,_,h⟩
  · exact (hp rfl).elim
  · exact h

lemma ofNS_ns (hp : P ≠ 0) : ofNS (ns hp) = P := by
  cases P
  · exact (hp rfl).elim
  · rfl

lemma eqn (hp : P ≠ 0) :
    P.y^2 + E.a₁*P.x*P.y + E.a₃*P.y = P.x^3 + E.a₂*P.x^2 + E.a₄*P.x + E.a₆ :=
  (equation_iff ..).mp (ns hp).1

section
variable (E) [E.IsElliptic]

def mk (u v : F)
    (h : v^2 + E.a₁*u*v + E.a₃*v = u^3 + E.a₂*u^2 + E.a₄*u + E.a₆) : Pt E :=
  ofNS (equation_iff_nonsingular.mp ((equation_iff ..).mpr h))

variable (u v) (h : v^2 + E.a₁*u*v + E.a₃*v = u^3 + E.a₂*u^2 + E.a₄*u + E.a₆)
@[simp] lemma mk_ne : mk E u v h ≠ 0 := ofNS_ne _
@[simp] lemma x_mk : (mk E u v h).x = u := rfl
@[simp] lemma y_mk : (mk E u v h).y = v := rfl
end

lemma eq_of_xy (hp : P ≠ 0) (hq : Q ≠ 0) (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  rw [← ofNS_ns hp, ← ofNS_ns hq]
  change Point.some _ _ (ns hp) = Point.some _ _ (ns hq)
  rw [Point.some.injEq]
  exact ⟨hx, hy⟩

lemma ext (hz : P = 0 ↔ Q = 0) (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  by_cases hp : P = 0
  · exact hp.trans (hz.mp hp).symm
  exact eq_of_xy hp (hz.not.mp hp) hx hy

lemma x_eq_iff (hp : P ≠ 0) (hq : Q ≠ 0) : P.x = Q.x ↔ P = Q ∨ P = -Q := by
  rw [← ofNS_ns hp, ← ofNS_ns hq]
  exact Point.X_eq_iff

@[simp] lemma x_neg (P : Pt E) : (-P).x = P.x := by cases P <;> rfl

lemma y_neg (hp : P ≠ 0) : (-P).y = -P.y - E.a₁ * P.x - E.a₃ := by
  rw [← ofNS_ns hp]; rfl

lemma add_eq_zero_iff (hp : P ≠ 0) (hq : Q ≠ 0) :
    P + Q = 0 ↔ P.x = Q.x ∧ P.y = -Q.y - E.a₁ * Q.x - E.a₃ := by
  rw [add_eq_zero_iff_eq_neg, ← y_neg hq, ← x_neg Q]
  exact ⟨fun h => ⟨congrArg x h, congrArg y h⟩,
    fun h => eq_of_xy hp (neg_ne_zero.mpr hq) h.1 h.2⟩

def dx (P : Pt E) : F := 3*P.x^2 + 2*E.a₂*P.x + E.a₄ - E.a₁*P.y
def dy (P : Pt E) : F := 2*P.y + E.a₁*P.x + E.a₃

lemma gradient (hp : P ≠ 0) : P.dx ≠ 0 ∨ P.dy ≠ 0 := by
  rcases ((nonsingular_iff' ..).mp (ns hp)).2 with h | h
  · exact .inl (sub_ne_zero.mpr (sub_ne_zero.mp h).symm)
  · exact .inr h

lemma dy_eq_sub (hp : P ≠ 0) : P.dy = P.y - (-P).y := by rw [dy, y_neg hp]; ring

lemma dy_eq_zero_iff (hp : P ≠ 0) : P.dy = 0 ↔ P + P = 0 := by
  rw [dy_eq_sub hp, sub_eq_zero, y_neg hp, add_eq_zero_iff hp hp, and_iff_right rfl]




structure Chord (P Q : Pt E) (m : F) : Prop where
  left : P ≠ 0
  right : Q ≠ 0
  through : m * (P.x - Q.x) = P.y - Q.y
  cross : m * (P.y + Q.y + E.a₁*P.x + E.a₃) =
    P.x^2 + P.x*Q.x + Q.x^2 + E.a₂*(P.x + Q.x) + E.a₄ - E.a₁*Q.y

namespace Chord
variable {m n : F}

lemma secant (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P.x ≠ Q.x)
    (hm : m * (P.x - Q.x) = P.y - Q.y) : Chord P Q m := by
  refine ⟨hp,hq,hm,mul_right_cancel₀ (sub_ne_zero.mpr hne) ?_⟩
  rw [mul_right_comm, hm]
  linear_combination eqn hp - eqn hq

lemma tangent_iff (hp : P ≠ 0) : Chord P P m ↔ m * P.dy = P.dx := by
  unfold dx dy
  refine ⟨fun h => ?_, fun ht => ⟨hp,hp,by simp,?_⟩⟩
  · linear_combination h.cross
  · linear_combination ht

lemma tangent (hp : P ≠ 0) (ht : m * P.dy = P.dx) : Chord P P m :=
  (tangent_iff hp).mpr ht

lemma tangent_eq (h : Chord P P m) : m * P.dy = P.dx :=
  (tangent_iff h.left).mp h

lemma eq_of_x (h : Chord P Q m) (hx : P.x = Q.x) : P = Q :=
  eq_of_xy h.left h.right hx (sub_eq_zero.mp (by rw [← h.through, hx, sub_self, mul_zero]))

lemma ne (h : Chord P Q m) : P + Q ≠ 0 := by
  intro hz
  obtain rfl := h.eq_of_x ((add_eq_zero_iff h.left h.right).mp hz).1
  have hy := (dy_eq_zero_iff h.left).mpr hz
  apply (gradient h.left).elim
  · intro hx; apply hx; rw [← h.tangent_eq, hy, mul_zero]
  · exact fun h => h hy

lemma unique (h : Chord P Q m) (h' : Chord P Q n) : m = n := by
  by_cases hx : P.x = Q.x
  · obtain rfl := h.eq_of_x hx
    exact mul_right_cancel₀ ((dy_eq_zero_iff h.left).not.mpr h.ne)
      (h.tangent_eq.trans h'.tangent_eq.symm)
  · exact mul_right_cancel₀ (sub_ne_zero.mpr hx) (h.through.trans h'.through.symm)

lemma symm (h : Chord P Q m) : Chord Q P m := by
  refine ⟨h.right,h.left,?_,?_⟩
  · linear_combination -h.through
  · linear_combination h.cross - E.a₁ * h.through

end Chord

open scoped Classical in

def slope (P Q : Pt E) : F := E.toAffine.slope P.x Q.x P.y Q.y

private lemma not_opp (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) :
    ¬(P.x = Q.x ∧ P.y = E.toAffine.negY Q.x Q.y) :=
  (add_eq_zero_iff hp hq).not.mp ha

lemma chord (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) : Chord P Q (slope P Q) := by
  classical
  unfold slope
  by_cases hx : P.x = Q.x
  · obtain rfl := ((x_eq_iff hp hq).mp hx).resolve_right
      (add_eq_zero_iff_eq_neg.not.mp ha)
    apply Chord.tangent hp
    have hy : P.y ≠ E.toAffine.negY P.x P.y := fun h => not_opp hp hq ha ⟨rfl,h⟩
    rw [slope_of_Y_ne rfl hy, dy_eq_sub hp, y_neg hp]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hy)
  · apply Chord.secant hp hq hx
    rw [slope_of_X_ne hx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx)

lemma exists_chord (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) :
    ∃ m, Chord P Q m := ⟨_, chord hp hq ha⟩

open scoped Classical in
private lemma add_def (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) :
    P + Q = ofNS (nonsingular_add (ns hp) (ns hq) (not_opp hp hq ha)) := by
  calc P + Q = ofNS (ns hp) + ofNS (ns hq) := by rw [ofNS_ns hp, ofNS_ns hq]
       _ = ofNS (nonsingular_add (ns hp) (ns hq) (not_opp hp hq ha)) := Point.add_some (not_opp hp hq ha)

namespace Chord
variable {m : F}

lemma eq_slope (h : Chord P Q m) : m = slope P Q :=
  h.unique (chord h.left h.right h.ne)

lemma x_add (h : Chord P Q m) :
    (P + Q).x = m^2 + E.a₁*m - E.a₂ - P.x - Q.x := by
  rw [h.eq_slope, add_def h.left h.right h.ne]
  rfl

lemma y_add (h : Chord P Q m) :
    (P + Q).y = -(m*((P+Q).x - P.x) + P.y) - E.a₁*(P+Q).x - E.a₃ := by
  rw [h.eq_slope, add_def h.left h.right h.ne]
  rfl

lemma third (h : Chord P Q m) : (-(P+Q)).y = m*((P+Q).x - P.x) + P.y := by
  rw [y_neg h.ne, h.y_add]; ring

lemma derivative (h : Chord P Q m) :
    (P.x-Q.x) * (P.x-(P+Q).x) = P.dx - m*P.dy := by
  rw [dx, dy, h.x_add]
  linear_combination h.cross - (m + E.a₁)*h.through

end Chord


instance [Finite F] : Finite (Pt E) :=
  Finite.of_equiv (Option {xy : F × F // E.toAffine.Nonsingular xy.1 xy.2})
    E.toAffine.nonsingularPointEquiv.symm

end Pt
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.HW.Variable -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW.VC

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (E : WeierstrassCurve F) (c : VariableChange F)

def X (x : F) : F := c.u^2 * x + c.r
def Y (x y : F) : F := c.u^3 * y + c.s*c.u^2*x + c.t


lemma negY_Y (x y : F) : negY (toAffine E) (X c x) (Y c x y) = Y c x (negY (toAffine (c • E)) x y) := by
  simp only [negY, X, Y, toAffine, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring


lemma equation (x y : F) : Equation (toAffine E) (X c x) (Y c x y) ↔ Equation (toAffine (c • E)) x y := by
  rw [equation_iff', equation_iff']
  refine Iff.trans ?_ (mul_eq_zero_iff_left (pow_ne_zero 6 c.u.ne_zero))
  apply iff_of_eq
  congr 1
  simp only [X, Y, toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma X_bij : Function.Bijective (X c) := by
  unfold X
  exact (Equiv.addRight _).bijective.comp (Equiv.mulLeft₀ _ (pow_ne_zero _ c.u.ne_zero)).bijective

lemma Y_bij (x : F) : Function.Bijective (Y c x) := by
  unfold Y
  exact (Equiv.addRight _).bijective.comp ((Equiv.addRight _).bijective.comp
    (Equiv.mulLeft₀ _ (pow_ne_zero _ c.u.ne_zero)).bijective)



def dy (e : Affine F) (x y : F) : F := y - e.negY x y

def dx (e : Affine F) (x y : F) : F := 3*x^2 + 2*e.a₂*x + e.a₄ - e.a₁*y

lemma dy_Y (x y : F) : dy (toAffine E) (X c x) (Y c x y) = c.u^3 * dy (toAffine (c • E)) x y := by
  rw [dy, dy, negY_Y]
  unfold Y
  ring

lemma dx_Y (x y : F) :
    dx (toAffine E) (X c x) (Y c x y) = c.u^3 * (c.u * dx (toAffine (c • E)) x y + c.s * dy (toAffine (c • E)) x y) := by
  simp only [dx, dy, negY, X, Y, toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, Units.val_inv_eq_inv_val]
  field_simp
  ring


lemma slope_Y [DecidableEq F] {x y x' y' : F}
    (h : Equation (toAffine (c • E)) x y) (h' : Equation (toAffine (c • E)) x' y') (hne : ¬(x = x' ∧ y = negY (toAffine (c • E)) x' y')) :
    slope (toAffine E) (X c x) (X c x') (Y c x y) (Y c x' y') = c.u * slope (toAffine (c • E)) x x' y y' + c.s := by
  by_cases hx : x = x'
  · subst x'
    have hy : y ≠ negY (toAffine (c • E)) x y' := fun e => hne ⟨rfl, e⟩
    obtain rfl := Y_eq_of_Y_ne h h' rfl hy
    rw [slope_of_Y_ne rfl (by rw [negY_Y]; exact (Y_bij c _).1.ne hy), slope_of_Y_ne rfl hy]
    change dx (toAffine E) _ _ / dy (toAffine E) _ _ = _ * (dx (toAffine (c • E)) _ _ / dy (toAffine (c • E)) _ _) + _
    rw [dx_Y, dy_Y]
    have : dy (toAffine (c • E)) x y ≠ 0 := sub_ne_zero.mpr hy
    field_simp
  · rw [slope_of_X_ne ((X_bij c).1.ne hx), slope_of_X_ne hx,
      show X c x - X c x' = c.u^2 * (x-x') by unfold X; ring]
    have := sub_ne_zero.mpr hx
    unfold Y
    field_simp
    ring


lemma addX_X (x x' l : F) :
    addX (toAffine E) (X c x) (X c x') (c.u*l+c.s) = X c (addX (toAffine (c • E)) x x' l) := by
  simp only [addX, X, toAffine, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma addY_Y (x x' y l : F) :
    addY (toAffine E) (X c x) (X c x') (Y c x y) (c.u*l+c.s) =
      Y c (addX (toAffine (c • E)) x x' l) (addY (toAffine (c • E)) x x' y l) := by
  rw [addY, addY, negAddY, negAddY, addX_X, ← negY_Y]
  congr 1
  unfold X Y
  ring

variable [E.IsElliptic]

lemma ns (x y : F) : Nonsingular (toAffine E) (X c x) (Y c x y) ↔ Nonsingular (toAffine (c • E)) x y := by
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular, equation]

def point : Point (toAffine (c • E)) → Point (toAffine E)
  | .zero => .zero
  | .some x y h => .some _ _ ((ns E c x y).mpr h)


lemma bij_point : Function.Bijective (point E c) := by
  constructor
  · rintro (_|⟨x,y,h⟩) (_|⟨x',y',h'⟩) he <;> simp only [point, Point.some.injEq] at he
    · rfl
    · cases he
    · cases he
    · obtain rfl := (X_bij c).1 he.1
      obtain rfl := (Y_bij c _).1 he.2
      rfl
  · rintro (_|⟨x,y,h⟩)
    · exact ⟨.zero, rfl⟩
    obtain ⟨x, rfl⟩ := (X_bij c).2 x
    obtain ⟨y, rfl⟩ := (Y_bij c x).2 y
    exact ⟨.some _ _ ((ns E c x y).mp h), rfl⟩

variable [DecidableEq F]

lemma point_add (p q : Point (toAffine (c • E))) : point E c (p + q) = point E c p + point E c q := by
  have hz : point E c 0 = 0 := rfl
  rcases p with _|⟨x,y,h⟩
  · rw [← Point.zero_def, hz, zero_add, zero_add]
  rcases q with _|⟨x',y',h'⟩
  · rw [← Point.zero_def, hz, add_zero, add_zero]
  by_cases he : x = x' ∧ y = negY (toAffine (c • E)) x' y'
  · obtain ⟨rfl, he⟩ := he
    rw [Point.add_of_Y_eq rfl he, hz, point, point,
      Point.add_of_Y_eq rfl (by rw [negY_Y, he])]
  rw [Point.add_some he, point, point, point, Point.add_some, Point.some.injEq,
    slope_Y E c h.1 h'.1 he, addX_X, addY_Y]
  · exact ⟨rfl, rfl⟩

  · rw [negY_Y]
    rintro ⟨hx,hy⟩
    obtain rfl := (X_bij c).1 hx
    exact he ⟨rfl, (Y_bij c _).1 hy⟩



def equiv : Point (toAffine (c • E)) ≃+ Point (toAffine E) where
  toEquiv := Equiv.ofBijective _ (bij_point E c)
  map_add' := point_add E c

end OAI.NumberTheory.RankCircuits.HW.VC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Transport -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve

variable {F K L : Type*} [Field F] [Field K] [Field L]
variable {E : WeierstrassCurve F} {B : WeierstrassCurve K} {D : WeierstrassCurve L}

namespace Pt

section Map
variable (f : F →+* K) (h : E.map f = B)

open scoped Classical in

def map (f : F →+* K) (h : E.map f = B) : Pt E →+ Pt B :=
  h ▸ (letI := f.toAlgebra; Affine.Point.baseChange F K (W' := E.toAffine))

lemma map_injective : Function.Injective (map f h) := by
  classical
  subst B
  let := f.toAlgebra
  exact Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId F K)

@[simp] lemma map_eq_zero (P : Pt E) : map f h P = 0 ↔ P = 0 :=
  map_eq_zero_iff _ (map_injective f h)

lemma map_ne_zero {P : Pt E} (hp : P ≠ 0) : map f h P ≠ 0 :=
  (map_eq_zero ..).not.mpr hp

@[simp] lemma map_inj {P Q : Pt E} : map f h P = map f h Q ↔ P = Q :=
  (map_injective f h).eq_iff

@[simp] lemma x_map (P : Pt E) : (map f h P).x = f P.x := by
  subst B; cases P
  · exact (map_zero f).symm
  · rfl

@[simp] lemma y_map (P : Pt E) : (map f h P).y = f P.y := by
  subst B; cases P
  · exact (map_zero f).symm
  · rfl

@[simp] lemma dy_map (P : Pt E) : (map f h P).dy = f P.dy := by
  subst B
  simp [dy, map_ofNat]

lemma exists_map {Q : Pt B} (hx : Q.x ∈ Set.range f) (hy : Q.y ∈ Set.range f) :
    ∃ P, map f h P = Q := by
  by_cases hq : Q = 0
  · exact ⟨0, by rw [map_zero, hq]⟩
  subst B
  obtain ⟨u,hu⟩ := hx; obtain ⟨v,hv⟩ := hy
  have hns : E.toAffine.Nonsingular u v :=
    (Affine.map_nonsingular _ f.injective u v).mp (by rw [hu,hv]; exact ns hq)
  refine ⟨ofNS hns, eq_of_xy (map_ne_zero _ _ (ofNS_ne hns)) hq ?_ ?_⟩
  · rw [x_map, x_ofNS, hu]
  · rw [y_map, y_ofNS, hv]

lemma map_surjective (hf : Function.Surjective f) : Function.Surjective (map f h) :=
  fun _ => exists_map f h (hf _) (hf _)

lemma map_map (g : K →+* L) (hg : B.map g = D) (P : Pt E) :
    map g hg (map f h P) =
      map (g.comp f) (by rw [← E.map_map, h, hg]) P := by
  apply ext <;> simp

end Map

section Change
variable [E.IsElliptic]
variable {E' : WeierstrassCurve F} (c : VariableChange F) (h : c • E = E')

open scoped Classical in

def change (c : VariableChange F) (h : c • E = E') : Pt E ≃+ Pt E' :=
  h ▸ (HW.VC.equiv E c).symm

lemma x_change_symm {P : Pt E'} (hp : P ≠ 0) :
    ((change c h).symm P).x = (c.u:F)^2 * P.x + c.r := by
  subst E'; rw [← ofNS_ns hp]; rfl

lemma y_change_symm {P : Pt E'} (hp : P ≠ 0) :
    ((change c h).symm P).y = (c.u:F)^3 * P.y + c.s*(c.u:F)^2*P.x + c.t := by
  subst E'; rw [← ofNS_ns hp]; rfl

lemma x_change {P : Pt E} (hp : P ≠ 0) :
    (change c h P).x = (P.x - c.r) / (c.u:F)^2 := by
  have H : change c h P ≠ 0 := by simpa using hp
  have hx := x_change_symm c h H
  rw [AddEquiv.symm_apply_apply] at hx
  rw [hx, add_sub_cancel_right, mul_div_cancel_left₀ _ (pow_ne_zero _ c.u.ne_zero)]

lemma y_change {P : Pt E} (hp : P ≠ 0) :
    (change c h P).y = (P.y - c.s*(P.x - c.r) - c.t) / (c.u:F)^3 := by
  have H : change c h P ≠ 0 := by simpa using hp
  have hx := x_change_symm c h H
  have hy := y_change_symm c h H
  rw [AddEquiv.symm_apply_apply] at hx hy
  rw [hy, hx, eq_div_iff (pow_ne_zero _ c.u.ne_zero)]
  ring

lemma map_change [B.IsElliptic] {B' : WeierstrassCurve K} (d : VariableChange K)
    (hd : d • B = B') (f : F →+* K) (hf : E.map f = B) (hf' : E'.map f = B')
    (hc : c.map f = d) (P : Pt E) :
    map f hf' (change c h P) = change d hd (map f hf P) := by
  by_cases hp : P = 0
  · simp [hp]
  subst d
  apply ext
  · simp
  · rw [x_map, x_change _ _ hp, x_change _ _ (map_ne_zero _ _ hp), x_map]
    rw [map_div₀, map_sub, map_pow]; rfl
  · rw [y_map, y_change _ _ hp, y_change _ _ (map_ne_zero _ _ hp), x_map, y_map]
    rw [map_div₀, map_sub, map_sub, map_mul, map_sub, map_pow]; rfl

end Change

end Pt



variable [CharZero F] [CharZero K] [CharZero L]


abbrev spread (A : WeierstrassCurve ℚ) (F : Type*) [Field F] [CharZero F] :=
  A.map (Rat.castHom F)

lemma spread_map (A : WeierstrassCurve ℚ) (f : F →+* K) :
    (spread A F).map f = spread A K := by
  rw [spread, spread, WeierstrassCurve.map_map]
  exact congrArg A.map (Subsingleton.elim ..)

namespace Pt
variable {A : WeierstrassCurve ℚ} (f : F →+* K)


def act : Pt (spread A F) →+ Pt (spread A K) :=
  map f (spread_map A f)

variable (P : Pt (spread A F))

@[simp] lemma act_eq_zero : act f P = 0 ↔ P = 0 := map_eq_zero ..
@[simp] lemma x_act : (act f P).x = f P.x := x_map ..
@[simp] lemma y_act : (act f P).y = f P.y := y_map ..

@[simp] lemma act_id : act (RingHom.id F) P = P := by apply ext <;> simp

lemma act_act (g : K →+* L) : act g (act f P) = act (g.comp f) P := by apply ext <;> simp

lemma act_injective : Function.Injective (act (A := A) f) :=
  map_injective ..

@[simp] lemma act_inj {P Q : Pt (spread A F)} : act f P = act f Q ↔ P = Q :=
  (act_injective f).eq_iff

lemma exists_act {Q : Pt (spread A K)} (hx : Q.x ∈ Set.range f) (hy : Q.y ∈ Set.range f) :
    ∃ P : Pt (spread A F), act f P = Q :=
  exists_map f _ hx hy

section
variable [A.IsElliptic] {A' : WeierstrassCurve ℚ}


abbrev spreadChange (c : VariableChange ℚ) (h : c • A = A') :
    Pt (spread A F) ≃+ Pt (spread A' F) :=
  change (c.map (Rat.castHom F)) (by rw [spread, spread, map_variableChange, h])

lemma spreadChange_act (c : VariableChange ℚ) (h : c • A = A') :
    spreadChange c h (act f P) = act f (spreadChange c h P) := by
  symm
  apply map_change
  rw [VariableChange.map_map]
  exact congrArg c.map (Subsingleton.elim ..)

end
end Pt
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Geometry -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve

variable {G : Type} [AddCommGroup G]



abbrev Pull (n : ℕ) (Q : G) := {P : G // n • P = Q}

def Fibrous (G : Type) [AddCommGroup G] : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ Q : G, Nat.card (Pull n Q) = n^2


class Geometry : Prop where
  fibrous {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] : Fibrous (Pt E)

namespace Pull
variable {H : Type} [AddCommGroup H] {n : ℕ} {Q : G}

def map (f : G →+ H) (P : Pull n Q) : Pull n (f Q) :=
  ⟨f P, by rw [← map_nsmul, P.prop]⟩

lemma map_injective {f : G →+ H} (hf : Function.Injective f) :
    Function.Injective (map (n := n) (Q := Q) f) :=
  fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he))

end Pull

namespace Fibrous

variable {n : ℕ}

lemma finite (h : Fibrous G) (hn : n ≠ 0) (Q : G) : Finite (Pull n Q) :=
  Nat.finite_of_card_ne_zero (by rw [h n hn]; exact pow_ne_zero _ hn)

lemma divide (h : Fibrous G) (hn : n ≠ 0) (Q : G) : ∃ P, n • P = Q := by
  have hp : 0 < Nat.card (Pull n Q) := by rw [h n hn]; exact pow_pos (Nat.pos_of_ne_zero hn) _
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨P,P.prop⟩

lemma infinite (h : Fibrous G) : Infinite G := by
  refine ⟨fun _ => ?_⟩
  have hle := Nat.card_le_card_of_injective (α := Pull (Nat.card G+1) (0:G))
    Subtype.val Subtype.val_injective
  rw [h _ (Nat.succ_ne_zero _)] at hle
  nlinarith

lemma fill {T : Type} (h : Fibrous G) (hn : n ≠ 0) (f : T → G)
    (hc : Nat.card T = n^2) (hf : Function.Injective f)
    {Q : G} (hQ : ∀ t, n • f t = Q)
    {P : G} (hP : n • P = Q) : ∃ t, f t = P := by
  let g : T → Pull n Q := fun t => ⟨f t, hQ t⟩
  have := Nat.finite_of_card_ne_zero (α := T) (by rw [hc]; exact pow_ne_zero _ hn)
  have := h.finite hn Q
  obtain ⟨e⟩ := Finite.card_eq.mp (hc.trans (h n hn Q).symm)
  have hg : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  obtain ⟨t,ht⟩ := (Finite.injective_iff_surjective_of_equiv e).mp hg ⟨P,hP⟩
  exact ⟨t, congrArg Subtype.val ht⟩

lemma reflect {H : Type} [AddCommGroup H] (h : Fibrous G) (h' : Fibrous H)
    (hn : n ≠ 0) (f : G →+ H) (hf : Function.Injective f)
    {Q : G} {P : H} (hP : n • P = f Q) :
    ∃ P', n • P' = Q ∧ f P' = P := by
  obtain ⟨P', hP'⟩ := h'.fill hn (fun R : Pull n Q => f R) (h n hn Q)
    (hf.comp Subtype.val_injective) (fun R => (Pull.map f R).prop) hP
  exact ⟨P',P'.prop,hP'⟩

end Fibrous
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Bichar -/
section
section

namespace OAI.NumberTheory.RankCircuits.EC


structure Bichar (A M : Type*) [AddCommGroup A] [CommGroupWithZero M] where
  toFun : A → A → M
  nz : ∀ x y, toFun x y ≠ 0
  left : ∀ x y z, toFun (x+y) z = toFun x z * toFun y z
  right : ∀ x y z, toFun x (y+z) = toFun x y * toFun x z

namespace Bichar

variable {A M : Type*} [AddCommGroup A] [CommGroupWithZero M] (B : Bichar A M)

instance : FunLike (Bichar A M) A (A → M) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

@[simp] lemma ne_zero (x y) : B x y ≠ 0 := B.nz x y

lemma add_left (x y z) : B (x+y) z = B x z * B y z := B.left ..
lemma add_right (x y z) : B x (y+z) = B x y * B x z := B.right ..

@[simp] lemma zero_left (x) : B 0 x = 1 := by
  apply mul_right_cancel₀ (B.ne_zero 0 x)
  rw [← add_left, add_zero, one_mul]

@[simp] lemma zero_right (x) : B x 0 = 1 := by
  apply mul_right_cancel₀ (B.ne_zero x 0)
  rw [← add_right, add_zero, one_mul]

def row (x : A) : AddChar A M := ⟨B x, B.zero_right x, B.add_right x⟩
def col (y : A) : AddChar A M := ⟨fun x ↦ B x y, B.zero_left y, fun _ _ ↦ B.add_left ..⟩

lemma neg_left (x y) : B (-x) y = (B x y)⁻¹ :=
  (B.col y).map_neg_eq_inv x

lemma nsmul_left (n : ℕ) (x y) : B (n • x) y = B x y ^ n :=
  (B.col y).map_nsmul_eq_pow n x

lemma zsmul_left (n : ℤ) (x y) : B (n • x) y = B x y ^ n :=
  (B.col y).map_zsmul_eq_zpow n x

lemma sub_left (x z y) : B (x-z) y = B x y / B z y := by
  rw [sub_eq_add_neg, add_left, neg_left, div_eq_mul_inv]

lemma sum_left {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    B (∑ i ∈ s, f i) y = ∏ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, add_left, ih]

lemma neg_right (y x) : B y (-x) = (B y x)⁻¹ :=
  (B.row y).map_neg_eq_inv x

lemma nsmul_right (n : ℕ) (y x) : B y (n • x) = B y x ^ n :=
  (B.row y).map_nsmul_eq_pow n x

lemma zsmul_right (n : ℤ) (y x) : B y (n • x) = B y x ^ n :=
  (B.row y).map_zsmul_eq_zpow n x

lemma sub_right (y x z) : B y (x-z) = B y x / B y z := by
  rw [sub_eq_add_neg, add_right, neg_right, div_eq_mul_inv]

lemma sum_right {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    B y (∑ i ∈ s, f i) = ∏ i ∈ s, B y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, add_right, ih]


structure Perfect : Prop where
  self : ∀ x, B x x = 1
  detect : ∀ x, (∀ y, B x y = 1) → x = 0

lemma swap_of_alternating (h : ∀ x, B x x = 1) (x y) : B x y = (B y x)⁻¹ := by
  apply mul_right_cancel₀ (B.ne_zero y x)
  rw [inv_mul_cancel₀ (B.ne_zero y x)]
  have a := h (x+y)
  rw [add_left, add_right, add_right, h x, h y, one_mul, mul_one] at a
  exact a

variable {B}

lemma Perfect.swap (h : B.Perfect) (x y) : B x y = (B y x)⁻¹ :=
  B.swap_of_alternating h.self x y

lemma Perfect.detect' (h : B.Perfect) (y) (hy : ∀ x, B x y = 1) : y = 0 :=
  h.detect y fun x ↦ by rw [h.swap, hy, inv_one]

variable (B) (ι : Type*) [Fintype ι]

def pi : Bichar (ι → A) M where
  toFun x y := ∏ i, B (x i) (y i)
  nz _ _ := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ B.ne_zero _ _
  left x y z := by simp only [Pi.add_apply, add_left, Finset.prod_mul_distrib]
  right x y z := by simp only [Pi.add_apply, add_right, Finset.prod_mul_distrib]

variable {B}

lemma Perfect.pi (h : B.Perfect) : (B.pi ι).Perfect where
  self x := Finset.prod_eq_one fun _ _ ↦ h.self _
  detect x hx := by
    classical
    funext i
    refine h.detect _ fun y ↦ ?_
    have a := hx fun j ↦ if j = i then y else 0
    change ∏ j, B (x j) (if j = i then y else 0) = 1 at a
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)] at a
    · simpa using a
    · intro j _ hji; simp [hji]

lemma pi_apply (B : Bichar A M) (x y : ι → A) :
    B.pi ι x y = ∏ i, B (x i) (y i) := rfl

section

variable {K : Type*} [Field K] {C : Bichar A K} [Fintype A] [DecidableEq A]

lemma Perfect.sum_row (h : C.Perfect) (x) :
    ∑ y, C x y = if x = 0 then (Fintype.card A : K) else 0 := by
  classical
  split
  · subst x; simp
  · rename_i hx
    change ∑ y, C.row x y = 0
    rw [AddChar.sum_eq_ite, ite_eq_right]
    exact fun e ↦ hx <| h.detect x fun y ↦ DFunLike.congr_fun e y

lemma Perfect.sum_col (h : C.Perfect) (y) :
    ∑ x, C x y = if y = 0 then (Fintype.card A : K) else 0 := by
  have a (x) : C x y = C (-y) x := by rw [neg_left, h.swap]
  simp_rw [a]
  rw [h.sum_row]
  simp

lemma Perfect.orthogonal (h : C.Perfect) (x y) :
    ∑ t, C x t * C t y = if x = y then (Fintype.card A : K) else 0 := by
  have a (t) : C x t * C t y = C (x-y) t := by rw [sub_left, h.swap t, div_eq_mul_inv]
  simp_rw [a]
  rw [h.sum_row]
  simp [sub_eq_zero]

end

lemma congr_swap_of_alternating (ha : ∀ x, B x x = 1) (x y) : B y x * B x y = 1 := by
  rw [B.swap_of_alternating ha y x, inv_mul_cancel₀ (B.ne_zero x y)]

end Bichar

end OAI.NumberTheory.RankCircuits.EC
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Torus -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Function


def Z := ℝ × ℝ

namespace Z

instance : NormedAddCommGroup Z := inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
instance : NormedSpace ℝ Z := inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))
instance : NormedSpace ℚ Z := inferInstanceAs (NormedSpace ℚ (ℝ × ℝ))
instance : IsAddTorsionFree Z := inferInstanceAs (IsAddTorsionFree (ℝ × ℝ))
instance : Module.IsTorsionFree ℕ Z := inferInstanceAs (Module.IsTorsionFree ℕ (ℝ × ℝ))
instance : Infinite Z := inferInstanceAs (Infinite (ℝ × ℝ))
instance : ProperSpace Z := inferInstanceAs (ProperSpace (ℝ × ℝ))

def coord : Z ≃ₗᵢ[ℝ] ℝ × ℝ :=
  LinearIsometryEquiv.refl _ _

def mk (u v : ℝ) : Z := (u, v)

def u : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap

def v : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma u_mk (a b : ℝ) : u (mk a b) = a := rfl
@[simp] lemma v_mk (a b : ℝ) : v (mk a b) = b := rfl
@[simp] lemma mk_eta (z : Z) : mk (u z) (v z) = z := rfl
@[simp] lemma mk_zero : mk 0 0 = 0 := rfl

lemma ext {x y : Z} (hu : u x = u y) (hv : v x = v y) : x = y :=
  Prod.ext hu hv

lemma norm_def (z : Z) : ‖z‖ = max ‖u z‖ ‖v z‖ := rfl


def frac (n : ℕ) : Z →+ Z where
  toFun z := (n : ℚ)⁻¹ • z
  map_zero' := smul_zero _
  map_add' := smul_add _

@[simp] lemma nsmul_frac (n : ℕ) [NeZero n] (z) : n • frac n z = z := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_inv_smul₀ (by exact_mod_cast NeZero.ne n) z

@[simp] lemma frac_nsmul (n : ℕ) [NeZero n] (z) : frac n (n • z) = z := by
  rw [map_nsmul, nsmul_frac]

lemma frac_mul (n m : ℕ) (z) : frac (n*m) z = frac n (frac m z) := by
  change ((n*m : ℕ) : ℚ)⁻¹ • z = (n : ℚ)⁻¹ • (m : ℚ)⁻¹ • z
  rw [Nat.cast_mul, mul_inv, mul_smul]

end Z


def Pt := UnitAddCircle × UnitAddCircle

instance : NormedAddCommGroup Pt :=
  inferInstanceAs (NormedAddCommGroup (UnitAddCircle × UnitAddCircle))

namespace Pt

def coord : Pt ≃+ UnitAddCircle × UnitAddCircle :=
  AddEquiv.refl _

instance : CompactSpace Pt := inferInstanceAs (CompactSpace (UnitAddCircle × UnitAddCircle))
instance : ConnectedSpace Pt := inferInstanceAs (ConnectedSpace (UnitAddCircle × UnitAddCircle))
instance : DivisibleBy Pt ℤ := inferInstanceAs (DivisibleBy (UnitAddCircle × UnitAddCircle) ℤ)

lemma norm_coord (x : Pt) : ‖coord x‖ = ‖x‖ := rfl

lemma norm_le (x : Pt) : ‖x‖ ≤ 1 / 2 := by
  have hh (a : UnitAddCircle) : ‖a‖ ≤ 1 / 2 := by
    simpa only [abs_one] using AddCircle.norm_le_half_period (x := a) 1 one_ne_zero
  rw [← norm_coord, Prod.norm_def]
  exact max_le (hh _) (hh _)

end Pt


def pr : Z →+ Pt :=
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  Pt.coord.symm.toAddMonoidHom.comp (q.prodMap q)

lemma coord_pr (z : Z) : Pt.coord (pr z) = (↑(Z.u z), ↑(Z.v z)) := rfl

lemma norm_pr {z : Z} (hz : ‖z‖ ≤ 1 / 2) : ‖pr z‖ = ‖z‖ := by
  rw [Z.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hz
  rw [← Pt.norm_coord, coord_pr, Prod.norm_def, Z.norm_def]
  simp only [Real.norm_eq_abs]
  congr 1
  · exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rw [abs_one]; exact hz.1)
  · exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rw [abs_one]; exact hz.2)

lemma norm_pr_le (z : Z) : ‖pr z‖ ≤ ‖z‖ :=
  (le_total ‖z‖ _).elim (fun h ↦ (norm_pr h).le) ((pr z).norm_le.trans)

lemma continuous_pr : Continuous pr :=
  AddMonoidHomClass.continuous_of_bound pr 1 fun z ↦ by rw [one_mul]; exact norm_pr_le z

lemma pr_eq_zero_iff (z : Z) :
    pr z = 0 ↔ ∃ i j : ℤ, z = Z.mk i j := by
  rw [← Pt.coord.injective.eq_iff, coord_pr, map_zero, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨i, h⟩, ⟨j, e⟩⟩
    exact ⟨i, j, Z.ext h.symm e.symm⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩

lemma half_lt_norm {z : Z} (hz : pr z = 0) (hne : z ≠ 0) : 1 / 2 < ‖z‖ :=
  lt_of_not_ge fun h ↦ hne <| norm_eq_zero.mp <| by rw [← norm_pr h, hz, norm_zero]


def Pt.up (x : Pt) : Z :=
  let f := AddCircle.equivIco (1 : ℝ) (- (1 / 2))
  Z.mk (f (Pt.coord x).1) (f (Pt.coord x).2)

@[simp]
lemma pr_up (x : Pt) : pr x.up = x :=
  Pt.coord.injective (Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco)

lemma pr_surjective : Surjective pr := fun x ↦ ⟨_, pr_up x⟩

@[simp]
lemma Pt.norm_up (x : Pt) : ‖x.up‖ = ‖x‖ := by
  have hf (y : UnitAddCircle) :
      ‖((AddCircle.equivIco (1 : ℝ) (- (1 / 2)) y).val)‖ ≤ 1 / 2 := by
    let u := AddCircle.equivIco (1 : ℝ) (- (1 / 2)) y
    exact abs_le.mpr ⟨u.property.1, u.property.2.le.trans (by norm_num)⟩
  have hu : ‖x.up‖ ≤ 1 / 2 := by
    rw [Z.norm_def]
    exact max_le (hf _) (hf _)
  rw [← norm_pr hu, pr_up]

@[simp]
lemma Pt.up_zero : (0 : Pt).up = 0 := by rw [← norm_eq_zero, norm_up, norm_zero]

lemma isOpenMap_pr : IsOpenMap pr :=
  let hc : IsOpenMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  hc.prodMap hc

lemma isQuotientMap_pr : Topology.IsQuotientMap pr :=
  isOpenMap_pr.isQuotientMap continuous_pr pr_surjective

instance : DivisibleBy Pt ℕ := AddGroup.divisibleByNatOfDivisibleByInt Pt


def grid (n : ℕ) : AddSubgroup Pt := (nsmulAddMonoidHom n).ker


abbrev Grid (n : ℕ) := ↥(grid n)

variable {n m : ℕ}

lemma mem_grid {x : Pt} : x ∈ grid n ↔ n • x = 0 := Iff.rfl

lemma grid_mono (h : n ∣ m) : grid n ≤ grid m := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  rw [mem_grid, mul_comm, mul_smul, mem_grid.mp hx, smul_zero]

lemma one_le_norm {z : Z} (hz : pr z = 0) (hne : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨i, j, rfl⟩ := (pr_eq_zero_iff z).mp hz
  rw [Z.norm_def, le_max_iff, Z.u_mk, Z.v_mk]
  simp only [Real.norm_eq_abs]
  rcases ne_or_eq i 0 with hi|rfl
  · left; exact_mod_cast (Int.one_le_abs hi)
  · right
    have hj : j ≠ 0 := by rintro rfl; exact hne (by simp)
    exact_mod_cast (Int.one_le_abs hj)

lemma norm_grid [NeZero n] {x : Pt} (hx : x ∈ grid n) (hne : x ≠ 0) :
    1 ≤ n * ‖x‖ := by
  have h : n • x.up ≠ 0 := by
    apply smul_ne_zero (NeZero.ne n)
    rwa [← norm_pos_iff, Pt.norm_up, norm_pos_iff]
  rw [← Pt.norm_up, ← Real.norm_natCast, ← norm_smul, Nat.cast_smul_eq_nsmul]
  exact one_le_norm (by rw [map_nsmul, pr_up]; exact hx) h

namespace Grid

def inc (h : n ∣ m) : Grid n →+ Grid m := AddSubgroup.inclusion (grid_mono h)

@[simp]
lemma coe_inc (h : n ∣ m) (x : Grid n) : (inc h x : Pt) = x := rfl

lemma val_killed (x : Grid n) : n • (x : Pt) = 0 := x.property

lemma killed (x : Grid n) : n • x = 0 := Subtype.ext x.val_killed

variable [NeZero n]

def pair : ZMod n × ZMod n →+ Grid n :=
  let q : ZMod n × ZMod n →+ Pt :=
    Pt.coord.symm.toAddMonoidHom.comp (ZMod.toAddCircle.prodMap ZMod.toAddCircle)
  q.codRestrict (grid n) fun (x, y) ↦ by
    rw [mem_grid, ← map_nsmul, Prod.smul_mk]
    have hh (z : ZMod n) : n • z = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [hh, hh]
    exact map_zero q

lemma coord_pair (x : ZMod n × ZMod n) :
    Pt.coord (pair x) = (ZMod.toAddCircle x.1, ZMod.toAddCircle x.2) := rfl

lemma pair_intCast (i j : ℤ) :
    (pair ((i : ZMod n), j) : Pt) = pr (Z.mk (i / (n : ℝ)) (j / (n : ℝ))) := by
  apply Pt.coord.injective
  rw [coord_pair, coord_pr, Z.u_mk, Z.v_mk]
  simp only [ZMod.toAddCircle_intCast]

lemma pair_bijective : Bijective (pair (n := n)) := by
  constructor
  · intro x y h
    replace h := congrArg (fun z : Grid n ↦ Pt.coord z) h
    simp only [coord_pair, Prod.mk.injEq, (ZMod.toAddCircle_injective n).eq_iff] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := pr_surjective x
    rw [mem_grid, ← map_nsmul, pr_eq_zero_iff] at hx
    obtain ⟨i, j, h⟩ := hx
    refine ⟨(i,j), Subtype.ext ?_⟩
    rw [pair_intCast]
    change _ = pr z
    apply congrArg pr
    rw [← smul_right_inj (NeZero.ne n), h]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    apply Z.ext <;> simp <;> field_simp


def ofPair : ZMod n × ZMod n ≃+ Grid n := AddEquiv.ofBijective pair pair_bijective

instance : Fintype (Grid n) := Fintype.ofEquiv _ ofPair.toEquiv

lemma card : Fintype.card (Grid n) = n ^ 2 := by
  rw [← Fintype.card_congr (ofPair (n := n)).toEquiv, Fintype.card_prod, ZMod.card, sq]

end Grid

lemma period (i j : ℤ) : pr (Z.mk i j) = 0 :=
  (pr_eq_zero_iff _).mpr ⟨_, _, rfl⟩

lemma exists_order (n : ℕ) (hn : 0 < n) : ∃ x : Pt, addOrderOf x = n := by
  refine ⟨Pt.coord.symm (↑((1 : ℝ) / n),0), ?_⟩
  rw [AddEquiv.addOrderOf_eq, Prod.addOrderOf_mk, AddCircle.addOrderOf_period_div hn,
    addOrderOf_zero, Nat.lcm_one_right]

instance : Infinite Pt := by
  choose f hf using fun n : ℕ ↦ exists_order (n+1) (Nat.succ_pos _)
  refine Infinite.of_injective f fun {a b} h ↦ ?_
  exact Nat.succ.inj ((hf a).symm.trans (h ▸ hf b))

end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Phase -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC




structure Hamel where
  proj : Z →+ Z
  period : ∀ z, pr z = 0 → proj z = z
  tors : ∀ z, ∃ n : ℕ, 0 < n ∧ pr (n • proj z) = 0

lemma hamel_exists : Nonempty Hamel := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1:ℝ) ≠ 0 from one_ne_zero)
  let g : Z →+ Z := {
    toFun z := Z.mk (f (Z.u z)) (f (Z.v z))
    map_zero' := by simp
    map_add' := by intros; apply Z.ext <;> simp
  }
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff z).mp hz
    have hh (a : ℤ) : f a = a := by
      simpa [hf] using map_zsmul f a (1 : ℝ)
    simp [g, hh]
  · intro z
    change ∃ n : ℕ, 0 < n ∧ pr (n • Z.mk (f (Z.u z)) (f (Z.v z))) = 0
    generalize f (Z.u z) = a, f (Z.v z) = b
    refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos, ?_⟩
    rw [pr_eq_zero_iff]
    refine ⟨a.num * b.den, a.den * b.num, ?_⟩
    have ha := congrArg (fun t : ℚ ↦ (t : ℝ)) a.den_mul_eq_num
    have hb := congrArg (fun t : ℚ ↦ (t : ℝ)) b.den_mul_eq_num
    push_cast at ha hb
    apply Z.ext <;> simp [← ha, ← hb] <;> ring

def bar : Z →+ Z := hamel_exists.some.proj

lemma bar_period {z} (hz : pr z = 0) : bar z = z :=
  hamel_exists.some.period z hz

lemma bar_tors (z) : ∃ n : ℕ, 0 < n ∧ pr (n • bar z) = 0 :=
  hamel_exists.some.tors z

lemma bar_grid {z : Z} {n : ℕ} (hn : n ≠ 0) (hz : pr z ∈ grid n) : bar z = z := by
  rw [mem_grid, ← map_nsmul] at hz
  rw [← smul_right_inj hn, ← map_nsmul, bar_period hz]

@[simp] lemma bar_bar (z) : bar (bar z) = bar z := by
  obtain ⟨n, hn, e⟩ := bar_tors z
  rw [← smul_right_inj hn.ne', ← map_nsmul, bar_period e]


def turn : AddChar ℝ ℂ where
  toFun x := Complex.exp ((x : ℂ) * (Real.pi * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [add_mul, Complex.exp_add]

lemma turn_one : turn 1 = -1 := by simp [turn]

lemma turn_ne (x) : turn x ≠ 0 := Complex.exp_ne_zero _

lemma turn_sq (x) : turn x ^ 2 = 1 ↔ ∃ n : ℤ, x = n := by
  rw [sq, ← AddChar.map_add_eq_mul]
  simp only [turn, AddChar.coe_mk, Complex.exp_eq_one_iff]

  refine exists_congr fun n ↦ ?_
  push_cast
  have hp : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [show ((x : ℂ) + x) * (Real.pi * Complex.I) =
    x * (2 * Real.pi * Complex.I) by ring, mul_left_inj' hp]
  norm_cast

def Z.area (x y : Z) : ℝ := u x * v y - v x * u y


def phase : Bichar Z ℂ where
  toFun x y := turn (Z.area (bar x) (bar y))
  nz _ _ := turn_ne _
  left x y z := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; simp only [map_add, Z.area]; ring
  right x y z := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; simp only [map_add, Z.area]; ring

lemma phase_def (x y) : phase x y = turn (Z.area (bar x) (bar y)) := rfl

@[simp] lemma phase_self (x) : phase x x = 1 := by
  simp [phase_def, Z.area, mul_comm, AddChar.map_zero_eq_one]

lemma phase_swap (x y) : phase x y = (phase y x)⁻¹ :=
  phase.swap_of_alternating phase_self x y

@[simp] lemma phase_bar_left (x y) : phase (bar x) y = phase x y := by simp [phase_def]
@[simp] lemma phase_bar_right (x y) : phase x (bar y) = phase x y := by simp [phase_def]

lemma phase_sq_period {x y} (hx : pr x = 0) (hy : pr y = 0) : phase x y ^ 2 = 1 := by
  rw [phase_def, bar_period hx, bar_period hy, turn_sq]
  obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff _).mp hx
  obtain ⟨k,l,rfl⟩ := (pr_eq_zero_iff _).mp hy
  exact ⟨i*l-j*k, by simp [Z.area]⟩

lemma bar_period_of_phase (x) (h : ∀ y, pr y = 0 → phase x y ^ 2 = 1) : pr (bar x) = 0 := by
  have a (i j : ℤ) : ∃ k : ℤ, Z.u (bar x) * j - Z.v (bar x) * i = k := by
    specialize h _ (period i j)
    rw [phase_def, bar_period (period i j), turn_sq] at h
    exact h
  obtain ⟨i,hi⟩ := a 0 1
  obtain ⟨j,hj⟩ := a (-1) 0
  simp at hi hj
  exact (pr_eq_zero_iff _).mpr ⟨i,j,Z.ext hi hj⟩

lemma phase_pow_one {x y} {m n : ℕ} (hx : pr (m • bar x) = 0) (hy : pr (n • bar y) = 0) :
    phase x y ^ (n*m*2) = 1 := by
  simpa only [phase.nsmul_left, phase.nsmul_right, phase_bar_left, phase_bar_right, pow_mul]
    using phase_sq_period hx hy

lemma phase_tors (x y) : ∃ n : ℕ, 0 < n ∧ phase x y ^ n = 1 := by
  obtain ⟨m,hm,hx⟩ := bar_tors x
  obtain ⟨n,hn,hy⟩ := bar_tors y
  exact ⟨_,by positivity,phase_pow_one hx hy⟩

namespace Grid

def up {n} (x : Grid n) : Z := Pt.up x

@[simp] lemma pr_up {n} (x : Grid n) : pr x.up = (x : Pt) := EC.pr_up x

variable {n : ℕ}

lemma phase_sq_congr_left {x x' t : Z} (h : pr x = pr x') (ht : pr t ∈ grid n) :
    phase x t ^ (n*2) = phase x' t ^ (n*2) := by
  have a : phase (x-x') (n • t) ^ 2 = 1 :=
    phase_sq_period (by rw [map_sub,h,sub_self]) (by rw [map_nsmul]; exact ht)
  rw [phase.nsmul_right, ← pow_mul, phase.sub_left, div_pow] at a
  exact (div_eq_one_iff_eq (pow_ne_zero _ (phase.ne_zero _ _))).mp a

lemma phase_sq_congr_right {x x' t : Z} (h : pr x = pr x') (ht : pr t ∈ grid n) :
    phase t x ^ (n*2) = phase t x' ^ (n*2) := by
  rw [phase_swap t x, phase_swap t x', inv_pow, inv_pow, phase_sq_congr_left h ht]

lemma up_mem (x : Grid n) : pr x.up ∈ grid n := by rw [pr_up]; exact x.property


def chi (n : ℕ) : Bichar (Grid n) ℂ where
  toFun x t := phase t.up x.up ^ (n*2)
  nz _ _ := pow_ne_zero _ (phase.ne_zero _ _)
  left x y z := by
    rw [← mul_pow, ← phase.add_right]
    exact phase_sq_congr_right (by simp) z.up_mem
  right x y z := by
    rw [← mul_pow, ← phase.add_left]
    exact phase_sq_congr_left (by simp) x.up_mem

lemma chi_def (x t : Grid n) : chi n x t = phase t.up x.up ^ (n*2) := rfl

lemma chi_eq {x t : Grid n} {z w : Z} (hz : pr z = (x : Pt)) (hw : pr w = (t : Pt)) :
    chi n x t = phase w z ^ (n*2) := by
  rw [chi_def, phase_sq_congr_left ((pr_up t).trans hw.symm) x.up_mem]
  exact phase_sq_congr_right ((pr_up x).trans hz.symm) (by rw [hw]; exact t.property)

@[simp] lemma chi_self (x : Grid n) : chi n x x = 1 := by simp [chi_def]

lemma chi_swap (x t : Grid n) : chi n x t = (chi n t x)⁻¹ :=
  (chi n).swap_of_alternating chi_self x t

lemma chi_pow (x t : Grid n) : chi n x t ^ n = 1 := by
  rw [← (chi n).nsmul_left, x.killed, Bichar.zero_left]

lemma perfect (n : ℕ) [NeZero n] : (chi n).Perfect where
  self := chi_self
  detect x h := by
    apply Subtype.ext
    change (x : Pt) = 0
    rw [← pr_up, ← bar_grid (NeZero.ne n) x.up_mem]
    apply bar_period_of_phase
    intro y hy
    let z := (n : ℚ)⁻¹ • y
    have hz : n • z = y := by
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      exact smul_inv_smul₀ (by exact_mod_cast NeZero.ne n) y
    let t : Grid n := ⟨pr z, mem_grid.mpr (by rw [← map_nsmul, hz, hy])⟩
    rw [← hz, phase.nsmul_right, ← pow_mul,
      ← chi_eq (x := t) rfl (pr_up x), chi_swap t x, h, inv_one]

end Grid

end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Theta -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open UpperHalfPlane


structure Theta where
  tau : ℍ
  s : ℂ
  sne : s ≠ 0
  gauge : Bichar Pt ℂ

namespace Theta

variable (T : Theta)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic


def coord : Z →ₗ[ℝ] ℂ where
  toFun z := Z.v z * (T.tau : ℂ) + Z.u z
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [Complex.real_smul]; ring

lemma coord_def (z) : T.coord z = Z.v z * (T.tau : ℂ) + Z.u z := rfl

instance : FiniteDimensional ℝ Z := inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ))

lemma coord_bijective : Function.Bijective T.coord := by
  constructor
  · intro x y h
    obtain ⟨e,f⟩ := indep_real T.tau h
    exact Z.ext f e
  · intro z
    let b := z.im / T.tau.im
    refine ⟨Z.mk (z.re - b * T.tau.re) b, ?_⟩
    apply Complex.ext <;> simp [coord_def, b, T.tau.im_ne_zero]


def chart : Z ≃L[ℝ] ℂ :=
  ((LinearEquiv.ofBijective T.coord T.coord_bijective).trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ T.s T.sne).restrictScalars ℝ)).toContinuousLinearEquiv

lemma chart_def (x) : T.chart x = T.s * T.coord x := rfl

@[simp] lemma coord_chart_symm (t) : T.coord (T.chart.symm t) = t / T.s := by
  rw [eq_div_iff T.sne, mul_comm, ← chart_def, T.chart.apply_symm_apply]

lemma coord_lat (x) : T.coord x ∈ lat T.tau ↔ pr x = 0 := by
  rw [mem_lat, pr_eq_zero_iff]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨b,a,T.coord_bijective.injective (by rw [← h]; simp [coord_def])⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨b,a,by simp [coord_def]⟩

def q : Bichar Z ℂ where
  toFun x y := Complex.exp (((Z.v x : ℂ) * T.coord y - Z.area (bar x) y) * (Real.pi * Complex.I)) *
    T.gauge (pr x) (pr y)
  nz := by simp
  left x y z := by
    rw [map_add pr, T.gauge.add_left, mul_mul_mul_comm (Complex.exp _) (T.gauge (pr x) _) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area]; ring
  right x y z := by
    rw [map_add pr, T.gauge.add_right, mul_mul_mul_comm (Complex.exp _) (T.gauge _ (pr y)) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area]; ring


def lin : Bichar Z ℂ where
  toFun x y := Complex.exp (2 * Real.pi * Complex.I * Z.v x * T.coord y)
  nz := by simp
  left := by intros; rw [← Complex.exp_add]; congr 1; simp; ring
  right := by intros; rw [← Complex.exp_add]; congr 1; simp; ring

def frame : Bichar Z ℂ where
  toFun x y := T.q x y * T.q y x / T.lin x y
  nz := by simp
  left := by intros; simp only [Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ring_nf
  right := by intros; simp only [Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ring_nf

lemma frame_def (x y) : T.frame x y = T.q x y * T.q y x / T.lin x y := rfl

lemma frame_period {x} (hx : pr x = 0) (y) : T.frame x y = phase x y := by
  rw [frame_def, div_eq_iff (T.lin.ne_zero x y), phase_def, bar_period hx]
  change (Complex.exp _ * T.gauge (pr x) (pr y)) * (Complex.exp _ * T.gauge (pr y) (pr x))
    = Complex.exp _ * Complex.exp _
  rw [hx, Bichar.zero_left, Bichar.zero_right, mul_one, mul_one, bar_period hx,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; simp [coord_def,Z.area]; ring

def sigma (x : Z) : ℂ :=
  T.s * theta T.tau (T.coord x) * T.q x x

def psi (z x : Z) : ℂ :=
  T.sigma (x + z) * phase z x

open PeriodPair


def x (p : Pt) : ℂ :=
  ℘[stdPair T.tau] (T.coord p.up) / T.s ^ 2


def y (p : Pt) : ℂ :=
  ℘'[stdPair T.tau] (T.coord p.up) / (2 * T.s ^ 3)


def zeta (p : Pt) : ℂ :=
  (L T.tau (T.coord p.up) + 2 * Real.pi * Complex.I * Z.v p.up) / T.s

end Theta


def eps (x : Z) : ℂ :=
  turn (Z.u x ^ 2 + Z.u x * Z.v x + Z.v x ^ 2)

def mult (l x : Z) : ℂ :=
  eps l * phase l x


def Period (d : ℤ) (f : Z → ℂ) : Prop :=
  ∀ ⦃l⦄, pr l = 0 → ∀ x, f (l + x) = mult l x ^ d * f x

namespace Theta

variable (T : Theta)

open Classical in

def lead (x : Z) : ℂ :=
  if pr x = 0 then eps x else T.sigma x




def changeAt (d : ℤ) (z x y : Z) : ℂ :=
  (T.q y y * T.frame x y) ^ d * (T.frame z y * phase z y)


def trace (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) (t : ℂ) : ℂ :=
  f (x + T.chart.symm t) / T.changeAt d z x (T.chart.symm t)

def Hol (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) : Prop :=
  AnalyticAt ℂ (T.trace d z f x) 0




structure Sec (d : ℤ) (z : Z) (f : Z → ℂ) : Prop where
  per : Period d f
  hol : ∀ x, T.Hol d z f x


def Regular (d : ℤ) (z : Z) (S : Set Z) (f : Z → ℂ) : Prop :=
  ∃ k w g h, T.Sec (d+k) (z+w) g ∧ T.Sec k w h ∧
    ∀ x ∈ S, h x ≠ 0 ∧ g x = f x * h x

end Theta

end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Place -/
section
section

namespace OAI.NumberTheory.RankCircuits

scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Cp (p : Nat.Primes) := PadicComplex p.val

variable (K : Type*) [Field K]

abbrev Arch := K →+* ℂ
abbrev FinEmb (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace := Σ p, FinEmb K p

end OAI.NumberTheory.RankCircuits
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Atlas -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC


inductive World
  | inf (g : ℂ ≃+* ℂ)
  | fin {p : Nat.Primes} (g : ℂ ≃+* Cp p)

def World.v : World → AbsoluteValue ℂ ℝ
  | .inf g => (NormedField.toAbsoluteValue ℂ).comp g.toRingHom.injective
  | .fin g => (NormedField.toAbsoluteValue _).comp g.toRingHom.injective

def shortCurve (a b : ℤ) : WeierstrassCurve ℤ := ⟨0,0,0,a,b⟩

def curveTrace (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic in


structure Model where
  T : Theta
  (a b : ℤ)
  g2 : (stdPair T.tau).g₂ = -4 * (a : ℂ) * T.s ^ 4
  g3 : (stdPair T.tau).g₃ = -4 * (b : ℂ) * T.s ^ 6
  disc : 4*a^3 + 27*b^2 ≠ 0
  auto : (ℂ ≃+* ℂ) → Pt ≃+ Pt
  auto_x : ∀ g P, T.x (auto g P) = g (T.x P)
  auto_y : ∀ g P, T.y (auto g P) = g (T.y P)

def Model.Good (E : Model) (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬(p.val : ℤ) ∣ 4*E.a^3 + 27*E.b^2

def Model.tr (E : Model) : Nat.Primes → ℤ :=
  curveTrace (shortCurve E.a E.b)


structure Geo extends Model where
  delta : World → Pt → ℝ
  logN : World → Pt → ℝ
  metric : ∀ w z, w.v (T.sigma z) = delta w (pr z) * Real.exp (logN w (pr z))
  quadratic : ∀ w P Q, logN w (P+Q) + logN w (P-Q) = 2*(logN w P + logN w Q)
  Cgeo : ℕ
  Cgeo_pos : 0 < Cgeo
  coeff : a.natAbs + b.natAbs ≤ Cgeo
  x_metric : ∀ w P, P ≠ 0 →
    delta w P ^ 2 * max 1 (w.v (T.x P)) ∈ Set.Icc ((1:ℝ)/Cgeo) Cgeo
  arch_upper : ∀ g P, delta (.inf g) P ≤ Cgeo * ‖auto g P‖
  arch_lower : ∀ g P, ‖auto g P‖ ≤ Cgeo * delta (.inf g) P
  x_exact : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    toModel.Good p ∨ 1 < ‖g (T.x P)‖ →
    delta (.fin g) P ^ 2 * max 1 ‖g (T.x P)‖ = 1



structure Base extends Geo where
  r : ℕ
  r_pos : 0 < r
  seed : AddSubgroup Pt
  seed_torsion : ∀ P ∈ seed, IsOfFinAddOrder P → P = 0
  seed_fixed : ∀ g P, P ∈ seed → auto g P = P
  vec : Pt →+ EuclideanSpace ℝ (Fin r)
  arch_seed : ∀ g P, P ∈ seed → logN (.inf g) P = ‖vec P‖ ^ 2
  fin_seed : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ∈ seed → logN (.fin g) P = 0
  
  ell : Nat.Primes
  ell_large : 11 ≤ ell.val
  ell_good : toModel.Good ell
  ell_seed : ∀ (g : ℂ ≃+* Cp ell) P, P ∈ seed → delta (.fin g) P < 1
  
  rad : ℤ
  rad_ne : rad ≠ 0
  ell_rad : ¬ (ell.val : ℤ) ∣ rad
  root : ℂ
  root_sq : root ^ 2 = (rad : ℂ)
  bad : Finset Nat.Primes
  ell_bad : ell ∈ bad
  clean_good : ∀ p, p ∉ bad → toModel.Good p
  clean_large : ∀ p, p ∉ bad → 11 ≤ p.val
  clean_rad : ∀ p, p ∉ bad → ¬ (p.val : ℤ) ∣ rad

  
  C : ℕ
  C_large : 100 ≤ C
  C_dom : r + Cgeo + bad.card + rad.natAbs ≤ C
  bad_le : ∀ p ∈ bad, p.val ≤ C
  dense : ∀ v, ∃ P ∈ seed, dist (vec P) v ≤ C
  sep : ∀ p ∈ bad, ∀ (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    IsOfFinAddOrder P → 1 / (C : ℝ) ≤ delta (.fin g) P

namespace Base

variable (E : Base)

abbrev ℓ : ℕ := E.ell.val

def level (n : ℕ) : AddSubgroup Pt :=
  E.seed.comap (nsmulAddMonoidHom n)

def height (P : Pt) : ℝ := ‖E.vec P‖ ^ 2

end Base

def fullLevel (E : Base) (k : ℕ) : ℕ :=
  32 * (E.ℓ ^ k) ^ 32


def UnramifiedAt (K : Type*) [Field K] [CharZero K] (p : Nat.Primes) : Prop :=
  ∀ (e : FinEmb K p) (σ : K ≃ₐ[ℚ] K),
    (∀ x, ‖e x‖ ≤ 1 → ‖e (σ x) - e x‖ < 1) → σ = 1


structure Adequate (E : Base) (k : ℕ) (S : Subfield ℂ) : Prop where
  nf : NumberField S
  gal : IsGalois ℚ S
  unr : ∀ p, p ∉ E.bad → UnramifiedAt S p
  degree : Module.finrank ℚ S ∣ E.C * E.ℓ ^ (k*E.C)
  roots : ∀ z : ℂ, z ^ ((E.ℓ ^ k) ^ (256 + E.ℓ)) = 1 → z ∈ S
  root : E.root ∈ S
  x : ∀ P ∈ E.level (fullLevel E k), E.T.x P ∈ S
  y : ∀ P ∈ E.level (fullLevel E k), E.T.y P ∈ S
  sigma : ∀ z, pr z ∈ E.level (fullLevel E k) → E.T.sigma z ∈ S
  phase : ∀ z w, pr z ∈ E.level (fullLevel E k) → pr w ∈ E.level (fullLevel E k) → phase z w ∈ S


structure Env extends Base where
  sub : ℕ → Subfield ℂ
  adequate : ∀ k, C ≤ k → Adequate toBase k (sub k)


structure Job (E : Env) where
  k : ℕ
  large : E.C ≤ k

namespace Job

variable {E : Env} (J : Job E)

def d : ℕ := E.ℓ ^ J.k

def mainN : ℕ := 32 * J.d ^ 4

def fullN : ℕ := 32 * J.d ^ 32

def main : AddSubgroup Pt := E.level J.mainN

def full : AddSubgroup Pt := E.level J.fullN

def Test (p : Nat.Primes) : Prop := p ∉ E.bad ∧ p.val ≤ J.d

instance : NeZero J.k := ⟨(lt_of_lt_of_le (by decide : 0 < 100) (E.C_large.trans J.large)).ne'⟩

theorem d_pos : 0 < J.d := pow_pos E.ell.prop.pos _

instance : NeZero J.d := ⟨J.d_pos.ne'⟩

instance : NeZero J.mainN := by unfold mainN; infer_instance

instance : NeZero J.fullN := by unfold fullN; infer_instance


def b : Pt :=
  (exists_order (J.d ^ 8) (pow_pos J.d_pos _)).choose

theorem b_order : addOrderOf J.b = J.d ^ 8 :=
  (exists_order (J.d ^ 8) (pow_pos J.d_pos _)).choose_spec


def K := ↥(E.sub J.k)

instance : Field J.K := inferInstanceAs (Field ↥(E.sub J.k))

instance : NumberField J.K := (E.adequate _ J.large).nf

instance : IsGalois ℚ J.K := (E.adequate _ J.large).gal

def incl : J.K →+* ℂ := (E.sub J.k).subtype

open Classical in

def read (x : ℂ) : J.K :=
  if h : x ∈ E.sub J.k then
    show ↥(E.sub J.k) from ⟨x,h⟩
  else 0

abbrev Gal := J.K ≃ₐ[ℚ] J.K

end Job


def Model.θ (E : Model) (p : Nat.Primes) : ℝ :=
  Real.arccos (E.tr p / (2 * Real.sqrt p.val))

namespace Base

variable (E : Base)

open Classical in
def flip (p : Nat.Primes) : Bool :=
  decide (¬IsSquare (E.rad : ZMod p.val))


def angle (p : Nat.Primes) : ℝ :=
  if E.flip p then E.θ p + Real.pi else E.θ p

def Untwisted : Prop := E.rad = 1



structure Matches (W : WeierstrassCurve ℤ) (r : ℕ) : Prop where
  rank_or : r = 0 ∨ (r = E.r ∧ E.Untwisted)
  cos : ∀ p, p ∉ E.bad →
    2 * Real.sqrt p.val * Real.cos (E.angle p) = (curveTrace W p : ℝ)

end Base

def Admissible (W : WeierstrassCurve ℤ) : Prop :=
  W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.Δ ≠ 0


def Existence : Prop :=
  ∀ W : WeierstrassCurve ℤ, Admissible W → ∀ r : ℕ,
    ∀ P : Fin r → (W.map (Int.castRingHom ℚ)).toAffine.Point, LinearIndependent ℤ P →
    ∃ E : Env, E.Matches W r

end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Curve -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC



def discriminant (a b : ℤ) : ℤ := -16*(4*a^3 + 27*b^2)


def Smooth (a b : ℤ) (F : Type*) [Field F] : Prop :=
  (discriminant a b : F) ≠ 0

variable {F K : Type*} [Field F] [Field K] {a b : ℤ}

lemma smooth_char_zero [CharZero F] (h : 4*a^3 + 27*b^2 ≠ 0) : Smooth a b F := by
  rw [Smooth, Int.cast_ne_zero]
  exact mul_ne_zero (by decide) h

lemma discriminant_cast (a b) :
    (discriminant a b : F) = -16*(4*(a:F)^3 + 27*(b:F)^2) := by
  simp [discriminant]

lemma Smooth.two (h : Smooth a b F) : (2:F) ≠ 0 := by
  rw [Smooth,discriminant_cast, show (16:F) = 2^4 by ring] at h
  intro e
  rw [e] at h
  simp at h

lemma Smooth.disc (h : Smooth a b F) : 4*(a:F)^3 + 27*(b:F)^2 ≠ 0 := by
  rw [Smooth,discriminant_cast] at h
  exact right_ne_zero_of_mul h

lemma Smooth.map_iff (j : F →+* K) : Smooth a b K ↔ Smooth a b F := by
  rw [Smooth,Smooth,←map_intCast j]
  exact map_ne_zero_iff _ j.injective

def On (a b : ℤ) (x y : F) := y^2 = x^3 + a*x + b

namespace On

variable {x y : F}

lemma map_iff (j : F →+* K) : On a b (j x) (j y) ↔ On a b x y := by
  unfold On
  rw [←map_intCast j a,←map_intCast j b, ←map_pow, ←map_pow, ←map_mul, ←map_add, ←map_add,
    j.injective.eq_iff]

lemma map (h : On a b x y) (j : F →+* K) : On a b (j x) (j y) :=
  (map_iff j).mpr h

lemma discriminant_expansion (h : On a b x y) :
    let d := 3*x^2 + a
    (discriminant a b : F) =
      d^2 * (16*((3*x)^2-4*d)) +
        (2*y)^2 * (4*(-4*(3*x)^3-27*y^2+18*(3*x)*d)) := by
  dsimp only
  rw [discriminant_cast,mul_pow 2 y, h]
  ring

lemma smooth (h : On a b x y) (s : Smooth a b F) :
    3*x^2+a ≠ 0 ∨ 2*y ≠ 0 := by
  by_contra! hh
  exact s (by rw [h.discriminant_expansion,hh.1,hh.2]; ring)

end On



structure Slope (a : ℤ) (x y u v m : F) : Prop where
  slope : m * (x-u) = y-v
  dual : m * (y+v) = x^2 + x*u + u^2 + a

structure Chord (a : ℤ) (x y u v X Y m : F) : Prop extends Slope a x y u v m where
  sum : X = m^2 - x - u
  last : Y = m*(x-X) - y

namespace Slope

variable {x y u v m n : F}

lemma of_ne (hxy : On a b x y) (huv : On a b u v) (h : x ≠ u)
    (hm : m*(x-u) = y-v) : Slope a x y u v m := by
  refine ⟨hm, mul_right_cancel₀ (sub_ne_zero.mpr h) ?_⟩
  unfold On at *
  linear_combination hxy - huv + (y+v)*hm

lemma self (hm : m*(2*y) = 3*x^2 + a) : Slope a x y x y m :=
  ⟨by ring, by linear_combination hm⟩

lemma nonvertical (h : Slope a x y u v m) (s : Smooth a b F) (hxy : On a b x y) :
    x ≠ u ∨ y + v ≠ 0 := by
  by_contra! hh
  rcases hh with ⟨rfl,e⟩
  have yv : y = v := sub_eq_zero.mp (by rw [←h.slope];ring)
  rcases hxy.smooth s with hz|hz
  · apply hz
    linear_combination -h.dual + m * e
  · exact hz (by linear_combination yv + e)

lemma unique (h : Slope a x y u v m) (h' : Slope a x y u v n) (s : Smooth a b F)
    (hxy : On a b x y) : m = n := by
  rcases h.nonvertical s hxy with ne|ne
  · exact mul_right_cancel₀ (sub_ne_zero.mpr ne) (h.slope.trans h'.slope.symm)
  · exact mul_right_cancel₀ ne (h.dual.trans h'.dual.symm)

end Slope

namespace Chord

variable {x y u v X Y m : F}

lemma map (h : Chord a x y u v X Y m) (j : F →+* K) :
    Chord a (j x) (j y) (j u) (j v) (j X) (j Y) (j m) :=
  ⟨⟨by simpa using congrArg j h.slope, by simpa using congrArg j h.dual⟩,
   by simpa using congrArg j h.sum, by simpa using congrArg j h.last⟩

lemma pair (h : Chord a x y u v X Y m) :
    x*u+u*X+X*x = a-2*m*(y-m*x) := by
  rw [h.sum]
  linear_combination h.dual - m*h.slope

lemma prod (h : Chord a x y u v X Y m) (hxy : On a b x y) :
    x*u*X = (y-m*x)^2 - b := by
  unfold On at hxy
  linear_combination x*h.pair - hxy - x^2*h.sum

end Chord



structure Curve (a b : ℤ) (F G : Type*) [Field F] [AddCommGroup G] where
  smooth : Smooth a b F
  x : G → F
  y : G → F
  x0 : x 0 = 0
  y0 : y 0 = 0
  on : ∀ {P}, P ≠ 0 → On a b (x P) (y P)
  exists_pt : ∀ {u v}, On a b u v → ∃ P, P ≠ 0 ∧ x P = u ∧ y P = v
  inj : ∀ {P Q}, P ≠ 0 → Q ≠ 0 → x P = x Q → y P = y Q → P = Q
  x_neg : ∀ P, x (-P) = x P
  y_neg : ∀ P, y (-P) = -y P
  add : ∀ {P Q}, P ≠ 0 → Q ≠ 0 → P+Q ≠ 0 → ∃ m,
    Chord a (x P) (y P) (x Q) (y Q) (x (P+Q)) (y (P+Q)) m

namespace Curve

@[simp] lemma _s_x0 {a b : ℤ} {G : Type*} [AddCommGroup G] (E : Curve a b F G) : E.x 0 = 0 := E.x0
@[simp] lemma _s_y0 {a b : ℤ} {G : Type*} [AddCommGroup G] (E : Curve a b F G) : E.y 0 = 0 := E.y0
@[simp] lemma _s_x_neg {a b : ℤ} {G : Type*} [AddCommGroup G] (E : Curve a b F G) (P : G) : E.x (-P) = E.x P := E.x_neg P
@[simp] lemma _s_y_neg {a b : ℤ} {G : Type*} [AddCommGroup G] (E : Curve a b F G) (P : G) : E.y (-P) = -E.y P := E.y_neg P

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable (E : Curve a b F G)

lemma ext {P Q} (h : P = 0 ↔ Q = 0) (hx : E.x P = E.x Q) (hy : E.y P = E.y Q) :
    P = Q := by
  by_cases hp : P = 0
  · exact hp.trans (h.mp hp).symm
  exact E.inj hp (h.not.mp hp) hx hy

lemma add_of_chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) {X Y m}
    (h : Chord a (E.x P) (E.y P) (E.x Q) (E.y Q) X Y m) :
    P+Q ≠ 0 ∧ E.x (P+Q) = X ∧ E.y (P+Q) = Y := by
  have ne : P+Q ≠ 0 := by
    intro eq
    have := h.nonvertical E.smooth (E.on hp)
    rw [eq_neg_of_add_eq_zero_left eq] at this
    simp at this
  obtain ⟨n,c⟩ := E.add hp hq ne
  have mn := h.unique c.toSlope E.smooth (E.on hp)
  subst n
  have e := c.sum.trans h.sum.symm
  exact ⟨ne,e,by rw [c.last,h.last,e]⟩

lemma x_eq_iff {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) : E.x P = E.x Q ↔ P = Q ∨ P = -Q := by
  constructor
  · intro eq
    have sy : E.y P ^ 2 = E.y Q ^ 2 := by
      rw [show E.y P ^ 2 = _ from E.on hp, show E.y Q ^ 2 = _ from E.on hq,eq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sy with e|e
    · exact .inl (E.inj hp hq eq e)
    · exact .inr (E.inj hp (by simpa) (by simpa) (by simpa))
  · rintro (rfl|rfl) <;> simp

lemma y_eq_zero (P) : E.y P = 0 ↔ P + P = 0 := by
  constructor
  · intro e
    rw [←neg_eq_iff_add_eq_zero]
    exact E.ext (by simp) (by simp) (by simp [e])
  · intro h
    have : E.y P = -E.y P := (congrArg E.y (eq_neg_of_add_eq_zero_left h)).trans (E.y_neg P)
    exact (mul_eq_zero_iff_left E.smooth.two).mp (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp this)

def mkPt {x y : F} (h : On a b x y) : G :=
  (E.exists_pt h).choose

@[simp] lemma mkPt_ne {x y} (h : On a b x y) : E.mkPt h ≠ 0 := (E.exists_pt h).choose_spec.1
@[simp] lemma x_mkPt {x y} (h : On a b x y) : E.x (E.mkPt h) = x := (E.exists_pt h).choose_spec.2.1
@[simp] lemma y_mkPt {x y} (h : On a b x y) : E.y (E.mkPt h) = y := (E.exists_pt h).choose_spec.2.2

variable (D : Curve a b K H) (j : F →+* K)

lemma exists_map : ∃ f : G →+ H, ∀ P,
    (f P = 0 ↔ P = 0) ∧ D.x (f P) = j (E.x P) ∧ D.y (f P) = j (E.y P) := by
  classical
  let f := fun P ↦ if h : P ≠ 0 then D.mkPt ((E.on h).map j) else 0
  have f0 : f 0 = 0 := by simp [f]

  have ne (P) : f P = 0 ↔ P = 0 := by
    by_cases h : P = 0 <;> simp [f,h]
  have x (P) : D.x (f P) = j (E.x P) := by
    by_cases h : P = 0 <;> simp [f,h]
  have y (P) : D.y (f P) = j (E.y P) := by
    by_cases h : P = 0 <;> simp [f,h]
  refine ⟨⟨⟨f,f0⟩,?_⟩, fun P ↦ ⟨ne P,x P,y P⟩⟩
  intro P Q
  change f (P+Q) = f P + f Q
  rcases eq_or_ne P 0 with rfl|hp
  · simp [f0]
  rcases eq_or_ne Q 0 with rfl|hq
  · simp [f0]
  by_cases h : P+Q = 0
  · rw [h,f0, eq_comm, ←eq_neg_iff_add_eq_zero,eq_neg_of_add_eq_zero_left h]
    exact D.ext (by simp [ne]) (by simp [x]) (by simp [y])
  obtain ⟨m,c⟩ := E.add hp hq h
  have cj := c.map j
  simp only [←x,←y] at cj
  obtain ⟨n,ex,ey⟩ := D.add_of_chord ((ne P).not.mpr hp) ((ne Q).not.mpr hq) cj
  exact (D.inj n ((ne _).not.mpr h) ex ey).symm

def map : G →+ H := (E.exists_map D j).choose

@[simp] lemma map_zero_iff (P) : E.map D j P = 0 ↔ P = 0 :=
  ((E.exists_map D j).choose_spec P).1

@[simp] lemma x_map (P) : D.x (E.map D j P) = j (E.x P) :=
  ((E.exists_map D j).choose_spec P).2.1

@[simp] lemma y_map (P) : D.y (E.map D j P) = j (E.y P) :=
  ((E.exists_map D j).choose_spec P).2.2

lemma map_injective : Function.Injective (E.map D j) :=
  (injective_iff_map_eq_zero _).mpr fun P ↦ (E.map_zero_iff D j P).mp

lemma mem_range (P) : (∃ Q, E.map D j Q = P) ↔
    (∃ x, j x = D.x P) ∧ (∃ y, j y = D.y P) := by
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨⟨_,(E.x_map ..).symm⟩,⟨_,(E.y_map ..).symm⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    rcases eq_or_ne P 0 with rfl|hp
    · exact ⟨0,by simp⟩
    have h : On a b x y := (On.map_iff j).mp (by rw [hx,hy]; exact D.on hp)
    exact ⟨E.mkPt h, D.inj (by simp) hp (by simp [hx]) (by simp [hy])⟩

end Curve
end OAI.NumberTheory.RankCircuits.EC
end
end
end

