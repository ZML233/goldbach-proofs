import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part51
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.NumberTheory.Padics.ProperSpace

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Spark -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

abbrev F (p : Nat.Primes) := ZMod p
abbrev G (p : Nat.Primes) := GLoc p

def χ (p : Nat.Primes) : G p →* ℤ_[p] :=
  (Units.coeHom _).comp (locCyc p p)

def ω (p : Nat.Primes) : G p →* F p :=
  PadicInt.toZMod.toMonoidHom.comp (χ p)

lemma χ_cycl (g : G p) : χ p g = (cycl p (loc p g) : ℤ_[p]) := rfl

lemma ω_cycl (g : G p) : ω p g = (cycl₁ p (loc p g) : F p) := rfl

lemma red_χ (g : G p) : PadicInt.toZMod (χ p g) = ω p g := rfl

lemma χ_cont (p : Nat.Primes) : Continuous (χ p) :=
  Units.continuous_val.comp ((continuous_cycl p).comp (continuous_loc p))

lemma ω_cont (p : Nat.Primes) : Continuous (ω p) :=
  continuous_toZMod.comp (χ_cont p)

lemma char_ne {R : Type*} [MonoidWithZero R] [Nontrivial R] (r : G p →* R) (g : G p) :
    r g ≠ 0 := (r.toHomUnits g).ne_zero

lemma char_inv (r : G p →* F p) (g : G p) : r g⁻¹ = (r g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, inv_mul_cancel, map_one]

lemma ω_prim (p : Nat.Primes) : IsPrimitiveRoot (ω p (tau p)) ((p : ℕ)-1) :=
  primitive_cycl₁_tau p

lemma ω_tau (hp : 2 < (p : ℕ)) : ω p (tau p) ≠ 1 := (ω_prim p).ne_one (by omega)

lemma ω_wild {g : G p} (hg : g ∈ wild p) : ω p g = 1 := by
  rw [ω_cycl, cycl₁_wild p hg, Units.val_one]

def μ (a : F p) : QL p := via p (zeta p) ^ a.val

private lemma root_p (p : Nat.Primes) : via p (zeta p) ^ (p : ℕ) = 1 :=
  (via_primitive p p.2.ne_zero).pow_eq_one

lemma μ_add (a b : F p) : μ (a+b) = μ a * μ b := root_add (root_p p) a b

lemma μ_mul (a b : F p) : μ (a*b) = μ a ^ b.val := root_mul (root_p p) a b

lemma μ_zero : μ (0 : F p) = 1 := by simp [μ]

lemma μ_one : μ (1 : F p) = via p (zeta p) := root_one (root_p p)

lemma μ_neg (a : F p) : μ (-a) = (μ a)⁻¹ := root_neg (root_p p) a

lemma μ_sub (a b : F p) : μ (a-b) = μ a / μ b := by
  rw [sub_eq_add_neg, μ_add, μ_neg, div_eq_mul_inv]

lemma μ_pow (a : F p) : μ a ^ (p : ℕ) = 1 := by
  rw [μ, pow_right_comm, root_p, one_pow]

lemma μ_inj : Injective (μ (p := p)) := root_injective (via_primitive p p.2.ne_zero)

lemma μ_hits {x : QL p} (hx : x ^ (p : ℕ) = 1) : ∃ a, μ a = x := by
  obtain ⟨i,_,hi⟩ := (via_primitive p p.2.ne_zero).eq_pow_of_pow_eq_one hx
  exact ⟨i, (root_nat (root_p p) i).trans hi⟩

lemma μ_ne (a : F p) : μ a ≠ 0 := by
  intro h
  have := μ_pow a
  rw [h, zero_pow p.2.ne_zero] at this
  exact zero_ne_one this

lemma μ_act (g : G p) (a : F p) : g (μ a) = μ (ω p g * a) := by
  rw [cycl₁_pow_loc p p g (μ_pow _), mul_comm, μ_mul, ω_cycl]

lemma μ_norm (a : F p) : ‖μ a‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one p.2.ne_zero |>.mp
  rw [← norm_pow, μ_pow, norm_one, one_pow]

lemma μ_primitive {a : F p} (ha : a ≠ 0) : IsPrimitiveRoot (μ a) p :=
  (via_primitive p p.2.ne_zero).pow_of_coprime _
    (p.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ha)) (ZMod.val_lt _))).symm

lemma μ_dist {a : F p} (ha : a ≠ 0) :
    ‖μ a - 1‖ ^ ((p : ℕ)-1) = ‖((p : ℕ) : QL p)‖ := by
  simpa only [pow_one, Nat.totient_prime p.2] using
    primitive_norm_pow p (n := 1) (by decide) (z := μ a) (by rw [pow_one]; exact μ_primitive ha)

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Tip -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

variable {σ : G p →* F p}


structure Tip (σ : G p →* F p) (x : G p → F p) : Prop where
  cont : Continuous x
  law (g h) : x (g*h) = x g + σ g * x h
  pinned : σ (tau p) ≠ 1 → x (tau p) = 0

namespace Tip

variable {x y : G p → F p}

lemma zero (σ : G p →* F p) : Tip σ 0 where
  cont := continuous_const
  law g h := by simp
  pinned _ := rfl

lemma add (hx : Tip σ x) (hy : Tip σ y) : Tip σ (x+y) where
  cont := hx.cont.add hy.cont
  law g h := by simp only [Pi.add_apply,hx.law,hy.law]; ring
  pinned h := by rw [Pi.add_apply,hx.pinned h,hy.pinned h,add_zero]

lemma smul (a : F p) (hx : Tip σ x) : Tip σ (a • x) where
  cont := continuous_const.mul hx.cont
  law g h := by simp only [Pi.smul_apply,smul_eq_mul,hx.law]; ring
  pinned h := by rw [Pi.smul_apply,hx.pinned h,smul_zero]

lemma one (hx : Tip σ x) : x 1 = 0 := by
  simpa only [mul_one,map_one,one_mul,left_eq_add] using hx.law 1 1

lemma plain (hx : Tip 1 x) (g h) : x (g*h) = x g + x h := by rw [hx.law]; simp

lemma horizontal (hc : Continuous x) (hl : ∀ g h, x (g*h) = x g + x h) :
    Tip 1 x where
  cont := hc
  law g h := by simpa using hl g h
  pinned h := absurd rfl h

end Tip

lemma Tip.pow {x : G p → F p} (hx : Tip σ x) {g} (hg : σ g = 1) (n : ℕ) :
    x (g ^ n) = (n : F p) * x g := by
  induction n with
  | zero => simp [hx.one]
  | succ n ih => rw [pow_succ',hx.law,hg,ih,Nat.cast_succ]; ring

def tips (σ : G p →* F p) : Submodule (F p) (G p → F p) where
        carrier := {x | Tip σ x}
  /- -/ add_mem' := Tip.add
        smul_mem' a := Tip.smul a
        zero_mem' := Tip.zero _

lemma isTip (x : tips σ) : Tip σ x.val := x.property

abbrev Idx := Fin 2


def Probes (σ : G p →* F p) (q : Idx → G p) : Prop :=
  ∀ x : G p → F p, Tip σ x → (∀ i, x (q i) = 0) → x = 0

def hitTip (σ : G p →* F p) (g : G p) : tips σ →ₗ[F p] F p :=
  (LinearMap.proj g).comp (tips σ).subtype

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Sight -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

abbrev 𝔯 (p : Nat.Primes) := PadicInt.toZMod (p := p)
abbrev 𝔭 (p : Nat.Primes) : ℤ_[p] := (p : ℕ)

lemma red_p (p : Nat.Primes) : 𝔯 p (𝔭 p) = 0 := by rw [𝔭,map_natCast,ZMod.natCast_self]

lemma red_dvd {x : ℤ_[p]} (h : 𝔯 p x = 0) : 𝔭 p ∣ x :=
  (PadicInt.norm_lt_one_iff_dvd _).mp (padic_zero_iff.mp h)

variable {R : Type} [AddCommGroup R] [Module ℤ_[p] R]


def diff (r : G p → ℤ_[p]) (y : G p → R) (g h) :=
  y (g*h) - y g - r g • y h

lemma diff_sub (r : G p → ℤ_[p]) (x y : G p → R) (g h) :
    diff r (x-y) g h = diff r x g h - diff r y g h := by
  simp only [diff,Pi.sub_apply,smul_sub]; abel

lemma diff_add (r : G p → ℤ_[p]) (x y : G p → R) (g h) :
    diff r (x+y) g h = diff r x g h + diff r y g h := by
  simp only [diff,Pi.add_apply,smul_add]; abel

lemma diff_one (y : G p → R) (g h) :
    diff 1 y g h = y (g*h) - y g - y h := by simp [diff]

variable [TopologicalSpace R]


structure Sight (S T : Submodule ℤ_[p] R) where
  see : R → F p
  cont : ContinuousOn see S
  add {x y} : x ∈ S → y ∈ S → see (x+y) = see x + see y
  scale (c : ℤ_[p]) {x} : x ∈ S → see (c • x) = 𝔯 p c * see x
  kills {x} : x ∈ S → x ∈ T → see x = 0

namespace Sight

variable {S T : Submodule ℤ_[p] R} (s : Sight S T)

lemma zero : s.see 0 = 0 := s.kills S.zero_mem T.zero_mem

lemma sub {x y} (hx : x ∈ S) (hy : y ∈ S) : s.see (x-y) = s.see x - s.see y := by
  rw [eq_sub_iff_add_eq, ← s.add (S.sub_mem hx hy) hy, sub_add_cancel]

lemma eq {x y} (hx : x ∈ S) (hy : y ∈ S) (h : x-y ∈ T) : s.see x = s.see y := by
  rw [← sub_eq_zero, ← s.sub hx hy]
  exact s.kills (S.sub_mem hx hy) h

lemma bend (r : G p → ℤ_[p]) {y : G p → R} (hy : ∀ g, y g ∈ S) (g h) :
    s.see (diff r y g h) =
      s.see (y (g*h)) - s.see (y g) - 𝔯 p (r g) * s.see (y h) := by
  rw [diff,s.sub (sub_mem (hy _) (hy _)) (S.smul_mem _ (hy _)),s.sub (hy _) (hy _),
    s.scale _ (hy _)]

lemma tip (σ : G p →* F p) (r : G p → ℤ_[p]) (hr : ∀ g, 𝔯 p (r g) = σ g)
    (y : G p → R) (cy : Continuous y) (hy : ∀ g, y g ∈ S)
    (law : ∀ g h, diff r y g h ∈ T)
    (pinned : σ (tau p) ≠ 1 → y (tau p) ∈ T) :
    Tip σ (s.see ∘ y) where
  cont := s.cont.comp_continuous cy hy
  law g h := by
    have e := s.kills (x := diff r y g h)
      (sub_mem (sub_mem (hy _) (hy _)) (S.smul_mem _ (hy _))) (law g h)
    rw [s.bend _ hy,hr,sub_sub,sub_eq_zero] at e
    exact e
  pinned h := s.kills (hy _) (pinned h)

omit [TopologicalSpace R] in
private lemma linear (f : S →+ F p) (c : ℤ_[p]) (x : S) :
    f (c • x) = 𝔯 p c * f x := by
  let n := (𝔯 p c).val
  have e : (n : F p) = 𝔯 p c := ZMod.natCast_zmod_val _
  obtain ⟨b,hb⟩ := red_dvd (x := c - (n : ℤ_[p])) (by rw [map_sub,map_natCast,e,sub_self])
  rw [← e, sub_eq_iff_eq_add.mp hb, add_smul, map_add, Nat.cast_smul_eq_nsmul, map_nsmul,
    nsmul_eq_mul, mul_smul, 𝔭, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul,
    ZMod.natCast_self,zero_mul,zero_add]

variable [T2Space R] [IsTopologicalAddGroup R] [ContinuousSMul ℤ_[p] R]

private lemma continuous (fg : S.FG) (f : S →+ F p) : Continuous f := by
  have : Module.Finite ℤ_[p] S := Module.Finite.iff_fg.mpr fg
  let K : Submodule ℤ_[p] S :=
    { f.ker with
      smul_mem' := fun c _ (h : _ = 0) => show _ = 0 by rw [linear,h,mul_zero] }
  have closed := (Submodule.isCompact_of_fg (IsNoetherian.noetherian K)).isClosed
  rw [continuous_iff_isClosed]
  intro V _
  let J := V ∩ Set.range f
  choose y hy using fun a : J => a.property.2
  have e : f ⁻¹' V = ⋃ a, (fun x => x - y a) ⁻¹' (K : Set S) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨⟨f x,hx,x,rfl⟩,show _ = 0 by rw [map_sub,hy,sub_eq_zero]⟩
    · rintro ⟨a,(ha : _ = 0)⟩
      rw [map_sub,hy,sub_eq_zero] at ha
      exact show f x ∈ V from ha.symm ▸ a.property.1
  rw [e]
  exact isClosed_iUnion_of_finite fun a => closed.preimage (continuous_id.sub continuous_const)

lemma detect (fg : S.FG) (span : ∀ x ∈ S, 𝔭 p • x ∈ T)
    {x} (hx : x ∈ S) (h : ∀ s : Sight S T, s.see x = 0) : x ∈ T := by
  classical
  by_contra n
  obtain ⟨f,fx,ft⟩ := Tap.detect (p := p) (x := (⟨x,hx⟩ : S))
    (T.comap S.subtype).toAddSubgroup
    (fun y => show (p : ℕ) • y.val ∈ T by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
      exact span _ y.property)
    n
  let g (y : R) := if h : y ∈ S then f ⟨y,h⟩ else 0
  have eq (y : R) (hy : y ∈ S) : g y = f ⟨y,hy⟩ := dite_eq_left hy
  let s : Sight S T :=
    { see := g
      cont := continuousOn_iff_continuous_domRestrict.mpr
        ((continuous fg f).congr fun y => (eq _ y.property).symm)
      add := fun ha hb => by
        rw [eq _ (add_mem ha hb),eq _ ha,eq _ hb]
        exact map_add f ⟨_,ha⟩ ⟨_,hb⟩
      scale := fun c _ ha => by
        rw [eq _ (S.smul_mem _ ha),eq _ ha]
        exact linear f c ⟨_,ha⟩
      kills := fun ha ht => (eq _ ha).trans (ft _ ht) }
  exact fx ((eq x hx).symm.trans (h s))


lemma pass (S T : Submodule ℤ_[p] R) (fg : S.FG) (span : ∀ x ∈ S, 𝔭 p • x ∈ T)
    {σ : G p →* F p} {q} (probe : Probes σ q)
    (r : G p → ℤ_[p]) (hr : ∀ g, 𝔯 p (r g) = σ g)
    (y : G p → R) (cy : Continuous y) (hy : ∀ g, y g ∈ S)
    (pinned : σ (tau p) ≠ 1 → y (tau p) ∈ T)
    (hit : ∀ i, y (q i) ∈ T)
    (law : ∀ g h, diff r y g h ∈ T) :
    ∀ g, y g ∈ T := fun g =>
  detect fg span (hy g) fun s =>
    congrFun (probe _ (s.tip σ r hr y cy hy law pinned)
      (fun i => s.kills (hy _) (hit i))) g

end Sight
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Slim -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open Module

variable {m n : ℕ} {X Y : Type}

lemma thin_mono (h : Thin p m X) (le : m ≤ n) : Thin p n X :=
  ⟨h.1,h.2.trans (Nat.pow_le_pow_right p.2.pos le)⟩

lemma thin_module (p : Nat.Primes) (V : Type) [AddCommGroup V] [Module (F p) V] [Finite V] :
    Thin p (finrank (F p) V) V := ⟨inferInstance,(Thin.card_module p _).le⟩

lemma thin_F (p : Nat.Primes) : Thin p 1 (F p) :=
  ⟨inferInstance,by rw [pow_one]; exact Thin.card_p.le⟩

lemma thin_family (p : Nat.Primes) (ι : Type) [Finite ι] :
    Thin p (Nat.card ι) (ι → F p) :=
  ⟨inferInstance,by rw [Nat.card_fun, Thin.card_p]⟩

lemma thin_sub {P Q : X → Prop} (h : Thin p n {x // Q x})
    (hsub : ∀ x, P x → Q x) : Thin p n {x // P x} :=
  h.inj (fun x => ⟨x,hsub _ x.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun x : Subtype Q => x.val) e))

lemma thin_prod (hx : Thin p m X) (hy : Thin p n Y) : Thin p (m+n) (X × Y) := by
  have := hx.1
  have := hy.1
  exact ⟨inferInstance,by rw [Nat.card_prod,pow_add]; exact Nat.mul_le_mul hx.2 hy.2⟩

lemma thin_zero (p : Nat.Primes) (X : Type) [Subsingleton X] : Thin p 0 X := by
  refine ⟨inferInstance,?_⟩
  cases nonempty_fintype X
  rw [pow_zero, Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim ..)



lemma thin_step [AddCommGroup X] {P Q : X → Prop}
    (b : Thin p m Y) (h : Thin p n (Subtype Q)) (f : Subtype P → Y)
    (sep : ∀ x y, f x = f y → Q (x.val - y.val)) :
    Thin p (m+n) (Subtype P) := by
  cases isEmpty_or_nonempty (Subtype P)
  · exact thin_mono (thin_zero ..) (Nat.zero_le _)
  refine (thin_prod b h).inj
    (fun x => (f x,⟨_,sep x (invFun f (f x)) (invFun_eq ⟨x,rfl⟩).symm⟩)) ?_
  intro x y e
  have he : f x = f y := congrArg Prod.fst e
  have ee : x.val - (invFun f (f x)).val = y.val - (invFun f (f y)).val :=
    congrArg (fun z => z.2.val) e
  rw [he] at ee
  exact Subtype.ext (sub_left_inj.mp ee)

lemma fixed_residue {x : kL p} (h : x ^ (p : ℕ) = x) :
    ∃ a : F p, algebraMap (F p) (kL p) a = x :=
  (show (⊥ : Subfield (kL p)) ≤ (algebraMap (F p) (kL p)).fieldRange from bot_le)
    ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr h)



lemma thin_descent {V : Type} [AddCommGroup V] [Module (kL p) V]
    [FiniteDimensional (kL p) V]
    (v : X → V) (inj : Injective v)
    (h : ∀ {ι : Type} [Fintype ι] (a : ι → X) (b : ι → kL p) x,
      ∑ i, b i • v (a i) = v x → ∑ i, (b i ^ (p : ℕ)) • v (a i) = v x) :
    Thin p (finrank (kL p) V) X := by
  obtain ⟨ι,a,-,hs,li⟩ := exists_linearIndependent' (kL p) v
  have := li.finite
  cases nonempty_fintype ι
  have repr (x : X) :
      ∃ c : ι → F p, ∑ i, algebraMap (F p) (kL p) (c i) • (v ∘ a) i = v x := by
    have hmem : v x ∈ Submodule.span (kL p) (Set.range (v ∘ a)) :=
      hs.symm ▸ Submodule.subset_span (Set.mem_range_self x)
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem

    have he := Fintype.linearIndependent_iffₛ.mp li (fun i => b i ^ (p : ℕ)) b
      ((h a b x hb).trans hb.symm)
    choose c hc using fun i => fixed_residue (he i)
    exact ⟨c,by simpa only [hc] using hb⟩
  choose c hc using repr
  refine thin_mono ((thin_family p ι).inj c ?_) ?_
  · intro x y e
    apply inj
    rw [← hc x, ← hc y,e]
  · rw [Nat.card_eq_fintype_card]
    exact li.fintype_card_le_finrank

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Bands -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

def Still (C : G p → F p) : Prop :=
  (∀ g ∈ inertia p, C g = 0) ∧ C (frob p) = 1


def Wave (A : G p → F p) : Prop :=
  Tip 1 A ∧ ∃ g ∈ inertia p, A g = 1

lemma Wave.withStill {A C : G p → F p} (hA : Wave A) (hC : Tip 1 C) (h : Still C) :
    Wave (A+C) := by
  obtain ⟨g,hg,e⟩ := hA.2
  exact ⟨hA.1.add hC,g,hg,by rw [Pi.add_apply,e,h.1 _ hg,add_zero]⟩

open Polynomial

lemma finds_still (p : Nat.Primes) : ∃ C : G p → F p, Tip 1 C ∧ Still C := by
  let P : Polynomial (kL p) := X ^ (p : ℕ) - (X+C 1)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (by
    unfold P
    rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
    · exact_mod_cast p.2.ne_zero
    · rw [degree_X_add_C,degree_X_pow]
      exact_mod_cast p.2.one_lt)
  have he : x ^ (p : ℕ) = x+1 := sub_eq_zero.mp (by simpa [IsRoot,P] using hx)
  let i := algebraMap (F p) (kL p)
  let c (y : kL p) := invFun i (y-x)
  let f (g : G p) := c (air p g x)
  have hf (g : G p) : i (f g) = air p g x - x := invFun_eq (fixed_residue (by
    rw [sub_pow_char, ← map_pow,he,map_add,map_one,add_sub_add_right_eq_sub]))
  refine ⟨f,Tip.horizontal (((locally_eval (F p) x).comp c).continuous.comp
      (continuous_air p)) (fun g h => ?_),fun g hg => ?_,?_⟩
  · have e : air p g (air p h x) - air p g x = i (f h) := by
      rw [← map_sub, ← hf]
      exact AlgEquiv.commutes _ _
    apply i.injective
    rw [hf,map_add,hf,← e,map_mul,AlgEquiv.mul_apply,add_comm,sub_add_sub_cancel]
  · apply i.injective
    rw [hf,map_zero,(air_eq_one p).mpr hg,AlgEquiv.one_apply,sub_self]
  · apply i.injective
    rw [hf,map_one,(air_eq_drift p).mpr (froben_frob p),drift_apply,he,add_sub_cancel_left]

def Rough (x : QL p) : Prop := ∀ y : ℚ_[p], ‖x‖ ≠ ‖y‖

lemma Rough.ne {x : QL p} (h : Rough x) : x ≠ 0 := fun e => h 0 (by rw [e,norm_zero,norm_zero])

namespace Wave
variable {A : G p → F p}

def Calm (A : G p → F p) (x : QL p) : Prop :=
  ∀ g h, A g = A h → g x = h x

lemma shift (h : Wave A) (t : F p) : ∃ g ∈ inertia p, A g = t := by
  obtain ⟨j,hj,ej⟩ := h.2
  exact ⟨_,(inertia p).pow_mem hj t.val,
    by rw [h.1.pow rfl,ej,mul_one,ZMod.natCast_zmod_val]⟩


lemma residue (h : Wave A) {x : QL p} (hc : Calm A x) (hx : ‖x‖ ≤ 1) :
    ∃ y : ℚ_[p], ‖x-(algebraMap ℚ_[p] (QL p)) y‖ < 1 := by
  obtain ⟨j,hj,ej⟩ := h.shift (A (frob p))
  obtain ⟨a,ha⟩ := fixed_residue (x := small p x)
    (by rw [← small_frob, ← hc _ _ ej,small_inertia p hj])
  refine ⟨a.val,?_⟩
  rw [map_natCast]
  have bnd : ‖(a.val : QL p)‖ ≤ 1 := by simpa only [map_natCast] using bound_intQL p a.val
  rw [← small_eq_iff p hx bnd,small_natCast, ← ha, ← map_natCast
    (algebraMap (F p) (kL p)),ZMod.natCast_zmod_val]

lemma minimal_rough (h : Wave A) {x : QL p} (hc : Calm A x) (hx : x ≠ 0)
    (min : ∀ y, ‖x‖ ≤ ‖x-(algebraMap ℚ_[p] (QL p)) y‖) : Rough x := by
  intro y ey
  have n : ‖(algebraMap ℚ_[p] (QL p)) y‖ = ‖x‖ := by rw [norm_ratQL,ey]
  have pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨z,hz⟩ := h.residue (x := x / (algebraMap ℚ_[p] (QL p)) y) (by
    intro g j e
    rw [map_div₀,map_div₀,AlgEquiv.commutes,AlgEquiv.commutes,hc _ _ e])
    (by rw [norm_div,n,div_self pos.ne'])
  have ne : (algebraMap ℚ_[p] (QL p)) y ≠ 0 := norm_pos_iff.mp (by rwa [n])
  rw [div_sub' ne,norm_div,n,div_lt_one pos,← map_mul] at hz
  exact hz.not_ge (min _)

lemma nearest (x : QL p) : ∃ y, ∀ z, ‖x - (algebraMap ℚ_[p] (QL p)) y‖ ≤ ‖x - (algebraMap ℚ_[p] (QL p)) z‖ := by
  let d (z : ℚ_[p]) := ‖x - (algebraMap ℚ_[p] (QL p)) z‖
  have cd : Continuous d := (continuous_const.sub (continuous_algebraMap _ _)).norm
  let S := Metric.closedBall (0 : ℚ_[p]) (‖x‖ + ‖x‖)
  have hz : 0 ∈ S := Metric.mem_closedBall_self (by positivity)
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,hz⟩ cd.continuousOn
  refine ⟨y,fun z => ?_⟩
  rcases le_total (d 0) (d z) with le|le
  · exact (hy hz).trans le
  · apply hy
    rw [Metric.mem_closedBall,dist_zero_right,← norm_ratQL p z,
      ← sub_sub_cancel x ((algebraMap ℚ_[p] (QL p)) z)]
    exact (norm_sub_le ..).trans (add_le_add le_rfl (le.trans (by simp [d])))

lemma find_rough (h : Wave A) : ∃ x, Calm A x ∧ Rough x := by
  let f : G p →* Multiplicative (F p) :=
    { toFun := fun g => Multiplicative.ofAdd (A g)
      map_one' := congrArg Multiplicative.ofAdd h.1.one
      map_mul' := fun g j => congrArg Multiplicative.ofAdd (h.1.plain g j) }
  obtain ⟨x,hx,hne⟩ : ∃ x : QL p, (∀ g ∈ f.ker, g x = x) ∧ ¬ ∃ y, (algebraMap ℚ_[p] (QL p)) y = x := by
    by_contra n
    have top := whole_of_fixed ℚ_[p] f.ker (isClosed_eq h.1.cont continuous_const)
      (fun x hx => by_contra fun e => n ⟨x,hx,e⟩)
    obtain ⟨g,_,eg⟩ := h.2
    exact one_ne_zero (eg.symm.trans (show g ∈ f.ker by rw [top]; trivial))
  obtain ⟨y,hy⟩ := nearest x
  have calm : Calm A (x-(algebraMap ℚ_[p] (QL p)) y) := by
    intro g j e
    have e' : f g = f j := congrArg Multiplicative.ofAdd e
    rw [map_sub,map_sub,AlgEquiv.commutes,AlgEquiv.commutes]
    have ee := congrArg g (hx (g⁻¹*j) (by rw [MonoidHom.mem_ker,map_mul,map_inv,e',inv_mul_cancel]))
    rw [← AlgEquiv.mul_apply,mul_inv_cancel_left] at ee
    rw [ee]
  exact ⟨_,calm,h.minimal_rough calm (sub_ne_zero.mpr fun e => hne ⟨_,e.symm⟩)
    (fun z => by rw [sub_sub, ← map_add]; exact hy _)⟩

lemma roots (h : Wave A) :
    ∃ r : F p → QL p, (∀ t, r t ≠ 0) ∧ Rough (∏ t, r t) ∧
      ∀ g t, (g (r t)) ^ (p : ℕ) = (r (t+A g)) ^ (p : ℕ) := by
  obtain ⟨x,hc,hx⟩ := h.find_rough
  choose j _ hj using h.shift
  choose r hr using fun t => IsAlgClosed.exists_pow_nat_eq (j t x) p.2.pos
  refine ⟨r,fun t e => ?_, ?_,fun g t => ?_⟩
  · apply (map_ne_zero (j t)).mpr hx.ne
    rw [← hr,e,zero_pow p.2.ne_zero]
  · have eq : ‖∏ t, r t‖ = ‖x‖ := by
      apply pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) p.2.ne_zero |>.mp
      rw [← norm_pow, ← Finset.prod_pow, norm_prod]
      simp only [hr,norm_gloc,Finset.prod_const,Finset.card_univ,F,ZMod.card]
    intro y
    rw [eq]
    exact hx y
  · rw [← map_pow,hr,hr,← AlgEquiv.mul_apply]
    exact hc _ _ (by rw [h.1.plain,hj,hj,add_comm])

end Wave
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Transport -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

lemma Resid.tilt_h0 (r : Resid χ) (u : (Mat (ZMod p))ˣ) : (r.tilt u).h0 = r.h0 := by
  have le (s : Resid χ) (v : (Mat (ZMod p))ˣ) : s.h0 ≤ (s.tilt v).h0 := by
    have h (x : sl p) (hx : x ∈ s.fixSl) : slAdj p v x ∈ (s.tilt v).fixSl := by
      refine (mem_fixSl_comm _).mpr fun g => ?_
      change turn v (s.rho g) * turn v x.val = turn v x.val * turn v (s.rho g)
      rw [← map_mul, s.mem_fixSl_comm.mp hx g, map_mul]
    let f : s.fixSl →ₗ[ZMod p] (s.tilt v).fixSl :=
      (slAdj p v).restrict h
    refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
    intro x y e
    have he : turn v x.val.val = turn v y.val.val :=
      congrArg Subtype.val (congrArg Subtype.val e)
    exact Subtype.ext (Subtype.ext ((turn v).injective he))
  exact (show (r.tilt u).h0 ≤ r.h0 by simpa only [tilt_inv] using le (r.tilt u) u⁻¹).antisymm (le r u)

namespace Transport

variable (u : (Mat ℤ_[p])ˣ)


def twist : Mat (QL p) ≃ₐ[QL p] Mat (QL p) :=
  turn (turnMap (ink p) u)

lemma twist_inv (X) : twist u⁻¹ (twist u X) = X := by
  rw [twist, twist, map_inv, turn_inv]

lemma twist_inv' (X) : twist u (twist u⁻¹ X) = X := by
  simpa using twist_inv u⁻¹ X

lemma twist_red {X : Mat (QL p)} {A} (h : MatRed X A) :
    MatRed (twist u X) (turn (baseRed p u) A) := by
  rw [twist, turn_def, turn_def, ← map_inv, ← map_inv]
  exact ((MatRed.ink_map _).mul h).mul (MatRed.ink_map _)

lemma twist_one {X : Mat (QL p)} (h : MatRed X 1) : MatRed (twist u X) 1 := by
  simpa only [map_one] using twist_red u h

lemma twist_mem {R : Subalgebra ℤ_[p] (ι → QL p)} {X} (h : MatIn R X) :
    MatIn R (fun i => twist u (X i)) := by
  simp only [twist, turn_def, ← map_inv]
  exact ((MatIn.ink_map _ _).mul h).mul (MatIn.ink_map _ _)

def tip (V : Lifting r) : Lifting (r.tilt (baseRed p u)) where
  rho := (twist u).toMonoidHom.comp V.rho
  continuous := (turn_continuous _).comp V.continuous
  det g := (turn_det _ _).trans (V.det g)
  reduction g := twist_red u (V.reduction g)

lemma tip_mem {R : Subalgebra ℤ_[p] (ι → QL p)} {z : ι → Lifting r} (h : EntriesIn R z) :
    EntriesIn R (tip u ∘ z) :=
  fun g => twist_mem u (h g)

variable (b : Gauge (r.tilt (baseRed p u)))

def pull : Gauge r where
  spin V := twist u⁻¹ (b.spin (tip u V))
  back V := twist u⁻¹ (b.back (tip u V))
  spin_back V := by rw [← map_mul, b.spin_back, map_one]
  back_spin V := by rw [← map_mul, b.back_spin, map_one]
  spin_reduction _ := twist_one _ (b.spin_reduction _)
  back_reduction _ := twist_one _ (b.back_reduction _)
  generate h :=
    ⟨twist_mem _ (b.generate (tip_mem u h)).1,
      twist_mem _ (b.generate (tip_mem u h)).2⟩

lemma pull_slice (V : Lifting r) (g : G) :
    ((pull u b).slice V).rho g = twist u⁻¹ ((b.slice (tip u V)).rho g) := by
  have ht : (tip u V).rho g = twist u (V.rho g) := rfl
  rw [Gauge.slice_rho, Gauge.slice_rho, map_mul, map_mul, ht, twist_inv]
  rfl

lemma pull_mem (z : ι → Lifting r) (R : Subalgebra ℤ_[p] (ι → QL p)) :
    EntriesIn R ((pull u b).slice ∘ z) ↔ EntriesIn R (b.slice ∘ tip u ∘ z) := by
  simp only [EntriesIn, Function.comp_apply, pull_slice]
  refine ⟨fun h g => ?_, fun h g => twist_mem _ (h g)⟩
  simpa only [twist_inv'] using twist_mem u (h g)

end Transport

open Transport in
theorem HasChart.of_tilt (r : LRes p p) (u : (Mat (ZMod p))ˣ)
    (h : HasChart (r.tilt u)) : HasChart r := by
  obtain ⟨w,rfl⟩ := baseRed_surjective p u
  obtain ⟨b, ⟨ch⟩⟩ := h
  refine ⟨pull w b, ⟨{ Index := ch.Index
                       Labels := ch.Labels
                       finiteIndex := ch.finiteIndex
                       finiteLabels := ch.finiteLabels
                       dim := ch.dim.trans (by rw [r.tilt_h0])
                       tone := ch.tone
                       clear := ch.clear
                       coord := fun i => ch.coord i ∘ tip w
                       small := fun _ i => ch.small (Set.mem_univ _) i
                       generation := ?_
                       ties := ?_ }⟩⟩
  · intro ι _ z _ R
    rw [pull_mem, ch.generation (fun _ => Set.mem_univ _)]
    rfl
  · intro ι _ z _
    exact ch.ties (z := tip w ∘ z) (fun _ => Set.mem_univ _)

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Face -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Face (p : Nat.Primes) where
  odd : 2 < (p : ℕ)
  r : LRes p p
  upper (g) : r.rho g 1 0 = 0
  diagonal : r.rho (tau p) 0 1 = 0

lemma two_ne (hp : 2 < (p : ℕ)) : (2 : F p) ≠ 0 := by
  exact_mod_cast (show ((2 : ℕ) : F p) ≠ 0 from fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide) hp ((CharP.cast_eq_zero_iff _ _ _).mp h))

lemma det_eq (r : LRes p p) (g : G p) : (r.rho g).det = ω p g := r.det g

lemma pair_eq (r : LRes p p) {g : G p} (h : r.rho g 1 0 = 0) :
    r.rho g 0 0 * r.rho g 1 1 = ω p g := by
  rw [← det_eq r,Matrix.det_fin_two,h,mul_zero,sub_zero]

lemma pair_ne (hp : 2 < (p : ℕ)) (r : LRes p p) (h : r.rho (tau p) 1 0 = 0) :
    r.rho (tau p) 0 0 ≠ r.rho (tau p) 1 1 := by
  intro he
  have e := pair_eq r h
  rw [he,← sq] at e
  have ne := (mul_ne_zero_iff.mp ((pair_eq r h).symm ▸ char_ne (ω p) (tau p))).2
  obtain ⟨k,hk⟩ := p.2.odd_of_ne_two hp.ne'
  apply Nat.not_dvd_of_pos_of_lt (m := ((p : ℕ)-1)) (n := k) (by omega) (by omega)
  apply (ω_prim p).dvd_of_pow_eq_one
  rw [← e, ← pow_mul, show 2*k = ((p : ℕ)-1) by omega]
  exact ZMod.pow_card_sub_one_eq_one ne

lemma mm {A : Type} [CommRing A] (X Y : Mat A) (i j : Fin 2) :
    (X*Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]

lemma entry_eq {A : Type} {X Y : Mat A} (h : X = Y) (i j : Fin 2) : X i j = Y i j := h ▸ rfl

lemma commute_diagonal {T X : Mat (F p)} (hl : T 1 0 = 0) (hu : T 0 1 = 0)
    (hne : T 0 0 ≠ T 1 1) (h : X*T = T*X) : X 1 0 = 0 ∧ X 0 1 = 0 := by
  constructor
  · have e := entry_eq h 1 0
    rw [mm,mm,hl,mul_zero,zero_mul,add_zero,zero_add,mul_comm] at e
    by_contra ne
    exact hne (mul_right_cancel₀ ne e)
  · have e := entry_eq h 0 1
    rw [mm,mm,hu,mul_zero,zero_mul,add_zero,zero_add,mul_comm] at e
    by_contra ne
    exact hne (mul_right_cancel₀ ne e.symm)

lemma diagonal_pow {T : Mat (F p)} (hl : T 1 0 = 0) (hu : T 0 1 = 0) : T ^ (p : ℕ) = T := by
  let v i := T i i
  have he : T = Matrix.diagonal v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v,hl,hu]
  have hv : v ^ (p : ℕ) = v := funext fun _ => ZMod.pow_card _
  rw [he,Matrix.diagonal_pow,hv]

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Bias -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

private def Canon (a : F p) (u : ℤ_[p]) :=
  𝔯 p u = a ∧ (u = 0 ∨ u ^ ((p : ℕ)-1) = 1)

private lemma nd (p : Nat.Primes) : ¬ (p : ℕ) ∣ (p : ℕ)-1 :=
  Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt p.2.one_lt) (Nat.sub_lt p.2.pos Nat.zero_lt_one)

private lemma exists_canon (a : F p) : ∃ u, Canon a u := by
  by_cases ha : a = 0
  · exact ⟨0,(map_zero _).trans ha.symm,Or.inl rfl⟩
  obtain ⟨x,hx,e⟩ := lift_root p (a := algebraMap (F p) (kL p) a)
    (by rw [← map_pow,ZMod.pow_card_sub_one_eq_one ha,map_one]) (nd p)
  have fix (g : G p) : g x = x := eq_root p
    (by rw [← map_pow,e,map_one]) e (nd p) (by rw [← air_small,hx,AlgEquiv.commutes])
  obtain ⟨u,rfl⟩ := gloc_fixed_int p fix
    (norm_of_root p (Nat.sub_pos_of_lt p.2.one_lt).ne' e).le
  rw [small_int] at hx
  exact ⟨u,(algebraMap _ _).injective hx,
    Or.inr (ink_injective p (by rw [map_pow,map_one]; exact e))⟩

private lemma canon_unique {a : F p} {x y} (hx : Canon a x) (hy : Canon a y) : x = y := by
  by_cases ha : a = 0
  · have eq {x} (h : Canon a x) : x = 0 := by
      apply h.2.resolve_right
      intro e
      apply zero_ne_one' (F p)
      have := congrArg (𝔯 p) e
      rwa [map_pow,h.1,ha,zero_pow (Nat.sub_pos_of_lt p.2.one_lt).ne',map_one] at this
    exact (eq hx).trans (eq hy).symm
  have root {x} (h : Canon a x) : ink p x ^ ((p : ℕ)-1) = 1 := by
    rw [← map_pow,h.2.resolve_left _,map_one]
    rintro rfl
    exact ha (h.1.symm.trans (map_zero _))
  apply ink_injective p
  apply eq_root p (root hx) (root hy) (nd p)
  simpa only [ink,small_int] using congrArg (algebraMap (F p) (kL p)) (hx.1.trans hy.1.symm)

def teich (p : Nat.Primes) : F p →* ℤ_[p] where
  toFun a := (exists_canon a).choose
  map_one' := canon_unique (exists_canon _).choose_spec ⟨map_one _,Or.inr (one_pow _)⟩
  map_mul' a b := by
    have x := (exists_canon a).choose_spec
    have y := (exists_canon b).choose_spec
    refine canon_unique (exists_canon _).choose_spec ⟨by rw [map_mul,x.1,y.1],?_⟩
    rcases x.2 with e|e
    · exact Or.inl (by rw [e,zero_mul])
    rcases y.2 with f|f
    · exact Or.inl (by rw [f,mul_zero])
    exact Or.inr (by rw [mul_pow,e,f,one_mul])

lemma red_teich (a : F p) : 𝔯 p (teich p a) = a := (exists_canon a).choose_spec.1

def rev {M : Type} [CommMonoid M] (r : G p →* M) : G p →* M where
  toFun g := r g⁻¹
  map_one' := by rw [inv_one,map_one]
  map_mul' _ _ := by rw [mul_inv_rev,map_mul,mul_comm]

lemma rev_val {M : Type} [CommMonoid M] (r : G p →* M) (g) : rev r g = r g⁻¹ := rfl

lemma char_cancel {M : Type} [CommMonoid M] (r : G p →* M) (g) : r g * r g⁻¹ = 1 := by
  rw [← map_mul,mul_inv_cancel,map_one]

lemma rev_cont {M : Type} [CommMonoid M] [TopologicalSpace M]
    {r : G p →* M} (h : Continuous r) : Continuous (rev r) := h.comp continuous_inv

def tiltChar (p : Nat.Primes) : G p →* ℤ_[p] :=
  (rev (χ p) * (teich p).comp (ω p)) ^ 2

lemma tiltChar_val (g : G p) :
    tiltChar p g = (χ p g⁻¹ * teich p (ω p g))^2 := by
  rw [tiltChar,MonoidHom.pow_apply]
  rfl

lemma tiltChar_red (g : G p) : 𝔯 p (tiltChar p g) = 1 := by
  rw [tiltChar_val,map_pow,map_mul,red_teich]
  change (ω p g⁻¹ * ω p g)^2 = 1
  rw [mul_comm,char_cancel,one_pow]

lemma tiltChar_cont (p : Nat.Primes) : Continuous (tiltChar p) := by
  rw [show ⇑(tiltChar p) = _ from funext tiltChar_val]
  exact ((rev_cont (χ_cont p)).mul
    ((continuous_of_discreteTopology (f := teich p)).comp (ω_cont p))).pow _

private lemma tiltDiv (g : G p) : 𝔭 p ∣ tiltChar p g - 1 :=
  red_dvd (by rw [map_sub,tiltChar_red,map_one,sub_self])

def bias (p : Nat.Primes) (g : G p) : ℤ_[p] := (tiltDiv g).choose

lemma tilt_eq (g : G p) : tiltChar p g = 1 + 𝔭 p * bias p g := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact (tiltDiv g).choose_spec

lemma p_nonzero (p : Nat.Primes) : 𝔭 p ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero

lemma bias_cont (p : Nat.Primes) : Continuous (bias p) := by
  let f (x : ℤ_[p]) := 1 + 𝔭 p*x
  have cf : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have inj : Injective f := fun _ _ e =>
    mul_left_cancel₀ (p_nonzero p) (add_left_cancel e)
  apply (cf.isClosedEmbedding inj).isInducing.continuous_iff.mpr
  exact (tiltChar_cont p).congr tilt_eq

lemma bias_mul (g h : G p) :
    bias p (g*h) = bias p g + bias p h + 𝔭 p * bias p g * bias p h := by
  apply mul_left_cancel₀ (p_nonzero p)
  apply add_left_cancel (a := 1)
  rw [← tilt_eq,map_mul,tilt_eq,tilt_eq]
  ring

def biasLine (p : Nat.Primes) := fun g => 𝔯 p (bias p g)

lemma bias_wave (hp : 2 < (p : ℕ)) : Wave (biasLine p) := by
  refine ⟨Tip.horizontal (continuous_toZMod.comp (bias_cont p)) (fun g h => ?_),?_⟩
  · unfold biasLine
    rw [bias_mul,map_add,map_add,map_mul,map_mul,red_p,zero_mul,zero_mul,add_zero]
  let t := teich p (2: F p)⁻¹
  let a := 1 + 𝔭 p * t
  have ra : 𝔯 p a = 1 := by unfold a; rw [map_add,map_one,map_mul,red_p,zero_mul,add_zero]
  have ua : IsUnit a := padic_unit_iff.mpr (ra.trans_ne one_ne_zero)
  obtain ⟨g,hg,eg⟩ := cycl_onto_inertia p ua.unit
  have cg : χ p g = a := (congrArg Units.val eg).trans ua.unit_spec
  have og : ω p g = 1 := (congrArg (𝔯 p) cg).trans ra
  refine ⟨g⁻¹, (inertia p).inv_mem hg, ?_⟩
  have e : bias p g⁻¹ = 2*t + 𝔭 p * t^2 := by
    apply mul_left_cancel₀ (p_nonzero p)
    apply add_left_cancel (a := 1)
    rw [← tilt_eq,tiltChar_val,inv_inv,cg,char_inv,og,inv_one,map_one,mul_one]
    unfold a
    ring
  rw [biasLine,e,map_add,map_mul,map_ofNat,red_teich,map_mul,red_p,zero_mul,add_zero,
    mul_inv_cancel₀ (two_ne hp)]

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Plane -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

lemma char_cancel' {M : Type} [CommMonoid M] (r : G p →* M) (g) : r g⁻¹ * r g = 1 :=
  (mul_comm ..).trans (char_cancel r g)

namespace Face
variable (E : Face p)

def α : G p →* F p where
  toFun g := E.r.rho g 0 0
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul,mm,E.upper,mul_zero,add_zero]

def β : G p →* F p where
  toFun g := E.r.rho g 1 1
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul,mm,E.upper,zero_mul,zero_add]

lemma ctα : Continuous E.α := E.r.continuous.matrix_elem 0 0
lemma ctβ : Continuous E.β := E.r.continuous.matrix_elem 1 1

lemma pair (g) : E.α g * E.β g = ω p g := pair_eq E.r (E.upper g)

lemma ne_tau : E.α (tau p) ≠ E.β (tau p) := pair_ne E.odd E.r (E.upper _)

def σ := E.α * rev E.β
def σ' := E.β * rev E.α

lemma ctσ : Continuous E.σ := E.ctα.mul (rev_cont E.ctβ)
lemma ctσ' : Continuous E.σ' := E.ctβ.mul (rev_cont E.ctα)

lemma σ_val (g) : E.σ g = E.α g * E.β g⁻¹ := rfl
lemma σ'_val (g) : E.σ' g = E.β g * E.α g⁻¹ := rfl

lemma σ_tau : E.σ (tau p) ≠ 1 := fun h =>
  E.ne_tau (mul_right_cancel₀ (char_ne E.β (tau p)⁻¹) (h.trans (char_cancel _ _).symm))

lemma σ'_tau : E.σ' (tau p) ≠ 1 := fun h =>
  E.ne_tau.symm (mul_right_cancel₀ (char_ne E.α (tau p)⁻¹) (h.trans (char_cancel _ _).symm))

def run (g : G p) := E.r.rho g 0 1 * E.β g⁻¹

lemma run_zero (g) : E.run g = 0 ↔ E.r.rho g 0 1 = 0 :=
  mul_eq_zero_iff_right (char_ne E.β g⁻¹)

lemma run_tip : Tip E.σ E.run where
  cont := (E.r.continuous.matrix_elem 0 1).mul (rev_cont E.ctβ)
  law g h := by
    rw [run,map_mul,mm,mul_inv_rev,map_mul,add_mul,mul_assoc _ (E.r.rho h 1 1),
      show E.r.rho h 1 1 = E.β h from rfl, ← mul_assoc (E.β h),char_cancel,one_mul,
/- -/ add_comm,run,σ_val,run,show E.r.rho g 0 0 = E.α g from rfl]
    ring
  pinned _ := (E.run_zero _).mpr E.diagonal

def βz : G p →* ℤ_[p] := (teich p).comp E.β
def αz : G p →* ℤ_[p] := χ p * rev E.βz

lemma βz_val (g) : E.βz g = teich p (E.β g) := rfl
lemma αz_val (g) : E.αz g = χ p g * E.βz g⁻¹ := rfl

lemma redβ (g) : 𝔯 p (E.βz g) = E.β g := red_teich _

lemma redα (g) : 𝔯 p (E.αz g) = E.α g := by
  rw [αz_val,map_mul,redβ,show 𝔯 p (χ p g) = ω p g from rfl,
    ← E.pair,mul_assoc,char_cancel,mul_one]

lemma pairz (g) : E.αz g * E.βz g = χ p g := by
  rw [αz_val,mul_assoc,char_cancel',mul_one]

lemma ctβz : Continuous E.βz :=
  (continuous_of_discreteTopology (f := teich p)).comp E.ctβ

lemma ctαz : Continuous E.αz := (χ_cont p).mul (rev_cont E.ctβz)

def rise (g : G p) := E.αz g * E.βz g⁻¹
def sink (g : G p) := E.βz g * E.αz g⁻¹

lemma red_rise (g) : 𝔯 p (E.rise g) = E.σ g := by rw [rise,map_mul,redα,redβ,σ_val]

lemma red_sink (g) : 𝔯 p (E.sink g) = E.σ' g := by rw [sink,map_mul,redβ,redα,σ'_val]


def NorthRow := E.σ = ω p


def SouthRow := E.σ' = ω p

lemma north (h : E.NorthRow) : E.rise = χ p := by
  funext g
  have e := DFunLike.congr_fun h g
  rw [σ_val, ← E.pair] at e
  have b := mul_left_cancel₀ (char_ne _ _) e
  have bz : E.βz g⁻¹ = E.βz g := congrArg (teich p) b
  rw [rise,bz,pairz]

lemma south (h : E.SouthRow) (g) :
    E.sink g = χ p g * tiltChar p g := by
  have e : E.β g ^ 2 = ω p g ^ 2 := by
    rw [sq,sq]
    calc
      _ = E.σ' g * ω p g := by
        rw [σ'_val, ← E.pair, ← mul_assoc,mul_assoc (E.β g) (E.α g⁻¹),
            char_cancel',mul_one]
      _ = _ := by rw [show E.σ' = ω p from h]
  have ez : E.βz g ^ 2 = teich p (ω p g)^2 := by rw [βz_val,← map_pow,e,map_pow]
  rw [sink,αz_val,inv_inv,mul_left_comm, ← sq,ez,tiltChar_val,mul_pow,
    ← mul_assoc (χ p g),sq (χ p g⁻¹), ← mul_assoc (χ p g),
    char_cancel,one_mul]

end Face
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Lantern -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open Filter Topology


def Glow {H : Subgroup (G p)} (c : H → F p) (r : QL p) : Prop :=
  r ≠ 0 ∧ ∀ h : H, h.val r = μ (c h) * r

lemma Glow.multiply {H : Subgroup (G p)} {c d e : H → F p} {r s : QL p}
    (hr : Glow c r) (hs : Glow d s) (he : ∀ h, e h = c h + d h) :
    Glow e (r*s) := by
  refine ⟨mul_ne_zero hr.1 hs.1, fun h => ?_⟩
  rw [map_mul, hr.2, hs.2, he, μ_add, mul_mul_mul_comm]

lemma Glow.scale {H : Subgroup (G p)} {c : H → F p} {r s : QL p}
    (hr : Glow c r) (hs : s ≠ 0) (hf : ∀ h : H, h.val s = s) :
    Glow c (s*r) := by
  refine ⟨mul_ne_zero hs hr.1, fun h => ?_⟩
  rw [map_mul, hf, hr.2, mul_left_comm]

lemma Glow.ratio {H : Subgroup (G p)} {c : H → F p} {r s : QL p}
    (hr : Glow c r) (hs : Glow c s) (h : H) : h.val (r / s) = r / s := by
  rw [map_div₀, hr.2, hs.2, mul_div_mul_left _ _ (μ_ne _)]

variable {H : Subgroup (G p)} {c : H → F p}

private def slot (E : IntermediateField ℚ_[p] (QL p)) (h : H) : E →ₐ[ℚ_[p]] QL p :=
  h.val.toAlgHom.comp E.val

private lemma cut (hc : Continuous c)
    (hd : ∀ g h, c (g*h) = c g + ω p g.val * c h) :
    ∃ E : IntermediateField ℚ_[p] (QL p), FiniteDimensional ℚ_[p] E ∧
      ∀ g h, slot E g = slot E h → c g = c h := by
  have near : {g | c g = c 1} ∈ 𝓝 (1 : H) :=
    hc.continuousAt (isOpen_discrete {c 1} |>.mem_nhds rfl)
  rw [nhds_subtype] at near
  obtain ⟨U,hU,hu⟩ := mem_comap.mp near
  obtain ⟨E,hfin,hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp hU
  refine ⟨E,hfin,fun g h eq => ?_⟩
  have h0 : c (g⁻¹*h) = c 1 := by
    apply hu
    apply hE
    apply (E.mem_fixingSubgroup_iff _).mpr
    intro x hx
    have : g.val x = h.val x := DFunLike.congr_fun eq ⟨x,hx⟩
    change (g.val⁻¹ * h.val) x = x
    rw [AlgEquiv.mul_apply, ← this, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl
  simpa only [mul_one, mul_inv_cancel_left] using
    (show c (g * 1) = c (g * (g⁻¹*h)) from by rw [hd,hd g (_*_),h0])

lemma finds_glow (hc : Continuous c) (hd : ∀ g h, c (g*h) = c g + ω p g.val * c h) :
    ∃ r, Glow c r := by
  obtain ⟨E,hfin,hE⟩ := cut hc hd
  let f := slot (H := H) E
  let I := Set.range f
  let i (g : H) : I := ⟨f g,g,rfl⟩
  have surj : Surjective i := by rintro ⟨_,g,rfl⟩; exact ⟨g,rfl⟩
  choose s hs using (fun j => surj j)
  let a (j : I) := μ (-c (s j))
  have ha (g : H) : a (i g) = μ (-c g) := by
    unfold a
    rw [hE _ g (congrArg Subtype.val (hs (i g)))]
  let := Fintype.ofFinite I
  obtain ⟨x,hx⟩ : ∃ x : E, ∑ j : I, a j * j.val x ≠ 0 := by
    by_contra! hh
    have li := (linearIndependent_algHom_toLinearMap ℚ_[p] E (QL p)).comp
      (fun j : I => j.val) Subtype.val_injective
    apply μ_ne (-c (s (i 1)))
    refine Fintype.linearIndependent_iff.mp li a ?_ (i 1)
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact hh x
  refine ⟨_,hx,fun g => ?_⟩
  let u (j : I) := i (g * s j)
  have hu (h : H) : u (i h) = i (g*h) := by
    apply Subtype.ext
    apply AlgHom.ext
    intro y
    exact congrArg g.val (DFunLike.congr_fun (congrArg Subtype.val (hs (i h))) y)

  have bu : Bijective u := Finite.surjective_iff_bijective.mp fun j =>
    ⟨i (g⁻¹ * s j), by rw [hu,mul_inv_cancel_left,hs]⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.ofBijective u bu) _ _ (fun j => ?_)
  rw [Equiv.ofBijective_apply]
  obtain ⟨h,rfl⟩ := surj j
  rw [hu, ha, ha, map_mul, μ_act, ← mul_assoc, ← μ_add, hd,
    neg_add, add_neg_cancel_left, mul_neg]
  rfl

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Ring -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Loop (p : Nat.Primes) where
  e : ℕ
  d : ℕ
  size : e = d * ((p : ℕ)-1)
  tame : ¬(p : ℕ) ∣ e

namespace Loop
variable (L : Loop p)

lemma ne : L.e ≠ 0 := level_ne_zero L.tame

instance : NeZero L.e := ⟨L.ne⟩

lemma d_pos : 0 < L.d := Nat.pos_of_ne_zero fun h => L.ne (by rw [L.size,h,zero_mul])

def cut := L.d * (p : ℕ)

lemma cut_eq : L.cut = L.d + L.e := by
  rw [cut,L.size,← mul_one_add]
  congr 1
  have := p.2.pos
  omega

def H : Subgroup (G p) where
  carrier := {g | g ∈ inertia p ∧ North.tame p L.e g = 0}
  one_mem' := ⟨one_mem _, tame_one _ _⟩
  mul_mem' := by
    rintro g h ⟨gi,hg⟩ ⟨hi,hh⟩
    exact ⟨mul_mem gi hi, by rw [tame_mul gi hi,hg,hh,zero_add]⟩
  inv_mem' := by
    rintro g ⟨gi,hg⟩
    exact ⟨inv_mem gi, by rw [tame_inv gi,hg,neg_zero]⟩

lemma wild_le : wild p ≤ L.H :=
  fun _ hg => ⟨wild_le_inertia p hg, tame_wild hg _⟩

lemma tau_pow : tau p ^ L.e ∈ L.H :=
  ⟨pow_mem (tau_mem p) _, by rw [tame_pow (tau_mem p), ZMod.natCast_self, zero_mul]⟩

lemma ω_eq {g : G p} (hg : g ∈ L.H) : ω p g = 1 := by
  have d : ((p : ℕ)-1) ∣ L.e := by rw [L.size]; exact dvd_mul_left _ _
  apply (algebraMap (F p) (kL p)).injective
  rw [ω_cycl, cycl₁_inertia p hg.1, ← tame_cast L.tame d, hg.2,
    map_zero, ZMod.val_zero, pow_zero, map_one]

instance : L.H.Normal where
  conj_mem h hh g := by
    have hi : g*h*g⁻¹ ∈ inertia p := (inferInstance : (inertia p).Normal).conj_mem _ hh.1 _
    refine ⟨hi,?_⟩
    obtain ⟨x,hx⟩ := exists_radical p L.ne
    have hy : (g⁻¹) x ^ L.e = (p : ℕ) := by rw [← map_pow, hx, map_natCast]
    rw [tame_eq_iff hi L.tame hx, ZMod.val_zero, pow_zero, one_mul,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply, tame_action hh.1 L.tame hy, hh.2,
      ZMod.val_zero, pow_zero, one_mul, ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl


lemma refine (S : Set (G p)) (ho : IsOpen S) (hw : (wild p : Set (G p)) ⊆ S) :
    ∃ L : Loop p, (L.H : Set (G p)) ⊆ S := by
  by_contra hn
  suffices ∃ g ∈ inertia p, g ∈ Sᶜ ∧ ∀ n, ¬(p : ℕ) ∣ n → North.tame p n g = 0 by
    obtain ⟨g,gi,hg,h⟩ := this
    exact hg (hw (wild_of_tame gi h))

  apply joint_tame ho.isClosed_compl (fun _ => 0) (fun _ _ _ _ => map_zero _)
  intro n nd
  have nt : ¬(p : ℕ) ∣ n * ((p : ℕ)-1) := by
    rw [p.2.dvd_mul]
    have := p.2.two_le
    exact not_or.mpr ⟨nd,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  let L : Loop p := ⟨_,n,rfl,nt⟩
  obtain ⟨g,hg,ng⟩ := Set.not_subset.mp (fun h => hn ⟨L,h⟩)
  exact ⟨g,hg.1,ng, by rw [← tame_cast L.tame (dvd_mul_right _ _), hg.2, map_zero]⟩

lemma prod_shift {M : Type*} [CommMonoid M] (f : ℕ → M) {n : ℕ} (h : f n = f 0) :
    ∏ i ∈ Finset.range n, f (i+1) = ∏ i ∈ Finset.range n, f i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.prod_range_succ, h, Finset.prod_range_succ']

private lemma inertia_hold {x : QL p} (hw : ∀ g ∈ wild p, g x = x)
    (ht : tau p x = x) : ∀ g ∈ inertia p, g x = x := by
  let H := MulAction.stabilizer (G p) x
  have hc : IsClosed (H : Set (G p)) :=
    isClosed_eq (locally_eval ℚ_[p] x).continuous continuous_const
  exact fun _ hg => inertia_generates p H hc hw ht hg

lemma norm_e {x : QL p} (hx : x ≠ 0) (h : ∀ g : L.H, g.val x = x) :
    ∃ n : ℤ, ‖x‖ ^ L.e = ‖((p : ℕ) : QL p)‖ ^ n := by
  let y := ∏ i ∈ Finset.range L.e, (tau p ^ i) x
  have hy : ‖y‖ = ‖x‖ ^ L.e := by simp only [y,norm_prod,norm_gloc,Finset.prod_const,Finset.card_range]
  rw [← hy]
  have yn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  apply unram_zpow yn
  apply inertia_hold
  · intro g hg
    dsimp [y]
    rw [map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    let t := tau p ^ i
    have hm : t⁻¹*g*t ∈ L.H := by
      simpa only [inv_inv] using (inferInstance : L.H.Normal).conj_mem _ (L.wild_le hg) t⁻¹
    have he : (t⁻¹*g*t) x = x := h ⟨_,hm⟩
    replace he := congrArg t he
    rw [← AlgEquiv.mul_apply, mul_assoc t⁻¹, mul_inv_cancel_left] at he
    exact he
  · dsimp [y]
    rw [map_prod]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
    apply prod_shift (fun i => (tau p ^ i) x)
    rw [pow_zero]
    exact h ⟨_,L.tau_pow⟩

end Loop
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Gauge -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Loop
variable (L : Loop p)

lemma pn : (p : ℕ) * L.e ≠ 0 := mul_ne_zero p.2.ne_zero L.ne

def q := (exists_radical p (pn L)).choose

lemma spec : L.q ^ ((p : ℕ)*L.e) = (p : ℕ) := (exists_radical p (pn L)).choose_spec

lemma q_ne : L.q ≠ 0 := nonzero_radical (pn L) L.spec
lemma q_pos : 0 < ‖L.q‖ := norm_pos_iff.mpr L.q_ne

lemma q_lt : ‖L.q‖ < 1 := by
  by_contra! h
  have := one_le_pow₀ h (n := (p : ℕ)*L.e)
  rw [← norm_pow,L.spec] at this
  exact (norm_p_lt_one p).not_ge this

lemma cut_μ {a : F p} (ha : a ≠ 0) : ‖μ a - 1‖ = ‖L.q‖ ^ L.cut := by
  have pe : L.cut * ((p : ℕ)-1) = (p : ℕ)*L.e := by rw [cut,L.size]; ring
  apply (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    (Nat.sub_ne_zero_of_lt p.2.one_lt)).mp
  rw [μ_dist ha, ← pow_mul, pe, ← norm_pow,L.spec]

lemma anti : StrictAnti (fun n : ℤ => ‖L.q‖ ^ n) := zpow_right_strictAnti₀ L.q_pos L.q_lt

lemma qp : (L.q ^ (p : ℕ)) ^ L.e = (p : ℕ) := by rw [← pow_mul,L.spec]

lemma qp_fix (g : L.H) : g.val (L.q ^ (p : ℕ)) = L.q ^ (p : ℕ) := by
  rw [tame_action g.property.1 L.tame L.qp,g.property.2,ZMod.val_zero,pow_zero,one_mul]

lemma qn_fix {n : ℤ} (hn : ((p : ℕ) : ℤ) ∣ n) (g : L.H) : g.val (L.q^n) = L.q^n := by
  obtain ⟨m,rfl⟩ := hn
  rw [zpow_mul,zpow_natCast,map_zpow₀,L.qp_fix]

lemma fixed_norm {x : QL p} (hx : x ≠ 0) (h : ∀ g : L.H, g.val x = x) :
    ∃ n : ℤ, ‖x‖ = ‖L.q‖ ^ (((p : ℕ) : ℤ) * n) := by
  obtain ⟨n,hn⟩ := L.norm_e hx h
  refine ⟨n, (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) L.ne).mp ?_⟩
  rw [hn,zpow_mul,zpow_natCast, ← zpow_natCast _ L.e, ← zpow_mul,mul_comm n,
    zpow_mul,zpow_natCast, ← pow_mul, ← norm_pow,L.spec]

lemma fixed_dvd {x : QL p} {n : ℤ} (h : ∀ g : L.H, g.val x = x)
    (he : ‖x‖ = ‖L.q‖ ^ n) : ((p : ℕ) : ℤ) ∣ n := by
  obtain ⟨m,hm⟩ := L.fixed_norm (norm_pos_iff.mp (he.symm ▸ zpow_pos L.q_pos n)) h
  exact ⟨m,L.anti.injective (he.symm.trans hm)⟩

lemma fixed_extract {x : QL p} (hx : x ≠ 0) (h : ∀ g : L.H, g.val x = x)
    {r : ℝ} (hr : 0 ≤ r) (he : ‖x‖ = r ^ (p : ℕ)) :
    ∃ n : ℤ, r = ‖L.q‖ ^ n := by
  obtain ⟨n,hn⟩ := L.fixed_norm hx h
  rw [he,mul_comm _ n,zpow_mul,zpow_natCast] at hn
  exact ⟨n, (pow_left_inj₀ hr (zpow_nonneg (norm_nonneg _) _) p.2.ne_zero).mp hn⟩

def lamp := hue p (tau p) L.q

lemma lamp_prim : IsPrimitiveRoot L.lamp L.e := by
  have he : L.lamp ^ (p : ℕ) = small p (via p (zeta L.e)) := by
    rw [lamp, ← hue_pow,hue_radical (tau_mem p) L.tame L.qp,tame_tau _ L.tame]
    exact root_one (primitive_small_zeta L.tame).pow_eq_one
  have prim : IsPrimitiveRoot (L.lamp ^ (p : ℕ)) L.e := by
    rw [he]
    exact primitive_small_zeta L.tame
  constructor
  · apply (frobenius (kL p) p).injective
    rw [map_one,map_pow,frobenius_def,prim.pow_eq_one]

  · exact fun n hn => prim.dvd_of_pow_eq_one _ (by rw [pow_right_comm,hn,one_pow])

lemma match_fixed {x : QL p} {n : ℤ} (hn : ((p : ℕ) : ℤ) ∣ n) (hx : ‖x‖ = ‖L.q‖ ^ n) :
    ∃ y, ‖y‖ = ‖x‖ ∧ ‖x-y‖ < ‖x‖ ∧ ∀ g : L.H, g.val y = y := by
  let t := L.q ^ n
  have tp : 0 < ‖t‖ := by dsimp [t]; rw [norm_zpow]; exact zpow_pos L.q_pos n
  have te : ‖x‖ = ‖t‖ := hx.trans (norm_zpow _ _).symm
  have hu : ‖x/t‖ = 1 := by rw [norm_div, te, div_self tp.ne']
  obtain ⟨m,hm,h⟩ := residue_torsion p ((small_ne_zero p).mpr hu)
  obtain ⟨z,hz,hz'⟩ := lift_root p h hm
  have zn := norm_of_root p (level_ne_zero hm) hz'
  refine ⟨z*t, by rw [norm_mul,zn,one_mul,te], ?_, fun g => ?_⟩
  · have := (small_eq_iff p hu.le zn.le).mp hz.symm
    rw [div_sub' (norm_pos_iff.mp tp), mul_comm t z,norm_div,div_lt_one tp] at this
    exact this.trans_eq te.symm
  · rw [map_mul, inertia_root p g.property.1 hz' hm, L.qn_fix hn]

end Loop
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Shine -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Loop
variable (L : Loop p) {c : L.H → F p} {r : QL p}

def Start (c : L.H → F p) := ∃ r, Glow c r

def Depth (n : ℕ) (c : L.H → F p) := ∃ r, Glow c r ∧ ‖r-1‖ ≤ ‖L.q‖ ^ n

lemma cut_pos : 0 < L.cut := Nat.mul_pos L.d_pos p.2.pos

lemma shallow {n : ℕ} (hn : 0 < n) (h : ‖r-1‖ ≤ ‖L.q‖ ^ n) : ‖r-1‖ < 1 :=
  h.trans_lt (pow_lt_one₀ L.q_pos.le L.q_lt hn.ne')

open IsUltrametricDist

lemma match_norm {x y : QL p} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ :=
  calc
    _ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
    _ = _ := (norm_add_eq_max_of_norm_ne_norm h.ne).trans (max_eq_right h.le)

lemma near_unit (h : ‖r-1‖ < 1) : ‖r‖ = 1 :=
  (match_norm (by rwa [norm_one])).trans norm_one

lemma terminal (hc : L.Depth L.cut c) : c = 0 := by
  obtain ⟨r,hr,h⟩ := hc
  funext g
  by_contra ne
  have ne' : c g ≠ 0 := ne
  let t := μ (c g) - 1
  have he : ‖t‖ = ‖L.q‖ ^ L.cut := L.cut_μ ne'
  have tp : 0 < ‖t‖ := he.symm ▸ pow_pos L.q_pos _
  have fixed : g.val t = t := by
    dsimp [t]
    rw [map_sub, map_one, μ_act, L.ω_eq g.property, one_mul]
  have hh := (mem_inertia_iff p).mp g.property.1 ((r-1)/t)
    (by rw [norm_div, div_le_one tp, he]; exact h)
  rw [map_div₀, fixed, map_sub, map_one, hr.2, ← sub_div,
    sub_sub_sub_cancel_right, ← sub_one_mul, mul_div_cancel_left₀ _ (norm_pos_iff.mp tp)] at hh
  exact hh.ne (near_unit (L.shallow L.cut_pos h))

lemma depth_zero (n : ℕ) : L.Depth n 0 :=
  ⟨1, ⟨one_ne_zero, fun g => by rw [map_one, Pi.zero_apply, μ_zero, mul_one]⟩,
    by rw [sub_self,norm_zero]; exact pow_nonneg (norm_nonneg _) _⟩

lemma deeper {n : ℕ} (hr : Glow c r) (h : ‖r-1‖ < ‖L.q‖ ^ n) : L.Depth (n+1) c := by
  rcases le_or_gt ‖r-1‖ (‖L.q‖ ^ L.cut) with hs|hs
  · rw [L.terminal ⟨r,hr,hs⟩]
    exact L.depth_zero _
  have hu := near_unit (h.trans_le (pow_le_one₀ L.q_pos.le L.q_lt.le))
  let x := ∏ a : F p, (μ a * r - 1)
  have eq (a : F p) : ‖μ a * r - 1‖ = ‖r-1‖ := by
    by_cases e : a = 0
    · rw [e,μ_zero,one_mul]
    apply match_norm
    rw [sub_sub_sub_cancel_right, ← sub_one_mul, norm_mul, hu, mul_one, L.cut_μ e]
    exact hs
  have he : ‖x‖ = ‖r-1‖ ^ (p : ℕ) := by simp [x,norm_prod,eq,F,ZMod.card]
  have xp : x ≠ 0 := norm_pos_iff.mp (by rw [he]; exact pow_pos ((pow_pos L.q_pos _).trans hs) _)
  have hf (g : L.H) : g.val x = x := by
    unfold x
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.addRight (c g)) _ _ (fun a => ?_)

    rw [map_sub,map_one,map_mul,μ_act,L.ω_eq g.property,one_mul,hr.2,
      ← mul_assoc, ← μ_add]
    rfl
  obtain ⟨m,hm⟩ := L.fixed_extract xp hf (norm_nonneg _) he
  refine ⟨r,hr,?_⟩
  rw [hm, ← zpow_natCast] at h ⊢
  have : (n : ℤ) < m := lt_of_not_ge (fun he => h.not_ge (L.anti.antitone he))
  exact L.anti.antitone (by omega)

lemma deeper_of_close {n : ℕ} (hr : Glow c r) {y : QL p}
    (hf : ∀ g : L.H, g.val y = y) (h : ‖r-y‖ < ‖L.q‖ ^ n * ‖r‖) : L.Depth (n+1) c := by
  have hy : ‖y‖ = ‖r‖ := match_norm (by
    rw [norm_sub_rev]
    exact h.trans_le (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ L.q_pos.le L.q_lt.le)))
  have yp : 0 < ‖y‖ := hy.symm ▸ norm_pos_iff.mpr hr.1
  have yn := norm_pos_iff.mp yp
  apply L.deeper (hr.scale (inv_ne_zero yn) (fun g => by rw [map_inv₀,hf]))
  rw [← div_eq_inv_mul, div_sub_one yn, norm_div, div_lt_iff₀ yp, hy]
  exact h

lemma deeper_divisible {n : ℕ} (hn : 0 < n) (hd : (p : ℕ) ∣ n)
    (hc : L.Depth n c) : L.Depth (n+1) c := by
  obtain ⟨r,hr,h⟩ := hc
  rcases h.lt_or_eq with lt|eq
  · exact L.deeper hr lt

  obtain ⟨z,-,hz,hf⟩ := L.match_fixed (n := n) (x := r-1)
    (by exact_mod_cast hd) (by rw [zpow_natCast, eq])
  refine L.deeper_of_close hr (y := 1+z) (fun g => by rw [map_add,map_one,hf]) ?_
  rw [← sub_sub, near_unit (L.shallow hn h), mul_one, ← eq]
  exact hz

end Loop
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Pins -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

lemma Glow.div {H : Subgroup (G p)} {c d : H → F p} {r s : QL p}
    (hr : Glow c r) (hs : Glow d s) : Glow (c-d) (r/s) := by
  refine ⟨div_ne_zero hr.1 hs.1, fun h => ?_⟩
  rw [map_div₀, hr.2, hs.2, Pi.sub_apply, μ_sub, mul_div_mul_comm]

lemma Glow.fixed {H : Subgroup (G p)} {r : QL p}
    (hr : Glow (0 : H → F p) r) (h : H) : h.val r = r := by
  rw [hr.2,Pi.zero_apply,μ_zero,one_mul]

namespace Loop
variable (L : Loop p)

def Carried (g : G p) (c d : L.H → F p) : Prop :=
  ∀ j h : L.H, h.val * g = g * j.val → d h = ω p g * c j

lemma carried_glow {c d : L.H → F p} {r : QL p} (hr : Glow c r)
    {g : G p} (hd : L.Carried g c d) : Glow d (g r) := by
  refine ⟨(map_ne_zero _).mpr hr.1, fun h => ?_⟩
  let j : L.H := ⟨g⁻¹ * h.val * (g⁻¹)⁻¹,
    (inferInstance : L.H.Normal).conj_mem _ h.property _⟩
  have he : h.val * g = g * j.val := by dsimp [j]; rw [inv_inv,mul_assoc g⁻¹,mul_inv_cancel_left]
  rw [← AlgEquiv.mul_apply,he,AlgEquiv.mul_apply,hr.2,map_mul,μ_act,hd j h he]


structure Pin (P Q : (L.H → F p) → Prop)
    {K : Type} [AddCommGroup K] (action : G p → K → K) where
  mark : (L.H → F p) → K → Prop
  has {c} : P c → ∃ a, mark c a
  sub {c d a b} : mark c a → mark d b → mark (c-d) (a-b)
  zero {a} : mark 0 a → a = 0
  pass {c} : mark c 0 → Q c
  shift {g c d a} : mark c a → L.Carried g c d → mark d (action g a)

lemma Pin.unique {L : Loop p} {P Q} {K : Type} [AddCommGroup K] {action : G p → K → K}
    (π : L.Pin P Q action) {c a b} (ha : π.mark c a) (hb : π.mark c b) : a = b := by
  apply sub_eq_zero.mp
  apply π.zero
  simpa only [sub_self] using π.sub ha hb

def entry : L.Pin L.Start (L.Depth 1) (fun _ (a : F p) => a) where
  mark c a := ∃ r, Glow c r ∧ ∃ n : ℤ, ‖r‖ = ‖L.q‖ ^ n ∧ a = n
  has := by
    rintro c ⟨r,hr⟩
    have hf (g : L.H) : g.val (r ^ (p : ℕ)) = r ^ (p : ℕ) := by
      rw [map_pow,hr.2,mul_pow,μ_pow,one_mul]
    obtain ⟨n,hn⟩ := L.fixed_extract (pow_ne_zero _ hr.1) hf (norm_nonneg _) (norm_pow r p)
    exact ⟨n, r, hr, n, hn, rfl⟩

  sub := by
    rintro c d _ _ ⟨r,hr,n,hn,rfl⟩ ⟨s,hs,m,hm,rfl⟩
    exact ⟨_,hr.div hs,n-m,
      by rw [norm_div, hn, hm, zpow_sub₀ L.q_pos.ne'], (Int.cast_sub n m).symm⟩
  zero := by
    rintro _ ⟨r,hr,n,hn,rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n _).mpr (L.fixed_dvd hr.fixed hn)
  pass := by
    rintro c ⟨r,hr,n,hn,eq⟩
    obtain ⟨y,-,hy,hf⟩ := L.match_fixed
      ((ZMod.intCast_zmod_eq_zero_iff_dvd n _).mp eq.symm) hn
    exact L.deeper_of_close (n := 0) hr hf (by rw [pow_zero,one_mul]; exact hy)
  shift := by
    rintro g c d _ ⟨r,hr,n,hn,rfl⟩ hd
    exact ⟨_,L.carried_glow hr hd,n,by rw [norm_gloc,hn],rfl⟩

def blow (n : ℕ) (g : G p) (a : kL p) :=
  hue p g L.q ^ n * air p g a

def beam (n : ℕ) (r : QL p) := (r-1)/L.q^n

lemma beam_le {n : ℕ} {r} : ‖L.beam n r‖ ≤ 1 ↔ ‖r-1‖ ≤ ‖L.q‖ ^ n := by
  rw [beam,norm_div,norm_pow,div_le_one (pow_pos L.q_pos _)]

lemma beam_sub {n : ℕ} (hn : 0 < n) {r s}
    (hr : ‖L.beam n r‖ ≤ 1) (hs : ‖L.beam n s‖ ≤ 1) :
    ‖L.beam n (r/s)‖ ≤ 1 ∧
    small p (L.beam n r) - small p (L.beam n s) = small p (L.beam n (r/s)) := by
  have hd := L.shallow hn (L.beam_le.mp hs)
  have hu := near_unit hd
  have sn : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have sr : small p s = 1 := by
    rw [← small_one p, small_eq_iff p hu.le (norm_one (α := QL p)).le]
    exact hd
  have he : L.beam n r - L.beam n s = s * L.beam n (r/s) := by
    rw [beam,beam,beam, ← sub_div, ← mul_div_assoc, mul_sub, mul_div_cancel₀ _ sn,
      mul_one, sub_sub_sub_cancel_right]
  have hm : ‖L.beam n (r/s)‖ ≤ 1 := by
    rw [← one_mul ‖_‖, ← hu, ← norm_mul, ← he, hu, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hr (by rwa [norm_neg]))
  exact ⟨hm,by rw [← small_sub p hr hs, he, small_mul p hu.le hm,sr,one_mul]⟩

lemma beam_bound {n : ℕ} {r} :
    small p (L.beam n r) ≠ 0 ↔ ‖r-1‖ = ‖L.q‖ ^ n := by
  rw [small_ne_zero, beam, norm_div, norm_pow, div_eq_one_iff_eq (pow_pos L.q_pos n).ne']

lemma beam_blown {n : ℕ} {r} (hr : ‖L.beam n r‖ ≤ 1) (g : G p) :
    L.blow n g (small p (L.beam n r)) = small p (L.beam n (g r)) := by
  have hn := pow_ne_zero n L.q_ne
  have h0 : ‖g (L.q^n) / L.q^n‖ ≤ 1 := by
    rw [norm_div,norm_gloc,div_self (norm_ne_zero_iff.mpr hn)]
  rw [blow, ← hue_pow,hue,air_small, ← small_mul p h0 (by rwa [norm_gloc]),
    beam,beam,map_div₀,map_sub,map_one,div_mul_eq_mul_div,mul_div_cancel₀ _ ((map_ne_zero _).mpr hn)]

def exit {n : ℕ} (hn : ¬(p : ℕ) ∣ n) :
    L.Pin (L.Depth n) (L.Depth (n+1)) (L.blow n) where
  mark c a := ∃ r, Glow c r ∧ ‖L.beam n r‖ ≤ 1 ∧ a = small p (L.beam n r)
  has := by rintro c ⟨r,hr,h⟩; exact ⟨_,r,hr,L.beam_le.mpr h,rfl⟩
  sub := by
    rintro c d _ _ ⟨r,hr,h,rfl⟩ ⟨s,hs,k,rfl⟩
    exact ⟨_,hr.div hs,L.beam_sub (Nat.pos_of_ne_zero (level_ne_zero hn)) h k⟩

  zero := by
    rintro _ ⟨r,hr,-,rfl⟩
    by_contra ne
    have hf (g : L.H) : g.val (r-1) = r-1 := by rw [map_sub,map_one,hr.fixed]
    have hd := L.fixed_dvd (n := n) hf (by rw [zpow_natCast]; exact L.beam_bound.mp ne)
    exact hn (by exact_mod_cast hd)
  pass := by
    rintro c ⟨r,hr,h,eq⟩
    exact L.deeper hr ((L.beam_le.mp h).lt_of_ne (fun he => (L.beam_bound.mpr he) eq.symm))
  shift := by
    rintro g c d _ ⟨r,hr,h,rfl⟩ hd
    refine ⟨_,L.carried_glow hr hd, L.beam_le.mpr ?_, L.beam_blown h _⟩
    simpa only [map_sub,map_one] using
      ((norm_gloc g (r-1)).le.trans (L.beam_le.mp h))

end Loop
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Dust -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open Module



structure Dust (p : Nat.Primes) (M : Type) [AddCommGroup M] [Module (F p) M] where
  act : G p →* Module.End (F p) M
  L : Loop p
  level (g : L.H) : act g.val = 1

namespace Dust
variable {M : Type} [AddCommGroup M] [Module (F p) M]
variable (D : Dust p M)

structure Fleck (x : G p → M) : Prop where
  locally : IsLocallyConstant x
  law (g h) : x (g*h) = x g + D.act g (x h)

def Top (v : M) : Prop := ∀ g, D.act g v = ω p g • v

lemma find [Finite M] (ρ : G p →* Module.End (F p) M)
    (hc : ∀ v, IsLocallyConstant fun g => ρ g v)
    (hw : ∀ g ∈ wild p, ρ g = 1) :
    ∃ D : Dust p M, D.act = ρ := by
  let S := ⋂ v, {g | ρ g v = v}
  obtain ⟨L,hL⟩ := Loop.refine S (isOpen_iInter_of_finite fun v => hc v {v}) (by
    intro g hg
    exact Set.mem_iInter.mpr fun v => show ρ g v = v from by rw [hw _ hg]; rfl)
  exact ⟨⟨ρ,L,fun g => LinearMap.ext (fun v => Set.mem_iInter.mp (hL g.property) v)⟩,rfl⟩

variable {x y : G p → M}

lemma Fleck.sub {D : Dust p M} (hx : D.Fleck x) (hy : D.Fleck y) :
    D.Fleck (x-y) where
  locally := hx.locally.sub hy.locally
  law g h := by rw [Pi.sub_apply,hx.law,hy.law,Pi.sub_apply,Pi.sub_apply,map_sub]; abel

def wind (g : G p) : Module.End (F p) (M →ₗ[F p] F p) where
  toFun b := ω p g • b.comp (D.act g⁻¹)
  map_add' b c := by rw [LinearMap.add_comp, smul_add]
  map_smul' a b := by rw [LinearMap.smul_comp, smul_comm, RingHom.id_apply]

lemma wind_val (g) (b) (v) : D.wind g b v = ω p g * b (D.act g⁻¹ v) := rfl

lemma wind_mul (g h b) : D.wind (g*h) b = D.wind g (D.wind h b) := by
  refine LinearMap.ext (fun v => ?_)
  rw [wind_val,wind_val,wind_val,map_mul,mul_inv_rev,map_mul,
    mul_apply_eq_comp,mul_assoc]

lemma wind_one (b) : D.wind 1 b = b := by
  refine LinearMap.ext (fun v => ?_)
  rw [wind_val,map_one,one_mul,inv_one,map_one,Module.End.one_apply]

lemma wind_surj (g) : Surjective (D.wind g) :=
  fun b => ⟨D.wind g⁻¹ b, by rw [← wind_mul,mul_inv_cancel,wind_one]⟩

def ray (x : G p → M) (b : M →ₗ[F p] F p) (g : D.L.H) : F p := b (x g)

lemma carried (hx : D.Fleck x) (g b) :
    D.L.Carried g (D.ray x b) (D.ray x (D.wind g b)) := by
  intro j h he
  have e := congrArg x he
  rw [hx.law,hx.law,D.level,Module.End.one_apply,add_comm,add_right_inj] at e
  rw [ray,wind_val,e, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,map_one]
  rfl

def Layer (P : (D.L.H → F p) → Prop) (x : G p → M) : Prop :=
  D.Fleck x ∧ ∀ b, P (D.ray x b)

lemma layer_start (hx : D.Fleck x) : D.Layer D.L.Start x := by
  refine ⟨hx, fun b => finds_glow
    ((hx.locally.comp b).continuous.comp continuous_subtype_val) (fun g h => ?_)⟩
  rw [ray, Subgroup.coe_mul,hx.law,D.level,Module.End.one_apply,map_add,
    D.L.ω_eq g.property,one_mul]
  rfl

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Scales -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]


variable (D : Dust p M)

variable {K : Type} [AddCommGroup K] [Module (F p) K]
variable {actn : G p → K → K} {P Q : (D.L.H → F p) → Prop}

def Scales (actn : G p → K → K) (v : (M →ₗ[F p] F p) →ₗ[F p] K) : Prop :=
  ∀ g b, v (D.wind g b) = actn g (v b)

lemma mark (π : D.L.Pin P Q actn) {x} (hx : D.Layer P x) :
    ∃ v : Subtype (D.Scales actn), ∀ b, π.mark (D.ray x b) (v.val b) := by
  choose f hf using fun b => π.has (hx.2 b)
  have add (a b) : f (a+b) = f a + f b := by
    rw [← sub_eq_iff_eq_add]
    have hp := π.sub (hf (a+b)) (hf b)
    have he : D.ray x (a+b) - D.ray x b = D.ray x a := by
      ext; exact add_sub_cancel_right ..
    rw [he] at hp
    exact π.unique hp (hf a)
  refine ⟨⟨(AddMonoidHom.mk' f add).toZModLinearMap p, fun g b => ?_⟩, hf⟩
  exact π.unique (hf _) (π.shift (hf b) (D.carried hx.1 g b))

lemma pay (π : D.L.Pin P Q actn) {m n}
    (hm : Thin p m (Subtype (D.Scales actn)))
    (hn : Thin p n (Subtype (D.Layer Q))) :
    Thin p (m+n) (Subtype (D.Layer P)) := by
  choose f hf using fun x : Subtype (D.Layer P) => D.mark π x.property
  apply thin_step hm hn f
  intro x y he
  refine ⟨x.property.1.sub y.property.1, fun b => ?_⟩
  have hp := π.sub (hf x b) (hf y b)
  rw [he,sub_self] at hp
  have eq : D.ray (x.val - y.val) b = D.ray x.val b - D.ray y.val b :=
    funext fun _ => map_sub b _ _
  rw [eq]
  exact π.pass hp

variable [Finite M]

lemma scales_top (z : M)
    (hz : D.Scales (fun _ a => a) (evalEquiv (F p) M z)) : D.Top z := by
  intro g
  apply (evalEquiv (F p) M).injective
  apply LinearMap.ext
  intro b
  change b (D.act g z) = b _
  rw [map_smul,smul_eq_mul]
  have e : (b.comp (D.act g)) z = D.wind g (b.comp (D.act g)) z := (hz g (b.comp (D.act g))).symm
  rwa [wind_val, LinearMap.comp_apply,LinearMap.comp_apply, ← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel,map_one, Module.End.one_apply] at e

lemma pay_entry {m n} (hm : Thin p m (Subtype D.Top))
    (hn : Thin p n (Subtype (D.Layer (D.L.Depth 1)))) :
    Thin p (m+n) (Subtype D.Fleck) := by
  refine thin_sub (D.pay D.L.entry ?_ hn) (fun _ => D.layer_start)
  let e := evalEquiv (F p) M
  have hs (v : Subtype (D.Scales (fun _ (a : F p) => a))) : D.Top (e.symm v.val) := by
    apply D.scales_top
    rw [e.apply_symm_apply]
    exact v.property
  refine hm.inj (fun v => ⟨_,hs v⟩) ?_
  intro x y eq
  exact Subtype.ext (e.symm.injective (congrArg (fun z : Subtype D.Top => z.val) eq))

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Gem -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]


variable (D : Dust p M)


def op (g : G p) : Module.End (kL p) ((M →ₗ[F p] F p) →ₗ[F p] kL p) where
  toFun v := v.comp (D.wind g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gem (n : ℕ) := (D.op (tau p)).eigenspace (D.L.lamp ^ n)
def cost (n : ℕ) := finrank (kL p) (D.gem n)

variable {n : ℕ} {v : (M →ₗ[F p] F p) →ₗ[F p] kL p}

lemma mem_gem :
    v ∈ D.gem n ↔ ∀ b : (M →ₗ[F p] F p), v (D.wind (tau p) b) = D.L.lamp ^ n * v b :=
  Module.End.mem_eigenspace_iff.trans DFunLike.ext_iff

lemma scales_gem (h : D.Scales (D.L.blow n) v) : v ∈ D.gem n := by
  refine D.mem_gem.mpr (fun b => ?_)
  rw [h, Loop.blow, (air_eq_one p).mpr (tau_mem p)]
  rfl

lemma scales_frob (h : D.Scales (D.L.blow n) v) (b : (M →ₗ[F p] F p)) :
    v (D.wind (frob p) b) = hue p (frob p) D.L.q ^ n * frobenius (kL p) p (v b) := by
  rw [h, Loop.blow, (air_eq_drift p).mpr (froben_frob p), drift_apply, frobenius_def]

lemma thin_gem [Finite M] (n : ℕ) :
    Thin p (D.cost n) (Subtype (D.Scales (D.L.blow n))) := by
  let X := Subtype (D.Scales (D.L.blow n))
  let v (x : X) : D.gem n := ⟨x.val,D.scales_gem x.property⟩
  refine thin_descent (V := D.gem n) v (fun _ _ h => Subtype.ext (congrArg (D.gem n).subtype h)) ?_
  intro ι _ a s x hx
  replace hx := congrArg (D.gem n).subtype hx
  apply (D.gem n).subtype_injective
  rw [map_sum] at hx ⊢
  simp only [map_smul, v, Submodule.subtype_apply] at hx ⊢
  apply LinearMap.ext
  intro b
  obtain ⟨b,rfl⟩ := D.wind_surj (frob p) b

  replace hx := DFunLike.congr_fun hx b
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hx ⊢
  rw [D.scales_frob x.property, ← hx, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [D.scales_frob (a i).property, map_mul, frobenius_def _ (s i), mul_left_comm]

lemma pay_gem [Finite M] {m} (hn : ¬(p : ℕ) ∣ n)
    (hm : Thin p m (Subtype (D.Layer (D.L.Depth (n+1))))) :
    Thin p (D.cost n + m) (Subtype (D.Layer (D.L.Depth n))) :=
  D.pay (D.L.exit hn) (D.thin_gem n) hm

lemma gem_iter (hv : v ∈ D.gem n) (m : ℕ) (b : (M →ₗ[F p] F p)) :
    v (D.wind (tau p ^ m) b) = (D.L.lamp ^ n) ^ m * v b := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul, wind_one]
  | succ m ih =>
    rw [pow_succ', wind_mul, D.mem_gem.mp hv, ih, pow_succ', mul_assoc]

lemma gem_frob (hv : v ∈ D.gem n) :
    D.op (frob p) v ∈ D.gem (n * p) := by
  refine D.mem_gem.mpr (fun b => ?_)
  change v (D.wind (frob p) (D.wind (tau p) b)) = _
  rw [← wind_mul, frob_mul_tau, wind_mul, D.gem_iter hv,pow_mul]
  rfl

lemma op_inj (g) : Injective (D.op g) := by
  intro v w h
  apply LinearMap.ext
  intro b
  obtain ⟨b,rfl⟩ := D.wind_surj g b
  exact DFunLike.congr_fun h b

lemma cost_frob [Finite M] (n : ℕ) : D.cost n ≤ D.cost (n*p) := by
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (D.op (frob p)).restrict (fun _ => D.gem_frob (n := n))) ?_
  intro v w h
  exact Subtype.ext (D.op_inj (frob p) (congrArg Subtype.val h))

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Pile -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open Module Finset

private lemma sum_dim_le {ι K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {U : ι → Submodule K V} (h : iSupIndep U) (s : Finset ι) :
    ∑ i ∈ s, finrank K (U i) ≤ finrank K V := by
  classical
  suffices ∑ i ∈ s, finrank K (U i) = finrank K ↥(s.sup U) from
    this.le.trans (Submodule.finrank_le _)
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sup_empty,finrank_bot]
  | @insert i s hi ih =>
    have dis : Disjoint (U i) (s.sup U) :=
      (h i).mono_right (Finset.sup_le fun j hj =>
        le_iSup₂ (f := fun j (_ : j ≠ i) => U j) j (by rintro rfl; exact hi hj))
    rw [sum_insert hi, sup_insert, ih, ← Submodule.finrank_sup_add_finrank_inf_eq,
      dis.eq_bot, finrank_bot, add_zero]

namespace Loop

lemma tail_inj (L : Loop p) :
    Set.InjOn (fun n => L.lamp ^ n) ↑(Ioc L.d L.cut) := by
  intro i hi j hj he
  have hi' := mem_Ioc.mp hi
  have hj' := mem_Ioc.mp hj
  have := L.cut_eq
  let a := L.d+1
  change L.lamp ^ i = L.lamp ^ j at he
  rw [← pow_sub_mul_pow _ (show a ≤ i from hi'.1),
    ← pow_sub_mul_pow _ (show a ≤ j from hj'.1)] at he
  have hne := L.lamp_prim.ne_zero L.ne
  have h := L.lamp_prim.pow_inj (by dsimp [a]; omega) (by dsimp [a]; omega)
    (mul_right_cancel₀ (pow_ne_zero _ hne) he)
  dsimp [a] at h
  omega



lemma tail_cost (L : Loop p) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ c (n*p)) :
    ∑ n ∈ Ioc 0 L.cut with ¬(p : ℕ) ∣ n, c n ≤ ∑ n ∈ Ioc L.d L.cut, c n := by
  have h : ∑ n ∈ Ioc 0 L.d, c n ≤ ∑ n ∈ Ioc 0 L.cut with (p : ℕ) ∣ n, c n := by
    refine (sum_le_sum (fun n (_ : n ∈ Ioc 0 L.d) => hc n)).trans ?_
    rw [← sum_image (g := fun n => n * (p : ℕ))
      (fun _ _ _ _ e => mul_right_cancel₀ p.2.ne_zero e)]

    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨npos,le⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos npos p.2.pos, Nat.mul_le_mul_right _ le⟩,
      dvd_mul_left _ _⟩
  have he : ∑ n ∈ Ioc 0 L.d, c n + ∑ n ∈ Ioc L.d L.cut, c n = ∑ n ∈ Ioc 0 L.cut, c n := by
    rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by rw [L.cut_eq]; omega)]
  have := sum_filter_add_sum_filter_not (Ioc 0 L.cut) (fun n => (p : ℕ) ∣ n) c
  omega

end Loop

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]


variable (D : Dust p M)

variable [Finite M]

lemma cost_total :
    ∑ n ∈ Ioc 0 D.L.cut with ¬(p : ℕ) ∣ n, D.cost n ≤ finrank (F p) M := by
  classical
  refine (D.L.tail_cost D.cost D.cost_frob).trans ?_
  have h := sum_dim_le (D.op (tau p)).eigenspaces_iSupIndep
    ((Ioc D.L.d D.L.cut).image (fun n => D.L.lamp ^ n))
  rw [sum_image D.L.tail_inj, finrank_linearMap_self, finrank_linearMap_self] at h
  exact h

def Bare (x : G p → M) : Prop := D.Fleck x ∧ ∀ g : D.L.H, x g = 0

omit [Finite M] in
lemma bare_terminal {x} (hx : D.Layer (D.L.Depth (D.L.cut+1)) x) : D.Bare x := by
  refine ⟨hx.1,fun g => (forall_dual_apply_eq_zero_iff (F p) _).mp (fun b => ?_)⟩
  apply congrFun (_ : D.ray x b = 0) g
  obtain ⟨r,hr,h⟩ := hx.2 b
  apply D.L.terminal
  refine ⟨r,hr,h.trans ?_⟩
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg D.L.q_pos.le _) D.L.q_lt.le

lemma pay_tail {m} (endgame : Thin p m (Subtype D.Bare)) {a} (ha : a ≤ D.L.cut) :
    Thin p ((∑ n ∈ Ioc a D.L.cut with ¬(p : ℕ) ∣ n, D.cost n) + m)
      (Subtype (D.Layer (D.L.Depth (a+1)))) := by
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [Ioc_self,filter_empty,sum_empty,zero_add]
    exact thin_sub endgame (fun _ => D.bare_terminal)
  | of_succ a ha ih =>
    have he : Ioc a D.L.cut = insert (a+1) (Ioc (a+1) D.L.cut) := by
      ext
      simp only [mem_Ioc,mem_insert]
      omega
    rw [he,filter_insert]
    by_cases hd : (p : ℕ) ∣ a+1
    · rw [ite_eq_right (not_not.mpr hd)]
      exact thin_sub ih (fun _ h => ⟨h.1,fun b => D.L.deeper_divisible (Nat.succ_pos _) hd (h.2 b)⟩)

    · rw [ite_eq_left hd, sum_insert (by simp), add_assoc]
      exact D.pay_gem hd ih

lemma pay_all {m n} (endgame : Thin p m (Subtype D.Bare))
    (top : Thin p n (Subtype D.Top)) :
    Thin p (n + (finrank (F p) M + m)) (Subtype D.Fleck) :=
  D.pay_entry top
    (thin_mono (D.pay_tail endgame (Nat.zero_le _)) (Nat.add_le_add_right D.cost_total _))

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Count -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]

variable (D : Dust p M)

variable {x y : G p → M}

lemma Bare.sub {D : Dust p M} (hx : D.Bare x) (hy : D.Bare y) : D.Bare (x-y) :=
  ⟨hx.1.sub hy.1, fun h => by rw [Pi.sub_apply,hx.2,hy.2,sub_self]⟩

def spring := 1 - D.act (tau p)

open Finset

private lemma slide (f : ℕ → M) (n : ℕ) (h : f n = f 0) :
    ∑ i ∈ range n, f (i+1) = ∑ i ∈ range n, f i := by
  cases n with
  | zero => simp
  | succ n => rw [sum_range_succ,h,sum_range_succ']

lemma range_spring (hx : D.Bare x) : x (tau p) ∈ D.spring.range := by
  let f (i : ℕ) := x (tau p ^ i)
  have last : f D.L.e = f 0 := by
    dsimp [f]
    rw [pow_zero]
    exact (hx.2 ⟨_,D.L.tau_pow⟩).trans (hx.2 1).symm
  let t := ∑ i ∈ range D.L.e, f i
  have hi (i : ℕ) : f (i+1) = x (tau p) + D.act (tau p) (f i) :=
    (congrArg x (pow_succ' _ _)).trans (hx.1.law _ _)
  have he : (D.L.e : F p) • x (tau p) = D.spring t := by
    change _ = t - D.act (tau p) t
    rw [eq_sub_iff_add_eq]
    simpa only [hi,sum_add_distrib,sum_const,card_range,← map_sum,
      Nat.cast_smul_eq_nsmul] using slide f D.L.e last

  have en : (D.L.e : F p) ≠ 0 := fun e => D.L.tame ((CharP.cast_eq_zero_iff _ _ _).mp e)
  exact ⟨(D.L.e : F p)⁻¹ • t, by rw [map_smul,← he,inv_smul_smul₀ en]⟩

lemma bare_zero (hx : D.Bare x) (ht : x (tau p) = 0) :
    x (frob p) ∈ D.spring.ker ∧ (x (frob p) = 0 → x = 0) := by
  have x1 : x 1 = 0 := hx.2 1
  let S : Subgroup (G p) :=
    { carrier := {g | x g = 0}
      one_mem' := x1
      mul_mem' := fun {g h} (hg : x g = 0) (hh : x h = 0) =>
        show x (g*h) = 0 by rw [hx.1.law,hg,hh,map_zero,add_zero]
      inv_mem' := fun {g} (hg : x g = 0) =>
        show x g⁻¹ = 0 by
          have := hx.1.law g⁻¹ g
          rw [inv_mul_cancel,x1,hg,map_zero,add_zero] at this
          exact this.symm }
  have hc : IsClosed (S : Set (G p)) :=
    isOpen_compl_iff.mp (hx.1.locally ({0}ᶜ))
  have hw : wild p ≤ S := fun _ hg => hx.2 ⟨_,D.L.wild_le hg⟩
  constructor
  · let f := frob p
    have hi := inertia_generates p S hc hw ht
    have hz : x (f⁻¹ * tau p * f) = 0 := hi (by
      simpa only [inv_inv] using (inferInstance : (inertia p).Normal).conj_mem _ (tau_mem p) f⁻¹)

    have := hx.1.law f (f⁻¹ * tau p * f)
    rw [hz,map_zero,add_zero,mul_assoc f⁻¹,mul_inv_cancel_left,hx.1.law,ht,zero_add] at this
    exact show x f - D.act (tau p) (x f) = 0 from sub_eq_zero.mpr this.symm
  · intro hf
    have he := gloc_generates p S hc hw ht hf
    exact funext fun g => show g ∈ S by rw [he]; trivial

variable [Finite M]

lemma thin_bare : Thin p (finrank (F p) M) (Subtype D.Bare) := by
  let Q (x : G p → M) := D.Bare x ∧ x (tau p) = 0
  have z {x y} (hx : D.Bare x) (hy : D.Bare y) (h : x (tau p) = y (tau p)) : Q (x-y) :=
    ⟨hx.sub hy, sub_eq_zero.mpr h⟩
  have hq : Thin p (finrank (F p) D.spring.ker) (Subtype Q) := by
    refine (thin_module p D.spring.ker).inj
      (fun x => ⟨_,(D.bare_zero x.property.1 x.property.2).1⟩) ?_
    intro x y he
    have h := z x.property.1 y.property.1 (x.property.2.trans y.property.2.symm)
    have hf : x.val (frob p) = y.val (frob p) := congrArg Subtype.val he
    exact Subtype.ext (sub_eq_zero.mp ((D.bare_zero h.1 h.2).2 (sub_eq_zero.mpr hf)))
  rw [← D.spring.finrank_range_add_finrank_ker]
  exact thin_step (thin_module p D.spring.range) hq
    (fun x => ⟨_,D.range_spring x.property⟩)
    (fun x y he => z x.property y.property (congrArg Subtype.val he))


theorem count {h : ℕ} (top : Thin p h (Subtype D.Top)) :
    Thin p (h + 2 * finrank (F p) M) (Subtype D.Fleck) := by
  rw [two_mul]
  exact D.pay_all D.thin_bare top

theorem count_no_top (h : ∀ z, D.Top z → z = 0) :
    Thin p (2 * finrank (F p) M) (Subtype D.Fleck) := by
  have : Subsingleton (Subtype D.Top) := ⟨fun x y =>
    Subtype.ext ((h _ x.property).trans (h _ y.property).symm)⟩
  rw [← zero_add (2*_)]
  exact D.count (thin_zero ..)

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Width -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

variable {σ : G p →* F p}

open Filter Topology

lemma char_wild (hc : Continuous σ) {g} (hg : g ∈ wild p) : σ g = 1 := by
  obtain ⟨k,hk⟩ := (wild_tendsto hg).eventually
    (hc.continuousAt (isOpen_discrete {1} |>.mem_nhds (map_one σ))) |>.exists
  change σ (g ^ (p : ℕ)^k) = 1 at hk
  rw [map_pow] at hk
  induction k with
  | zero => simpa using hk
  | succ k ih => rw [pow_succ',pow_mul,ZMod.pow_card] at hk; exact ih hk

private def All (σ : G p →* F p) (x : G p → F p) :=
  Continuous x ∧ ∀ g h, x (g*h) = x g + σ g * x h

private lemma lc {x : G p → F p} (h : Continuous x) : IsLocallyConstant x :=
  fun S => (isOpen_discrete S).preimage h

private lemma all_thin (hc : Continuous σ) (n : ℕ) (hn : σ = ω p → 1 ≤ n) :
    Thin p (n+2) (Subtype (All σ)) := by
  let s := (algebraMap (F p) (Module.End (F p) (F p))).toMonoidHom
  obtain ⟨D,hD⟩ := Dust.find (s.comp σ) (fun _ => lc (hc.mul continuous_const))
    (fun g hg => by rw [MonoidHom.comp_apply,char_wild hc hg,map_one])
  have top : Thin p n (Subtype D.Top) := by
    by_cases he : σ = ω p
    · exact thin_mono ((thin_F p).inj _ Subtype.val_injective) (hn he)
    have hz (v : Subtype D.Top) : v.val = 0 := by
      by_contra ne
      exact he (MonoidHom.ext fun g => mul_right_cancel₀ ne (by
        have e := v.property g; rw [hD] at e; exact e))
    have : Subsingleton (Subtype D.Top) := ⟨fun u v => Subtype.ext ((hz u).trans (hz v).symm)⟩
    exact thin_mono (thin_zero ..) (Nat.zero_le _)
  have hd := D.count top
  rw [Module.finrank_self,mul_one] at hd
  exact thin_sub hd fun x hx => ⟨lc hx.1,fun g h => by rw [hD]; exact hx.2 g h⟩

lemma thin_horiz (hp : 2 < (p : ℕ)) : Thin p 2 (tips (1 : G p →* F p)) :=
  thin_sub (all_thin (σ := 1) continuous_const 0
    (fun h => ((ω_tau hp) (DFunLike.congr_fun h.symm _)).elim))
    (fun _ (hx : Tip _ _) => ⟨hx.cont,hx.law⟩)

private lemma thin_pin (hc : Continuous σ) (ht : σ (tau p) ≠ 1)
    (n : ℕ) (hn : σ = ω p → 1 ≤ n) : Thin p (n+1) (tips σ) := by
  let u (x : tips σ) (a : F p) g := x.val g + (σ g - 1) * a
  have all (x : tips σ) (a : F p) : All σ (u x a) := by
    refine ⟨(isTip x).cont.add ((hc.sub continuous_const).mul continuous_const), fun g h => ?_⟩
    unfold u
    rw [(isTip x).law,map_mul]
    ring
  have more : Thin p (n+2) (tips σ × F p) := by
    refine (all_thin hc n hn).inj (fun z => ⟨_,all z.1 z.2⟩) ?_
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have eq : u x a = u y b := congrArg Subtype.val h
    unfold u at eq
    have e := congrFun eq (tau p)
    rw [(isTip x).pinned ht,(isTip y).pinned ht,add_right_inj] at e
    obtain rfl := mul_left_cancel₀ (sub_ne_zero.mpr ht) e
    exact Prod.ext (Subtype.ext (funext fun g => add_right_cancel (congrFun eq g))) rfl
  exact more.cancel (m := 1) (by rw [Thin.card_p,pow_one]) le_rfl

lemma thin_vert (hp : 2 < (p : ℕ)) : Thin p 2 (tips (ω p)) :=
  thin_pin (ω_cont p) (ω_tau hp) 1 (fun _ => le_rfl)

lemma probes_short (hc : Continuous σ) (ht : σ (tau p) ≠ 1) (he : σ ≠ ω p) :
    ∃ q, Probes σ q ∧ q 1 = 1 := by
  have thin : Thin p 1 (tips σ) := thin_pin hc ht 0 (fun h => (he h).elim)
  obtain ⟨g,hg⟩ := thin.detect (hitTip σ) (fun _ h => Subtype.ext (funext h))
  refine ⟨fun i => if i = 0 then g 0 else 1, fun x hx h => ?_, rfl⟩
  exact congrArg Subtype.val (hg ⟨x,hx⟩ (Fin.forall_fin_one.mpr (h 0)))

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Probe -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

variable {σ : G p →* F p}

lemma tip_ker_detect (hs : σ = 1 ∨ σ (tau p) ≠ 1)
    {x} (hx : Tip σ x) (h : ∀ g, σ g = 1 → x g = 0) : x = 0 := by
  rcases hs with rfl | ht
  · exact funext fun g => h g rfl
  have same {g j} (he : σ g = σ j) : x g = x j := by
    have e := hx.law g (g⁻¹*j)
    rw [mul_inv_cancel_left,h (g⁻¹*j) (by rw [map_mul,← he,← map_mul,inv_mul_cancel,map_one]),
      mul_zero,add_zero] at e
    exact e.symm
  funext g
  have e := same (g := tau p * g) (j := g * tau p) (by rw [map_mul,map_mul,mul_comm])
  rw [hx.law,hx.law,hx.pinned ht,zero_add,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp (show (σ (tau p)-1)*x g = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr ht)

lemma surj_hit [Finite (tips σ)] (hs : σ = 1 ∨ σ (tau p) ≠ 1) : Surjective (hitTip σ) := by
  let S : Submodule (F p) (Module.Dual (F p) (tips σ)) :=
    { carrier := {f | ∃ g, σ g = 1 ∧ hitTip σ g = f}
      zero_mem' := ⟨1,map_one σ,LinearMap.ext fun x => (isTip x).one⟩
/- -/ add_mem' := by
        rintro _ _ ⟨g,hg,rfl⟩ ⟨j,hj,rfl⟩
        refine ⟨g*j,by rw [map_mul,hg,hj,one_mul],LinearMap.ext fun x => ?_⟩
        exact ((isTip x).law g j).trans (by rw [hg,one_mul]; rfl)
      smul_mem' := by
        rintro a _ ⟨g,hg,rfl⟩
        refine ⟨g ^ a.val,by rw [map_pow,hg,one_pow],LinearMap.ext fun x => ?_⟩
        exact ((isTip x).pow hg _).trans (by rw [ZMod.natCast_zmod_val]; rfl) }
  have hz : S.dualCoannihilator = ⊥ := eq_bot_iff.mpr fun x hx =>
    (Submodule.mem_bot _).mpr (Subtype.ext (tip_ker_detect hs (isTip x)
      (fun g hg => (Submodule.mem_dualCoannihilator _).mp hx _ ⟨g,hg,rfl⟩)))
  have top : S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S),hz,Submodule.dualAnnihilator_bot]
  intro f
  obtain ⟨g,_,h⟩ : f ∈ S := by rw [top]; trivial
  exact ⟨g,h⟩

lemma probes_of_inverse (thin : Thin p 2 (tips σ))
    (x : Idx → tips σ) (q : Idx → G p)
    (hx : ∀ i j, (x i).val (q j) = if i = j then 1 else 0) : Probes σ q := by
  let f (u : tips σ) (j : Idx) := hitTip σ (q j) u
  have onto : Surjective f := by
    intro v
    refine ⟨∑ i, v i • x i, funext fun j => ?_⟩
    have eq (i) : hitTip σ (q j) (x i) = _ := hx i j
    simp only [f,map_sum,map_smul,eq,smul_eq_mul,mul_ite,mul_zero,mul_one]
    exact Fintype.sum_ite_eq' j v
  have := thin.1
  have card : Nat.card (tips σ) = Nat.card (Idx → F p) := le_antisymm
    (by rw [Nat.card_fun,Nat.card_fin,Thin.card_p]; exact thin.2)
    (Nat.card_le_card_of_surjective f onto)
  cases nonempty_fintype (tips σ)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at card
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,card⟩
  intro u hu h
  exact congrArg Subtype.val (show (⟨u,hu⟩ : tips σ) = 0 from bij.1 (funext h))

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Basin -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

abbrev Line (p : Nat.Primes) := G p → F p
abbrev Sheet (p : Nat.Primes) := G p → G p → F p


def cup : Line p →ₗ[F p] Line p →ₗ[F p] Sheet p where
  toFun B :=
    { toFun := fun A g h => B g * A h
      map_add' := fun _ _ => funext₂ fun _ _ => mul_add ..
      map_smul' := fun _ _ => funext₂ fun _ _ => mul_left_comm .. }
  map_add' _ _ := LinearMap.ext fun _ => funext₂ fun _ _ => add_mul ..
  map_smul' _ _ := LinearMap.ext fun _ => funext₂ fun _ _ => mul_assoc ..

lemma cup_val (B A : Line p) (g h) : cup B A g h = B g * A h := rfl


def cap (A B : Line p) : Sheet p := fun g h => A g * ω p g * B h

def delta (u : Line p) : Sheet p := fun g h => u (g*h) - u g - ω p g * u h

def basin (p : Nat.Primes) : Submodule (F p) (Sheet p) where
        carrier := {w | ∃ u, Continuous u ∧ delta u = w}
        zero_mem' := ⟨0,continuous_const,funext₂ fun _ _ => by simp [delta]⟩
  /- -/ add_mem' := by
          rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
          exact ⟨u+v,hu.add hv,by funext g h; simp only [delta,Pi.add_apply]; ring⟩
        smul_mem' := by
          rintro c _ ⟨u,hu,rfl⟩
          exact ⟨c • u,continuous_const.mul hu,
            by funext g h; simp only [delta,Pi.smul_apply,smul_eq_mul]; ring⟩

lemma cup_cap {B A : Line p} (hB : Tip (ω p) B) (hA : Tip 1 A) :
    cup B A + cap A B ∈ basin p := by
  refine ⟨fun g => A g * B g,hA.cont.mul hB.cont,?_⟩
  funext g h
  rw [delta,hA.plain,hB.law,Pi.add_apply,Pi.add_apply,cup_val,cap]
  ring

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Swell -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

def Swell (B : Line p) : Prop :=
  ∃ x, Rough x ∧ ∀ g, g x = μ (B g) * x

lemma pull_cont {S : Type} [TopologicalSpace S] (u : S → F p)
    (h : IsLocallyConstant fun s => μ (u s)) : Continuous u := by
  have e := (h.comp (invFun μ)).continuous
  simpa only [Function.comp_def,leftInverse_invFun μ_inj _] using e

lemma Swell.tip {B : Line p} (h : Swell B)
    (hp : ω p (tau p) ≠ 1 → B (tau p) = 0) : Tip (ω p) B := by
  obtain ⟨x,hx,e⟩ := h
  refine ⟨pull_cont B ?_, fun g j => μ_inj (mul_right_cancel₀ hx.ne ?_), hp⟩
  · have eq : (fun g => μ (B g)) = (fun g => g x / x) :=
      funext fun g => (eq_div_iff hx.ne).mpr (e g).symm
    rw [eq]
    exact (locally_eval _ x).comp (· / x)
  · rw [← e,AlgEquiv.mul_apply,e,map_mul,μ_act,e,μ_add, ← mul_assoc,
      mul_comm _ (μ (B g))]

lemma Swell.pin {B A : Line p} (h : Swell B) (hA : Tip 1 A)
    (hc : cup B A ∈ basin p) :
    ∃ B', Swell B' ∧ Tip (ω p) B' ∧ cup B' A ∈ basin p := by
  let v := -B (tau p) / (ω p (tau p) - 1)
  let D : Line p := fun g => (ω p g - 1)*v
  have s : Swell (D+B) := by
    obtain ⟨x,hx,e⟩ := h
    refine ⟨μ v * x, fun y => ?_, fun g => ?_⟩
    · rw [norm_mul,μ_norm,one_mul]
      exact hx y
    · rw [map_mul,e,μ_act,Pi.add_apply,μ_add,mul_mul_mul_comm _ (μ (B g)) (μ v),
        ← μ_add (D g) v]
      rw [show D g + v = ω p g * v from by unfold D; ring]
  refine ⟨_,s,s.tip (fun hn => ?_),?_⟩
  · rw [Pi.add_apply]
    unfold D v
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hn),neg_add_cancel]
  · rw [map_add,LinearMap.add_apply]
    refine (basin p).add_mem ?_ hc
    refine ⟨fun g => -v * A g,continuous_const.mul hA.cont,?_⟩
    funext g j
    rw [delta,cup_val,hA.plain]
    unfold D
    ring

private lemma moment (A : Line p) (b : F p → Line p) (hc : ∀ t, Continuous (b t))
    (hb : ∀ t g h, b t (g*h) = b (t+A h) g + ω p g * b t h) :
    cup (fun g => ∑ t, b t g) A ∈ basin p := by
  refine ⟨fun g => ∑ t, b t g * -t,
    continuous_finsetSum _ (fun t _ => (hc t).mul continuous_const), ?_⟩
  funext g h
  have reindex (f : F p → F p) : ∑ t, f t = ∑ t, f (t+A h) :=
    (Equiv.sum_comp (Equiv.addRight (A h)) f).symm
  rw [delta,cup_val]
  rw [reindex (fun t => b t g * -t),reindex (fun t => b t g),
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hb]
  ring

lemma μ_sum {ι : Type} (f : ι → F p) (s : Finset ι) : μ (∑ t ∈ s, f t) = ∏ t ∈ s, μ (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ_zero]
  | insert _ _ h ih => rw [Finset.sum_insert h,μ_add,ih,Finset.prod_insert h]

lemma Wave.swell {A : Line p} (h : Wave A) :
    ∃ B, Swell B ∧ Tip (ω p) B ∧ cup B A ∈ basin p := by
  obtain ⟨r,hr,hx,he⟩ := h.roots
  choose b hb using fun t g => μ_hits (x := g (r t) / r (t+A g)) (by
    rw [div_pow,he,div_self]
    exact pow_ne_zero _ (hr _))
  have mul (g : G p) (t) : g (r t) = μ (b t g) * r (t+A g) :=
    ((eq_div_iff (hr _)).mp (hb t g)).symm
  have s : Swell (fun g => ∑ t, b t g) := by
    refine ⟨_,hx,fun g => ?_⟩
    have sh : ∏ t, r (t+A g) = ∏ t, r t := Equiv.prod_comp (Equiv.addRight (A g)) r
    simp only [map_prod,mul,Finset.prod_mul_distrib,sh,μ_sum]
  refine s.pin h.1 (moment A b (fun t => pull_cont _ ?_) (fun t g j => μ_inj ?_))
  · simp only [hb]
    have lc : IsLocallyConstant A := fun S => (isOpen_discrete S).preimage h.1.cont
    exact (locally_eval _ (r t)).div (lc.comp (fun a => r (t+a)))
  · apply mul_right_cancel₀ (hr (t+A (g*j)))
    rw [← mul,AlgEquiv.mul_apply,mul,map_mul,μ_act,mul,add_assoc,h.1.plain,
/- -/ add_comm (A j),μ_add,← mul_assoc,mul_comm _ (μ (b (t+A j) g))]

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Breaker -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

lemma Swell.against {B C : Line p} (hB : Swell B) (hC : Still C) :
    cup B C ∉ basin p := by
  rintro ⟨u,cu,du⟩
  have law (g j) : u (g*j) = u g + ω p g * u j + B g * C j := by
    have e := congrFun (congrFun du g) j
    rw [delta,cup_val] at e
    rw [← e]
    ring
  obtain ⟨T,ne,tr⟩ := finds_glow (H := inertia p) (c := fun j => u j.val)
    (cu.comp continuous_subtype_val) (fun g j => by
      rw [Subgroup.coe_mul,law,hC.1 _ j.property,mul_zero,add_zero])
  obtain ⟨x,hx,xe⟩ := hB
  let f := frob p
  let y := x*T*μ (u f)
  have inv (g : G p) (hg : g ∈ inertia p) : g (y / f T) = y / f T := by
    let j := f⁻¹ * g * f
    have hj : j ∈ inertia p := by
      simpa only [inv_inv] using (inferInstance : (inertia p).Normal).conj_mem _ hg f⁻¹
    have e : g * f = f * j := by unfold j; rw [mul_assoc f⁻¹,mul_inv_cancel_left]
    have h : B g + u g + ω p g * u f = ω p f * u j + u f := by
      have hh := congrArg u e
      rw [law,hC.2,mul_one,law,hC.1 _ hj,mul_zero,add_zero] at hh
      rw [add_assoc,add_comm (B g),hh,add_comm]
    have gt : g y = μ (ω p f * u j) * y := by
      unfold y
      rw [map_mul,map_mul,xe,(show g T = μ (u g) * T from tr ⟨_,hg⟩),μ_act,
        mul_mul_mul_comm _ x _ T,mul_right_comm _ (x*T), ← μ_add, ← μ_add,h,μ_add]
      ring
    rw [map_div₀,gt, ← AlgEquiv.mul_apply,e,AlgEquiv.mul_apply,
      (show j T = μ (u j) * T from tr ⟨_,hj⟩),map_mul,μ_act,
      mul_div_mul_left _ _ (μ_ne _)]
  obtain ⟨z,hz⟩ := unram_norm inv
  apply hx z
  unfold y at hz
  rwa [norm_div,norm_gloc,norm_mul,norm_mul,μ_norm,mul_one,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr ne)] at hz

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Lock -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Lock (p : Nat.Primes) where
  A : Idx → Line p
  B : Idx → Line p
  ah (i) : Tip 1 (A i)
  bh (i) : Tip (ω p) (B i)
  readout : Sheet p →ₗ[F p] F p
  kills : basin p ≤ readout.ker
  orth (i j) : readout (cup (B i) (A j)) = if i = j then 1 else 0
  flat : Idx → G p
  high : Idx → G p
  flat_ok : Probes 1 flat
  high_ok : Probes (ω p) high
  flat_val (i j) : A i (flat j) = if i = j then 1 else 0
  high_val (i j) : B i (high j) = if i = j then 1 else 0

namespace Lock

lemma opposite (L : Lock p) (i j) :
    L.readout (cap (L.A j) (L.B i)) = -(if i = j then 1 else 0) := by
  have h := LinearMap.mem_ker.mp (L.kills (cup_cap (L.bh i) (L.ah j)))
  rw [map_add,L.orth] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma read_two {x y : Sheet p} (hx : x ∉ basin p) (hy : y ∉ basin p) :
    ∃ r : Sheet p →ₗ[F p] F p, basin p ≤ r.ker ∧ r x ≠ 0 ∧ r y ≠ 0 := by
  let Q := Sheet p ⧸ basin p
  let i : Sheet p →ₗ[F p] Q := (basin p).mkQ
  have iz (z) : i z = 0 ↔ z ∈ basin p := Submodule.Quotient.mk_eq_zero _
  have sep (z) (hz : z ∉ basin p) : ∃ f : Q →ₗ[F p] F p, f (i z) ≠ 0 := by
    by_contra! h
    exact hz ((iz _).mp ((Module.forall_dual_apply_eq_zero_iff _ _).mp h))
  obtain ⟨f,hf⟩ := sep x hx
  obtain ⟨g,hg⟩ := sep y hy
  obtain ⟨r,hx',hy'⟩ : ∃ r : Q →ₗ[F p] F p, r (i x) ≠ 0 ∧ r (i y) ≠ 0 := by
    by_cases h : f (i y) ≠ 0
    · exact ⟨f,hf,h⟩
    by_cases h' : g (i x) ≠ 0
    · exact ⟨g,h',hg⟩
    exact ⟨f+g,by simpa [not_ne_iff.mp h'],by simpa [not_ne_iff.mp h]⟩
  refine ⟨r.comp i, fun z hz => LinearMap.mem_ker.mpr ?_, hx', hy'⟩
  rw [LinearMap.comp_apply,(iz _).mpr hz,map_zero]

private def Goal (D z : Line p) : Prop :=
  ∃ L : Lock p, L.A 0 = D ∧
    (Tip (ω p) z → z (L.high 0) = 0 ∨ z (L.high 1) = 0)

private lemma pack (hp : 2 < (p : ℕ)) (z : Line p) (A B : Idx → Line p)
    (ha : ∀ i, Tip 1 (A i)) (hb : ∀ i, Tip (ω p) (B i))
    (r : Sheet p →ₗ[F p] F p) (kills : basin p ≤ r.ker)
    (orth : ∀ i j, r (cup (B i) (A j)) = if i = j then 1 else 0)
    (hz : r (cup z (A 0)) = 0 ∨ r (cup z (A 1)) = 0) : Goal (A 0) z := by
  have := (thin_horiz hp).1
  have := (thin_vert hp).1
  choose q hq using fun j => surj_hit (Or.inl rfl)
    (r.comp ((cup (B j)).comp (tips 1).subtype))
  choose s hs using fun j => surj_hit (Or.inr (ω_tau hp))
    (r.comp ((cup.flip (A j)).comp (tips (ω p)).subtype))
  have ss (x) (hx : Tip (ω p) x) (j) : x (s j) = r (cup x (A j)) :=
    DFunLike.congr_fun (hs j) ⟨_,hx⟩
  have aq (i j) : A i (q j) = if i = j then 1 else 0 := by
    have e : A i (q j) = r (cup (B j) (A i)) := DFunLike.congr_fun (hq j) ⟨_,ha i⟩
    simp only [e,orth,eq_comm]
  have bs (i j) : B i (s j) = if i = j then 1 else 0 :=
    (ss _ (hb i) j).trans (orth i j)
  refine ⟨⟨A,B,ha,hb,r,kills,orth,q,s,
    probes_of_inverse (thin_horiz hp) (fun i => ⟨_,ha i⟩) q aq,
    probes_of_inverse (thin_vert hp) (fun i => ⟨_,hb i⟩) s bs,aq,bs⟩,
    rfl, fun h => ?_⟩
  change z (s 0) = 0 ∨ z (s 1) = 0
  rwa [ss z h,ss z h]

private lemma shear (hp : 2 < (p : ℕ)) (z : Line p) {D E U V : Line p}
    (hd : Tip 1 D) (he : Tip 1 E) (hu : Tip (ω p) U) (hv : Tip (ω p) V)
    (r : Sheet p →ₗ[F p] F p) (kills : basin p ≤ r.ker)
    (ud : r (cup U D) = 1) (ue : r (cup U E) = 0)
    (vd : r (cup V D) = 0) (ve : r (cup V E) = 1) : Goal D z := by
  let a := -r (cup z E) / r (cup z D)
  refine pack hp z ![D,E+a • D] ![U+(-a) • V,V]
    (Fin.forall_fin_two.mpr ⟨hd,he.add (hd.smul a)⟩)
    (Fin.forall_fin_two.mpr ⟨hu.add (hv.smul (-a)),hv⟩) r kills ?_ ?_
  · simp [Fin.forall_fin_two,map_add,map_smul,ud,ue,vd,ve]
  · by_cases h : r (cup z D) = 0
    · exact Or.inl h
    · right
      change r (cup z (E+a • D)) = 0
      rw [map_add,map_smul,map_add,map_smul,smul_eq_mul]
      unfold a
      rw [div_mul_cancel₀ _ h,add_neg_cancel]

lemma make (hp : 2 < (p : ℕ)) {D : Line p} (hd : Wave D) (z : Line p) :
    ∃ L : Lock p, L.A 0 = D ∧
      (Tip (ω p) z → z (L.high 0) = 0 ∨ z (L.high 1) = 0) := by
  obtain ⟨C,hc,hs⟩ := finds_still p
  have he := hd.withStill hc hs
  obtain ⟨U,su,hu,eu⟩ := he.swell
  obtain ⟨V,sv,hv,ev⟩ := hd.swell
  obtain ⟨r,kills,nu,nv⟩ := read_two (su.against hs) (sv.against hs)
  let u := r (cup U D)
  let v := r (cup V (D+C))
  have ue := LinearMap.mem_ker.mp (kills eu)
  have vd := LinearMap.mem_ker.mp (kills ev)
  have un : u ≠ 0 := by
    intro e
    unfold u at e
    rw [map_add,map_add,e,zero_add] at ue
    exact nu ue
  have vn : v ≠ 0 := by unfold v; rwa [map_add,map_add,vd,zero_add]
  apply shear hp z hd.1 he.1 (hu.smul u⁻¹) (hv.smul v⁻¹) r kills <;>
    rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
  · exact inv_mul_cancel₀ un
  · rw [ue,mul_zero]
  · rw [vd,mul_zero]
  · exact inv_mul_cancel₀ vn

end Lock
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Rotor -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Rotor (E : Face p) where
  gate : Lock p
  first : gate.A 0 = biasLine p
  up : Idx → G p
  down : Idx → G p
  up_ok : Probes E.σ up
  down_ok : Probes E.σ' down
  up_long : E.NorthRow → up = gate.high
  down_long : E.SouthRow → down = gate.high
  up_short : ¬ E.NorthRow → up 1 = 1
  down_short : ¬ E.SouthRow → down 1 = 1
  dry : E.run (up 0) = 0 ∨ E.run (up 1) = 0

lemma rotor (E : Face p) : Nonempty (Rotor E) := by
  obtain ⟨L,f,hl⟩ := Lock.make E.odd (bias_wave E.odd) E.run
  have pair {σ : G p →* F p} (c : Continuous σ) (t : σ (tau p) ≠ 1) :
      ∃ q, Probes σ q ∧ (σ = ω p → q = L.high) ∧ (σ ≠ ω p → q 1 = 1) := by
    by_cases h : σ = ω p
    · subst σ
      exact ⟨_,L.high_ok,fun _ => rfl,fun h => (h rfl).elim⟩
    · obtain ⟨_,hq,h1⟩ := probes_short c t h
      exact ⟨_,hq,fun e => (h e).elim,fun _ => h1⟩
  obtain ⟨q,oq,lq,sq⟩ := pair E.ctσ E.σ_tau
  obtain ⟨r,hr,lr,sr⟩ := pair E.ctσ' E.σ'_tau
  refine ⟨⟨L,f,q,r,oq,hr,lq,lr,sq,sr,?_⟩⟩
  by_cases e : E.σ = ω p
  · rw [lq e]
    exact hl (by rw [← e]; exact E.run_tip)
  · exact Or.inr (by rw [sq e]; exact E.run_tip.one)

namespace Rotor
variable {E : Face p} (R : Rotor E)

abbrev flat := R.gate.flat

lemma bias_flat (i : Idx) : 𝔯 p (bias p (R.flat i)) = if i = 0 then 1 else 0 := by
  rw [show 𝔯 p (bias p (R.flat i)) = biasLine p (R.flat i) from rfl, ← R.first]
  simpa only [eq_comm] using R.gate.flat_val 0 i

def Ice (i : Idx) := E.run (R.up i) ≠ 0

lemma unique {i j} (hi : R.Ice i) (hj : R.Ice j) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hj (R.dry.resolve_left hi)).elim
  · exact (hi (R.dry.resolve_left hj)).elim
  · rfl

lemma no_ice_one (n : ¬ E.NorthRow) : ¬ R.Ice 1 :=
  fun h => h (by rw [R.up_short n]; exact E.run_tip.one)

lemma diag_of_no_ice (h : ∀ i, ¬ R.Ice i) (g) : E.r.rho g 0 1 = 0 :=
  (E.run_zero _).mp (congrFun (R.up_ok E.run E.run_tip (fun i => not_ne_iff.mp (h i))) g)

lemma room (h : ∀ i, ¬ R.Ice i) : 1 ≤ E.r.h0 := by
  let t : sl p := ⟨!![1, 0; 0, -1], by rw [mem_sl,Matrix.trace_fin_two]; simp⟩
  have m : t ∈ E.r.fixSl := by
    rw [Resid.mem_fixSl_comm]
    intro g
    apply Matrix.ext
    intro i j
    rw [mm,mm]
    fin_cases i <;> fin_cases j <;> simp [t,E.upper,R.diag_of_no_ice h]
  have : Nontrivial E.r.fixSl :=
    ⟨⟨⟨t,m⟩,0, fun e => (one_ne_zero : (1 : F p) ≠ 0) (congrArg (fun x => x.val.val 0 0) e)⟩⟩
  exact Module.finrank_pos (R := ZMod p) (M := E.r.fixSl)

def block (i : Idx) := teich p (E.run (R.up i))

lemma red_block (i) : 𝔯 p (R.block i) = E.run (R.up i) := red_teich _

lemma unit_block {i} (hi : R.Ice i) : IsUnit (R.block i) :=
  padic_unit_iff.mpr ((R.red_block i).trans_ne hi)

end Rotor
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Tile -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open Function

variable {p : Nat.Primes}

open Wash

variable {α ρ : Type}

abbrev Word (α : Type) := Wash.Line α

structure Tile (α : Type) where
  mark : α
  body : Word α
  right : Word α

def Tile.left (T : Tile α) : Word α := some T.mark :: T.body

structure Floor (α ρ : Type) where
  tile : ρ → Tile α
  once (i) : some (tile i).mark ∉ (tile i).body
  unique {i j a} : a ∈ (tile i).left → a ∈ (tile j).left → i = j
  apart {i j a} : a ∈ (tile i).left → a ∉ (tile j).right

namespace Floor
open Classical

def cnt (l : Word α) : Option α → ℤ := fun a => l.count a

lemma cnt_ge (l : Word α) (a) : 0 ≤ cnt l a := Int.natCast_nonneg _

lemma cnt_zero {l : Word α} {a} (h : a ∉ l) : cnt l a = 0 := by
  simp [cnt,List.count_eq_zero_of_not_mem h]

lemma cnt_nil : cnt ([] : Word α) = 0 := funext fun _ => by simp [cnt]

lemma cnt_append (l m : Word α) : cnt (l++m) = cnt l + cnt m := by
  funext a
  simp [cnt]

lemma cnt_cons (a : Option α) (l : Word α) (b) :
    cnt (a :: l) b = cnt l b + (if a = b then 1 else 0) := by
  by_cases e : a = b <;> simp [cnt,e]

lemma cnt_perm {l m : Word α} : cnt l = cnt m ↔ l.Perm m := by
  simp [List.perm_iff_count,funext_iff,cnt]

lemma cnt_div {l m : Word α} (h : ∀ a ∈ l, cnt l a ≤ cnt m a) :
    ∃ k, m.Perm (l++k) := by
  have s := List.subperm_ext_iff.mpr (show ∀ a ∈ l, l.count a ≤ m.count a from
    fun a ha => Int.ofNat_le.mp (h _ ha))
  exact ⟨m.diff l,List.perm_iff_count.mpr fun a => by
    rw [List.count_append,List.count_diff,Nat.add_sub_of_le (s.count_le a)]⟩

variable (F : Floor α ρ)

def key (i : ρ) := some (F.tile i).mark

lemma belongs (i) : F.key i ∈ (F.tile i).left := List.mem_cons_self

lemma left_key (i j) : cnt (F.tile i).left (F.key j) = if j = i then 1 else 0 := by
  split
  · subst j
    rw [Tile.left,key,cnt_cons,cnt_zero (F.once i),ite_eq_left rfl,zero_add]
  · rename_i h
    exact cnt_zero (fun ha => h (F.unique (F.belongs j) ha))

lemma right_key (i j) : cnt (F.tile i).right (F.key j) = 0 :=
  cnt_zero (F.apart (F.belongs j))

def changeVec (i : ρ) := cnt (F.tile i).left - cnt (F.tile i).right

variable [Fintype ρ]


def balance (l : Word α) :=
  cnt l - ∑ i, cnt l (F.key i) • F.changeVec i

lemma balance_append (l m : Word α) : F.balance (l++m) = F.balance l + F.balance m := by
  simp only [balance,cnt_append,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  abel

lemma balance_perm {l m : Word α} (h : l.Perm m) : F.balance l = F.balance m := by
  rw [balance,balance,cnt_perm.mpr h]

lemma balance_tile (i : ρ) : F.balance (F.tile i).left = F.balance (F.tile i).right := by
  simp [balance,left_key,right_key,ite_smul,changeVec]

lemma balance_left (l : Word α) {i : ρ} {a} (ha : a ∈ (F.tile i).left) :
    F.balance l a = cnt l a - cnt l (F.key i) * cnt (F.tile i).left a := by
  rw [balance,Pi.sub_apply,Finset.sum_apply,Fintype.sum_eq_single i]
  · rw [Pi.smul_apply,changeVec,Pi.sub_apply,cnt_zero (F.apart ha),sub_zero,smul_eq_mul]
  · intro j hj
    rw [Pi.smul_apply,changeVec,Pi.sub_apply,cnt_zero (F.apart ha),sub_zero,
      cnt_zero (fun h => hj (F.unique h ha)),smul_zero]

lemma balance_key (l : Word α) (i : ρ) : F.balance l (F.key i) = 0 := by
  rw [F.balance_left l (F.belongs i),left_key,ite_eq_left rfl,mul_one,sub_self]

lemma extra {l m : Word α} (h : F.balance l = F.balance m)
    {i} (hi : cnt m (F.key i) < cnt l (F.key i)) :
    ∃ k, l.Perm ((F.tile i).left ++ k) := by
  apply cnt_div
  intro a ha
  have e := congrFun h a
  rw [F.balance_left _ ha,F.balance_left _ ha] at e
  have le := mul_le_mul_of_nonneg_right (show cnt m (F.key i) + 1 ≤ cnt l (F.key i) by omega)
    (cnt_ge (F.tile i).left a)
  rw [add_mul,one_mul] at le
  have := cnt_ge m a
  omega

lemma same {l m : Word α} (h : F.balance l = F.balance m)
    (eq : ∀ i, cnt l (F.key i) = cnt m (F.key i)) : l.Perm m := by
  simpa only [balance,eq,sub_left_inj,cnt_perm] using h

end Floor
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Pave -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open Function

variable {p : Nat.Primes}

open Wash Classical
namespace Floor

variable {α ρ : Type} [Fintype ρ]
variable (F : Floor α ρ) (w : Weight α)

section normalize

def marks (l : Word α) : ℤ := ∑ i, cnt l (F.key i)

def Normal (l : Word α) : Prop := ∀ i k, ¬ l.Perm ((F.tile i).left ++ k)

variable {w} {A : Type} [CommRing A] [Algebra ℤ_[p] A] {f : α → A}

def Stuck (p : Nat.Primes) (w : Weight α) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (f : α → A) : Prop :=
  ∀ i, Dye p w f (F.tile i).left (F.tile i).right

lemma shorten (i : ρ) (l k) (e : l.Perm ((F.tile i).left ++ k)) :
    (F.marks ((F.tile i).right ++ k)).toNat < (F.marks l).toNat := by
  simp only [marks,cnt_perm.mpr e,cnt_append,Pi.add_apply,left_key,right_key,
    zero_add,Finset.sum_add_distrib]
  rw [Fintype.sum_ite_eq']
  have : 0 ≤ ∑ j, cnt k (F.key j) := Finset.sum_nonneg (fun _ _ => cnt_ge _ _)
  omega

lemma normal (h : F.Stuck p w f) (l : Word α) :
    ∃ s, F.balance l = F.balance s ∧ Dye p w f l s ∧ F.Normal s := by
  induction n : (F.marks l).toNat using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases ok : F.Normal l
    · exact ⟨l,rfl,Dye.refl _,ok⟩
    unfold Normal at ok
    push Not at ok
    obtain ⟨i,k,e⟩ := ok
    obtain ⟨s,bs,ds,ns⟩ := ih _ ((F.shorten _ _ _ e).trans_eq n) _ rfl
    refine ⟨s,?_,(Dye.perm e).trans (((h i).append_right k).trans ds),ns⟩
    rw [F.balance_perm e,balance_append,balance_tile, ← balance_append,bs]

lemma dye (h : F.Stuck p w f) {l m} (e : F.balance l = F.balance m) : Dye p w f l m := by
  obtain ⟨s,bs,ds,ns⟩ := F.normal h l
  obtain ⟨t,bt,dt,nt⟩ := F.normal h m
  rw [bs,bt] at e
  refine ds.trans ((Dye.perm (F.same e ?_)).trans dt.symm)
  intro i
  apply le_antisymm
  · by_contra! hi
    obtain ⟨k,hk⟩ := F.extra e hi
    exact ns i k hk
  · by_contra! hi
    obtain ⟨k,hk⟩ := F.extra e.symm hi
    exact nt i k hk

end normalize

section amount
variable [Fintype α]

def amount : (Option α → ℤ) →+ ℤ where
  toFun c := ∑ a, c a * w.weight a
  map_zero' := by simp
  map_add' := by simp [add_mul,Finset.sum_add_distrib]

lemma amount_cnt (l : Word α) : amount w (cnt l) = w.mass l := by
  change ∑ a, cnt l a * (w.weight a : ℤ) = _
  induction l with
  | nil => simp [cnt_nil]
  | cons a l ih =>
    simp [cnt_cons,add_mul,Finset.sum_add_distrib,ih,add_comm]

lemma amount_balance (h : ∀ i, w.mass (F.tile i).left = w.mass (F.tile i).right) (l) :
    amount w (F.balance l) = w.mass l := by
  simp only [balance,changeVec,map_sub,map_sum,map_zsmul,amount_cnt,h,sub_self,
    smul_zero,Finset.sum_const_zero,sub_zero]

lemma balance_eq (h : ∀ i, w.mass (F.tile i).left = w.mass (F.tile i).right)
    {l m} (hm : w.mass l = w.mass m)
    (e : ∀ a, F.balance l (some a) = F.balance m (some a)) :
    F.balance l = F.balance m := by
  funext x
  cases x with
  | some a => exact e _
  | none =>
    have eq := (F.amount_balance w h l).trans ((congrArg _ hm).trans (F.amount_balance w h m).symm)
    simpa [amount,Fintype.sum_option,e] using eq

end amount

lemma balance_single_none (a : α) : F.balance [none] (some a) = 0 := by
  simp [balance,cnt,key]

end Floor

theorem Floor.page {α ρ : Type} [Finite α] [Finite ρ]
    (F : Floor α ρ) (w : Weight α)
    (d : ℕ) (bound : Nat.card α ≤ d + Nat.card ρ) :
    ∃ color : α → Fin d → ℤ, ∀ {p : Nat.Primes} {A : Type}
      [CommRing A] [Algebra ℤ_[p] A] {f : α → A},
      F.Stuck p w f → Ties p ⟨w,color⟩ f := by
  cases nonempty_fintype α
  cases nonempty_fintype ρ
  let g (i : ρ) := (F.tile i).mark
  have inj : Injective g := by
    intro i j e
    have he : F.key i = F.key j := congrArg some e
    exact F.unique (F.belongs i) (he.symm ▸ F.belongs j)
  let U := {a // a ∉ Set.range g}
  obtain ⟨e⟩ : Nonempty (U ↪ Fin d) := Embedding.nonempty_of_card_le (by
    unfold U
    rw [Fintype.card_fin,Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      (show Nat.card {a // a ∈ Set.range g} = _ from Nat.card_range_of_injective inj)]
    omega)
  let c (a : α) := extend e (fun u => F.balance [some a] (some u.val)) 0
  let t : Tone α (Fin d) := ⟨w,c⟩
  have tail (u : U) (l) : t.tail l (e u) = F.balance l (some u.val) := by
    induction l with
    | nil => simp [balance,cnt_nil]
    | cons x l ih =>
      rw [Tone.tail_cons,Pi.add_apply,ih,show x::l = [x]++l from rfl,
        balance_append,Pi.add_apply,add_left_inj]
      cases x with
      | none => rw [balance_single_none]; rfl
      | some a => change c a _ = _; exact e.injective.extend_apply _ _ u
  refine ⟨c, ?_⟩
  intro p A _ _ f h l m hm ht
  apply F.dye h
  apply F.balance_eq w (fun i => (h i).1) hm
  intro a
  by_cases ha : a ∈ Set.range g
  · obtain ⟨i,rfl⟩ := ha
    exact (F.balance_key l i).trans (F.balance_key m i).symm
  · let u : U := ⟨a,ha⟩
    exact (tail u l).symm.trans ((congrFun ht (e u)).trans (tail u m))

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Stack -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Rotor
open Wash Classical

variable {E : Face p} (R : Rotor E)

def wy (i : Idx) : ℕ := if R.Ice i then 0 else 1
def wx (i : Idx) : ℕ := 8 - R.wy i
def ww (i : Idx) : ℕ := if i = 0 then 14 else 20 - R.wx 1

lemma wy_max (i) : R.wy i ≤ 1 := by unfold wy; split <;> decide
lemma wx_min (i) : 7 ≤ R.wx i := by have := R.wy_max i; unfold wx; omega
lemma wx_max (i) : R.wx i ≤ 8 := Nat.sub_le ..
lemma ww_min (i) : 12 ≤ R.ww i := by have := R.wx_max 1; unfold ww; split <;> omega
lemma budget_up (i) : R.wx i + R.wy i = 8 := by have := R.wy_max i; unfold wx; omega
lemma budget_down : R.wx 1 + R.ww 1 = 20 := by
  have := R.wx_max 1
  rw [ww,ite_eq_right one_ne_zero]
  omega

def KeepY (i : Idx) := (i ≠ 1 ∨ E.NorthRow) ∧ ¬ R.Ice i
def KeepW (E : Face p) (i : Idx) := i ≠ 1 ∨ E.SouthRow

abbrev Slot := Idx ⊕ (Subtype R.KeepY ⊕ Subtype (KeepW E))
def RowTag (E : Face p) : Bool → Prop | true => E.NorthRow | false => E.SouthRow
abbrev Rows (E : Face p) := Subtype (RowTag E)

def x (i : Idx) : R.Slot := .inl i
def y (i : Idx) (h : R.KeepY i) : R.Slot := .inr (.inl ⟨i,h⟩)
def w (i : Idx) (h : KeepW E i) : R.Slot := .inr (.inr ⟨i,h⟩)

def weight : Weight R.Slot where
  val := Sum.elim R.wx (Sum.elim (fun i => R.wy i) (fun i => R.ww i))
  pos := by
    rintro (i | (i | i))
    · exact lt_of_lt_of_le (by decide) (R.wx_min _)
    · change 0 < R.wy i
      rw [wy,ite_eq_right i.property.2]; decide
    · exact lt_of_lt_of_le (by decide) (R.ww_min _)

lemma space : Nat.card R.Slot ≤ (E.r.h0 + 3) + Nat.card (Rows E) := by
  suffices Nat.card (Subtype R.KeepY) + Nat.card (Subtype (KeepW E)) ≤
      E.r.h0 + 1 + Nat.card (Rows E) by
    rw [Nat.card_sum,Nat.card_sum,Nat.card_fin]
    omega
  have count {ι : Type} [Fintype ι] (P : ι → Prop) : Nat.card (Subtype P) =
      ∑ i, if P i then 1 else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  have room (a : ¬ R.Ice 0) (b : ¬ R.Ice 1) : 1 ≤ E.r.h0 :=
    R.room (Fin.forall_fin_two.mpr ⟨a,b⟩)
  have := R.no_ice_one
  rw [Rows,count,count,count,Fin.sum_univ_two,Fin.sum_univ_two,Fintype.sum_bool]
  simp [KeepY,KeepW,RowTag]
  grind

def tail (n : E.NorthRow) (i : Idx) : Word R.Slot :=
  if h : R.Ice i then [] else [some (R.y i ⟨.inr n,h⟩)]

def tile : Rows E → Tile R.Slot
  | ⟨true,h⟩ => ⟨R.x 0,R.tail h 0,some (R.x 1) :: R.tail h 1⟩
  | ⟨false,h⟩ => ⟨R.w 0 (.inr h),[none],[some (R.x 1),some (R.w 1 (.inr h))]⟩

def tag : Option R.Slot → Option Bool
  | some (.inl i) => if i = 0 then some true else none
  | some (.inr (.inl i)) => if i.val = 0 then some true else none
  | some (.inr (.inr i)) => if i.val = 0 then some false else none
  | none => some false

lemma tag_left (j) : ∀ a ∈ (R.tile j).left, R.tag a = some j.val := by
  rcases j with ⟨(_ | _),h⟩
  · simp [tile,Tile.left,w,tag]
  · by_cases t : R.Ice 0 <;> simp [tile,Tile.left,tail,t,x,y,tag]

lemma tag_right (j) : ∀ a ∈ (R.tile j).right, R.tag a = none := by
  rcases j with ⟨(_ | _),h⟩
  · simp [tile,x,w,tag]
  · by_cases t : R.Ice 1 <;> simp [tile,tail,t,x,y,tag]

def floor : Floor R.Slot (Rows E) where
  tile := R.tile
  once := by
    rintro ⟨(_ | _),h⟩
    · simp [tile]
    · by_cases t : R.Ice 0 <;> simp [tile,tail,t,x,y]
  unique hi hj := Subtype.ext (Option.some.inj ((R.tag_left _ _ hi).symm.trans (R.tag_left _ _ hj)))
  apart hi hj := by simpa using (R.tag_left _ _ hi).symm.trans (R.tag_right _ _ hj)

end Rotor
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

