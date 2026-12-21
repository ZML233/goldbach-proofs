import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part61
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Dance -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical







structure Move (G X : Type*) [Group G] where
  act : G → X → X
  one (x) : act 1 x = x
  mul (g h x) : act (g*h) x = act g (act h x)


structure Dance (G A : Type*) [Group G] [AddCommGroup A] where
  act : G → A →+ A
  one (x) : act 1 x = x
  mul (g h x) : act (g*h) x = act g (act h x)

variable {G H : Type*} [Group G] [Group H]
variable {X A B : Type*} [AddCommGroup A] [AddCommGroup B]

instance : CoeFun (Move G X) (fun _ ↦ G → X → X) := ⟨Move.act⟩
instance : CoeFun (Dance G A) (fun _ ↦ G → A →+ A) := ⟨Dance.act⟩

@[simp] lemma _s_Move_one (s : Move G X) (x : X) : s 1 x = x := s.one x
@[simp] lemma _s_Dance_one (s : Dance G A) (x : A) : s 1 x = x := s.one x

namespace Move

variable (s : Move G X)

def pre (f : H →* G) : Move H X where
  act h := s (f h)
  one x := by simp
  mul _ _ _ := by rw [map_mul,s.mul]

@[simp] lemma inv_act (g : G) (x : X) : s g⁻¹ (s g x) = x := by rw [← s.mul]; simp
@[simp] lemma act_inv (g : G) (x : X) : s g (s g⁻¹ x) = x := by rw [← s.mul]; simp

def perm (g : G) : Equiv.Perm X := ⟨s g,s g⁻¹,s.inv_act g,s.act_inv g⟩

@[simp] lemma perm_apply (g : G) (x : X) : s.perm g x = s g x := rfl
lemma injective (g : G) : Function.Injective (s g) := (s.perm g).injective

lemma eq (g : G) (x y : X) : s g x = y ↔ x = s g⁻¹ y :=
  (s.perm g).apply_eq_iff_eq_symm


def Free (Q : Subgroup G) (x : X) : Prop := ∀ g ∈ Q, s g x = x → g = 1

lemma Free.injective {Q : Subgroup G} {x : X} (h : s.Free Q x) :
    Function.Injective (fun g : Q ↦ s g x) := by
  intro g k e
  exact Subtype.ext (inv_mul_eq_one.mp (h _ (Q.mul_mem (Q.inv_mem g.2) k.2)
    (by rw [s.mul, ← show s g x = s k x from e, s.inv_act])))

def row (A : Type*) [AddCommGroup A] : Dance G (X → A) where
  act g := { toFun := fun f x ↦ f (s g⁻¹ x), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  one f := funext fun x ↦ by change f (s 1⁻¹ x) = _; simp
  mul g h f := funext fun x ↦ by change f (s _ x) = _; rw [mul_inv_rev,s.mul]; rfl

@[simp] lemma row_apply (g : G) (f : X → A) (x : X) : s.row A g f x = f (s g⁻¹ x) := rfl

end Move

namespace Dance

variable (r : Dance G A) (s : Dance G B)

def move : Move G A := ⟨fun g ↦ r g,r.one,r.mul⟩

@[simp] lemma inv_act (g : G) (a : A) : r g⁻¹ (r g a) = a := r.move.inv_act ..
@[simp] lemma act_inv (g : G) (a : A) : r g (r g⁻¹ a) = a := r.move.act_inv ..
lemma injective (g : G) : Function.Injective (r g) := r.move.injective _
lemma commute {g h : G} (c : Commute g h) (a : A) : r g (r h a) = r h (r g a) := by
  rw [← r.mul,← r.mul,c.eq]

def trivial (G A : Type*) [Group G] [AddCommGroup A] : Dance G A :=
  ⟨fun _ ↦ .id _,fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp] lemma trivial_apply (g : G) (a : A) : trivial G A g a = a := rfl

def pre (f : H →* G) : Dance H A :=
  ⟨fun h ↦ r (f h), (r.move.pre f).one, (r.move.pre f).mul⟩

@[simp] lemma pre_apply (f : H →* G) (h : H) : r.pre f h = r (f h) := rfl

def prod : Dance G (A × B) where
  act g := (r g).prodMap (s g)
  one _ := Prod.ext (r.one _) (s.one _)
  mul _ _ _ := Prod.ext (r.mul ..) (s.mul ..)

lemma prod_apply (g : G) (x : A × B) : r.prod s g x = (r g x.1, s g x.2) := rfl

def Stable (U : AddSubgroup A) := ∀ g, ∀ ⦃a⦄, a ∈ U → r g a ∈ U

variable {U : AddSubgroup A}

def sub (u : r.Stable U) : Dance G U where
  act g := ((r g).comp U.subtype).codRestrict _ (fun a ↦ u g a.2)
  one _ := Subtype.ext (r.one _)
  mul _ _ _ := Subtype.ext (r.mul ..)

@[simp] lemma sub_val (u : r.Stable U) (g : G) (a : U) :
    (r.sub u g a).val = r g a := rfl

def quotient (u : r.Stable U) : Dance G (A ⧸ U) where
  act g := QuotientAddGroup.map _ _ (r g) (u g)
  one x := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective U x
    exact congrArg (QuotientAddGroup.mk' U) (r.one a)
  mul g h x := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective U x
    exact congrArg (QuotientAddGroup.mk' U) (r.mul g h a)

@[simp] lemma quotient_mk (u : r.Stable U) (g : G) (a : A) :
    r.quotient u g a = ↑(r g a) := rfl

def Sync (f : A →+ B) := ∀ g a, f (r g a) = s g (f a)

lemma sync_sub (u : r.Stable U) : (r.sub u).Sync r U.subtype := fun _ _ ↦ rfl

lemma sync_quot (u : r.Stable U) :
    r.Sync (r.quotient u) (QuotientAddGroup.mk' U) := fun _ _ ↦ rfl

def fixed (Q : Subgroup G) : AddSubgroup A where
        carrier := {a | ∀ g ∈ Q, r g a = a}
        zero_mem' := fun _ _ ↦ map_zero _
  /- -/ add_mem' ha hb g h := by rw [map_add,ha g h,hb g h]
        neg_mem' ha g h := by rw [map_neg,ha g h]

lemma mem_fixed (Q : Subgroup G) (a : A) :
    a ∈ r.fixed Q ↔ ∀ g ∈ Q, r g a = a := .rfl

def delta (g : G) : A →+ A := r g - .id _
lemma delta_apply (g : G) (a : A) : r.delta g a = r g a - a := rfl

def stab (a : A) : Subgroup G where
  carrier := {g | r g a = a}
  one_mem' := r.one a
  mul_mem' {g h} (e : r g a = a) (f : r h a = a) := by
    change r (g*h) a = a; rw [r.mul,f,e]
  inv_mem' {g} (e : r g a = a) := by
    simpa [e] using r.inv_act g a

lemma fixed_powers (g : G) : r.fixed (.zpowers g) = (r.delta g).ker := by
  ext a
  rw [AddMonoidHom.mem_ker,delta_apply,sub_eq_zero]
  exact (show Subgroup.zpowers g ≤ r.stab a ↔ g ∈ r.stab a from Subgroup.zpowers_le)

variable [Finite G]
variable (Q : Subgroup G)

def sweep : A →+ A :=
  letI := Fintype.ofFinite Q
  { toFun := fun a ↦ ∑ g : Q, r g a
    map_zero' := by simp
    map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib] }

lemma sweep_apply [inst : Fintype Q] (a : A) :
    r.sweep Q a = ∑ g : Q, r g a := by
  rw [← Subsingleton.elim (Fintype.ofFinite Q) inst]
  rfl

lemma sweep_fixed (a : A) : r.sweep Q a ∈ r.fixed Q := by
  let := Fintype.ofFinite Q
  intro g h
  simp_rw [sweep_apply,map_sum,← r.mul]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨g,h⟩ : Q)) (fun k ↦ r k a)

lemma sweep_act {g : G} (h : g ∈ Q) (a : A) : r.sweep Q (r g a) = r.sweep Q a := by
  let := Fintype.ofFinite Q
  simp_rw [sweep_apply,← r.mul]
  exact Equiv.sum_comp (Equiv.mulRight (⟨g,h⟩ : Q)) (fun k ↦ r k a)

lemma sweep_card {a : A} (h : a ∈ r.fixed Q) : r.sweep Q a = Nat.card Q • a := by
  let := Fintype.ofFinite Q
  rw [sweep_apply]
  simp [fun k : Q ↦ h _ k.2,Nat.card_eq_fintype_card]

lemma delta_zero {g : G} (hg : g ∈ Q) : (r.delta g).range ≤ (r.sweep Q).ker := by
  rintro _ ⟨a,rfl⟩
  rw [AddMonoidHom.mem_ker, delta_apply, map_sub, sweep_act _ _ hg, sub_self]

lemma sweep_le : (r.sweep Q).range ≤ r.fixed Q := by rintro _ ⟨a,rfl⟩; exact r.sweep_fixed Q a

lemma product_sweep (x : A × B) :
    (r.prod s).sweep Q x = (r.sweep Q x.1,s.sweep Q x.2) := by
  let := Fintype.ofFinite Q
  simp_rw [sweep_apply]
  exact Prod.ext (map_sum (AddMonoidHom.fst A B) _ _) (map_sum (AddMonoidHom.snd A B) _ _)

end Dance

namespace Dance.Sync

variable {r : Dance G A} {s : Dance G B} {f : A →+ B}

lemma stable_ker (h : r.Sync s f) : r.Stable f.ker :=
  fun g a (e : f a = 0) ↦ show f (r g a) = 0 from by rw [h, e, map_zero]

lemma stable_range (h : r.Sync s f) : s.Stable f.range := by
  rintro g _ ⟨a,rfl⟩; exact ⟨_,h g a⟩

lemma map_fixed (h : r.Sync s f) {Q : Subgroup G} {a : A}
    (hx : a ∈ r.fixed Q) : f a ∈ s.fixed Q :=
  fun g hg ↦ by rw [← h,hx g hg]

lemma map_sweep [Finite G] (h : r.Sync s f) (Q : Subgroup G) (a : A) :
    f (r.sweep Q a) = s.sweep Q (f a) := by
  let := Fintype.ofFinite Q
  simp [sweep_apply,map_sum,h _ _]

end Dance.Sync

namespace Move

variable (s : Move G X) (Q : Subgroup G)

def orbit (x : X) : Set X := {y | ∃ g ∈ Q, s g x = y}

lemma orbit_self (x : X) : x ∈ s.orbit Q x := ⟨1,Q.one_mem,s.one x⟩

lemma orbit_eq {g : G} (h : g ∈ Q) (x : X) : s.orbit Q (s g x) = s.orbit Q x := by
  apply Set.Subset.antisymm
  · rintro y ⟨k,hk,rfl⟩; exact ⟨_,Q.mul_mem hk h,s.mul ..⟩
  · rintro y ⟨k,hk,rfl⟩; exact ⟨_,Q.mul_mem hk (Q.inv_mem h),by rw [s.mul,s.inv_act]⟩

def base (x : X) : X := (show (s.orbit Q x).Nonempty from ⟨_,s.orbit_self Q x⟩).choose

lemma base_rel (x : X) : ∃ g ∈ Q, s g x = s.base Q x :=
  (show (s.orbit Q x).Nonempty from ⟨_,s.orbit_self Q x⟩).choose_spec

lemma base_eq {g : G} (h : g ∈ Q) (x : X) : s.base Q (s g x) = s.base Q x := by
  simp only [base, s.orbit_eq Q h]

lemma row_fixed (f : X → A) :
    f ∈ (s.row A).fixed Q ↔ ∀ g ∈ Q, ∀ x, f (s g x) = f x := by
  constructor
  · exact fun h g hg x ↦ by simpa using congrFun (h g⁻¹ (Q.inv_mem hg)) x
  · exact fun h g hg ↦ funext (h _ (Q.inv_mem hg))

def slice (f : X → A) (x : X) : A := if s.base Q x = x then f x else 0

lemma sweep_slice [Finite G] (f : X → A)
    (fix : ∀ g ∈ Q, ∀ x, f (s g x) = f x)
    (free : ∀ x, f x ≠ 0 → s.Free Q x) :
    (s.row A).sweep Q (s.slice Q f) = f := by
  let := Fintype.ofFinite Q
  funext x
  rw [Dance.sweep_apply,Finset.sum_apply]
  simp only [row_apply,slice,fun g : Q ↦ s.base_eq Q (Q.inv_mem g.2),
    fun g : Q ↦ fix _ (Q.inv_mem g.2)]
  by_cases n : f x = 0
  · simp [n]
  obtain ⟨g,hg,e⟩ := s.base_rel Q x
  let k : Q := ⟨g,hg⟩
  have h : s.base Q x = s k x := e.symm
  have iff (l : Q) : s.base Q x = s l.val⁻¹ x ↔ k⁻¹ = l := by
    rw [h, inv_eq_iff_eq_inv]
    change s k x = s (l⁻¹:Q) x ↔ k = l⁻¹
    exact (Free.injective s (free x n)).eq_iff
  simp [iff]
end Move
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Stamp -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Module hiding Finite



variable (K : Type) [Field K] [NumberField K]

abbrev Deck := K ≃ₐ[ℚ] K

abbrev Rim := InfinitePlace K

abbrev Token := Additive Kˣ

abbrev Scroll := Token K × ℤ

abbrev Face := Rim K → ℤ

variable {K}

def Token.raw (x : Token K) : K := x.toMul


namespace Token
omit [NumberField K]

lemma ne (x : Token K) : x.raw ≠ 0 := x.toMul.ne_zero
@[simp] lemma zero_raw : (0 : Token K).raw = 1 := rfl
lemma add (x y : Token K) : raw (x+y) = x.raw*y.raw := rfl
lemma neg (x : Token K) : raw (-x) = x.raw⁻¹ := by simp [raw]
lemma sub (x y : Token K) : raw (x-y) = x.raw/y.raw := by simp [raw]
lemma nsmul (n : ℕ) (x : Token K) : raw (n • x) = x.raw^n := rfl

lemma ext {x y : Token K} (h : x.raw = y.raw) : x = y :=
  Additive.toMul.injective (Units.ext h)

def of (x : K) (n : x ≠ 0) : Token K := .ofMul (Units.mk0 x n)
@[simp] lemma of_raw (x : K) (n) : (of x n).raw = x := rfl
end Token

def tokens : Dance (Deck K) (Token K) where
  act g := (Units.map g.toRingEquiv.toMulEquiv.toMonoidHom).toAdditive
  one _ := Token.ext rfl
  mul _ _ _ := Token.ext rfl

@[simp] lemma tokens_raw (g : Deck K) (x : Token K) :
    Token.raw (tokens g x) = g x.raw := rfl

def scrolls := tokens.prod (Dance.trivial (Deck K) ℤ)
def rims : Move (Deck K) (Rim K) := ⟨(· • ·), one_smul _,mul_smul⟩
lemma rims_apply (g : Deck K) (w : Rim K) (x : K) :
    rims g w x = w (g⁻¹ x) := rfl
def faces := (rims (K := K)).row ℤ

lemma div_token (x : Token K) : divAdd x = divisor x.raw := rfl

abbrev stamps (K : Type) [Field K] [NumberField K] : AddSubgroup (Token K) := divAdd.ker

def mintStamp : Additive (𝓞 K)ˣ →+ Token K :=
  (Units.map (algebraMap (𝓞 K) K).toMonoidHom).toAdditive

lemma mint_stamp (x : Additive (𝓞 K)ˣ) : mintStamp x ∈ stamps K := by
  have pos (y : Additive (𝓞 K)ˣ) : 0 ≤ divAdd (mintStamp y) :=
    divisor_int y.toMul.val
  have := pos (-x)
  rw [map_neg,map_neg,neg_nonneg] at this
  exact this.antisymm (pos _)

lemma stamp_int (x : Token K) (h : x ∈ stamps K) : ∃ a : 𝓞 K, (a:K) = x.raw :=
  lat_zero.mp ((lat_iff x.ne).mpr ((show divisor x.raw = 0 from h).ge))

lemma stamp_cover (x : Token K) (h : x ∈ stamps K) :
    ∃ a, mintStamp a = x := by
  obtain ⟨a,e⟩ := stamp_int x h
  obtain ⟨b,f⟩ := stamp_int (-x) (neg_mem h)
  have eq : a * b = 1 := Subtype.ext (show (a:K)*b = 1 by rw [e,f,← Token.add]; simp)
  exact ⟨.ofMul ⟨a,b,eq,(mul_comm ..).trans eq⟩,Token.ext e⟩

def mintEquiv : Additive (𝓞 K)ˣ ≃+ stamps K :=
  AddEquiv.ofBijective (mintStamp.codRestrict _ mint_stamp)
    ⟨fun _ _ e ↦ Additive.toMul.injective (Units.ext
      (Subtype.ext (congrArg (fun x : stamps K ↦ x.val.raw) e))),
      fun x ↦ let ⟨a,e⟩ := stamp_cover x.val x.2; ⟨a,Subtype.ext e⟩⟩

lemma token_stable : tokens.Stable (stamps K) := by
  intro g x h
  obtain ⟨a,rfl⟩ := stamp_cover x h
  let b := Units.map (RingOfIntegers.mapRingHom g.toAlgHom.toRingHom).toMonoidHom a.toMul
  rw [show tokens g (mintStamp a) = mintStamp (.ofMul b) from Token.ext rfl]
  exact mint_stamp _

def slant (w : Rim K) : Token K →+ ℝ where
  toFun x := w.mult * Real.log (w x.raw)
  map_zero' := by simp
  map_add' x y := by
    rw [Token.add,map_mul, Real.log_mul, mul_add]
    · exact (w.val.pos x.ne).ne'
    · exact (w.val.pos y.ne).ne'

lemma slant_sum {x : Token K} (h : x ∈ stamps K) : ∑ w, slant w x = 0 := by
  obtain ⟨a,rfl⟩ := stamp_cover x h
  exact Units.sum_mult_mul_log a.toMul

omit [NumberField K] in
lemma slant_neg (w : Rim K) (x : Token K) :
    slant w x < 0 ↔ Real.log (w x.raw) < 0 :=
  by simpa [slant] using
    (mul_lt_mul_iff_right₀ (show 0 < (w.mult:ℝ) by exact_mod_cast (show 0 < w.mult from InfinitePlace.mult_pos))
      (b := Real.log (w x.raw)) (c := 0))

lemma flags : ∃ a : Rim K → Token K,
    (∀ w, a w ∈ stamps K) ∧ (∀ g w, tokens g (a w) = a (rims g w)) ∧
    ∀ w v, v ≠ w → slant v (a w) < 0 := by
  let := Fintype.ofFinite (Deck K)
  choose u hu using Units.dirichletUnitTheorem.exists_unit K
  let f (w : Rim K) := mintStamp (.ofMul (u w))
  refine ⟨fun w ↦ ∑ g : Deck K, tokens g (f (rims g⁻¹ w)),
    fun w ↦ sum_mem (fun _ _ ↦ token_stable _ (mint_stamp _)), ?_, ?_⟩
  · intro g w
    beta_reduce
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft g)
      (fun k ↦ tokens k (f (rims k⁻¹ (rims g w))))]
    simp [tokens.mul,rims.mul]
  · intro w v ne
    rw [map_sum]
    refine Finset.sum_neg (fun g _ ↦ (slant_neg ..).mpr ?_) Finset.univ_nonempty
    simpa [rims_apply,f] using! hu (rims g⁻¹ w) (rims g⁻¹ v)
      ((rims.injective _).ne ne)

private lemma slant_indep {a : Rim K → Token K} (ha : ∀ w, a w ∈ stamps K)
    (n : ∀ w v, v ≠ w → slant v (a w) < 0)
    (x : Face K) (hs : ∑ w, x w = 0) (he : ∑ w, x w • a w = 0) : x = 0 := by
  by_contra hx
  obtain ⟨p,hp⟩ : ∃ p, 0 < x p := by
    by_contra! h
    exact hx (funext fun p ↦ (Finset.sum_eq_zero_iff_of_nonpos (fun i _ ↦ h i)).mp hs p
      (Finset.mem_univ p))
  let s := Finset.univ.filter (fun w ↦ 0 < x w)
  have mem (w) : w ∈ s ↔ 0 < x w := by simp [s]
  have non : sᶜ.Nonempty := by
    by_contra! h
    exact (Finset.sum_pos (s := Finset.univ) (f := x)
      (fun w _ ↦ (mem w).mp (by by_contra nh; simpa [h] using Finset.mem_compl.mpr nh))
      ⟨p,Finset.mem_univ p⟩).ne' hs
  let L (w) := ∑ v ∈ s, slant v (a w)
  have pos (w) (hw : 0 < x w) : 0 < x w • L w := by
    have eq : ∑ v ∈ sᶜ, slant v (a w) < 0 :=
      Finset.sum_neg (fun v h ↦ n _ _ (ne_of_mem_of_not_mem ((mem w).mpr hw)
        (Finset.mem_compl.mp h)).symm) non
    have lp : 0 < L w := by
      unfold L
      linarith [Finset.sum_add_sum_compl s (fun v ↦ slant v (a w)), slant_sum (ha w)]
    rw [zsmul_eq_mul]; exact mul_pos (by exact_mod_cast hw) lp
  have nn (w) : 0 ≤ x w • L w := by
    by_cases hw : 0 < x w
    · exact (pos w hw).le
    have nw : w ∉ s := mt (mem w).mp hw
    rw [zsmul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast le_of_not_gt hw)
      (Finset.sum_nonpos (fun v h ↦ (n w v (ne_of_mem_of_not_mem h nw)).le))
  have : 0 < ∑ w, x w • L w :=
    Finset.sum_pos' (fun w _ ↦ nn w) ⟨p,Finset.mem_univ p,pos p hp⟩
  simp_rw [L,Finset.smul_sum,← map_zsmul] at this
  rw [Finset.sum_comm] at this
  simp only [← map_sum,he,map_zero,Finset.sum_const_zero,lt_self_iff_false] at this

abbrev Blank (K : Type) [Field K] [NumberField K] := stamps K × ℤ

def clean : Dance (Deck K) (Blank K) :=
  (tokens.sub token_stable).prod (Dance.trivial _ _)

lemma inscribe : ∃ f : Face K →+ Blank K, faces.Sync clean f ∧ Function.Injective f := by
  obtain ⟨a,ha,e,n⟩ := flags (K := K)
  let v (w : Rim K) : stamps K := ⟨a w,ha w⟩
  let f : Face K →+ Blank K :=
    { toFun := fun x ↦ (∑ w, x w • v w, ∑ w, x w)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [add_zsmul,Finset.sum_add_distrib] }
  refine ⟨f,fun g x ↦ Prod.ext ?_ ?_,(injective_iff_map_eq_zero f).mpr ?_⟩
  · change ∑ w, x (rims g⁻¹ w) • v w =
      (tokens.sub token_stable) g (∑ w, x w • v w)
    rw [map_sum]
    exact Fintype.sum_equiv (rims.perm g⁻¹) _ _ (fun w ↦ by
      rw [map_zsmul]
      congr 1
      exact Subtype.ext (by simp [v,e]))
  · exact Equiv.sum_comp (rims.perm g⁻¹) x
  · intro x h
    refine slant_indep ha n x (congrArg Prod.snd h) ?_
    have hh : ∑ w, x w • v w = 0 := congrArg Prod.fst h
    apply_fun (stamps K).subtype at hh
    simp only [map_sum,map_zero,map_zsmul] at hh
    exact hh

lemma finite_quot_rank {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ B]
    {f : A →+ B} (i : Function.Injective f)
    (h : finrank ℤ A = finrank ℤ B) : Finite (B ⧸ f.range) := by
  have z := f.toIntLinearMap.range.finrank_quotient_add_finrank
  rw [← (LinearEquiv.ofInjective f.toIntLinearMap i).finrank_eq, h] at z
  let := Submodule.Quotient.module f.toIntLinearMap.range
  exact finite_of_fg_torsion (B ⧸ f.toIntLinearMap.range)
    (finrank_eq_zero_iff_isTorsion.mp (by simpa using z))

private lemma rank_extra {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    finrank ℤ (A × ℤ) = 1 + finrank ℤ A := by
  rw [← (LinearMap.snd ℤ A ℤ).ker.finrank_quotient_add_finrank,
    ((LinearMap.snd ℤ A ℤ).quotKerEquivOfSurjective LinearMap.snd_surjective).finrank_eq,
    finrank_self, ← LinearMap.range_inl,
    ← (LinearEquiv.ofInjective _ LinearMap.inl_injective).finrank_eq]

lemma stamps_fg : Module.Finite ℤ (stamps K) :=
  Module.Finite.equiv mintEquiv.toIntLinearEquiv

lemma blank_quot {f : Face K →+ Blank K} (i : Function.Injective f) :
    Finite (Blank K ⧸ f.range) := by
  have := stamps_fg (K := K)
  apply finite_quot_rank i
  unfold Blank Face Rim
  have e : finrank ℤ (Additive (𝓞 K)ˣ) = finrank ℤ (stamps K) :=
    mintEquiv.toIntLinearEquiv.finrank_eq
  rw [rank_extra, ← e, Units.finrank_eq,
    Units.rank, finrank_fintype_fun_eq_card]
  exact (Nat.add_sub_of_le Fintype.card_pos).symm
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Flight -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North
variable {K L M : Type}
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

def V.below (w : V L) (i : K →+* L) : V K :=
  post w.p ((send (v := w) rfl).choose.comp i)

variable {p : Nat.Primes}

@[simp] lemma below_p (w : V L) (i : K →+* L) :
    (w.below i).p = w.p := post_p ..

lemma below_eq {w : V L} {a : Emb L} (h : post p a = w)
    (i : K →+* L) : w.below i = post p (a.comp i) := by
  obtain rfl : p = w.p := by rw [← h,post_p]
  obtain ⟨g,rfl⟩ := ((post_spec w.p).fiber ..).mp
    ((send (v := w) rfl).choose_spec.trans h.symm)
  rw [Emb.smul_comp, post_loc]; rfl

lemma below_post (p : Nat.Primes) (a : Emb L) (i : K →+* L) :
    (post p a).below i = post p (a.comp i) := below_eq rfl _

lemma below_surj (i : K →+* L) (v : V K) : ∃ w : V L, w.below i = v := by
  obtain ⟨a,e⟩ := send (v := v) rfl
  obtain ⟨b,rfl⟩ := a.extend i
  exact ⟨_,(below_post v.p b i).trans e⟩

lemma every_post {R : V K → Prop} (h : ∀ p a, R (post p a)) (v) : R v := by
  obtain ⟨a,e⟩ := send (v := v) rfl
  exact e ▸ h _ a

lemma below_comp (i : K →+* L) (j : L →+* M) :
    ∀ w : V M, w.below (j.comp i) = (w.below j).below i :=
  every_post fun _ _ ↦ by rw [below_post,below_post,below_post]; rfl

lemma below_id : ∀ v : V K, v.below (RingHom.id K) = v :=
  every_post fun _ _ ↦ by rw [below_post]; rfl

lemma Glassy.div_below (h : Glassy L p) (i : K →+* L) (x)
    (w : V L) (hw : w.p = p) : divisor (i x) w = divisor x (w.below i) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a,rfl⟩ := send hw
  have hx' := (map_ne_zero i).mpr hx
  have e := ((post_spec p).norm_pow a _ hx')
  rw [h.e _ hw] at e
  have e' := ((post_spec p).norm_pow (a.comp i) _ hx)
  rw [(h.below i).e _ (post_p ..)] at e'
  rw [below_post]
  exact neg_injective ((zpow_right_strictMono₀
    (Nat.one_lt_cast.mpr p.prop.one_lt)).injective (e.symm.trans e'))

def hoist (i : K →+* L) : D K →+ D L where
  toFun J := Finsupp.ofSupportFinite (fun w ↦ J (w.below i))
    ((overP L (J.support.image V.p)).finite_toSet.subset fun w hw ↦
      mem_over.mpr (Finset.mem_image.mpr ⟨_,Finsupp.mem_support_iff.mpr hw,below_p w i⟩))
  map_zero' := Finsupp.ext fun _ ↦ rfl
  map_add' _ _ := Finsupp.ext fun _ ↦ rfl

lemma hoist_apply (i : K →+* L) (J) (w) : hoist i J w = J (w.below i) := rfl

lemma hoist_inj (i : K →+* L) : Function.Injective (hoist i) :=
  fun _ _ h ↦ Finsupp.ext fun v ↦ by
    obtain ⟨w,rfl⟩ := below_surj i v
    exact DFunLike.congr_fun h w

lemma hoist_id (J : D K) : hoist (RingHom.id K) J = J :=
  Finsupp.ext fun _ ↦ by rw [hoist_apply,below_id]

lemma hoist_comp (i : K →+* L) (j : L →+* M) (J) :
    hoist (j.comp i) J = hoist j (hoist i J) :=
  Finsupp.ext fun _ ↦ by rw [hoist_apply,below_comp]; rfl

abbrev Track (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) : Type :=
  awayGroup (overP K S)

variable {S : Finset Nat.Primes}

lemma hoist_away (i : K →+* L) (J) :
    Away (overP L S) (hoist i J) ↔ Away (overP K S) J := by
  constructor
  · intro h v hv
    obtain ⟨w,rfl⟩ := below_surj i v
    exact h w (by simpa using hv)
  · exact fun h w hw ↦ h _ (by simpa using hw)

abbrev lay (S : Finset Nat.Primes) : D K →+ Track K S :=
  toAway (overP K S)

lemma lay_val (S : Finset Nat.Primes) (J : D K) :
    (lay S J).val = cut (overP K S) J := rfl

lemma Away.lay {J : D K} (h : Away (overP K S) J) : (lay S J).val = J := h.cut_eq

@[simp] lemma lay_self (J : Track K S) : lay S J.val = J :=
  Subtype.ext (Away.lay J.prop)

def fly (i : K →+* L) : Track K S →+ Track L S :=
  ((hoist i).comp (awayGroup (overP K S)).subtype).codRestrict _
    (fun J ↦ (hoist_away i _).mpr J.prop)

lemma fly_val (i : K →+* L) (J : Track K S) :
    (fly i J).val = hoist i J.val := rfl

lemma fly_inj (i : K →+* L) : Function.Injective (fly (S := S) i) :=
  fun _ _ e ↦ Subtype.ext (hoist_inj i (congrArg Subtype.val e))

lemma fly_id (J : Track K S) : fly (RingHom.id K) J = J := Subtype.ext (hoist_id _)

lemma fly_comp (i : K →+* L) (j : L →+* M) (J : Track K S) :
    fly (j.comp i) J = fly j (fly i J) := Subtype.ext (hoist_comp ..)

lemma fly_lay (S : Finset Nat.Primes) (i : K →+* L) (J : D K) :
    fly i (lay S J) = lay S (hoist i J) :=
  Subtype.ext (Finsupp.ext fun w ↦ by simp [fly_val, lay_val, hoist_apply, cut_apply])

lemma ClearSky.fly_div (h : ClearSky L S) (i : K →+* L) (x) :
    fly i (lay S (divisor x)) = lay S (divisor (i x)) := by
  rw [fly_lay]
  refine Subtype.ext (Finsupp.ext fun w ↦ ?_)
  by_cases m : w.p ∈ S
  · simp [lay_val,cut_apply,m]
  · simp [lay_val,cut_apply,m,hoist_apply,(h _ m).div_below i x w rfl]

abbrev asHom (g : Deck K) : K →+* K := g.toAlgHom.toRingHom

def rig : Move (Deck K) (Emb K) where
  act g a := a.comp (asHom g⁻¹)
  one _ := Emb.ext fun _ ↦ rfl
  mul g h a := by rw [mul_inv_rev]; rfl

lemma rig_apply (g : Deck K) (a : Emb K) (x : K) : rig g a x = a (g⁻¹ x) := rfl

lemma rig_inv (g : Deck K) (a : Emb K) : rig g⁻¹ a = a.comp (asHom g) :=
  congrArg (fun h ↦ a.comp (asHom h)) (inv_inv g)

lemma rig_smul (g : Deck K) (τ : GQ) (a : Emb K) :
    rig g (τ • a) = τ • rig g a := rfl

lemma rig_inj (a : Emb K) : Function.Injective (fun g ↦ rig g a) :=
  fun _ _ e ↦ inv_injective (AlgEquiv.ext fun x ↦ a.injective (DFunLike.congr_fun e x))

def ports : Move (Deck K) (V K) where
  act g v := v.below (asHom g⁻¹)
  one := below_id
  mul g h v := by rw [← below_comp,mul_inv_rev]; rfl

lemma ports_post (g : Deck K) (p : Nat.Primes) (a : Emb K) :
    ports g (post p a) = post p (rig g a) :=
  below_post ..

@[simp] lemma ports_p (g : Deck K) (v : V K) : (ports g v).p = v.p := below_p ..

lemma ports_inv (g : Deck K) (v : V K) :
    ports g⁻¹ v = v.below (asHom g) :=
  congrArg (fun h ↦ v.below (asHom h)) (inv_inv g)

def tracks : Dance (Deck K) (Track K S) where
  act g := fly (asHom g)
  one := fly_id
  mul g h := fly_comp (asHom h) (asHom g)

lemma tracks_fly (g : Deck K) : tracks (S := S) g = fly (asHom g) := rfl

lemma tracks_apply (g : Deck K) (J : Track K S) (v : V K) :
    (tracks g J).val v = J.val (ports g⁻¹ v) := by rw [ports_inv]; rfl

lemma tracks_atom (g : Deck K) (S : Finset Nat.Primes) (v : V K) :
    tracks g (lay S v.atom) = lay S (ports g v).atom :=
  Subtype.ext (Finsupp.ext fun w ↦ by
    simp [tracks_apply,lay_val,cut_apply,V.atom_apply,ports.eq g v w])

lemma ports_e (g : Deck K) : ∀ v, (ports g v).e = v.e :=
  every_post fun p a ↦ by
    rw [ports_post, ← (post_spec p).inertia_count, ← (post_spec p).inertia_count]
    symm
    apply Set.BijOn.ncard_eq (f := rig g)
    exact ⟨by rintro _ ⟨τ,hτ,rfl⟩; exact ⟨τ,hτ,rfl⟩, (rig.injective _).injOn, by
      rintro _ ⟨τ,hτ,rfl⟩; exact ⟨_,⟨τ,hτ,rfl⟩,rfl⟩⟩

lemma ports_div (g : Deck K) (x : K) :
    ∀ v, divisor (g x) v = divisor x (ports g⁻¹ v) :=
  every_post fun p a ↦ by
    by_cases hx : x = 0
    · simp [hx]
    have e₁ := (post_spec p).norm_pow a _ ((map_ne_zero g).mpr hx)
    have e₂ := (post_spec p).norm_pow (rig g⁻¹ a) _ hx
    rw [← ports_post,ports_e,rig_inv] at e₂
    exact neg_injective ((zpow_right_strictMono₀
      (Nat.one_lt_cast.mpr p.prop.one_lt)).injective (e₁.symm.trans e₂))

lemma tracks_div (S : Finset Nat.Primes) (g : Deck K) (x) :
    tracks g (lay S (divisor x)) = lay S (divisor (g x)) :=
  Subtype.ext (Finsupp.ext fun v ↦ by
    simp [tracks_apply,lay_val,cut_apply,ports_div])

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Cover -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {i : K →+* L} {Q : Subgroup (Deck L)} {S : Finset Nat.Primes}


structure Cover (i : K →+* L) (Q : Subgroup (Deck L)) : Prop where
  fix : ∀ g ∈ Q, ∀ x, g (i x) = i x
  trans {a b : Emb L} : a.comp i = b.comp i → ∃ g ∈ Q, rig g a = b

namespace Cover

variable (h : Cover i Q)
include h

omit [NumberField K] in
lemma rig_comp {g} (hg : g ∈ Q) (a : Emb L) : (rig g a).comp i = a.comp i :=
  Emb.ext fun x ↦ by rw [Emb.comp_apply,rig_apply,h.fix _ (Q.inv_mem hg)]; rfl

lemma ports_below {g} (hg : g ∈ Q) :
    ∀ w, (ports g w).below i = w.below i :=
  every_post fun _ _ ↦ by rw [ports_post,below_post,below_post,h.rig_comp hg]

lemma fiber_card (a : Emb K) : Set.ncard {b : Emb L | b.comp i = a} = Nat.card Q := by
  obtain ⟨a,rfl⟩ := a.extend i
  change _ = Nat.card (Q : Set (Deck L))
  rw [Nat.card_coe_set_eq]
  symm
  apply Set.BijOn.ncard_eq (f := fun g ↦ rig g a)
  exact ⟨fun _ hg ↦ h.rig_comp hg a,(rig_inj a).injOn, fun _ e ↦ h.trans (Eq.symm e)⟩

lemma ports_trans {w w' : V L} (e : w.below i = w'.below i) :
    ∃ g ∈ Q, ports g w = w' := by
  obtain ⟨p,hw⟩ : ∃ p, w.p = p := ⟨_,rfl⟩
  have hw' : w'.p = p := by simpa [hw] using congrArg V.p e.symm
  obtain ⟨a,rfl⟩ := send hw
  obtain ⟨b,rfl⟩ := send hw'
  rw [below_post,below_post,(post_spec p).fiber] at e
  obtain ⟨τ,e⟩ := e
  rw [← Emb.smul_comp] at e
  obtain ⟨g,hg,rfl⟩ := h.trans e
  exact ⟨g,hg, by rw [ports_post,rig_smul,post_loc]⟩

lemma fly_fixed (J : Track K S) : fly i J ∈ tracks.fixed Q :=
  fun g hg ↦ Subtype.ext (Finsupp.ext fun w ↦ by
    simp [tracks_apply,fly_val,hoist_apply,h.ports_below (Q.inv_mem hg)])

lemma descend (I : Track L S) (hI : I ∈ tracks.fixed Q) :
    ∃ J, fly i J = I := by
  choose s E using below_surj i
  let J : D K := Finsupp.ofSupportFinite (fun v ↦ I.val (s v))
    ((I.val.support.image (fun w ↦ w.below i)).finite_toSet.subset fun v hv ↦
      Finset.mem_image.mpr ⟨_,Finsupp.mem_support_iff.mpr hv,E v⟩)
  have e : hoist i J = I.val := Finsupp.ext fun w ↦ by
    obtain ⟨g,hg,eg⟩ := h.ports_trans (E (w.below i))
    change I.val (s (w.below i)) = _
    rw [(ports.eq ..).mp eg,← tracks_apply,hI g hg]
  exact ⟨⟨J,(hoist_away i _).mp (e.symm ▸ I.prop)⟩,Subtype.ext e⟩

end Cover

lemma ports_f (g : Deck K) : ∀ v, (ports g v).f = v.f :=
  every_post fun p a ↦ by
    apply mul_left_cancel₀ (post p a).e_pos.ne'
    nth_rw 1 [← ports_e g]
    rw [← (post_spec p).count _ (by simp),← (post_spec p).count _ (post_p ..)]
    symm
    apply Set.BijOn.ncard_eq (f := rig g)
    refine ⟨fun b e ↦ ?_, (rig.injective g).injOn, fun b e ↦ ?_⟩
    · exact (ports_post ..).symm.trans (congrArg (ports g) e)
    · refine ⟨rig g⁻¹ b,?_,rig.act_inv ..⟩
      exact (ports_post ..).symm.trans ((ports.eq ..).mp (Eq.symm e)).symm

def Split (i : K →+* L) (v : V K) : Prop :=
  ∃ w : V L, w.below i = v ∧ w.f = v.f

variable {p : Nat.Primes}

lemma Glassy.f_dvd (g : Glassy L p) (i : K →+* L) (w : V L) (hp : w.p = p) :
    (w.below i).f ∣ w.f := by
  obtain ⟨a,rfl⟩ := send hp
  rw [below_post, ← (g.below i).period, ← Emb.smul_comp, g.fixes]

lemma Glassy.zperiod (g : Glassy K p) (a : Emb K) (n : ℤ) :
    fr p ^ n • a = a ↔ ((post p a).f : ℤ) ∣ n := by
  cases n with
  | ofNat n =>
    change _ ^ (n : ℤ) • a = _ ↔ _ ∣ (n : ℤ)
    rw [zpow_natCast,g.period,Int.natCast_dvd_natCast]
  | negSucc n =>
    rw [show Int.negSucc n = -(n.succ : ℤ) from rfl, dvd_neg,zpow_neg,zpow_natCast,inv_smul_eq_iff,eq_comm,g.period,
      Int.natCast_dvd_natCast]

namespace Cover

variable (h : Cover i Q)
include h

lemma above_split (w : V L) :
    Split i (w.below i) ↔ w.f = (w.below i).f := by
  refine ⟨?_,fun e ↦ ⟨w,rfl,e⟩⟩
  rintro ⟨v,e,f⟩
  obtain ⟨g,_,rfl⟩ := h.ports_trans e
  exact (ports_f ..).trans f

lemma split_post (g : Glassy L p) (a : Emb L) :
    Split i (post p (a.comp i)) ↔
      fr p ^ (post p (a.comp i)).f • a = a := by
  rw [← below_post,h.above_split,g.period]
  exact ⟨fun e ↦ dvd_of_eq e,fun d ↦ Nat.dvd_antisymm d (g.f_dvd _ _ (post_p ..))⟩

lemma free (g : Glassy L p) (w : V L) (hp : w.p = p)
    (s : Split i (w.below i)) : ports.Free Q w := by
  obtain ⟨a,rfl⟩ := send hp
  intro τ ht ft
  apply rig_inj a
  beta_reduce
  rw [rig.one]
  obtain ⟨z,e⟩ := (g.fiber ..).mp (ft.symm.trans (ports_post ..))
  rw [← e,g.zperiod,(h.above_split _).mp s,below_post, ← (g.below i).zperiod,
    ← Emb.smul_comp, e, h.rig_comp ht]

lemma hoist_split [Fintype Q] (g : Glassy L p) (w : V L) (hp : w.p = p)
    (s : Split i (w.below i)) :
    hoist i (w.below i).atom = ∑ τ : Q, (ports τ.val w).atom := by
  ext v
  rw [hoist_apply,V.atom_apply,Finsupp.finsetSum_apply]
  split
  next e =>
    obtain ⟨τ,ht,rfl⟩ := h.ports_trans e
    rw [Finset.sum_eq_single (⟨τ,ht⟩ : Q), V.atom_apply,ite_eq_left rfl]
    · intro σ _ ne
      rw [V.atom_apply,ite_eq_right]
      exact fun e ↦ ne ((h.free g w hp s).injective ports e)
    · simp
  next e =>
    symm
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [V.atom_apply,ite_eq_right]
    rintro rfl
    exact e (h.ports_below τ.prop w).symm

lemma fly_split (S : Finset Nat.Primes) (g : Glassy L p)
    (w : V L) (hp : w.p = p) (s : Split i (w.below i)) :
    fly i (lay S (w.below i).atom) = tracks.sweep Q (lay S w.atom) := by
  let := Fintype.ofFinite Q
  rw [fly_lay,h.hoist_split g w hp s,map_sum,Dance.sweep_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ (tracks_atom ..).symm

end Cover

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Nest -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter Topology
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def Emb.air : Emb K ≃ Arch K :=
  Equiv.ofBijective (fun a ↦ arch.comp a.hom) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ e ↦ Emb.ext fun x ↦ arch.injective (DFunLike.congr_fun e x),
    Emb.card K |>.trans ((Fintype.card_congr (RingHom.equivRatAlgHom K ℂ)).trans
      (AlgHom.card ..)).symm⟩)

lemma Emb.air_apply (a : Emb K) (x : K) : a.air x = arch (a x) := rfl

lemma Emb.air_conj (a : Emb K) : (conjInf • a).air = ComplexEmbedding.conjugate a.air :=
  RingHom.ext fun _ ↦ arch_conjInf _

lemma dark : IsTotallyComplex K ↔ ∀ a : Emb K, conjInf • a ≠ a := by
  constructor
  · intro h a e
    exact IsTotallyComplex.complexEmbedding_not_isReal a.air (a.air_conj.symm.trans (congrArg Emb.air e))
  · intro h
    constructor
    intro w
    obtain ⟨a,e⟩ := Emb.air.surjective w.embedding
    rw [← w.mk_embedding,← e,InfinitePlace.isComplex_mk_iff]
    exact fun e ↦ Emb.air.injective.ne (h a) (a.air_conj.trans e)

namespace Emb

def den (a : Emb K) : Subgroup GQ := MulAction.stabilizer _ a

lemma den_open (a : Emb K) : IsOpen (a.den : Set GQ) :=
  isOpen_iff_mem_nhds.mpr fun g hg ↦ (a.eventually_smul g).mono fun _ e ↦ e.trans hg

lemma foreign (a : Emb K) (y : QB) :
    (∀ g ∈ a.den, g y = y) ↔ ∃ x, a x = y := by
  have eq : (alg a).fieldRange.fixingSubgroup = a.den := by
    ext g
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h ↦ Emb.ext fun x ↦ h _ ⟨x,rfl⟩,fun h _ hy ↦ by
      obtain ⟨x,rfl⟩ := hy; exact DFunLike.congr_fun h x⟩
  rw [← eq]
  change _ ↔ y ∈ (alg a).fieldRange
  simpa only [InfiniteGalois.fixedField_fixingSubgroup] using
    (IntermediateField.mem_fixedField_iff (alg a).fieldRange.fixingSubgroup y).symm

lemma pull {a : Emb K} {b : Emb L} (h : b.den ≤ a.den) :
    ∃ i : K →+* L, b.comp i = a := by
  choose f e using fun x ↦ (b.foreign (a x)).mp fun g hg ↦ DFunLike.congr_fun (h hg) x
  exact ⟨{
    toFun := f
    map_zero' := b.injective (by simp [e])
    map_one' := b.injective (by simp [e])
    map_add' _ _ := b.injective (by simp [e])
    map_mul' _ _ := b.injective (by simp [e])
  }, Emb.ext e⟩

theorem nest (H : Subgroup GQ) (h : IsOpen (H : Set GQ)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a : Emb K), a.den = H := by
  let F := IntermediateField.fixedField H
  have e : F.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen h⟩
  have openF : IsOpen (F.fixingSubgroup : Set GQ) := by rw [e]; exact h
  have := (InfiniteGalois.isOpen_iff_finite F).mp openF
  let := NumberField.of_module_finite ℚ F
  let a : Emb F := F.val.toRingHom
  refine ⟨F, inferInstance, inferInstance, a, Eq.trans ?_ e⟩
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx ↦ DFunLike.congr_fun h ⟨x,hx⟩,fun h ↦ Emb.ext fun x ↦ h x.val x.prop⟩

def Sends (a : Emb K) (g : GQ) (t : Deck K) : Prop :=
  rig t⁻¹ a = g • a

namespace Sends
variable {a : Emb K} {g h : GQ} {t u : Deck K}

lemma iff : a.Sends g t ↔ ∀ x, a (t x) = g (a x) := by
  rw [Sends,rig_inv]
  exact ⟨fun e ↦ DFunLike.congr_fun e,fun e ↦ Emb.ext e⟩

lemma apply (s : a.Sends g t) : ∀ x, a (t x) = g (a x) := iff.mp s

lemma mul (s : a.Sends g t) (s' : a.Sends h u) : a.Sends (g*h) (t*u) :=
  iff.mpr fun x ↦ (s.apply _).trans (congrArg g (s'.apply x))

lemma one : a.Sends 1 1 := iff.mpr (fun _ ↦ rfl)

lemma inv (s : a.Sends g t) : a.Sends g⁻¹ t⁻¹ :=
  iff.mpr fun x ↦ g.injective (by rw [← s.apply]; simp)

lemma pow (s : a.Sends g t) (n : ℕ) : a.Sends (g^n) (t^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul s

lemma unique (s : a.Sends g t) (u' : a.Sends g u) : t = u :=
  inv_injective (rig_inj a (s.trans u'.symm))

lemma ker (s : a.Sends g t) : t = 1 ↔ g ∈ a.den :=
  ⟨fun e ↦ by rw [e,Sends,inv_one,rig.one] at s; exact s.symm,
   fun e ↦ s.unique (by rw [Sends,inv_one,rig.one]; exact Eq.symm e)⟩
end Sends

omit [NumberField K] in
lemma den_smul (a : Emb K) (h g : GQ) :
    g ∈ (h • a).den ↔ h⁻¹*g*h ∈ a.den := by
  change g • h • a = h • a ↔ _ • a = a
  rw [mul_smul,mul_smul,inv_smul_eq_iff]

lemma sends_exists (a : Emb K) (g : GQ)
    (h : ∀ z ∈ a.den, g⁻¹*z*g ∈ a.den) : ∃ t, a.Sends g t := by
  obtain ⟨i,e⟩ := pull (show a.den ≤ (g • a).den from fun z m ↦ (den_smul ..).mpr (h z m))
  let j := RingHom.equivRatAlgHom K K i
  exact ⟨AlgEquiv.ofBijective j ⟨j.injective,(LinearMap.injective_iff_surjective).mp
    (show Function.Injective j.toLinearMap from j.injective)⟩, Sends.iff.mpr
    (DFunLike.congr_fun e)⟩

lemma sent (a : Emb K) (t : Deck K) : ∃ g, a.Sends g t :=
  let ⟨g,e⟩ := a.trans (rig t⁻¹ a); ⟨g,e.symm⟩

lemma sender (a : Emb K) {G : Type*} [Group G] (f : G →* GQ)
    (h : ∀ g, ∃ t, a.Sends (f g) t) :
    ∃ π : G →* Deck K, ∀ g, a.Sends (f g) (π g) := by
  choose π e using h
  exact ⟨{
    toFun := π
    map_one' := (e 1).unique (by rw [map_one]; exact Sends.one)
    map_mul' x y := (e _).unique (by rw [map_mul]; exact (e x).mul (e y))
  }, e⟩

omit [NumberField K] in
lemma cover_iff (b : Emb L) (i : K →+* L) (Q : Subgroup (Deck L)) :
    Cover i Q ↔
      ∀ g : GQ, g ∈ (b.comp i).den ↔ ∃ t ∈ Q, b.Sends g t := by
  constructor
  · intro h g
    change (g • b).comp i = _ ↔ _
    constructor
    · intro e
      obtain ⟨t,ht,s⟩ := h.trans e.symm
      exact ⟨t⁻¹,Q.inv_mem ht,by rw [Sends,inv_inv,s]⟩
    · rintro ⟨t,ht,s⟩
      rw [← show _ = g • b from s]
      exact h.rig_comp (Q.inv_mem ht) b
  · intro h
    constructor
    · intro t ht x
      obtain ⟨g,s⟩ := b.sent t
      have m := (h g).mpr ⟨t,ht,s⟩
      exact b.injective ((s.apply _).trans (DFunLike.congr_fun m x))
    · intro c d e
      obtain ⟨u,rfl⟩ := b.trans c
      obtain ⟨v,rfl⟩ := b.trans d
      rw [smul_comp,smul_comp] at e
      have m : (u⁻¹*v) • b.comp i = b.comp i := by rw [mul_smul,← e,inv_smul_smul]
      obtain ⟨t,ht,s⟩ := (h _).mp m
      have e : rig t⁻¹ b = _ := s
      exact ⟨t⁻¹,Q.inv_mem ht,by rw [rig_smul,e,mul_smul,smul_inv_smul]⟩

lemma cover (a : Emb K) (b : Emb L) (le : b.den ≤ a.den)
    (π : a.den →* Deck L) (s : ∀ g, b.Sends g.val (π g)) :
    ∃ i : K →+* L, b.comp i = a ∧ Cover i π.range := by
  obtain ⟨i,rfl⟩ := pull le
  refine ⟨i,rfl,(b.cover_iff ..).mpr fun g ↦
    ⟨fun m ↦ ⟨_,⟨_,rfl⟩,s ⟨g,m⟩⟩, ?_⟩⟩
  rintro ⟨_,⟨h,rfl⟩,z⟩
  have e := le (((s h).inv.mul z).ker.mp (inv_mul_cancel _))
  simpa using (b.comp i).den.mul_mem h.prop e

lemma dark_iff (a : Emb K) :
    IsTotallyComplex K ↔ ∀ h : GQ, h⁻¹*conjInf*h ∉ a.den := by
  rw [dark]
  simp_rw [← den_smul]
  exact ⟨fun e h ↦ e (h • a), fun e b ↦ by obtain ⟨h,rfl⟩ := a.trans b; exact e h⟩

lemma glass_iff (a : Emb K) (p) :
    Glassy K p ↔ ∀ g ∈ inertia p, ∀ h : GQ, h⁻¹*loc p g*h ∈ a.den := by
  simp_rw [← den_smul]
  exact ⟨fun e g hg h ↦ e g hg (h • a), fun e g hg b ↦ by
    obtain ⟨h,rfl⟩ := a.trans b; exact e g hg h⟩

lemma surround (U : Set GQ) (h : U ∈ 𝓝 1) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a : Emb K),
      (a.den : Set GQ) ⊆ U ∧ a.den.Normal := by
  obtain ⟨W,sub,o,id⟩ := mem_nhds_iff.mp h
  obtain ⟨H,s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o id
  obtain ⟨K,f,n,a,e⟩ := nest H.toSubgroup H.isOpen'
  exact ⟨K,f,n,a,by rw [e]; exact s.trans sub, by rw [e]; infer_instance⟩

end Emb

lemma eventual_inertia (U : Set GQ) (h : U ∈ 𝓝 1) :
    ∀ᶠ p in cofinite, ∀ g ∈ inertia p, ∀ z : GQ, z⁻¹*loc p g*z ∈ U := by
  obtain ⟨K,f,n,a,s,-⟩ := Emb.surround U h
  exact (glassy K).mono fun p e g hg z ↦ s ((a.glass_iff p).mp e g hg z)

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.PNT -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.PNT

open Filter Real


def logp (p : Nat.Primes) : ℝ := log p.val


def W (x : ℝ) : ℝ := ∑' p : Nat.Primes, if logp p ≤ x then logp p else 0


def Basic : Prop := (fun x => W x - exp x) =o[atTop] exp


def Effective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |W x - exp x| ≤ C * exp (x / 2) * (1 + x) ^ 2

theorem logp_pos (p : Nat.Primes) : 0 < logp p := by
  exact log_pos (by exact_mod_cast p.property.one_lt)

theorem finite_logp_le (x : ℝ) : {p : Nat.Primes | logp p ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  apply Set.Finite.of_injOn _ Subtype.val_injective.injOn (Set.finite_Iio n)
  intro p (hp : logp p ≤ x)
  change p.val < n
  change log (p.val : ℝ) ≤ x at hp
  rw [log_le_iff_le_exp (by exact_mod_cast p.property.pos)] at hp
  exact_mod_cast hp.trans_lt hn


def primesLE (x : ℝ) : Finset Nat.Primes := (finite_logp_le x).toFinset

@[simp] theorem mem_primesLE {x : ℝ} {p : Nat.Primes} : p ∈ primesLE x ↔ logp p ≤ x :=
  Set.Finite.mem_toFinset _

theorem W_eq_sum (x : ℝ) : W x = ∑ p ∈ primesLE x, logp p := by
  rw [W, tsum_eq_sum (s := primesLE x)]
  · exact Finset.sum_congr rfl fun p hp => ite_eq_left (mem_primesLE.mp hp)
  · exact fun p hp => ite_eq_right (mt mem_primesLE.mpr hp)


def primesOC (x y : ℝ) : Finset Nat.Primes := primesLE y \ primesLE x

@[simp] theorem mem_primesOC {x y : ℝ} {p : Nat.Primes} :
    p ∈ primesOC x y ↔ x < logp p ∧ logp p ≤ y := by
  simp [primesOC, and_comm]

theorem sum_primesOC {x y : ℝ} (h : x ≤ y) :
    ∑ p ∈ primesOC x y, logp p = W y - W x := by
  rw [primesOC, Finset.sum_sdiff_eq_sub]
  · rw [W_eq_sum, W_eq_sum]
  · exact fun p hp => mem_primesLE.mpr ((mem_primesLE.mp hp).trans h)

theorem W_mono : Monotone W := by
  intro x y h
  rw [← sub_nonneg, ← sum_primesOC h]
  exact Finset.sum_nonneg fun p _ => (logp_pos p).le

theorem W_nonneg (x : ℝ) : 0 ≤ W x := by
  rw [W_eq_sum]
  exact Finset.sum_nonneg fun p _ => (logp_pos p).le

open scoped Topology

theorem Basic.tendsto_W (h : Basic) :
    Tendsto (fun t => W t / exp t) atTop (𝓝 1) := by
  unfold Basic at h
  simpa only [sub_div, div_self (exp_pos _).ne', sub_add_cancel, zero_add] using
    h.tendsto_div_nhds_zero.add_const 1

theorem Basic.tendsto_add_W (h : Basic) (x : ℝ) :
    Tendsto (fun t => W (t + x) / exp t) atTop (𝓝 (exp x)) := by
  rw [← one_mul (exp x)]
  refine Tendsto.congr' ?_
    ((h.tendsto_W.comp (tendsto_atTop_add_const_right _ x tendsto_id)).mul_const _)
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp, id, exp_add]
  field_simp

theorem Basic.tendsto_add_sum (h : Basic) {x y : ℝ} (hxy : x ≤ y) :
    Tendsto (fun t => (∑ p ∈ primesOC (t + x) (t + y), logp p) / exp t) atTop (𝓝 (exp y - exp x)) := by
  simp_rw [fun t : ℝ => sum_primesOC (add_le_add_right hxy t), sub_div]
  exact (h.tendsto_add_W y).sub (h.tendsto_add_W x)

theorem Basic.prime (h : Basic) {x y : ℝ} (hxy : x < y) :
    ∀ᶠ t in atTop, ∃ p : Nat.Primes, t + x < logp p ∧ logp p < t + y := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_between hxy
  filter_upwards [(h.tendsto_add_sum hz₁.le).eventually
    (lt_mem_nhds (sub_pos.mpr (exp_lt_exp.mpr hz₁)))] with t ht
  obtain ⟨p, hp⟩ : (primesOC (t + x) (t + z)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp [hn] at ht
  rw [mem_primesOC] at hp
  exact ⟨p, hp.1, hp.2.trans_lt (add_lt_add_right hz₂ _)⟩

end OAI.NumberTheory.RankCircuits.PNT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.DirSeries -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DirSeries


open PNT Set Filter
open scoped Topology

abbrev PP := Nat.Primes × ℕ+

namespace PP

variable (q : PP)

abbrev p := q.1
abbrev k := q.2.val
lemma k_pos : 0 < q.k := q.2.property

def y : ℝ := q.k * logp q.p

lemma y_pos : 0 < q.y :=
  mul_pos (by exact_mod_cast q.k_pos) (logp_pos q.p)

end PP


def Abs (c : PP → ℂ) (σ : ℝ) : Prop :=
  Summable fun q ↦ ‖c q‖ * Real.exp (-σ * q.y)

variable {c : PP → ℂ} {σ τ : ℝ}

lemma summable_prime (h : 1 < σ) :
    Summable fun p : Nat.Primes ↦ Real.exp (-σ * logp p) := by
  refine ((Real.summable_one_div_nat_rpow.mpr h).comp_injective
    (Subtype.val_injective (p := Nat.Prime))).congr fun p ↦ ?_
  dsimp
  rw [one_div, Real.rpow_def_of_pos (by exact_mod_cast p.property.pos), ← Real.exp_neg]
  congr 1
  grind [logp]

lemma summable_geo {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun n : ℕ+ ↦ Real.exp (-a * (n.val - b)) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  refine ((h.mul_right (Real.exp (a*b))).comp_injective
    (show Function.Injective (fun n : ℕ+ ↦ n.val) from Subtype.val_injective)).congr fun n ↦ ?_
  dsimp
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  linarith

lemma abs_of_power_bound (b : ℝ) (hs : 0 < σ) (hb : 1 < σ * b) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, c q ≠ 0 → b ≤ q.k ∧ ‖c q‖ ≤ C) : Abs c σ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (((summable_prime hb).mul_of_nonneg
    (summable_geo (mul_pos hs hl) b)
    (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)).mul_left C).of_nonneg_of_le
      (fun q ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun q ↦ ?_
  rw [← Real.exp_add]
  by_cases h : c q = 0
  · rw [h, norm_zero, zero_mul]
    positivity
  obtain ⟨hk,hc'⟩ := hc q h
  refine mul_le_mul hc' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC
  have hlp : Real.log 2 ≤ logp q.p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast q.p.property.two_le)
  unfold PP.y
  nlinarith [mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hk)) (sub_nonneg.mpr hlp)]

lemma abs_of_bound (h : 1 < σ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, ‖c q‖ ≤ C) : Abs c σ :=
  abs_of_power_bound 1 (lt_trans zero_lt_one h) (by rwa [mul_one]) C hC
    (fun q _ ↦ ⟨by exact_mod_cast q.k_pos, hc q⟩)

lemma summable_pp (h : 1 < σ) :
    Summable (fun q : PP ↦ Real.exp (-σ * q.y)) := by
  simpa only [Abs, norm_one, one_mul] using
    abs_of_bound (c := fun _ ↦ 1) h 1 zero_le_one (by simp)

lemma finite_y_le (x : ℝ) : {q : PP | q.y ≤ x}.Finite := by
  have hf := (summable_pp (σ := 2) (by norm_num)).tendsto_cofinite_zero
  refine (mem_cofinite.mp (hf.eventually (gt_mem_nhds (Real.exp_pos (-2*x))))).subset ?_
  intro q (hq : q.y ≤ x)
  change ¬ Real.exp (-2 * q.y) < Real.exp (-2 * x)
  rw [Real.exp_lt_exp]
  linarith

def through (x : ℝ) : Finset PP := (finite_y_le x).toFinset

@[simp] lemma mem_through {x : ℝ} {q : PP} : q ∈ through x ↔ q.y ≤ x :=
  Set.Finite.mem_toFinset _

lemma Abs.mono (h : Abs c σ) (hle : σ ≤ τ) : Abs c τ :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact (@Classical.byContradiction (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg τ) q.y) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg σ) q.y)) fun h ↦ let _d0 : Real → Real → Real := @Cash.Proof.node Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d1 : Cash.Proof.Q → Real → Real := @Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d2 : Real → Real := _d1 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)); let _d3 : Real → Nat → Real → Real := @Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d4 : Real → Real := _d3 q.y (nat_lit 1); let _d5 : Real := @Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d6 : Real := _d3 τ (nat_lit 1) _d5; let _d7 : Real := _d4 _d6; let _d8 : Real := _d2 _d7; let _d9 : Real → Real := _d1 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)); let _d10 : Real → Real := _d3 σ (nat_lit 1); let _d11 : Real := _d4 _d5; let _d12 : Real := _d10 _d11; let _d13 : Real := _d9 _d12; let _d14 : Real := _d0 _d8 _d13; let _d15 : Real := _d9 _d7; let _d16 : Real := _d2 _d12; let _d17 : Real := _d0 _d15 _d16; let _d18 : Real := @Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d19 : Real := _d2 _d6; let _d20 : Real := _d10 _d5; let _d21 : Real := _d9 _d20; let _d22 : Real := _d0 _d19 _d21; let _d23 : Real := _d2 _d11; have _d24 : ∀ (k : Cash.Proof.Kind) (x y r : Real), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))))))))) y x) r → @Cash.Proof.cmp Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) k x y → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) k r := @Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d25 : ∀ (x y p q r : Real), @Eq Real x p → @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))))))))) y) q → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) p q r → @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))))))))) x y) r := @Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d26 : ∀ (x : Real), @Eq Real x (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) x (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := @Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d27 : @Eq Real τ (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := _d26 τ; have _d28 : ∀ (x p q : Real), @Eq Real x p → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) p q (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) → @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))))))))) x) q := @Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d29 : ∀ (m : Real) (a b : Cash.Proof.Q), @Eq Bool (Cash.Proof.okAdd a b (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) true → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) a m) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) b m) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) := @Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d30 : @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))))))))) σ) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) σ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := _d28 σ (_d2 _d20) _d21 (_d26 σ) (_d29 _d20 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)); have _d31 : ∀ (x y : Real), @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) x y (@Cash.Proof.node Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) x y) := @Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d32 : ∀ (x y r : Real), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))))))))) y x) r → @Cash.Proof.cmp Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) Cash.Proof.Kind.gt x y → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) Cash.Proof.Kind.gt r := _d24 Cash.Proof.Kind.gt; have _d33 : @Eq Real q.y (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := _d26 q.y; have _d34 : @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) := @Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d18; have _d35 : ∀ (m n r : Real) (a b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) m n r → @Eq Bool (Cash.Proof.okMul a b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) a m) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) b n) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) c r) := @Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d36 : ∀ (a b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) → @Eq Bool (Cash.Proof.okMul a b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) a (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) b (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) c (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))))) := _d35 _d6 _d11 _d7; have _d37 : @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := @Cash.Proof.preR Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y _d6 _d5 _d6 (nat_lit 1) (@Cash.Proof.epsR Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d6); have _d38 : @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) σ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) σ (nat_lit 1) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))))) := _d35 _d20 _d11 _d12 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.preL Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) σ _d5 _d11 _d11 (nat_lit 1) (@Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d11)) (@Eq.refl Bool true); have _d39 : ∀ (x y p q r : Real), @Eq Real x p → @Eq Real y q → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) p q r → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))))))) x y) r := @Cash.Proof.normMul Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); @Cash.Proof.hfalse Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.hadd Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) Cash.Proof.Kind.ge Cash.Proof.Kind.gt _d14 _d17 _d18 (@Cash.Proof.hmul Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) Cash.Proof.Kind.ge Cash.Proof.Kind.gt _d22 _d23 _d14 (_d24 Cash.Proof.Kind.ge σ τ _d22 (_d25 τ σ _d19 _d21 _d22 _d27 _d30 (_d31 _d19 _d21)) hle) (_d32 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) q.y _d23 (_d25 q.y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) _d23 _d18 _d23 _d33 (_d28 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) _d18 _d18 (@Cash.Proof.normZero Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) _d34) (@Cash.Proof.azr Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d23)) (PP.y_pos q)) (@Cash.Proof.mulL Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d19 _d21 _d23 _d8 _d13 _d14 (_d36 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _d37 (@Eq.refl Bool true)) _d38 (_d31 _d8 _d13))) (_d32 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg σ) q.y) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg τ) q.y) _d17 (_d25 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg τ) q.y) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg σ) q.y) _d15 _d16 _d17 (_d39 (@Neg.neg Real Real.instNeg τ) q.y (_d9 _d6) _d23 _d15 (_d28 τ _d19 (_d9 _d6) _d27 (_d29 _d6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) _d33 (_d36 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _d37 (@Eq.refl Bool true))) (_d28 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg σ) q.y) _d13 _d16 (_d39 (@Neg.neg Real Real.instNeg σ) q.y _d21 _d23 _d13 _d30 _d33 _d38) (_d29 _d12 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true))) (_d31 _d15 _d16)) (@Cash.Proof.negLE Real Real.linearOrder (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg τ) q.y) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg σ) q.y) h)) (@Cash.Proof.both Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d8 _d13 _d15 _d16 _d18 _d18 _d18 (_d29 _d7 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (_d29 _d12 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) _d34))))) (norm_nonneg _))
    h

def diff (c : PP → ℂ) (q : PP) : ℂ := c q * q.y

lemma Abs.diff (h : Abs c σ) (hlt : σ < τ) : Abs (diff c) τ := by
  refine (Summable.mul_left (τ-σ)⁻¹ h).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q ↦ ?_)
  rw [DirSeries.diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.y_pos.le]
  have he := Real.exp_add ((τ-σ) * q.y) (-τ * q.y)
  rw [show (τ-σ)*q.y + -τ*q.y = -σ*q.y by linarith] at he
  rw [he]
  rw [le_inv_mul_iff₀ (sub_pos.mpr hlt)]
  have h1 : (τ - σ) * q.y ≤ Real.exp ((τ - σ) * q.y) := by linarith [Real.add_one_le_exp ((τ - σ) * q.y)]
  have h2 : 0 ≤ ‖c q‖ * Real.exp (-τ * q.y) := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

def term (c : PP → ℂ) (s : ℂ) (q : PP) := c q * Complex.exp (-s * q.y)

def total (c : PP → ℂ) (s : ℂ) := ∑' q, term c s q

variable {s : ℂ}

lemma norm_term (q : PP) : ‖term c s q‖ = ‖c q‖ * Real.exp (-s.re * q.y) := by
  simp [term, Complex.norm_exp]

lemma Abs.sum (h : Abs c s.re) : Summable (term c s) :=
  .of_norm (by simp_rw [norm_term]; exact h)

lemma Abs.hasSum (h : Abs c s.re) : HasSum (term c s) (total c s) :=
  h.sum.hasSum

lemma half_open (x : ℝ) : IsOpen {s : ℂ | x < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

lemma half_conn (x : ℝ) : IsPreconnected {s : ℂ | x < s.re} :=
  (convex_halfSpace_gt Complex.reLm.isLinear x).isPreconnected

lemma Abs.hasDerivAt (h : Abs c σ) (hs : σ < s.re) :
    HasDerivAt (total c) (-total (DirSeries.diff c) s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [total, ← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun q s ↦ term c s q)
    (g' := fun q s ↦ -term (DirSeries.diff c) s q)
    (h.diff hτ) (half_open τ) (half_conn τ) ?_ ?_ hτ' (h.mono hs.le).sum hτ'
  · intro q z _
    unfold term DirSeries.diff
    refine (((hasDerivAt_id' z).neg.mul_const (q.y : ℂ)).cexp.const_mul (c q)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  · intro q z (hz : τ < z.re)
    rw [norm_neg, norm_term]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact (@Classical.byContradiction (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg z.re) q.y) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg τ) q.y)) fun h ↦ let _d0 : Real → Real → Real := @Cash.Proof.node Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d1 : Cash.Proof.Q → Real → Real := @Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d2 : Real → Real := _d1 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)); let _d3 : Real → Nat → Real → Real := @Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d4 : Real → Real := _d3 q.y (nat_lit 1); let _d5 : Real := @Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d6 : Real := _d3 z.re (nat_lit 1) _d5; let _d7 : Real := _d4 _d6; let _d8 : Real := _d2 _d7; let _d9 : Real → Real := _d1 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)); let _d10 : Real → Real := _d3 τ (nat_lit 1); let _d11 : Real := _d4 _d5; let _d12 : Real := _d10 _d11; let _d13 : Real := _d9 _d12; let _d14 : Real := _d0 _d8 _d13; let _d15 : Real := _d9 _d7; let _d16 : Real := _d2 _d12; let _d17 : Real := _d0 _d15 _d16; let _d18 : Real := @Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d19 : Real := _d2 _d6; let _d20 : Real := _d10 _d5; let _d21 : Real := _d9 _d20; let _d22 : Real := _d0 _d19 _d21; let _d23 : Real := _d2 _d11; have _d24 : ∀ (x y r : Real), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))))))))) y x) r → @Cash.Proof.cmp Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) Cash.Proof.Kind.gt x y → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) Cash.Proof.Kind.gt r := @Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) Cash.Proof.Kind.gt; have _d25 : ∀ (x y p q r : Real), @Eq Real x p → @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))))))))) y) q → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) p q r → @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))))))))) x y) r := @Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d26 : ∀ (x : Real), @Eq Real x (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) x (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := @Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d27 : @Eq Real z.re (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) z.re (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := _d26 z.re; have _d28 : ∀ (x p q : Real), @Eq Real x p → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) p q (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) → @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))))))))) x) q := @Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d29 : ∀ (m : Real) (a b : Cash.Proof.Q), @Eq Bool (Cash.Proof.okAdd a b (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) true → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) a m) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) b m) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) := @Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d30 : @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))))))))) τ) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := _d28 τ (_d2 _d20) _d21 (_d26 τ) (_d29 _d20 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)); have _d31 : ∀ (x y : Real), @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) x y (@Cash.Proof.node Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) x y) := @Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d32 : @Eq Real q.y (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := _d26 q.y; have _d33 : @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) := @Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d18; have _d34 : ∀ (m n r : Real) (a b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) m n r → @Eq Bool (Cash.Proof.okMul a b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) a m) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) b n) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) c r) := @Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); have _d35 : ∀ (a b c : Cash.Proof.Q), @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) z.re (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) z.re (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) → @Eq Bool (Cash.Proof.okMul a b c) true → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) a (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) z.re (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) b (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) c (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) z.re (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))))) := _d34 _d6 _d11 _d7; have _d36 : @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) z.re (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) z.re (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) := @Cash.Proof.preR Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y _d6 _d5 _d6 (nat_lit 1) (@Cash.Proof.epsR Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d6); have _d37 : @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ (nat_lit 1) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) q.y (nat_lit 1) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing))))) := _d34 _d20 _d11 _d12 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.preL Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) τ _d5 _d11 _d11 (nat_lit 1) (@Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d11)) (@Eq.refl Bool true); have _d38 : ∀ (x y p q r : Real), @Eq Real x p → @Eq Real y q → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) p q r → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)))))))) x y) r := @Cash.Proof.normMul Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing); let _d39 : Real := _d9 _d6; @Cash.Proof.hfalse Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@Cash.Proof.hadd Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) Cash.Proof.Kind.gt Cash.Proof.Kind.gt _d14 _d17 _d18 (@Cash.Proof.hmul Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) Cash.Proof.Kind.gt Cash.Proof.Kind.gt _d22 _d23 _d14 (_d24 τ z.re _d22 (_d25 z.re τ _d19 _d21 _d22 _d27 _d30 (_d31 _d19 _d21)) hz) (_d24 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) q.y _d23 (_d25 q.y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) _d23 _d18 _d23 _d32 (_d28 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) _d18 _d18 (@Cash.Proof.normZero Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing)) _d33) (@Cash.Proof.azr Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d23)) (PP.y_pos q)) (@Cash.Proof.mulL Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d19 _d21 _d23 _d8 _d13 _d14 (_d35 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _d36 (@Eq.refl Bool true)) _d37 (_d31 _d8 _d13))) (_d24 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg τ) q.y) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg z.re) q.y) _d17 (_d25 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg z.re) q.y) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg τ) q.y) _d15 _d16 _d17 (_d38 (@Neg.neg Real Real.instNeg z.re) q.y _d39 _d23 _d15 (_d28 z.re _d19 _d39 _d27 (_d29 _d6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) _d32 (_d35 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _d36 (@Eq.refl Bool true))) (_d28 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg τ) q.y) _d13 _d16 (_d38 (@Neg.neg Real Real.instNeg τ) q.y _d21 _d23 _d13 _d30 _d32 _d37) (_d29 _d12 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true))) (_d31 _d15 _d16)) (@Cash.Proof.negLE Real Real.linearOrder (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg z.re) q.y) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg τ) q.y) h)) (@Cash.Proof.both Real (@Cash.Proof.Setup.mk Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) _d8 _d13 _d15 _d16 _d18 _d18 _d18 (_d29 _d7 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (_d29 _d12 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) _d33))))) (norm_nonneg _)

end OAI.NumberTheory.RankCircuits.DirSeries
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Echo -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open DirSeries Filter
open scoped Topology ComplexConjugate

def ppn (q : PP) : ℕ := q.p.val ^ q.k

lemma ppn_pos (q : PP) : 0 < ppn q := pow_pos q.p.prop.pos _
lemma ppn_one (q : PP) : 1 < ppn q := one_lt_pow₀ q.p.prop.one_lt q.k_pos.ne'

lemma ppn_log (q : PP) : Real.log (ppn q) = q.y := by
  rw [ppn,Nat.cast_pow,Real.log_pow]; rfl

def wt (s : ℂ) (n : ℕ) := Complex.exp (-s * Real.log n)

lemma wt_ne (s : ℂ) (n : ℕ) : wt s n ≠ 0 := Complex.exp_ne_zero _
@[simp] lemma wt_one (s : ℂ) : wt s 1 = 1 := by simp [wt]

lemma wt_mul (s : ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    wt s (m*n) = wt s m * wt s n := by
  rw [wt,wt,wt,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Complex.ofReal_add,mul_add,Complex.exp_add]

lemma wt_pow (s : ℂ) (m n : ℕ) : wt s (m^n) = wt s m ^ n := by
  rw [wt,wt,Nat.cast_pow,Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_left_comm,Complex.exp_nat_mul]

lemma norm_wt (s : ℂ) (n : ℕ) : ‖wt s n‖ = Real.exp (-s.re * Real.log n) := by
  rw [wt,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

lemma norm_wt_lt {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 1 < n) : ‖wt s n‖ < 1 := by
  rw [norm_wt,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by simpa) (Real.log_pos (by exact_mod_cast hn))

def boundedEcho : Submodule ℂ (PP → ℂ) where
        carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖f q‖ ≤ C}
        zero_mem' := ⟨0,le_rfl,by simp⟩
  /- -/ add_mem' := by
          rintro f g ⟨C,h,hf⟩ ⟨D,j,hg⟩
          exact ⟨_,add_nonneg h j,fun q ↦ (norm_add_le ..).trans (add_le_add (hf q) (hg q))⟩
        smul_mem' := by
          rintro c f ⟨C,h,hf⟩
          exact ⟨_,mul_nonneg (norm_nonneg c) h,fun q ↦ by
            rw [Pi.smul_apply,norm_smul]; gcongr; exact hf _⟩

def Echo := ↥boundedEcho

instance : AddCommGroup Echo := inferInstanceAs (AddCommGroup ↥boundedEcho)
instance : Module ℂ Echo := inferInstanceAs (Module ℂ ↥boundedEcho)
instance : FunLike Echo PP ℂ where
  coe E := E.1
  coe_injective _ _ := Subtype.ext

namespace Echo

variable (E F : Echo)

lemma ext {E F : Echo} (h : ∀ q, E q = F q) : E = F := DFunLike.ext _ _ h

lemma bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖E q‖ ≤ C := E.2

def eval (q : PP) : Echo →ₗ[ℂ] ℂ where
  toFun E := E q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma zero_apply (q : PP) : (0 : Echo) q = 0 := rfl
@[simp] lemma add_apply (q : PP) : (E+F) q = E q + F q := rfl
@[simp] lemma neg_apply (q : PP) : (-E) q = -E q := rfl
@[simp] lemma sub_apply (q : PP) : (E-F) q = E q - F q := rfl
@[simp] lemma smul_apply (c : ℂ) (q : PP) : (c • E) q = c * E q := rfl
@[simp] lemma nsmul_apply (n : ℕ) (q : PP) : (n • E) q = n • E q := rfl
@[simp] lemma sum_apply {ι : Type*} (t : Finset ι) (f : ι → Echo) (q : PP) :
    (∑ i ∈ t, f i) q = ∑ i ∈ t, f i q := map_sum (eval q) f t

def bar : Echo := ⟨fun q ↦ conj (E q), by
  obtain ⟨C,h,b⟩ := E.bound
  exact ⟨_,h,fun q ↦ by simpa using b q⟩⟩

@[simp] lemma bar_apply (q : PP) : E.bar q = conj (E q) := rfl
@[simp] lemma bar_bar : E.bar.bar = E := by apply Echo.ext; intro _; simp


def logWt (q : PP) := E q / q.k

def L (s : ℂ) := Complex.exp (total E.logWt s)
def slope (s : ℂ) := total (diff E.logWt) s

lemma L_ne (s : ℂ) : E.L s ≠ 0 := Complex.exp_ne_zero _

variable {σ : ℝ} {s : ℂ}

lemma log_abs (h : 1 < σ) : Abs E.logWt σ := by
  obtain ⟨_,hC,b⟩ := E.bound
  apply abs_of_bound h _ hC
  intro q
  rw [logWt,norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast q.k_pos)).trans (b q)

lemma slope_abs (h : 1 < σ) : Abs (diff E.logWt) σ :=
  let ⟨_,l,r⟩ := exists_between h
  (E.log_abs l).diff r

lemma diff_logWt (q : PP) : diff E.logWt q = E q * PNT.logp q.p := by
  rw [diff,logWt,PP.y,Complex.ofReal_mul,Complex.ofReal_natCast, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast q.k_pos.ne')]

lemma slope_hasSum (h : 1 < s.re) :
    HasSum (fun q ↦ E q * (PNT.logp q.p * wt s (ppn q))) (E.slope s) := by
  refine (E.slope_abs h).hasSum.congr_fun (fun q ↦ ?_)
  rw [term,diff_logWt,wt,ppn_log,mul_assoc]

lemma hasDerivAt (h : 1 < s.re) : HasDerivAt E.L (E.L s * -E.slope s) s :=
  let ⟨_,l,r⟩ := exists_between h
  ((E.log_abs l).hasDerivAt r).cexp

lemma L_add (h : 1 < s.re) : (E+F).L s = E.L s * F.L s := by
  rw [L,L,L,← Complex.exp_add]
  congr 1
  refine ((E+F).log_abs h).hasSum.unique
    (((E.log_abs h).hasSum.add (F.log_abs h).hasSum).congr_fun (fun q ↦ ?_))
  simp [term,logWt,add_div,add_mul]

@[simp] lemma L_zero (s : ℂ) : (0 : Echo).L s = 1 := by simp [L,total,term,logWt]

lemma L_neg (h : 1 < s.re) : (-E).L s = (E.L s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← L_add _ _ h,neg_add_cancel,L_zero])

lemma L_sub (h : 1 < s.re) : (E-F).L s = E.L s / F.L s := by
  rw [sub_eq_add_neg,L_add _ _ h,L_neg _ h,div_eq_mul_inv]

lemma L_sum {ι : Type*} (t : Finset ι) (f : ι → Echo) (h : 1 < s.re) :
    (∑ i ∈ t, f i).L s = ∏ i ∈ t, (f i).L s := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi,L_add _ _ h,ih,Finset.prod_insert hi]

lemma L_bar (s : ℂ) : E.bar.L s = conj (E.L (conj s)) := by
  rw [L,L,← Complex.exp_conj,total,total,tsum_congr (g := fun q ↦
    conj (term E.logWt (conj s) q)) _,← RCLike.conj_tsum]
  intro q
  simp [term,logWt,← Complex.exp_conj]

lemma L_lower (h : 1 < σ) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, σ ≤ s.re → c ≤ ‖E.L s‖ := by
  let B q := ‖E.logWt q‖ * Real.exp (-σ * q.y)
  refine ⟨_,Real.exp_pos (-(∑' q, B q)), fun s hs ↦ ?_⟩
  rw [L,Complex.norm_exp,Real.exp_le_exp]
  apply le_trans _ ((abs_le.mp (Complex.abs_re_le_norm _)).1)
  rw [neg_le_neg_iff,total]
  apply (norm_tsum_le_tsum_norm (E.log_abs (h.trans_le hs)).sum.norm).trans
  apply (E.log_abs (h.trans_le hs)).sum.norm.tsum_le_tsum _ (E.log_abs h)
  intro q
  rw [norm_term]
  gcongr
  exact q.y_pos.le

end Echo


structure MultWt where
  hom : ℕ →* ℂ
  bound : ∀ n, ‖hom n‖ ≤ 1

namespace MultWt

instance : FunLike MultWt ℕ ℂ where
  coe χ := χ.hom
  coe_injective := by rintro ⟨χ,_⟩ ⟨ψ,_⟩ h; cases DFunLike.coe_injective h; rfl

instance : MonoidHomClass MultWt ℕ ℂ where
  map_one χ := map_one χ.hom
  map_mul χ := map_mul χ.hom

def skip (p : Nat.Primes) : MultWt where
  hom :=
    { toFun := fun n ↦ if p.val ∣ n then 0 else 1
      map_one' := ite_eq_right p.prop.not_dvd_one
      map_mul' := by
        intro x y
        by_cases h : p.val ∣ x <;> simp [p.prop.dvd_mul,h] }
  bound n := by change ‖if p.val ∣ n then (0 : ℂ) else 1‖ ≤ _; split <;> simp

lemma skip_eq (p : Nat.Primes) (n : ℕ) :
    skip p n = if p.val ∣ n then 0 else 1 := rfl

lemma skip_ppn (p : Nat.Primes) (q : PP) :
    skip p (ppn q) = if q.p = p then 0 else 1 := by
  have e : p.val ∣ ppn q ↔ q.p = p := by
    constructor
    · intro h
      exact (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.p.prop).mp
        (p.prop.dvd_of_dvd_pow h))).symm
    · rintro rfl; exact dvd_pow_self _ q.k_pos.ne'
  simp only [skip_eq,e]

end MultWt

lemma MultWt.le_one (χ : MultWt) (n : ℕ) : ‖χ n‖ ≤ 1 := χ.bound n

def Echo.twist (χ : MultWt) : Echo →+ Echo where
  toFun E := ⟨fun q ↦ χ (ppn q) * E q, by
    obtain ⟨C,h,b⟩ := E.bound
    exact ⟨_,h,fun q ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.le_one _)).trans (b _)⟩⟩
  map_zero' := Echo.ext (fun _ ↦ mul_zero _)
  map_add' _ _ := Echo.ext (fun _ ↦ mul_add ..)

lemma Echo.twist_apply (χ : MultWt) (E : Echo) (q : PP) :
    twist χ E q = χ (ppn q) * E q := rfl
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.EchoCoeff -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical



open DirSeries Filter
open scoped Topology ComplexConjugate

namespace Echo

abbrev Word := Σ n : ℕ, Fin n → PP

private lemma tensor {𝕜 : Type} [RCLike 𝕜] [FiniteDimensional ℝ 𝕜] {f : PP → 𝕜} {z : 𝕜}
    (h : HasSum f z) (n : ℕ) : HasSum (fun w : Fin n → PP ↦ ∏ i, f (w i)) (z^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← (Fin.consEquiv (fun _ ↦ PP)).hasSum_iff]
    apply (h.mul ih (h.summable.norm.mul_norm ih.summable.norm).of_norm).congr_fun
    rintro ⟨x,w⟩
    simp [Fin.prod_univ_succ]

private lemma expansion {f : PP → ℂ} {z : ℂ} (h : HasSum f z) :
    HasSum (fun w : Word ↦ (∏ i, f (w.2 i)) / w.1.factorial) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine HasSum.sigma_of_hasSum (NormedSpace.expSeries_div_hasSum_exp z) ?_ ?_
  · intro n
    exact (tensor h n).div_const (n.factorial : ℂ)
  apply Summable.of_norm
  simp only [norm_div,norm_prod,Complex.norm_natCast]
  let h' := fun n ↦ (tensor h.summable.norm.hasSum n).div_const (n.factorial : ℝ)
  exact (summable_sigma_of_nonneg (fun w ↦ by positivity)).mpr
    ⟨fun n ↦ (h' n).summable, (NormedSpace.expSeries_div_hasSum_exp _).summable.congr
      (fun n ↦ (h' n).tsum_eq.symm)⟩

end Echo

lemma sum_fiber {α β : Type*} {f : α → ℂ} {w : β → ℂ} {z : ℂ} (p : α → β)
    (h : HasSum (fun a ↦ f a * w (p a)) z) :
    HasSum (fun b ↦ (∑' a : {a // p a = b}, f a.val) * w b) z := by
  have hh := (Equiv.sigmaFiberEquiv p).hasSum_iff.mpr h
  refine hh.sigma (fun b ↦ ?_)
  have hb := hh.summable.sigma_factor b
  rw [← tsum_mul_right]
  let g (a : {a // p a = b}) := f a.val * w (p a.val)
  have : ∑' a : {a // p a = b}, f a.val * w b = ∑' a, g a :=
    tsum_congr fun a ↦ by unfold g; rw [a.prop]
  rw [this]
  exact hb.hasSum

lemma wt_prod {ι : Type*} (s : ℂ) (t : Finset ι) (n : ι → ℕ) (pos : ∀ i, 0 < n i) :
    wt s (∏ i ∈ t, n i) = ∏ i ∈ t, wt s (n i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, wt_mul _ (pos _) (Finset.prod_pos (fun i _ ↦ pos i)),
      Finset.prod_insert hi, ih]

namespace Echo

variable (E : Echo)

def wordN (w : Word) := ∏ i, ppn (w.2 i)

def wordWt (w : Word) := (∏ i, E.logWt (w.2 i)) / w.1.factorial

def coeff (n : ℕ) := ∑' w : {w // wordN w = n}, E.wordWt w

lemma hasSum {s : ℂ} (h : 1 < s.re) :
    HasSum (fun n ↦ E.coeff n * wt s n) (E.L s) := by
  apply sum_fiber (f := E.wordWt) wordN
  refine (expansion (E.log_abs h).hasSum).congr_fun fun w ↦ ?_
  rw [wordWt,wordN,wt_prod _ _ _ (fun _ ↦ ppn_pos _), div_mul_eq_mul_div,
    ← Finset.prod_mul_distrib]
  simp_rw [term,wt,ppn_log]

@[simp] lemma coeff_zero : E.coeff 0 = 0 := by
  have : IsEmpty {w // wordN w = 0} :=
    ⟨fun w ↦ (show 0 < wordN w.val from Finset.prod_pos (fun _ _ ↦ ppn_pos _)).ne' w.prop⟩
  simp [coeff]

lemma twist_coeff (χ : MultWt) (n : ℕ) :
    (twist χ E).coeff n = χ n * E.coeff n := by
  rw [coeff,coeff,← tsum_mul_left]
  apply tsum_congr
  rintro ⟨w,rfl⟩
  change (twist χ E).wordWt w = χ (wordN w) * E.wordWt w
  rw [wordWt,wordN,wordWt,map_prod,← mul_div_assoc,← Finset.prod_mul_distrib]
  simp [logWt,twist_apply,mul_div_assoc]

open scoped ComplexOrder in
lemma coeff_nn (h : ∀ q, 0 ≤ E q) (n : ℕ) : 0 ≤ E.coeff n :=
  tsum_nonneg (fun _ ↦ div_nonneg
    (Finset.prod_nonneg (fun _ _ ↦ div_nonneg (h _) (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _))

@[simp] lemma coeff_one : E.coeff 1 = 1 := by
  let w : {w // wordN w = 1} := ⟨⟨0,finZeroElim⟩,by simp [wordN]⟩
  rw [coeff,tsum_eq_single w]
  · simp [w,wordWt]
  rintro ⟨⟨n,f⟩,h⟩ ne
  exfalso
  cases n with
  | zero =>
    refine ne (Subtype.ext ?_)
    exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)
  | succ n =>
    rw [wordN] at h
    change ∏ i, ppn (f i) = 1 at h
    rw [Fin.prod_univ_succ] at h
    exact (ppn_one _).ne' (mul_eq_one.mp h).1

end Echo

lemma wt_cpow (s : ℂ) {n : ℕ} (h : n ≠ 0) : wt s n = (n : ℂ)^(-s) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr h), wt, mul_comm,
    Complex.ofReal_log (by positivity),Complex.ofReal_natCast]

lemma lSeries_of_hasSum {f : ℕ → ℂ} (hf : f 0 = 0) {s z : ℂ}
    (h : HasSum (fun n ↦ f n * wt s n) z) : LSeriesHasSum f s z :=
  h.congr_fun fun n ↦ by
    rw [LSeries.term_def₀ hf]
    by_cases h : n = 0
    · simp [h,hf]
    rw [wt_cpow s h]

lemma Echo.lSeries (E : Echo) {s : ℂ} (h : 1 < s.re) : LSeriesHasSum E.coeff s (E.L s) :=
  lSeries_of_hasSum E.coeff_zero (E.hasSum h)

lemma Echo.coeff_eq (E : Echo) {f : ℕ → ℂ} (hf : f 0 = 0)
    (h : ∀ s : ℂ, 1 < s.re → HasSum (fun n ↦ f n * wt s n) (E.L s))
    (n : ℕ) : E.coeff n = f n := by
  by_cases hn : n = 0
  · simp [hn,hf]
  have l := fun s hs ↦ lSeries_of_hasSum hf (h s hs)
  apply LSeries.eq_of_LSeries_eventually_eq
    ((E.lSeries (s := 2) (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _))
    ((l 2 (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) _ hn
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact (E.lSeries hx).LSeries_eq.trans (l x hx).LSeries_eq.symm

def pushCoeff (d : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if d ∣ n then f (n/d) else 0

lemma push_mul {d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) (n : ℕ) :
    pushCoeff d f (d*n) = f n := by simp [pushCoeff, Nat.mul_div_cancel_left n hd]

lemma hasSum_push {d : ℕ} (hd : 0 < d) {f : ℕ → ℂ} (hf : f 0 = 0) {s z : ℂ}
    (h : HasSum (fun n ↦ f n * wt s n) z) :
    HasSum (fun n ↦ pushCoeff d f n * wt s n) (z * wt s d) := by
  have inj : Function.Injective (d * ·) := fun _ _ ↦ Nat.eq_of_mul_eq_mul_left hd
  rw [← inj.hasSum_iff]
  · refine (h.mul_right _).congr_fun fun n ↦ ?_
    rw [Function.comp_apply,push_mul hd]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [hf]
    rw [wt_mul s hd hn,mul_comm (wt s d), ← mul_assoc]
  intro n hn
  have : ¬ d ∣ n := fun ⟨m,e⟩ ↦ hn ⟨_,e.symm⟩
  simp [pushCoeff,this]

lemma Echo.coeff_fade (E : Echo) (p : Nat.Primes)
    (h : ∀ q : PP, q.p = p → E q = 0) {n : ℕ} (d : p.val ∣ n) :
    E.coeff n = 0 := by
  have eq : twist (MultWt.skip p) E = E := ext fun q ↦ by
    rw [twist_apply,MultWt.skip_ppn]
    split <;> simp [*]
  rw [← eq,twist_coeff,MultWt.skip_eq,ite_eq_left d,zero_mul]
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Leaf -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical



open DirSeries Filter
open scoped Topology ComplexConjugate

structure Leaf where
  p : Nat.Primes
  f : ℕ
  pos : 0 < f
  u : ℂ
  bound : ‖u‖ ≤ 1

namespace Leaf

variable (a : Leaf)

def n : ℕ := a.p.val ^ a.f
lemma n_one : 1 < a.n := one_lt_pow₀ a.p.prop.one_lt a.pos.ne'
lemma n_pos : 0 < a.n := lt_trans zero_lt_one a.n_one

def wtAt (q : PP) :=
  if q.p = a.p ∧ a.f ∣ q.k then a.f * a.u ^ (q.k / a.f) else 0

lemma wtAt_bound (q : PP) : ‖a.wtAt q‖ ≤ a.f := by
  unfold wtAt
  split
  · rw [norm_mul,Complex.norm_natCast,norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) a.bound)
  · simp

def echo : Echo := ⟨a.wtAt,_,Nat.cast_nonneg _,a.wtAt_bound⟩

lemma echo_apply (q : PP) : a.echo q =
    if q.p = a.p ∧ a.f ∣ q.k then a.f * a.u ^ (q.k / a.f) else 0 := rfl

lemma echo_zero (h : a.u = 0) : a.echo = 0 := by
  apply Echo.ext
  intro q
  rw [echo_apply,h,Echo.zero_apply]
  split
  · rw [zero_pow (Nat.div_pos (Nat.le_of_dvd q.k_pos ‹_ ∧ _›.2) a.pos).ne',mul_zero]
  rfl

def pol (s : ℂ) := 1 - a.u * wt s a.n

lemma psmall {s : ℂ} (h : 0 < s.re) : ‖a.u * wt s a.n‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) a.bound)
    (norm_wt_lt h a.n_one)

lemma pol_ne {s : ℂ} (h : 0 < s.re) : a.pol s ≠ 0 :=
  sub_ne_zero.mpr fun e ↦ (psmall a h).ne (by rw [← e, norm_one])

lemma diff_pol : Differentiable ℂ a.pol := by unfold pol wt; fun_prop

lemma hasSum {s : ℂ} (h : 0 < s.re) :
    HasSum (term a.echo.logWt s) (-Complex.log (a.pol s)) := by
  let i (j : ℕ) : PP := (a.p,⟨a.f * (j+1),mul_pos a.pos (Nat.succ_pos _)⟩)
  have inj : Function.Injective i := by
    intro j k h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left a.pos (congrArg PP.k h))
  rw [← inj.hasSum_iff]
  · have hs : HasSum (fun j : ℕ ↦ (a.u * wt s a.n)^(j+1) / ((j+1 : ℕ) : ℂ))
        (-Complex.log (a.pol s)) := by
      simpa [pol] using (hasSum_nat_add_iff' 1).mpr
        (Complex.hasSum_taylorSeries_neg_log (a.psmall h))
    apply hs.congr_fun
    intro j
    rw [Function.comp_apply,term,Echo.logWt,echo_apply,
      ite_eq_left (show (i j).p = a.p ∧ a.f ∣ (i j).k from ⟨rfl,dvd_mul_right ..⟩),
      ← ppn_log,← wt]
    have e : ppn (i j) = a.n ^ (j+1) := pow_mul ..
    rw [e, wt_pow, mul_pow, show (i j).k = a.f * (j+1) from rfl,
      Nat.mul_div_cancel_left _ a.pos,Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr a.pos.ne'), div_mul_eq_mul_div]
  · intro q hq
    rw [term,Echo.logWt,echo_apply,ite_eq_right,zero_div,zero_mul]
    rintro ⟨hp,j,e⟩
    cases j with
    | zero => rw [mul_zero] at e; exact q.k_pos.ne' e
    | succ j => exact hq ⟨j,Prod.ext hp.symm (Subtype.ext e.symm)⟩

lemma L_eq {s : ℂ} (h : 0 < s.re) : a.echo.L s = (a.pol s)⁻¹ := by
  rw [Echo.L,total,(a.hasSum h).tsum_eq, Complex.exp_neg,Complex.exp_log (a.pol_ne h)]

lemma coeff_sub (E : Echo) (m : ℕ) :
    (E - a.echo).coeff m = E.coeff m - a.u * pushCoeff a.n E.coeff m := by
  apply Echo.coeff_eq _ (f := fun m ↦ E.coeff m - a.u * pushCoeff a.n E.coeff m)
  · simp [pushCoeff]
  intro s hs
  rw [Echo.L_sub _ _ hs,L_eq _ (by linarith),div_inv_eq_mul,pol,mul_sub,mul_one,
    mul_left_comm (E.L s)]
  have h := E.hasSum hs
  exact (h.sub ((hasSum_push a.n_pos E.coeff_zero h).mul_left a.u)).congr_fun
    (fun m ↦ by rw [sub_mul,mul_assoc])

def bar : Leaf := { a with u := conj a.u, bound := by simpa using a.bound }

lemma echo_bar : a.bar.echo = a.echo.bar := by
  apply Echo.ext
  intro q
  simp only [Echo.bar_apply,echo_apply,bar]
  split <;> simp

def twisted (χ : MultWt) : Leaf :=
  { a with
    u := χ a.n * a.u
    bound := by
      rw [norm_mul]; exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (χ.le_one _) (norm_nonneg _) a.bound }

lemma echo_twisted (χ : MultWt) : (a.twisted χ).echo = Echo.twist χ a.echo := by
  apply Echo.ext
  intro q
  simp only [Echo.twist_apply,echo_apply,twisted]
  split
  next h =>
    have e : ppn q = a.n ^ (q.k / a.f) := by
      rw [ppn,h.1,n, ← pow_mul,Nat.mul_div_cancel' h.2]
    rw [mul_pow,e,map_pow,mul_left_comm]
  rw [mul_zero]

end Leaf

def Spark (z : ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ z^n = 1

lemma Spark.norm {z : ℂ} (h : Spark z) : ‖z‖ = 1 :=
  let ⟨_,hn,e⟩ := h
  pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne' |>.mp (by rw [← norm_pow,e,norm_one,one_pow])

lemma Spark.conj {z : ℂ} (h : Spark z) : Spark (conj z) :=
  let ⟨_,hn,e⟩ := h
  ⟨_,hn,by rw [← map_pow,e,map_one]⟩

namespace Echo


def finitePart : AddSubgroup Echo :=
  AddSubgroup.closure {E | ∃ a : Leaf, Spark a.u ∧ E = a.echo}

lemma leaf_finite (a : Leaf) (h : Spark a.u) : a.echo ∈ finitePart :=
  AddSubgroup.subset_closure ⟨a,h,rfl⟩


lemma finite_ind {P : Echo → Prop} {E : Echo} (h : E ∈ finitePart)
    (leaf : ∀ a : Leaf, Spark a.u → P a.echo)
    (zero : P 0)
    (add : ∀ E F, E ∈ finitePart → F ∈ finitePart → P E → P F → P (E+F))
    (neg : ∀ E, E ∈ finitePart → P E → P (-E)) : P E :=
  AddSubgroup.closure_induction (p := fun E _ ↦ P E)
    (by rintro _ ⟨a,h,rfl⟩; exact leaf _ h) zero add neg h

def part (p : Nat.Primes) : Echo →+ Echo :=
  AddMonoidHom.id _ - twist (MultWt.skip p)

lemma part_apply (p : Nat.Primes) (E : Echo) (q : PP) :
    part p E q = if q.p = p then E q else 0 := by
  change E q - MultWt.skip p (ppn q) * E q = _
  rw [MultWt.skip_ppn]
  split <;> simp

lemma part_leaf (p : Nat.Primes) (a : Leaf) :
    part p a.echo = if a.p = p then a.echo else 0 := by
  apply Echo.ext; intro q
  rw [part_apply]
  by_cases h : q.p = a.p
  · rw [h]; split <;> rfl
  split_ifs <;> simp [Leaf.echo_apply,h]

def organic : AddSubgroup Echo where
        carrier := {E | ∀ p, part p E ∈ finitePart}
        zero_mem' p := by rw [map_zero]; exact zero_mem _
  /- -/ add_mem' h j p := by rw [map_add]; exact add_mem (h p) (j p)
        neg_mem' h p := by rw [map_neg]; exact neg_mem (h p)

lemma mem_organic {E : Echo} :
    E ∈ organic ↔ ∀ p, part p E ∈ finitePart := .rfl

lemma finite_le : finitePart ≤ organic := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨a,h,rfl⟩ p
  rw [part_leaf]
  split
  · exact leaf_finite _ h
  · exact zero_mem _

lemma bar_zero : (0 : Echo).bar = 0 := by apply Echo.ext; intro _; simp
lemma bar_add (E F : Echo) : (E+F).bar = E.bar + F.bar := by apply Echo.ext; intro _; simp
lemma bar_neg (E : Echo) : (-E).bar = -E.bar := by apply Echo.ext; intro _; simp

lemma bar_organic {E : Echo} (h : E ∈ organic) : E.bar ∈ organic := by
  intro p
  rw [show part p E.bar = (part p E).bar by
    apply Echo.ext; intro _; rw [part_apply,bar_apply,bar_apply,part_apply]; split <;> simp]
  refine finite_ind (P := fun X ↦ X.bar ∈ finitePart) (h p) (fun a ha ↦ ?_) ?_ ?_ ?_
  · rw [← Leaf.echo_bar]
    exact leaf_finite _ ha.conj
  · rw [bar_zero]; exact zero_mem _
  · intro _ _ _ _ h j; rw [bar_add]; exact add_mem h j
  · intro _ _ h; rw [bar_neg]; exact neg_mem h

lemma finite_of_sparse {E : Echo} (h : E ∈ organic) (t : Finset Nat.Primes)
    (vanish : ∀ q : PP, q.p ∉ t → E q = 0) : E ∈ finitePart := by
  have : E = ∑ p ∈ t, part p E := by
    apply Echo.ext; intro q
    simp only [sum_apply,part_apply,Finset.sum_ite_eq]
    split
    · rfl
    · exact vanish q ‹_›
  rw [this]
  exact sum_mem (fun p _ ↦ h p)

lemma coeff_integral {E : Echo} (h : E ∈ organic) (R : Subring ℂ)
    (incl : ∀ z, Spark z → z ∈ R) (n : ℕ) : E.coeff n ∈ R := by
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · rw [coeff_zero]; exact zero_mem _
    by_cases one : n = 1
    · rw [one,coeff_one]; exact one_mem _
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
    let l : Nat.Primes := ⟨p,hp⟩
    have shift (F : Echo) (hf : F ∈ finitePart) :
        ∀ X ∈ organic, (X-F).coeff n ∈ R ↔ X.coeff n ∈ R := by
      refine finite_ind (P := fun Y ↦ ∀ X ∈ organic, (X-Y).coeff n ∈ R ↔ X.coeff n ∈ R)
        hf ?_ (by simp) ?_ ?_
      · intro a s X hx
        rw [Leaf.coeff_sub]
        have t : pushCoeff a.n X.coeff n ∈ R := by
          unfold pushCoeff
          split
          · exact ih _ (Nat.div_lt_self hn a.n_one) hx
          · exact zero_mem _
        have j := R.mul_mem (incl _ s) t
        exact ⟨fun h ↦ by simpa using add_mem h j, fun h ↦ sub_mem h j⟩
      · intro _ _ m _ f g X hx
        rw [← sub_sub, g _ (sub_mem hx (finite_le m)), f _ hx]
      · intro Y m f X hx
        rw [sub_neg_eq_add,← f _ (add_mem hx (finite_le m)),add_sub_cancel_right]
    rw [← shift _ (h l) _ h]
    rw [coeff_fade _ l (fun q e ↦ by rw [sub_apply,part_apply,ite_eq_left e,sub_self]) d]
    exact zero_mem _

end Echo
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

