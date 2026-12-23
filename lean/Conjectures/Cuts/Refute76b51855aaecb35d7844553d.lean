import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.List
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

noncomputable section

namespace RefuteC08OrbitModel

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open scoped Classical

private abbrev F2 := ZMod 2

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma f2_eq_zero_or_one (c : F2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

/-! ### 1. Tagged shape monoid and basis monoid -/

private structure Shape where
  f : ℝ → List ℕ
  fin : {r : ℝ | f r ≠ []}.Finite
  ge2 : ∀ r, ∀ d ∈ f r, 2 ≤ d

private lemma Shape.ext {a b : Shape} (h : a.f = b.f) : a = b := by
  cases a; cases b; cases h; rfl

private def shapeOne : Shape where
  f := fun _ => []
  fin := by simp
  ge2 := by simp

private def shapeMul (a b : Shape) : Shape where
  f := fun r => a.f r ++ b.f r
  fin := (a.fin.union b.fin).subset fun r hr => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hr (by simp [h.1, h.2])
  ge2 := fun r d hd => by
    rcases List.mem_append.mp hd with h | h
    · exact a.ge2 r d h
    · exact b.ge2 r d h

private instance : Monoid Shape where
  one := shapeOne
  mul := shapeMul
  mul_assoc a b c := Shape.ext (funext fun r => List.append_assoc (a.f r) (b.f r) (c.f r))
  one_mul a := Shape.ext (funext fun r => List.nil_append (a.f r))
  mul_one a := Shape.ext (funext fun r => List.append_nil (a.f r))

private def singleShape (r0 : ℝ) (n : ℕ) (hn : 2 ≤ n) : Shape where
  f := fun r => if r = r0 then [n] else []
  fin := (Set.finite_singleton r0).subset fun r hr => by
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hr
    exact hr.1
  ge2 := fun r d hd => by
    by_cases h : r = r0
    · simp only [h, ↓reduceIte, List.mem_singleton] at hd
      exact hd ▸ hn
    · simp [h] at hd

private lemma forall₂_append {a₁ b₁ a₂ b₂ : List ℕ}
    (h₁ : List.Forall₂ (· < ·) a₁ b₁) (h₂ : List.Forall₂ (· < ·) a₂ b₂) :
    List.Forall₂ (· < ·) (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private lemma forall₂_take_drop {l₁ l₂ l : List ℕ}
    (h : List.Forall₂ (· < ·) l (l₁ ++ l₂)) :
    List.Forall₂ (· < ·) (l.take l₁.length) l₁ ∧
    List.Forall₂ (· < ·) (l.drop l₁.length) l₂ := by
  induction l₁ generalizing l with
  | nil => simpa using h
  | cons d ds ih =>
    cases h with
    | cons ha htail =>
      rcases ih htail with ⟨ht, hd⟩
      exact ⟨List.Forall₂.cons ha ht, hd⟩

private lemma forall₂_nil_right {l : List ℕ} (h : List.Forall₂ (· < ·) l []) : l = [] := by
  cases h; rfl

private structure BasisEl (X : Shape) where
  u : ℝ → List ℕ
  ok : ∀ r, List.Forall₂ (· < ·) (u r) (X.f r)

private lemma BasisEl.ext {X : Shape} {a b : BasisEl X} (h : a.u = b.u) : a = b := by
  cases a; cases b; cases h; rfl

private lemma BasisEl.heq_of_u_eq {X Y : Shape} {a : BasisEl X} {b : BasisEl Y}
    (hXY : X = Y) (hu : a.u = b.u) : HEq a b := by
  subst hXY
  exact heq_of_eq (BasisEl.ext hu)

private def basisOne : BasisEl (1 : Shape) where
  u := fun _ => []
  ok := fun _ => List.Forall₂.nil

private def basisMul {X Y : Shape} (a : BasisEl X) (b : BasisEl Y) : BasisEl (X * Y) where
  u := fun r => a.u r ++ b.u r
  ok := fun r => forall₂_append (a.ok r) (b.ok r)

private def basisLeft {X Y : Shape} (c : BasisEl (X * Y)) : BasisEl X where
  u := fun r => (c.u r).take (X.f r).length
  ok := fun r => (forall₂_take_drop (c.ok r)).1

private def basisRight {X Y : Shape} (c : BasisEl (X * Y)) : BasisEl Y where
  u := fun r => (c.u r).drop (X.f r).length
  ok := fun r => (forall₂_take_drop (c.ok r)).2

private lemma basisLeft_mul {X Y : Shape} (a : BasisEl X) (b : BasisEl Y) :
    basisLeft (basisMul a b) = a := by
  apply BasisEl.ext; funext r
  exact List.take_left' (a.ok r).length_eq

private lemma basisRight_mul {X Y : Shape} (a : BasisEl X) (b : BasisEl Y) :
    basisRight (basisMul a b) = b := by
  apply BasisEl.ext; funext r
  exact List.drop_left' (a.ok r).length_eq

private lemma basisMul_left_right {X Y : Shape} (c : BasisEl (X * Y)) :
    basisMul (basisLeft c) (basisRight c) = c := by
  apply BasisEl.ext; funext r
  exact List.take_append_drop (X.f r).length (c.u r)

private def basisMulEquiv (X Y : Shape) : BasisEl X × BasisEl Y ≃ BasisEl (X * Y) where
  toFun p := basisMul p.1 p.2
  invFun c := (basisLeft c, basisRight c)
  left_inv p := Prod.ext (basisLeft_mul p.1 p.2) (basisRight_mul p.1 p.2)
  right_inv c := basisMul_left_right c

private lemma finite_list_forall₂ (L : List ℕ) :
    Finite { l : List ℕ // List.Forall₂ (· < ·) l L } := by
  induction L with
  | nil =>
    refine Finite.of_equiv Unit ?_
    exact {
      toFun := fun _ => ⟨[], List.Forall₂.nil⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨l, hl⟩ => Subtype.ext (forall₂_nil_right hl).symm
    }
  | cons d ds ih =>
    have : Finite { l : List ℕ // List.Forall₂ (· < ·) l ds } := ih
    refine Finite.of_equiv (Fin d × { l : List ℕ // List.Forall₂ (· < ·) l ds }) ?_
    exact {
      toFun := fun p => ⟨p.1.val :: p.2.val, List.Forall₂.cons p.1.isLt p.2.property⟩
      invFun := fun ⟨l, hl⟩ =>
        match l, hl with
        | [], hl => False.elim (by cases hl)
        | a :: as, hl =>
          have h := List.forall₂_cons.mp hl
          (⟨a, h.1⟩, ⟨as, h.2⟩)
      left_inv := fun ⟨⟨a, ha⟩, ⟨as, has⟩⟩ => rfl
      right_inv := fun ⟨l, hl⟩ => by
        cases l with
        | nil => cases hl
        | cons a as => rfl
    }

private lemma finite_basisEl (X : Shape) : Finite (BasisEl X) := by
  classical
  let s := X.fin.toFinset
  have : ∀ r : s, Finite { l : List ℕ // List.Forall₂ (· < ·) l (X.f r.1) } :=
    fun r => finite_list_forall₂ (X.f r.1)
  refine Finite.of_injective
    (fun (a : BasisEl X) (r : s) =>
      (⟨a.u r.1, a.ok r.1⟩ : { l : List ℕ // List.Forall₂ (· < ·) l (X.f r.1) })) ?_
  intro a b h
  apply BasisEl.ext; funext r
  by_cases hr : r ∈ s
  · exact congrArg Subtype.val (congrFun h ⟨r, hr⟩)
  · have hfr : X.f r = [] := by
      by_contra hne
      exact hr (X.fin.mem_toFinset.mpr hne)
    have ha : a.u r = [] := forall₂_nil_right (hfr ▸ a.ok r)
    have hb : b.u r = [] := forall₂_nil_right (hfr ▸ b.ok r)
    rw [ha, hb]

private instance instFintypeBasisEl (X : Shape) : Fintype (BasisEl X) :=
  @Fintype.ofFinite _ (finite_basisEl X)

private lemma nonempty_basisEl (X : Shape) : Nonempty (BasisEl X) := by
  refine ⟨⟨fun r => (X.f r).map (fun _ => 0), fun r => ?_⟩⟩
  have hge : ∀ d ∈ X.f r, 2 ≤ d := X.ge2 r
  generalize X.f r = L at hge ⊢
  induction L with
  | nil => exact List.Forall₂.nil
  | cons d ds ih =>
    refine List.Forall₂.cons ?_ (ih fun e he => hge e (List.mem_cons_of_mem d he))
    have hd := hge d (List.mem_cons_self ..)
    dsimp only
    omega

private lemma card_basisEl_one : Fintype.card (BasisEl (1 : Shape)) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨basisOne, fun a => BasisEl.ext (funext fun r => ?_)⟩
  exact forall₂_nil_right (a.ok r)

private lemma card_basisEl_single (r0 : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (BasisEl (singleShape r0 n hn)) = n := by
  have hlen1 : ∀ a : BasisEl (singleShape r0 n hn),
      ∃ k, k < n ∧ a.u r0 = [k] := fun a => by
    have h : List.Forall₂ (· < ·) (a.u r0) [n] := by
      simpa [singleShape] using a.ok r0
    generalize a.u r0 = l at h
    cases h with
    | cons hk hnil =>
      have h0 := forall₂_nil_right hnil
      subst h0
      exact ⟨_, hk, rfl⟩
  have e : BasisEl (singleShape r0 n hn) ≃ Fin n := {
    toFun := fun a => ⟨(a.u r0).headD 0, by
      rcases hlen1 a with ⟨k, hk, hq⟩
      rw [hq]; exact hk⟩
    invFun := fun k => ⟨fun r => if r = r0 then [k.val] else [], fun r => by
      by_cases hr : r = r0
      · simp [singleShape, hr, k.isLt]
      · simp [singleShape, hr]⟩
    left_inv := fun a => by
      apply BasisEl.ext; funext r
      by_cases hr : r = r0
      · subst hr
        rcases hlen1 a with ⟨k, _, hq⟩
        simp [hq]
      · have h : List.Forall₂ (· < ·) (a.u r) [] := by simpa [singleShape, hr] using a.ok r
        have h0 := forall₂_nil_right h
        simp [hr, h0]
    right_inv := fun k => by ext; simp
  }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_basisEl_pos (X : Shape) : 0 < Fintype.card (BasisEl X) := by
  have := nonempty_basisEl X
  exact Fintype.card_pos

private abbrev BM : Type := Σ X : Shape, BasisEl X

private instance : Monoid BM where
  one := ⟨1, basisOne⟩
  mul a b := ⟨a.1 * b.1, basisMul a.2 b.2⟩
  mul_assoc a b c := Sigma.ext (mul_assoc a.1 b.1 c.1)
    (BasisEl.heq_of_u_eq (mul_assoc a.1 b.1 c.1) (funext fun r => List.append_assoc _ _ _))
  one_mul a := Sigma.ext (one_mul a.1)
    (BasisEl.heq_of_u_eq (one_mul a.1) (funext fun r => List.nil_append _))
  mul_one a := Sigma.ext (mul_one a.1)
    (BasisEl.heq_of_u_eq (mul_one a.1) (funext fun r => List.append_nil _))

/-! ### 2. Objects and ambient element algebra in Type 1 -/

private abbrev Ob1 : Type 1 := ULift.{1, 0} (WithZero Shape)
private abbrev BM1 : Type 1 := ULift.{1, 0} BM
private abbrev El1 : Type 1 := MonoidAlgebra F2 BM1

private instance : Zero Ob1 := ⟨ULift.up 0⟩
private instance : Monoid Ob1 := ULift.monoid

private def stdOb (n : ℕ) : Ob1 :=
  match n with
  | 0 => ULift.up 0
  | 1 => ULift.up 1
  | k + 2 => ULift.up (WithZero.coe (singleShape 0 (k + 2) (by omega)))

private def obDim (X : Ob1) : ℕ :=
  match X.down with
  | (none : Option Shape) => 0
  | (some S : Option Shape) => Fintype.card (BasisEl S)

private lemma obDim_std (n : ℕ) : obDim (stdOb n) = n := by
  match n with
  | 0 => rfl
  | 1 => exact card_basisEl_one
  | k + 2 => exact card_basisEl_single 0 (k + 2) (by omega)

private lemma obDim_eq_zero_iff (X : Ob1) : obDim X = 0 ↔ X = 0 := by
  rcases X with ⟨x⟩
  cases x with
  | zero => simp [obDim]; rfl
  | coe S =>
    constructor
    · intro h; exact absurd h (Nat.ne_of_gt (card_basisEl_pos S))
    · intro h; cases h

private def el (S : Shape) (a : BasisEl S) : El1 :=
  MonoidAlgebra.single (ULift.up ⟨S, a⟩) (1 : F2)

private lemma el_mul {S T : Shape} (a : BasisEl S) (b : BasisEl T) :
    el S a * el T b = el (S * T) (basisMul a b) := by
  unfold el
  rw [MonoidAlgebra.single_mul_single, one_mul]
  rfl

private def coeffHom : El1 →+ (BM1 →₀ F2) where
  toFun := MonoidAlgebra.coeff
  map_zero' := MonoidAlgebra.coeff_zero
  map_add' := MonoidAlgebra.coeff_add

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → El1) (m : BM1) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma coeff_mul_ne_zero {u v : El1} {m : BM1} (h : (u * v).coeff m ≠ 0) :
    ∃ a ∈ u.coeff.support, ∃ b ∈ v.coeff.support, a * b = m := by
  by_contra hall
  push Not at hall
  apply h
  rw [MonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  simp [hall a ha b hb]

private def fiberSG (X : Ob1) : AddSubgroup El1 :=
  match X.down with
  | (none : Option Shape) => ⊥
  | (some S : Option Shape) =>
    ⟨⟨⟨{ e : El1 | ∀ m ∈ e.coeff.support, m.down.1 = S },
      fun {x y} hx hy m hm => by
        rw [MonoidAlgebra.coeff_add] at hm
        rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
        · exact hx m h
        · exact hy m h⟩,
      by simp⟩,
      fun {x} hx m hm => by
        rw [MonoidAlgebra.coeff_neg, Finsupp.support_neg] at hm
        exact hx m hm⟩

private def prHom (X : Ob1) : El1 →+ El1 :=
  match X.down with
  | (none : Option Shape) => 0
  | (some S : Option Shape) => {
      toFun := fun e => MonoidAlgebra.ofCoeff (e.coeff.filter (fun m : BM1 => m.down.1 = S))
      map_zero' := by
        apply MonoidAlgebra.ext; ext m
        simp [Finsupp.filter_apply]
      map_add' := fun x y => by
        apply MonoidAlgebra.ext; ext m
        by_cases h : m.down.1 = S <;> simp [h]
    }

private lemma pr_mem_fiber (X : Ob1) (e : El1) : prHom X e ∈ fiberSG X := by
  rcases X with ⟨x⟩
  cases x with
  | zero => simp [prHom, fiberSG]
  | coe S =>
    intro m hm
    have h1 := Finsupp.mem_support_iff.mp hm
    by_contra hne
    exact h1 (by simp [prHom, hne])

private lemma pr_self_fiber (X : Ob1) {e : El1} (he : e ∈ fiberSG X) : prHom X e = e := by
  rcases X with ⟨x⟩
  cases x with
  | zero =>
    have h0 : e = 0 := he
    simp [prHom, h0]
  | coe S =>
    apply MonoidAlgebra.ext; ext m
    by_cases h : m.down.1 = S
    · simp [prHom, h]
    · simp only [prHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.filter_apply, h, ↓reduceIte]
      symm
      by_contra hne
      exact h (he m (Finsupp.mem_support_iff.mpr hne))

private lemma pr_ne_fiber {X Y : Ob1} (hXY : X ≠ Y) {e : El1} (he : e ∈ fiberSG Y) :
    prHom X e = 0 := by
  rcases X with ⟨x⟩; rcases Y with ⟨y⟩
  cases x with
  | zero => rfl
  | coe S =>
    cases y with
    | zero =>
      have h0 : e = 0 := he
      simp [h0]
    | coe T =>
      have hST : S ≠ T := fun h => hXY (by rw [h])
      apply MonoidAlgebra.ext; ext m
      by_cases h : m.down.1 = S
      · simp only [prHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.filter_apply, h, ↓reduceIte,
          MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        by_contra hne
        exact hST (h.symm.trans (he m (Finsupp.mem_support_iff.mpr hne)))
      · simp [prHom, h]

private lemma el_mem_fiber (S : Shape) (a : BasisEl S) :
    el S a ∈ fiberSG (ULift.up (WithZero.coe S)) := by
  intro m hm
  rw [el, MonoidAlgebra.coeff_single] at hm
  have h := Finsupp.support_single_subset hm
  simp only [Finset.mem_singleton] at h
  rw [h]

private def admProp (U : AddSubgroup El1) : Prop :=
  (∀ X : Ob1, ∀ e ∈ U, prHom X e ∈ U) ∧
  ∃ s : Finset Ob1, ∀ e ∈ U, ∀ m ∈ e.coeff.support, ULift.up (WithZero.coe m.down.1) ∈ s

private def arrowsSG (X Y : Ob1) : AddSubgroup (El1 →+ El1) :=
  ⟨⟨⟨{ f : El1 →+ El1 | (∀ e, f (prHom X e) = f e) ∧ (∀ e, f e ∈ fiberSG Y) },
    fun {f g} hf hg =>
      ⟨fun e => by simp [hf.1 e, hg.1 e], fun e => (fiberSG Y).add_mem (hf.2 e) (hg.2 e)⟩⟩,
    ⟨fun _ => rfl, fun _ => (fiberSG Y).zero_mem⟩⟩,
    fun {f} hf => ⟨fun e => by simp [hf.1 e], fun e => (fiberSG Y).neg_mem (hf.2 e)⟩⟩

/-! ### 3. F2-module structure on AddSubgroup El1 and fiber equivalences -/

private def toSubmod (U : AddSubgroup El1) : Submodule F2 El1 where
  toAddSubmonoid := U.toAddSubmonoid
  smul_mem' c x hx := by
    rcases f2_eq_zero_or_one c with rfl | rfl
    · simp
    · simpa using hx

private def toLinMap (f : El1 →+ El1) : El1 →ₗ[F2] El1 where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by
    rcases f2_eq_zero_or_one c with rfl | rfl <;> simp

private lemma finite_fiber (X : Ob1) : Finite (fiberSG X) := by
  rcases X with ⟨x⟩
  cases x with
  | zero =>
    refine Finite.of_equiv Unit ?_
    exact {
      toFun := fun _ => ⟨0, rfl⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨e, he⟩ => Subtype.ext (by exact he.symm)
    }
  | coe S =>
    refine Finite.of_injective (fun (e : fiberSG (ULift.up (WithZero.coe S))) (a : BasisEl S) =>
      e.1.coeff (ULift.up ⟨S, a⟩)) ?_
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    apply Subtype.ext; apply MonoidAlgebra.ext; ext ⟨⟨T, b⟩⟩
    by_cases hTS : T = S
    · subst hTS; exact congrFun h b
    · have h1 : e₁.coeff (ULift.up ⟨T, b⟩) = 0 := by
        by_contra hne; exact hTS (he₁ _ (Finsupp.mem_support_iff.mpr hne))
      have h2 : e₂.coeff (ULift.up ⟨T, b⟩) = 0 := by
        by_contra hne; exact hTS (he₂ _ (Finsupp.mem_support_iff.mpr hne))
      rw [h1, h2]

private instance instFiniteSubmodFiber (X : Ob1) : Finite (toSubmod (fiberSG X)) :=
  finite_fiber X

private instance instFiniteDimFiber (X : Ob1) : Module.Finite F2 (toSubmod (fiberSG X)) :=
  Module.Finite.of_finite

private lemma sum_pr_of_bound {s : Finset Ob1} {x : El1}
    (hx : ∀ m ∈ x.coeff.support, ULift.up (WithZero.coe m.down.1) ∈ s) :
    ∑ X ∈ s, prHom X x = x := by
  classical
  apply MonoidAlgebra.ext; ext m
  rw [coeff_finset_sum]
  by_cases hm : m ∈ x.coeff.support
  · have hmem : ULift.up (WithZero.coe m.down.1) ∈ s := hx m hm
    rw [Finset.sum_eq_single (ULift.up (WithZero.coe m.down.1))]
    · simp [prHom]
    · intro Y _ hY
      rcases Y with ⟨y⟩
      cases y with
      | zero => rfl
      | coe T =>
        have hne : m.down.1 ≠ T := fun h => hY (by rw [h])
        simp [prHom, hne]
    · intro h; exact absurd hmem h
  · have hz : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hz]
    apply Finset.sum_eq_zero
    intro Y _
    rcases Y with ⟨y⟩
    cases y with
    | zero => rfl
    | coe T =>
      by_cases h : m.down.1 = T <;> simp [prHom, h, hz]

private lemma finite_adm {U : AddSubgroup El1} (hU : admProp U) : Finite (toSubmod U) := by
  rcases hU.2 with ⟨s, hs⟩
  have : ∀ X : s, Finite (fiberSG X.1) := fun X => finite_fiber X.1
  refine Finite.of_injective
    (fun (e : toSubmod U) (X : s) => (⟨prHom X.1 e.1, pr_mem_fiber X.1 e.1⟩ : fiberSG X.1)) ?_
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
  apply Subtype.ext
  dsimp only
  rw [← sum_pr_of_bound (hs e₁ he₁), ← sum_pr_of_bound (hs e₂ he₂)]
  refine Finset.sum_congr rfl fun X hX => ?_
  exact congrArg Subtype.val (congrFun h ⟨X, hX⟩)

private lemma finiteDim_adm {U : AddSubgroup El1} (hU : admProp U) :
    Module.Finite F2 (toSubmod U) := by
  have := finite_adm hU
  exact Module.Finite.of_finite

private def fiberEquiv (S : Shape) :
    toSubmod (fiberSG (ULift.up (WithZero.coe S))) ≃ₗ[F2] (BasisEl S → F2) where
  toFun e a := e.1.coeff (ULift.up ⟨S, a⟩)
  map_add' _ _ := by funext a; simp
  map_smul' _ _ := by funext a; simp
  invFun g := ⟨∑ a : BasisEl S, g a • el S a, by
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (el_mem_fiber S a)⟩
  left_inv e := by
    apply Subtype.ext; apply MonoidAlgebra.ext; ext ⟨⟨T, b⟩⟩
    rw [coeff_finset_sum]
    by_cases hTS : T = S
    · subst hTS
      rw [Finset.sum_eq_single b]
      · simp [el]
      · intro a _ hab
        have hne : (ULift.up (⟨T, b⟩ : BM) : BM1) ≠ ULift.up ⟨T, a⟩ := fun h => by
          have := congrArg ULift.down h
          have := eq_of_heq (Sigma.mk.inj_iff.mp this).2
          exact hab this.symm
        simp [el, Finsupp.single_eq_of_ne hne]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · have hz : e.1.coeff (ULift.up ⟨T, b⟩) = 0 := by
        by_contra hne; exact hTS (e.2 _ (Finsupp.mem_support_iff.mpr hne))
      rw [hz]
      apply Finset.sum_eq_zero
      intro a _
      have hne : (ULift.up (⟨T, b⟩ : BM) : BM1) ≠ ULift.up ⟨S, a⟩ := fun h => by
        have := congrArg (fun z : BM1 => z.down.1) h
        exact hTS this
      simp [el, Finsupp.single_eq_of_ne hne]
  right_inv g := by
    funext b
    dsimp only
    rw [coeff_finset_sum, Finset.sum_eq_single b]
    · simp [el]
    · intro a _ hab
      have hne : (ULift.up (⟨S, b⟩ : BM) : BM1) ≠ ULift.up ⟨S, a⟩ := fun h => by
        have := congrArg ULift.down h
        have := eq_of_heq (Sigma.mk.inj_iff.mp this).2
        exact hab this.symm
      simp [el, Finsupp.single_eq_of_ne hne]
    · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma finrank_fiber (X : Ob1) :
    Module.finrank F2 (toSubmod (fiberSG X)) = obDim X := by
  rcases X with ⟨x⟩
  cases x with
  | zero =>
    have hbot : toSubmod (fiberSG (ULift.up (0 : WithZero Shape))) = ⊥ := rfl
    rw [hbot]
    exact finrank_bot F2 El1
  | coe S =>
    rw [(fiberEquiv S).finrank_eq, Module.finrank_pi_fintype]
    simp [obDim]

private lemma linearEquiv_of_dim_eq {X Y : Ob1} (h : obDim X = obDim Y) :
    Nonempty (toSubmod (fiberSG X) ≃ₗ[F2] toSubmod (fiberSG Y)) :=
  ⟨LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fiber, finrank_fiber, h])⟩

private def prSub (X : Ob1) (e : El1) : toSubmod (fiberSG X) :=
  ⟨prHom X e, pr_mem_fiber X e⟩

private lemma prSub_zero (X : Ob1) : prSub X 0 = 0 :=
  Subtype.ext (map_zero (prHom X))

private lemma prSub_add (X : Ob1) (x y : El1) : prSub X (x + y) = prSub X x + prSub X y :=
  Subtype.ext (map_add (prHom X) x y)

private lemma prSub_self (X : Ob1) (x : toSubmod (fiberSG X)) : prSub X x.1 = x :=
  Subtype.ext (pr_self_fiber X x.2)

private def mkArrHom (X Y : Ob1) (L : toSubmod (fiberSG X) →ₗ[F2] toSubmod (fiberSG Y)) :
    El1 →+ El1 where
  toFun e := (L (prSub X e)).1
  map_zero' := by rw [prSub_zero, map_zero]; rfl
  map_add' x y := by rw [prSub_add, map_add]; rfl

private lemma mkArrHom_mem (X Y : Ob1) (L : toSubmod (fiberSG X) →ₗ[F2] toSubmod (fiberSG Y)) :
    mkArrHom X Y L ∈ arrowsSG X Y := by
  refine ⟨fun e => ?_, fun e => (L (prSub X e)).2⟩
  change (L (prSub X (prHom X e))).1 = (L (prSub X e)).1
  exact congrArg (fun v => (L v).1) (prSub_self X (prSub X e))

/-! ### 4. Direct sum operations on Ob1 -/

private def plusOb (X Y : Ob1) : Ob1 := stdOb (obDim X + obDim Y)

private def plusEquiv (X Y : Ob1) :
    (toSubmod (fiberSG X) × toSubmod (fiberSG Y)) ≃ₗ[F2] toSubmod (fiberSG (plusOb X Y)) := by
  refine LinearEquiv.ofFinrankEq _ _ ?_
  rw [Module.finrank_prod, finrank_fiber, finrank_fiber, finrank_fiber, plusOb, obDim_std]

private def fstHom (X Y : Ob1) : El1 →+ El1 :=
  mkArrHom (plusOb X Y) X ((LinearMap.fst F2 _ _).comp (plusEquiv X Y).symm.toLinearMap)

private def sndHom (X Y : Ob1) : El1 →+ El1 :=
  mkArrHom (plusOb X Y) Y ((LinearMap.snd F2 _ _).comp (plusEquiv X Y).symm.toLinearMap)

private def inlHom (X Y : Ob1) : El1 →+ El1 :=
  mkArrHom X (plusOb X Y) ((plusEquiv X Y).toLinearMap.comp (LinearMap.inl F2 _ _))

private def inrHom (X Y : Ob1) : El1 →+ El1 :=
  mkArrHom Y (plusOb X Y) ((plusEquiv X Y).toLinearMap.comp (LinearMap.inr F2 _ _))

/-! ### 5. The Sheet G0 -/

private abbrev G0 : Sheet where
  Ob := Ob1
  El := El1
  adm := admProp
  fiber := fiberSG
  pr := prHom
  arrows := arrowsSG
  zero := ULift.up 0
  plus := plusOb
  fst := fstHom
  snd := sndHom
  inl := inlHom
  inr := inrHom
  adm_bot := ⟨fun X e he => by
    have h0 : e = 0 := he
    simp [h0], ⟨∅, fun e he => by have h0 : e = 0 := he; simp [h0]⟩⟩
  adm_inf := fun {U V} hU hV =>
    ⟨fun X e he => ⟨hU.1 X e he.1, hV.1 X e he.2⟩,
     let ⟨s, hs⟩ := hU.2
     ⟨s, fun e he m hm => hs e he.1 m hm⟩⟩
  adm_sup := fun {U V} hU hV => by
    classical
    refine ⟨fun X e he => ?_, ?_⟩
    · rcases AddSubgroup.mem_sup.mp he with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact AddSubgroup.mem_sup.mpr ⟨prHom X u, hU.1 X u hu, prHom X v, hV.1 X v hv, rfl⟩
    · rcases hU.2 with ⟨sU, hsU⟩
      rcases hV.2 with ⟨sV, hsV⟩
      refine ⟨sU ∪ sV, fun e he m hm => ?_⟩
      rcases AddSubgroup.mem_sup.mp he with ⟨u, hu, v, hv, rfl⟩
      rw [MonoidAlgebra.coeff_add] at hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
      · exact Finset.mem_union_left sV (hsU u hu m h)
      · exact Finset.mem_union_right sU (hsV v hv m h)
  adm_fiber := fun X => by
    refine ⟨fun Y e he => ?_, ⟨{X}, fun e he m hm => ?_⟩⟩
    · by_cases h : Y = X
      · subst h; rw [pr_self_fiber Y he]; exact he
      · rw [pr_ne_fiber h he]; exact (fiberSG X).zero_mem
    · rcases X with ⟨x⟩
      cases x with
      | zero =>
        have h0 : e = 0 := he
        simp [h0] at hm
      | coe S =>
        have hS := he m hm
        simp [hS]
  pr_mem := pr_mem_fiber
  pr_self := fun X {_} he => pr_self_fiber X he
  pr_ne := fun hXY he => pr_ne_fiber hXY he
  adm_closed := fun hU => hU.1
  adm_finite := fun {U} hU => by
    rcases hU.2 with ⟨s, hs⟩
    exact ⟨s, fun e he => sum_pr_of_bound (hs e he)⟩
  src_rule := fun hf => hf.1
  tgt_rule := fun hf => hf.2
  adm_map := fun {X Y f U} hf _ => by
    refine ⟨fun Z e he => ?_, ⟨{Y}, fun e he m hm => ?_⟩⟩
    · have heY : e ∈ fiberSG Y := by
        rcases AddSubgroup.mem_map.mp he with ⟨u, _, rfl⟩
        exact hf.2 u
      by_cases h : Z = Y
      · subst h; rw [pr_self_fiber Z heY]; exact he
      · rw [pr_ne_fiber h heY]; exact AddSubgroup.zero_mem _
    · have heY : e ∈ fiberSG Y := by
        rcases AddSubgroup.mem_map.mp he with ⟨u, _, rfl⟩
        exact hf.2 u
      rcases Y with ⟨y⟩
      cases y with
      | zero =>
        have h0 : e = 0 := heY
        simp [h0] at hm
      | coe S =>
        have hS := heY m hm
        simp [hS]
  adm_comap := fun {X Y f V} _ _ => by
    refine ⟨fun Z e he => ?_, ⟨{X}, fun e he m hm => ?_⟩⟩
    · by_cases h : Z = X
      · subst h; rw [pr_self_fiber Z he.1]; exact he
      · rw [pr_ne_fiber h he.1]; exact AddSubgroup.zero_mem _
    · rcases X with ⟨x⟩
      cases x with
      | zero =>
        have h0 : e = 0 := he.1
        simp [h0] at hm
      | coe S =>
        have hS := he.1 m hm
        simp [hS]
  id_rule := fun X => ⟨fun e => pr_self_fiber X (pr_mem_fiber X e), fun e => pr_mem_fiber X e⟩
  comp_rule := fun {X Y Z f g} hf hg =>
    ⟨fun e => by simp [hf.1 e], fun e => hg.2 (f e)⟩
  fiber_zero := rfl
  fst_rule := fun X Y => mkArrHom_mem _ _ _
  snd_rule := fun X Y => mkArrHom_mem _ _ _
  inl_rule := fun X Y => mkArrHom_mem _ _ _
  inr_rule := fun X Y => mkArrHom_mem _ _ _
  fst_pair := fun X Y x y => by
    have hadd : prSub (plusOb X Y) (inlHom X Y x + inrHom X Y y) =
        plusEquiv X Y (prSub X x, prSub Y y) := by
      rw [prSub_add]
      change prSub (plusOb X Y) (plusEquiv X Y (prSub X x, 0)).1 +
             prSub (plusOb X Y) (plusEquiv X Y (0, prSub Y y)).1 = _
      rw [prSub_self, prSub_self, ← map_add]
      simp
    change ((LinearMap.fst F2 _ _).comp (plusEquiv X Y).symm.toLinearMap
      (prSub (plusOb X Y) (inlHom X Y x + inrHom X Y y))).1 = prHom X x
    rw [hadd]
    simp [prSub]
  snd_pair := fun X Y x y => by
    have hadd : prSub (plusOb X Y) (inlHom X Y x + inrHom X Y y) =
        plusEquiv X Y (prSub X x, prSub Y y) := by
      rw [prSub_add]
      change prSub (plusOb X Y) (plusEquiv X Y (prSub X x, 0)).1 +
             prSub (plusOb X Y) (plusEquiv X Y (0, prSub Y y)).1 = _
      rw [prSub_self, prSub_self, ← map_add]
      simp
    change ((LinearMap.snd F2 _ _).comp (plusEquiv X Y).symm.toLinearMap
      (prSub (plusOb X Y) (inlHom X Y x + inrHom X Y y))).1 = prHom Y y
    rw [hadd]
    simp [prSub]
  pair_fst_snd := fun X Y z => by
    let p := (plusEquiv X Y).symm (prSub (plusOb X Y) z)
    change (plusEquiv X Y (prSub X p.1.1, 0)).1 +
           (plusEquiv X Y (0, prSub Y p.2.1)).1 = (prSub (plusOb X Y) z).1
    rw [prSub_self X p.1, prSub_self Y p.2]
    change (plusEquiv X Y (p.1, 0) + plusEquiv X Y (0, p.2)).1 = (prSub (plusOb X Y) z).1
    rw [← map_add]
    have hp : (p.1, (0 : toSubmod (fiberSG Y))) + ((0 : toSubmod (fiberSG X)), p.2) = p := by
      ext <;> simp
    rw [hp]
    exact congrArg Subtype.val ((plusEquiv X Y).apply_symm_apply _)
  graph_rule := fun _ _ _ h1 h2 _ => ⟨h1, h2⟩

/-! ### 6. Ab and StrictZero for G0 -/

private def regIncl (X : G0.Ob) (U : G0.Cut) (h : U ≤ X.full) : G0.Arr := by
  classical
  by_cases hfull : U = X.full
  · exact X.id
  · let n := Module.finrank F2 (toSubmod U.sg)
    have : Module.Finite F2 (toSubmod U.sg) := finiteDim_adm U.adm
    let e : toSubmod (fiberSG (stdOb n)) ≃ₗ[F2] toSubmod U.sg :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fiber, obDim_std])
    let L : toSubmod (fiberSG (stdOb n)) →ₗ[F2] toSubmod (fiberSG X) :=
      (Submodule.inclusion (show toSubmod U.sg ≤ toSubmod (fiberSG X) from h)).comp e.toLinearMap
    exact ⟨stdOb n, X, mkArrHom (stdOb n) X L, mkArrHom_mem (stdOb n) X L⟩

private lemma regIncl_tgt (X : G0.Ob) (U : G0.Cut) (h : U ≤ X.full) :
    (regIncl X U h).tgt = X := by
  classical
  unfold regIncl
  split_ifs <;> rfl

private lemma regIncl_mono (X : G0.Ob) (U : G0.Cut) (h : U ≤ X.full) :
    (regIncl X U h).Mono := by
  classical
  unfold regIncl
  split_ifs with hfull
  · apply Cut.sg_injective; apply le_antisymm _ bot_le
    intro x hx
    have h1 : x ∈ fiberSG X := hx.1
    have h2 : prHom X x = 0 := hx.2
    rw [pr_self_fiber X h1] at h2
    exact h2
  · apply Cut.sg_injective; apply le_antisymm _ bot_le
    intro x hx
    let n := Module.finrank F2 (toSubmod U.sg)
    have : Module.Finite F2 (toSubmod U.sg) := finiteDim_adm U.adm
    let e : toSubmod (fiberSG (stdOb n)) ≃ₗ[F2] toSubmod U.sg :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fiber, obDim_std])
    have h1 : x ∈ fiberSG (stdOb n) := hx.1
    have h2 : (e (prSub (stdOb n) x)).1 = 0 := hx.2
    have h3 : prSub (stdOb n) x = 0 := e.injective (by rw [map_zero]; exact Subtype.ext h2)
    have h4 : prHom (stdOb n) x = 0 := congrArg Subtype.val h3
    rw [pr_self_fiber (stdOb n) h1] at h4
    exact h4

private lemma regIncl_im (X : G0.Ob) (U : G0.Cut) (h : U ≤ X.full) :
    (regIncl X U h).im = U := by
  classical
  unfold regIncl
  split_ifs with hfull
  · subst hfull
    apply Cut.sg_injective; ext y
    simp only [Arr.im, Arr.map, Ob.id, Ob.full, AddSubgroup.mem_map]
    constructor
    · rintro ⟨x, _, rfl⟩; exact pr_mem_fiber X x
    · intro hy; exact ⟨y, hy, pr_self_fiber X hy⟩
  · apply Cut.sg_injective; ext y
    let n := Module.finrank F2 (toSubmod U.sg)
    have : Module.Finite F2 (toSubmod U.sg) := finiteDim_adm U.adm
    let e : toSubmod (fiberSG (stdOb n)) ≃ₗ[F2] toSubmod U.sg :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fiber, obDim_std])
    change (∃ x ∈ fiberSG (stdOb n), (e (prSub (stdOb n) x)).1 = y) ↔ y ∈ U.sg
    constructor
    · rintro ⟨x, _, rfl⟩
      exact (e (prSub (stdOb n) x)).2
    · intro hy
      let pre := e.symm ⟨y, hy⟩
      refine ⟨pre.1, pre.2, ?_⟩
      rw [prSub_self (stdOb n) pre]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

private def cokerProj (X : G0.Ob) (U : G0.Cut) (_h : U ≤ X.full) : G0.Arr := by
  classical
  by_cases hbot : U = ⊥
  · exact X.id
  · let Usub : Submodule F2 (toSubmod (fiberSG X)) :=
      (toSubmod U.sg).comap (toSubmod (fiberSG X)).subtype
    let Q := toSubmod (fiberSG X) ⧸ Usub
    let m := Module.finrank F2 Q
    let e : Q ≃ₗ[F2] toSubmod (fiberSG (stdOb m)) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fiber, obDim_std])
    let L : toSubmod (fiberSG X) →ₗ[F2] toSubmod (fiberSG (stdOb m)) :=
      e.toLinearMap.comp Usub.mkQ
    exact ⟨X, stdOb m, mkArrHom X (stdOb m) L, mkArrHom_mem X (stdOb m) L⟩

private lemma cokerProj_src (X : G0.Ob) (U : G0.Cut) (h : U ≤ X.full) :
    (cokerProj X U h).src = X := by
  classical
  unfold cokerProj; split_ifs <;> rfl

private lemma cokerProj_epi (X : G0.Ob) (U : G0.Cut) (h : U ≤ X.full) :
    (cokerProj X U h).Epi := by
  classical
  unfold cokerProj
  split_ifs with hbot
  · apply Cut.sg_injective; ext y
    simp only [Arr.im, Arr.map, Ob.id, Ob.full, AddSubgroup.mem_map]
    constructor
    · rintro ⟨x, _, rfl⟩; exact pr_mem_fiber X x
    · intro hy; exact ⟨y, hy, pr_self_fiber X hy⟩
  · apply Cut.sg_injective; ext y
    let Usub : Submodule F2 (toSubmod (fiberSG X)) :=
      (toSubmod U.sg).comap (toSubmod (fiberSG X)).subtype
    let Q := toSubmod (fiberSG X) ⧸ Usub
    let m := Module.finrank F2 Q
    let e : Q ≃ₗ[F2] toSubmod (fiberSG (stdOb m)) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fiber, obDim_std])
    change (∃ x ∈ fiberSG X, (e (Usub.mkQ (prSub X x))).1 = y) ↔ y ∈ fiberSG (stdOb m)
    constructor
    · rintro ⟨x, _, rfl⟩; exact (e (Usub.mkQ (prSub X x))).2
    · intro hy
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective Usub (e.symm ⟨y, hy⟩)
      refine ⟨x.1, x.2, ?_⟩
      rw [prSub_self X x, hx]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

private lemma cokerProj_ker (X : G0.Ob) (U : G0.Cut) (h : U ≤ X.full) :
    (cokerProj X U h).ker = U := by
  classical
  unfold cokerProj
  split_ifs with hbot
  · subst hbot
    apply Cut.sg_injective; apply le_antisymm _ bot_le
    intro x hx
    have h2 : prHom X x = 0 := hx.2
    rw [pr_self_fiber X hx.1] at h2
    exact h2
  · apply Cut.sg_injective; ext x
    let Usub : Submodule F2 (toSubmod (fiberSG X)) :=
      (toSubmod U.sg).comap (toSubmod (fiberSG X)).subtype
    let Q := toSubmod (fiberSG X) ⧸ Usub
    let m := Module.finrank F2 Q
    let e : Q ≃ₗ[F2] toSubmod (fiberSG (stdOb m)) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fiber, obDim_std])
    change (x ∈ fiberSG X ∧ (e (Usub.mkQ (prSub X x))).1 = 0) ↔ x ∈ U.sg
    constructor
    · rintro ⟨hxX, h0⟩
      have hpr : prSub X x = ⟨x, hxX⟩ := prSub_self X ⟨x, hxX⟩
      have hq : Usub.mkQ ⟨x, hxX⟩ = 0 := by
        apply e.injective
        apply Subtype.ext
        rw [← hpr, map_zero]
        exact h0
      exact (Submodule.Quotient.mk_eq_zero Usub).mp hq
    · intro hxU
      have hxX : x ∈ fiberSG X := h hxU
      refine ⟨hxX, ?_⟩
      have hpr : prSub X x = ⟨x, hxX⟩ := prSub_self X ⟨x, hxX⟩
      rw [hpr]
      have hq : Usub.mkQ ⟨x, hxX⟩ = 0 := (Submodule.Quotient.mk_eq_zero Usub).mpr hxU
      rw [hq, map_zero]; rfl

private instance : G0.Ab where
  incl := regIncl
  incl_tgt := regIncl_tgt
  incl_mono := regIncl_mono
  incl_im := regIncl_im
  proj := cokerProj
  proj_src := cokerProj_src
  proj_epi := cokerProj_epi
  proj_ker := cokerProj_ker

private instance : G0.StrictZero where
  eq_zero X hX := by
    have hdim : obDim X = 0 := by
      rw [← finrank_fiber X]
      have hsg : fiberSG X = ⊥ := congrArg Cut.sg hX
      rw [hsg]
      exact finrank_bot F2 El1
    exact (obDim_eq_zero_iff X).mp hdim
  incl_full X := by
    classical
    change regIncl X (X.full ⊓ X.full) inf_le_right = X.id
    simp [regIncl]
  proj_bot X := by
    classical
    change cokerProj X (⊥ ⊓ X.full) inf_le_right = X.id
    simp [cokerProj]

/-! ### 7. Tensor, Biexact, Rectangle, Tag, Length, Ranked, ProductLength for G0 -/

private def smulHom (v : El1) : F2 →+ El1 where
  toFun c := c • v
  map_zero' := zero_smul F2 v
  map_add' a b := add_smul a b v

private def arrMulRun (f g : G0.Arr) : El1 →+ El1 :=
  (Finsupp.liftAddHom (fun (m : BM1) => smulHom (
    match f.src.down, g.src.down with
    | (some S1 : Option Shape), (some S2 : Option Shape) =>
      if hm : m.down.1 = S1 * S2 then
        let b : BasisEl (S1 * S2) := hm ▸ m.down.2
        f.run (el S1 (basisLeft b)) * g.run (el S2 (basisRight b))
      else 0
    | _, _ => 0))).comp coeffHom

private lemma arrMulRun_el (f g : G0.Arr) {S1 S2 : Shape}
    (h1 : f.src = ULift.up (WithZero.coe S1)) (h2 : g.src = ULift.up (WithZero.coe S2))
    (a : BasisEl S1) (b : BasisEl S2) :
    arrMulRun f g (el (S1 * S2) (basisMul a b)) = f.run (el S1 a) * g.run (el S2 b) := by
  unfold arrMulRun
  simp only [AddMonoidHom.comp_apply, coeffHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    el, MonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single, smulHom]
  have h1' : f.src.down = some S1 := congrArg ULift.down h1
  have h2' : g.src.down = some S2 := congrArg ULift.down h2
  rw [h1', h2']
  simp only [↓reduceDIte, one_smul, basisLeft_mul, basisRight_mul]

private lemma arrMulRun_zero_of_ne (f g : G0.Arr) (m : BM1) (c : F2)
    (h : ULift.up (WithZero.coe m.down.1) ≠ f.src * g.src) :
    arrMulRun f g (MonoidAlgebra.single m c) = 0 := by
  unfold arrMulRun
  simp only [AddMonoidHom.comp_apply, coeffHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    MonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single, smulHom]
  cases h1 : f.src with | up x1 =>
  cases h2 : g.src with | up x2 =>
  cases x1 with
  | zero => simp
  | coe S1 =>
    cases x2 with
    | zero => simp
    | coe S2 =>
      have hm : m.down.1 ≠ S1 * S2 := fun heq => h (by rw [h1, h2, heq]; rfl)
      simp [hm]

private lemma mul_mem_fiber {X Y : Ob1} {u v : El1}
    (hu : u ∈ fiberSG X) (hv : v ∈ fiberSG Y) : u * v ∈ fiberSG (X * Y) := by
  rcases X with ⟨x⟩; rcases Y with ⟨y⟩
  cases x with
  | zero =>
    have h0 : u = 0 := hu
    simp [h0, fiberSG]
  | coe S1 =>
    cases y with
    | zero =>
      have h0 : v = 0 := hv
      simp [h0, fiberSG]
    | coe S2 =>
      intro m hm
      rcases coeff_mul_ne_zero (Finsupp.mem_support_iff.mp hm) with ⟨a, ha, b, hb, rfl⟩
      have hS1 := hu a ha
      have hS2 := hv b hb
      change a.down.1 * b.down.1 = S1 * S2
      rw [hS1, hS2]

private lemma arrMulRun_mem (f g : G0.Arr) :
    arrMulRun f g ∈ arrowsSG (f.src * g.src) (f.tgt * g.tgt) := by
  classical
  refine ⟨fun e => ?_, fun e => ?_⟩
  · induction e using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single m c =>
      by_cases h : ULift.up (WithZero.coe m.down.1) = f.src * g.src
      · have hpr : prHom (f.src * g.src) (MonoidAlgebra.single m c) = MonoidAlgebra.single m c := by
          cases hmul : f.src * g.src with | up z =>
          cases z with
          | zero => rw [hmul] at h; cases h
          | coe S =>
            have hS : m.down.1 = S := by
              rw [hmul] at h; exact WithZero.coe_inj.mp (congrArg ULift.down h)
            apply MonoidAlgebra.ext; ext k
            by_cases hk : k = m
            · subst hk; simp [prHom, hS]
            · by_cases hc : k.down.1 = S <;>
                simp [prHom, hc, Finsupp.single_eq_of_ne hk]
        rw [hpr]
      · have hpr : prHom (f.src * g.src) (MonoidAlgebra.single m c) = 0 := by
          cases hmul : f.src * g.src with | up z =>
          cases z with
          | zero => rfl
          | coe S =>
            have hS : m.down.1 ≠ S := fun heq => h (by rw [hmul, heq])
            apply MonoidAlgebra.ext; ext k
            by_cases hk : k = m
            · subst hk; simp [prHom, hS]
            · by_cases hc : k.down.1 = S <;>
                simp [prHom, hc, Finsupp.single_eq_of_ne hk]
        rw [hpr, map_zero, arrMulRun_zero_of_ne f g m c h]
  · induction e using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    | single m c =>
      unfold arrMulRun
      simp only [AddMonoidHom.comp_apply, coeffHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        MonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single, smulHom]
      cases h1 : f.src with | up x1 =>
      cases h2 : g.src with | up x2 =>
      cases x1 with
      | zero => simp
      | coe S1 =>
        cases x2 with
        | zero => simp
        | coe S2 =>
          by_cases hm : m.down.1 = S1 * S2
          · simp only [hm, ↓reduceDIte]
            rcases f2_eq_zero_or_one c with rfl | rfl
            · simp
            · rw [one_smul]
              exact mul_mem_fiber (f.good.2 _) (g.good.2 _)
          · simp only [hm, ↓reduceDIte, smul_zero]
            exact AddSubgroup.zero_mem _

private def arrMul (f g : G0.Arr) : G0.Arr :=
  ⟨f.src * g.src, f.tgt * g.tgt, arrMulRun f g, arrMulRun_mem f g⟩

private lemma arr_ext {f g : G0.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hr : ∀ (S : Shape) (a : BasisEl S), f.src = ULift.up (WithZero.coe S) →
      f.run (el S a) = g.run (el S a)) : f = g := by
  rcases f with ⟨fs, ft, fr, hfr⟩
  rcases g with ⟨gs, gt, gr, hgr⟩
  simp only at hs ht hr
  subst hs; subst ht
  congr 1
  apply AddMonoidHom.ext; intro e
  induction e using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single m c =>
    rcases f2_eq_zero_or_one c with rfl | rfl
    · simp
    · by_cases hm : ULift.up (WithZero.coe m.down.1) = fs
      · rcases m with ⟨⟨S, a⟩⟩
        exact hr S a hm.symm
      · have hpr : prHom fs (MonoidAlgebra.single m 1) = 0 :=
          pr_ne_fiber (Ne.symm hm) (el_mem_fiber m.down.1 m.down.2)
        rw [← hfr.1, ← hgr.1, hpr, map_zero, map_zero]

private lemma arrMulRun_mul (f g : G0.Arr) {u v : El1}
    (hu : u ∈ fiberSG f.src) (hv : v ∈ fiberSG g.src) :
    arrMulRun f g (u * v) = f.run u * g.run v := by
  cases h1 : f.src with | up x1 =>
  cases h2 : g.src with | up x2 =>
  rw [h1] at hu; rw [h2] at hv
  cases x1 with
  | zero =>
    have h0 : u = 0 := hu
    simp [h0]
  | coe S1 =>
    cases x2 with
    | zero =>
      have h0 : v = 0 := hv
      simp [h0]
    | coe S2 =>
      have hu' : u = ∑ a : BasisEl S1, u.coeff (ULift.up ⟨S1, a⟩) • el S1 a :=
        congrArg Subtype.val ((fiberEquiv S1).left_inv ⟨u, hu⟩).symm
      have hv' : v = ∑ b : BasisEl S2, v.coeff (ULift.up ⟨S2, b⟩) • el S2 b :=
        congrArg Subtype.val ((fiberEquiv S2).left_inv ⟨v, hv⟩).symm
      conv_lhs => rw [hu', hv']
      conv_rhs => rw [hu', hv']
      rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases f2_eq_zero_or_one (u.coeff (ULift.up ⟨S1, a⟩)) with ha | ha <;>
      rcases f2_eq_zero_or_one (v.coeff (ULift.up ⟨S2, b⟩)) with hb | hb <;>
      simp [ha, hb, el_mul, arrMulRun_el f g h1 h2 a b]

private lemma arrMul_assoc (f g h : G0.Arr) :
    arrMul (arrMul f g) h = arrMul f (arrMul g h) := by
  apply arr_ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  intro S a hS
  cases h1 : f.src with | up x1 =>
  cases h2 : g.src with | up x2 =>
  cases h3 : h.src with | up x3 =>
  cases x1 with
  | zero =>
    simp [arrMul, h1] at hS
    have : (0 : WithZero Shape) = WithZero.coe S := congrArg ULift.down hS
    exact absurd this (by simp)
  | coe S1 =>
    cases x2 with
    | zero =>
      simp [arrMul, h1, h2] at hS
      have : (0 : WithZero Shape) = WithZero.coe S := congrArg ULift.down hS
      exact absurd this (by simp)
    | coe S2 =>
      cases x3 with
      | zero =>
        simp [arrMul, h1, h2, h3] at hS
        have : (0 : WithZero Shape) = WithZero.coe S := congrArg ULift.down hS
        exact absurd this (by simp)
      | coe S3 =>
        have hSeq : (S1 * S2) * S3 = S := by
          simp only [arrMul, h1, h2, h3] at hS
          exact WithZero.coe_inj.mp (congrArg ULift.down hS)
        subst hSeq
        let a12 := basisLeft a
        let a3 := basisRight a
        let a1 := basisLeft a12
        let a2 := basisRight a12
        have ha : a = basisMul (basisMul a1 a2) a3 := by
          rw [basisMul_left_right, basisMul_left_right]
        rw [ha]
        change arrMulRun (arrMul f g) h (el ((S1 * S2) * S3) (basisMul (basisMul a1 a2) a3)) =
               arrMulRun f (arrMul g h) (el ((S1 * S2) * S3) (basisMul (basisMul a1 a2) a3))
        have hLHS : arrMulRun (arrMul f g) h (el ((S1 * S2) * S3) (basisMul (basisMul a1 a2) a3)) =
            (f.run (el S1 a1) * g.run (el S2 a2)) * h.run (el S3 a3) := by
          rw [arrMulRun_el (arrMul f g) h (by simp [arrMul, h1, h2]; rfl) h3 (basisMul a1 a2) a3]
          change arrMulRun f g (el (S1 * S2) (basisMul a1 a2)) * h.run (el S3 a3) = _
          rw [arrMulRun_el f g h1 h2 a1 a2]
        have hRHS : arrMulRun f (arrMul g h) (el ((S1 * S2) * S3) (basisMul (basisMul a1 a2) a3)) =
            f.run (el S1 a1) * (g.run (el S2 a2) * h.run (el S3 a3)) := by
          have heq : el ((S1 * S2) * S3) (basisMul (basisMul a1 a2) a3) =
              el S1 a1 * (el S2 a2 * el S3 a3) := by
            rw [← el_mul, ← el_mul, mul_assoc]
          rw [heq, arrMulRun_mul f (arrMul g h) (by rw [h1]; exact el_mem_fiber S1 a1)
            (by
              change el S2 a2 * el S3 a3 ∈ fiberSG (g.src * h.src)
              rw [h2, h3]
              exact mul_mem_fiber (el_mem_fiber S2 a2) (el_mem_fiber S3 a3))]
          congr 1
          change arrMulRun g h (el S2 a2 * el S3 a3) = _
          rw [el_mul, arrMulRun_el g h h2 h3 a2 a3]
        rw [hLHS, hRHS, mul_assoc]

private lemma arrMul_one_mul (f : G0.Arr) : arrMul ((1 : G0.Ob).id) f = f := by
  refine arr_ext (one_mul _) (one_mul _) fun S a hS => ?_
  have hf : f.src = ULift.up (WithZero.coe S) := by
    simpa [arrMul, Ob.id, one_mul] using hS
  have ha : el S a = el 1 basisOne * el S a := by
    rw [el_mul]
    exact congrArg (fun x => MonoidAlgebra.single (ULift.up x) (1 : F2)) (one_mul (⟨S, a⟩ : BM)).symm
  change arrMulRun (1 : G0.Ob).id f (el S a) = f.run (el S a)
  rw [ha, arrMulRun_mul (1 : G0.Ob).id f (el_mem_fiber 1 basisOne) (by rw [hf]; exact el_mem_fiber S a)]
  have hid : ((1 : G0.Ob).id).run (el 1 basisOne) = 1 := by
    change prHom (1 : Ob1) (el 1 basisOne) = 1
    rw [pr_self_fiber (1 : Ob1) (el_mem_fiber 1 basisOne)]
    rfl
  rw [hid, one_mul]
  exact congrArg f.run ha

private lemma arrMul_mul_one (f : G0.Arr) : arrMul f ((1 : G0.Ob).id) = f := by
  refine arr_ext (mul_one _) (mul_one _) fun S a hS => ?_
  have hf : f.src = ULift.up (WithZero.coe S) := by
    simpa [arrMul, Ob.id, mul_one] using hS
  have ha : el S a = el S a * el 1 basisOne := by
    rw [el_mul]
    exact congrArg (fun x => MonoidAlgebra.single (ULift.up x) (1 : F2)) (mul_one (⟨S, a⟩ : BM)).symm
  change arrMulRun f (1 : G0.Ob).id (el S a) = f.run (el S a)
  rw [ha, arrMulRun_mul f (1 : G0.Ob).id (by rw [hf]; exact el_mem_fiber S a) (el_mem_fiber 1 basisOne)]
  have hid : ((1 : G0.Ob).id).run (el 1 basisOne) = 1 := by
    change prHom (1 : Ob1) (el 1 basisOne) = 1
    rw [pr_self_fiber (1 : Ob1) (el_mem_fiber 1 basisOne)]
    rfl
  rw [hid, mul_one]
  exact congrArg f.run ha

private instance : Monoid G0.Arr where
  one := (1 : G0.Ob).id
  mul := arrMul
  mul_assoc := arrMul_assoc
  one_mul := arrMul_one_mul
  mul_one := arrMul_mul_one

private def braidRun (X Y : G0.Ob) : El1 →+ El1 :=
  (Finsupp.liftAddHom (fun (m : BM1) => smulHom (
    match X.down, Y.down with
    | (some S1 : Option Shape), (some S2 : Option Shape) =>
      if hm : m.down.1 = S1 * S2 then
        let b : BasisEl (S1 * S2) := hm ▸ m.down.2
        el (S2 * S1) (basisMul (basisRight b) (basisLeft b))
      else 0
    | _, _ => 0))).comp coeffHom

private lemma braidRun_el (S1 S2 : Shape) (a : BasisEl S1) (b : BasisEl S2) :
    braidRun (ULift.up (WithZero.coe S1)) (ULift.up (WithZero.coe S2))
      (el (S1 * S2) (basisMul a b)) = el (S2 * S1) (basisMul b a) := by
  unfold braidRun
  simp only [AddMonoidHom.comp_apply, coeffHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    el, MonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single, smulHom,
    ↓reduceDIte, one_smul, basisLeft_mul, basisRight_mul]

private lemma braidRun_mem (X Y : G0.Ob) :
    braidRun X Y ∈ arrowsSG (X * Y) (Y * X) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · induction e using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single m c =>
      by_cases h : ULift.up (WithZero.coe m.down.1) = X * Y
      · have hpr : prHom (X * Y) (MonoidAlgebra.single m c) = MonoidAlgebra.single m c := by
          cases hmul : X * Y with | up z =>
          cases z with
          | zero => rw [hmul] at h; cases h
          | coe S =>
            have hS : m.down.1 = S := by
              rw [hmul] at h; exact WithZero.coe_inj.mp (congrArg ULift.down h)
            apply MonoidAlgebra.ext; ext k
            by_cases hk : k = m
            · subst hk; simp [prHom, hS]
            · by_cases hc : k.down.1 = S <;>
                simp [prHom, hc, Finsupp.single_eq_of_ne hk]
        rw [hpr]
      · have hpr : prHom (X * Y) (MonoidAlgebra.single m c) = 0 := by
          cases hmul : X * Y with | up z =>
          cases z with
          | zero => rfl
          | coe S =>
            have hS : m.down.1 ≠ S := fun heq => h (by rw [hmul, heq])
            apply MonoidAlgebra.ext; ext k
            by_cases hk : k = m
            · subst hk; simp [prHom, hS]
            · by_cases hc : k.down.1 = S <;>
                simp [prHom, hc, Finsupp.single_eq_of_ne hk]
        rw [hpr, map_zero]
        unfold braidRun
        simp only [AddMonoidHom.comp_apply, coeffHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          MonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single, smulHom]
        cases X with | up x1 =>
        cases Y with | up x2 =>
        cases x1 with
        | zero => simp
        | coe S1 =>
          cases x2 with
          | zero => simp
          | coe S2 =>
            have hm : m.down.1 ≠ S1 * S2 := fun heq => h (by rw [heq]; rfl)
            simp [hm]
  · induction e using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    | single m c =>
      unfold braidRun
      simp only [AddMonoidHom.comp_apply, coeffHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        MonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single, smulHom]
      cases X with | up x1 =>
      cases Y with | up x2 =>
      cases x1 with
      | zero => simp
      | coe S1 =>
        cases x2 with
        | zero => simp
        | coe S2 =>
          by_cases hm : m.down.1 = S1 * S2
          · simp only [hm, ↓reduceDIte]
            rcases f2_eq_zero_or_one c with rfl | rfl
            · simp
            · rw [one_smul]; exact el_mem_fiber (S2 * S1) _
          · simp only [hm, ↓reduceDIte, smul_zero]; exact AddSubgroup.zero_mem _

private def braidArr (X Y : G0.Ob) : G0.Arr :=
  ⟨X * Y, Y * X, braidRun X Y, braidRun_mem X Y⟩

private lemma braidRun_mul (X Y : G0.Ob) {u v : El1}
    (hu : u ∈ fiberSG X) (hv : v ∈ fiberSG Y) :
    braidRun X Y (u * v) = v * u := by
  cases X with | up x1 =>
  cases Y with | up x2 =>
  cases x1 with
  | zero => have h0 : u = 0 := hu; simp [h0]
  | coe S1 =>
    cases x2 with
    | zero => have h0 : v = 0 := hv; simp [h0]
    | coe S2 =>
      have hu' : u = ∑ a : BasisEl S1, u.coeff (ULift.up ⟨S1, a⟩) • el S1 a :=
        congrArg Subtype.val ((fiberEquiv S1).left_inv ⟨u, hu⟩).symm
      have hv' : v = ∑ b : BasisEl S2, v.coeff (ULift.up ⟨S2, b⟩) • el S2 b :=
        congrArg Subtype.val ((fiberEquiv S2).left_inv ⟨v, hv⟩).symm
      conv_lhs => rw [hu', hv']
      conv_rhs => rw [hu', hv']
      rw [Finset.sum_mul, map_sum]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.mul_sum, map_sum]
      conv_rhs =>
        rw [Finset.sum_mul]
        arg 2; ext b
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rcases f2_eq_zero_or_one (u.coeff (ULift.up ⟨S1, a⟩)) with ha | ha <;>
      rcases f2_eq_zero_or_one (v.coeff (ULift.up ⟨S2, b⟩)) with hb | hb <;>
      simp [ha, hb, el_mul, braidRun_el S1 S2 a b]

private instance : G0.Tensor where
  braid := braidArr
  src_mul _ _ := rfl
  tgt_mul _ _ := rfl
  id_one := rfl
  id_mul X Y := by
    refine arr_ext rfl rfl fun S a hS => ?_
    have hS' : X * Y = ULift.up (WithZero.coe S) := hS
    cases X with | up x1 =>
    cases Y with | up x2 =>
    cases x1 with
    | zero =>
      have : (0 : WithZero Shape) * x2 = WithZero.coe S := congrArg ULift.down hS'
      simp at this
    | coe S1 =>
      cases x2 with
      | zero =>
        have : WithZero.coe S1 * (0 : WithZero Shape) = WithZero.coe S := congrArg ULift.down hS'
        simp at this
      | coe S2 =>
        have hSeq : S1 * S2 = S := WithZero.coe_inj.mp (congrArg ULift.down hS')
        subst hSeq
        let X1 : G0.Ob := ULift.up (WithZero.coe S1)
        let X2 : G0.Ob := ULift.up (WithZero.coe S2)
        let a1 := basisLeft a
        let a2 := basisRight a
        rw [← basisMul_left_right a]
        change prHom (X1 * X2) (el (S1 * S2) (basisMul a1 a2)) =
          arrMulRun (Ob.id (C := G0) X1) (Ob.id (C := G0) X2) (el (S1 * S2) (basisMul a1 a2))
        rw [pr_self_fiber (X1 * X2) (el_mem_fiber (S1 * S2) (basisMul a1 a2)),
            arrMulRun_el (Ob.id (C := G0) X1) (Ob.id (C := G0) X2) rfl rfl a1 a2]
        change el (S1 * S2) (basisMul a1 a2) = prHom X1 (el S1 a1) * prHom X2 (el S2 a2)
        rw [pr_self_fiber X1 (el_mem_fiber S1 a1), pr_self_fiber X2 (el_mem_fiber S2 a2), el_mul]
  comp_mul_comp {f g h k} hfg hhk := by
    refine arr_ext rfl rfl fun S a hS => ?_
    have hS' : g.src * k.src = ULift.up (WithZero.coe S) := hS
    cases h1 : g.src with | up x1 =>
    cases h2 : k.src with | up x2 =>
    cases x1 with
    | zero =>
      rw [h1] at hS'
      exact absurd (congrArg ULift.down hS') (by simp)
    | coe S1 =>
      cases x2 with
      | zero =>
        rw [h1, h2] at hS'
        exact absurd (congrArg ULift.down hS') (by simp)
      | coe S2 =>
        have hSeq : S1 * S2 = S := by
          rw [h1, h2] at hS'
          exact WithZero.coe_inj.mp (congrArg ULift.down hS')
        subst hSeq
        rw [← basisMul_left_right a]
        change arrMulRun (Arr.comp f g) (Arr.comp h k) (el (S1 * S2) (basisMul (basisLeft a) (basisRight a))) =
          arrMulRun f h (arrMulRun g k (el (S1 * S2) (basisMul (basisLeft a) (basisRight a))))
        rw [arrMulRun_el (Arr.comp f g) (Arr.comp h k) h1 h2,
            arrMulRun_el g k h1 h2]
        rw [arrMulRun_mul f h (hfg ▸ g.good.2 _) (hhk ▸ k.good.2 _)]
        rfl
  addMul {f g} p h := by
    refine arr_ext rfl rfl fun S a hS => ?_
    have hS' : f.src * h.src = ULift.up (WithZero.coe S) := hS
    cases h1 : f.src with | up x1 =>
    cases h2 : h.src with | up x2 =>
    cases x1 with
    | zero =>
      rw [h1] at hS'
      exact absurd (congrArg ULift.down hS') (by simp)
    | coe S1 =>
      cases x2 with
      | zero =>
        rw [h1, h2] at hS'
        exact absurd (congrArg ULift.down hS') (by simp)
      | coe S2 =>
        have hSeq : S1 * S2 = S := by
          rw [h1, h2] at hS'
          exact WithZero.coe_inj.mp (congrArg ULift.down hS')
        subst hSeq
        rw [← basisMul_left_right a]
        have hadd : (f + g).run (el S1 (basisLeft a)) =
            f.run (el S1 (basisLeft a)) + g.run (el S1 (basisLeft a)) := by
          change f.run (el S1 (basisLeft a)) +
            prHom f.tgt (g.run (prHom f.src (el S1 (basisLeft a)))) = _
          rw [h1, pr_self_fiber _ (el_mem_fiber S1 (basisLeft a)),
              pr_self_fiber f.tgt (p.tgt ▸ g.good.2 _)]
        have hpr : prHom (f.src * h.src) (el (S1 * S2) (basisMul (basisLeft a) (basisRight a))) =
            el (S1 * S2) (basisMul (basisLeft a) (basisRight a)) := by
          rw [h1, h2]
          exact pr_self_fiber _ (el_mem_fiber (S1 * S2) _)
        change arrMulRun (f + g) h (el (S1 * S2) (basisMul (basisLeft a) (basisRight a))) =
          arrMulRun f h (el (S1 * S2) (basisMul (basisLeft a) (basisRight a))) +
          prHom (f.tgt * h.tgt) (arrMulRun g h (prHom (f.src * h.src)
            (el (S1 * S2) (basisMul (basisLeft a) (basisRight a)))))
        rw [arrMulRun_el (f + g) h h1 h2, arrMulRun_el f h h1 h2, hpr,
            arrMulRun_el g h (p.src.symm.trans h1) h2,
            pr_self_fiber (f.tgt * h.tgt) (p.tgt ▸ mul_mem_fiber (g.good.2 _) (h.good.2 _)),
            hadd, add_mul]
  braid_on X Y := ⟨rfl, rfl⟩
  braid_braid X Y := by
    refine arr_ext rfl rfl fun S a hS => ?_
    have hS' : Y * X = ULift.up (WithZero.coe S) := hS
    cases X with | up x1 =>
    cases Y with | up x2 =>
    cases x1 with
    | zero =>
      have : x2 * (0 : WithZero Shape) = WithZero.coe S := congrArg ULift.down hS'
      simp at this
    | coe S1 =>
      cases x2 with
      | zero =>
        have : (0 : WithZero Shape) * WithZero.coe S1 = WithZero.coe S := congrArg ULift.down hS'
        simp at this
      | coe S2 =>
        have hSeq : S2 * S1 = S := WithZero.coe_inj.mp (congrArg ULift.down hS')
        subst hSeq
        let X1 : G0.Ob := ULift.up (WithZero.coe S1)
        let X2 : G0.Ob := ULift.up (WithZero.coe S2)
        let a1 := basisLeft a
        let a2 := basisRight a
        rw [← basisMul_left_right a]
        change braidRun X1 X2 (braidRun X2 X1 (el (S2 * S1) (basisMul a1 a2))) =
          prHom (X2 * X1) (el (S2 * S1) (basisMul a1 a2))
        rw [braidRun_el S2 S1 a1 a2, braidRun_el S1 S2 a2 a1,
            pr_self_fiber (X2 * X1) (el_mem_fiber (S2 * S1) (basisMul a1 a2))]
  braid_nat f g := by
    refine arr_ext rfl rfl fun S a hS => ?_
    have hS' : f.src * g.src = ULift.up (WithZero.coe S) := hS
    cases h1 : f.src with | up x1 =>
    cases h2 : g.src with | up x2 =>
    cases x1 with
    | zero =>
      rw [h1] at hS'
      exact absurd (congrArg ULift.down hS') (by simp)
    | coe S1 =>
      cases x2 with
      | zero =>
        rw [h1, h2] at hS'
        exact absurd (congrArg ULift.down hS') (by simp)
      | coe S2 =>
        have hSeq : S1 * S2 = S := by
          rw [h1, h2] at hS'
          exact WithZero.coe_inj.mp (congrArg ULift.down hS')
        subst hSeq
        rw [← basisMul_left_right a]
        change braidRun f.tgt g.tgt (arrMulRun f g (el (S1 * S2) (basisMul (basisLeft a) (basisRight a)))) =
          arrMulRun g f (braidRun (ULift.up (WithZero.coe S1)) (ULift.up (WithZero.coe S2))
            (el (S1 * S2) (basisMul (basisLeft a) (basisRight a))))
        rw [arrMulRun_el f g h1 h2, braidRun_mul f.tgt g.tgt (f.good.2 _) (g.good.2 _),
            braidRun_el S1 S2, arrMulRun_el g f h2 h1]
  braid_mul X Y Z := by
    refine arr_ext (mul_assoc X Y Z) (by change Z * (X * Y) = (Z * X) * Y; exact (mul_assoc Z X Y).symm) fun S a hS => ?_
    have hS' : (X * Y) * Z = ULift.up (WithZero.coe S) := hS
    cases X with | up x1 =>
    cases Y with | up x2 =>
    cases Z with | up x3 =>
    cases x1 with
    | zero =>
      have : (0 : WithZero Shape) * x2 * x3 = WithZero.coe S := congrArg ULift.down hS'
      simp at this
    | coe S1 =>
      cases x2 with
      | zero =>
        have : WithZero.coe S1 * (0 : WithZero Shape) * x3 = WithZero.coe S := congrArg ULift.down hS'
        simp at this
      | coe S2 =>
        cases x3 with
        | zero =>
          have : WithZero.coe S1 * WithZero.coe S2 * (0 : WithZero Shape) = WithZero.coe S :=
            congrArg ULift.down hS'
          simp at this
        | coe S3 =>
          have hSeq : (S1 * S2) * S3 = S := WithZero.coe_inj.mp (congrArg ULift.down hS')
          subst hSeq
          let X1 : G0.Ob := ULift.up (WithZero.coe S1)
          let X2 : G0.Ob := ULift.up (WithZero.coe S2)
          let X3 : G0.Ob := ULift.up (WithZero.coe S3)
          let a12 := basisLeft a
          let a3 := basisRight a
          let a1 := basisLeft a12
          let a2 := basisRight a12
          have ha : a = basisMul (basisMul a1 a2) a3 := by
            rw [basisMul_left_right, basisMul_left_right]
          rw [ha]
          have hLHS : braidRun (X1 * X2) X3
              (el ((S1 * S2) * S3) (basisMul (basisMul a1 a2) a3)) =
              el S3 a3 * el S1 a1 * el S2 a2 := by
            change braidRun (ULift.up (WithZero.coe (S1 * S2))) (ULift.up (WithZero.coe S3))
              (el ((S1 * S2) * S3) (basisMul (basisMul a1 a2) a3)) = _
            rw [braidRun_el (S1 * S2) S3 (basisMul a1 a2) a3, ← el_mul, ← el_mul, mul_assoc]
          have hRHS : arrMulRun (braidArr X1 X3) (Ob.id (C := G0) X2)
              (arrMulRun (Ob.id (C := G0) X1) (braidArr X2 X3)
                (el ((S1 * S2) * S3) (basisMul (basisMul a1 a2) a3))) =
              el S3 a3 * el S1 a1 * el S2 a2 := by
            have heq : el ((S1 * S2) * S3) (basisMul (basisMul a1 a2) a3) =
                el S1 a1 * (el S2 a2 * el S3 a3) := by
              rw [← el_mul, ← el_mul, mul_assoc]
            rw [heq, arrMulRun_mul (Ob.id (C := G0) X1) (braidArr X2 X3) (el_mem_fiber S1 a1)
              (mul_mem_fiber (el_mem_fiber S2 a2) (el_mem_fiber S3 a3))]
            have hid1 : (Ob.id (C := G0) X1).run (el S1 a1) = el S1 a1 :=
              pr_self_fiber X1 (el_mem_fiber S1 a1)
            rw [hid1]
            change arrMulRun (braidArr X1 X3) (Ob.id (C := G0) X2)
              (el S1 a1 * braidRun X2 X3 (el S2 a2 * el S3 a3)) = _
            rw [braidRun_mul X2 X3 (el_mem_fiber S2 a2) (el_mem_fiber S3 a3), ← mul_assoc]
            rw [arrMulRun_mul (braidArr X1 X3) (Ob.id (C := G0) X2)
              (mul_mem_fiber (el_mem_fiber S1 a1) (el_mem_fiber S3 a3))
              (el_mem_fiber S2 a2)]
            have hid2 : (Ob.id (C := G0) X2).run (el S2 a2) = el S2 a2 :=
              pr_self_fiber X2 (el_mem_fiber S2 a2)
            rw [hid2]
            change braidRun X1 X3 (el S1 a1 * el S3 a3) * el S2 a2 = _
            rw [braidRun_mul X1 X3 (el_mem_fiber S1 a1) (el_mem_fiber S3 a3)]
          change braidRun (X1 * X2) X3 _ =
            arrMulRun (braidArr X1 X3) (Ob.id (C := G0) X2)
              (arrMulRun (Ob.id (C := G0) X1) (braidArr X2 X3) _)
          rw [hLHS, hRHS]

/-! ### 8. Biexact for G0 -/

private def sliceEl {S1 S2 : Shape} (w : El1) (b : BasisEl S2) : El1 :=
  ∑ a : BasisEl S1, w.coeff (ULift.up ⟨S1 * S2, basisMul a b⟩) • el S1 a

private lemma sliceEl_mem {S1 S2 : Shape} (w : El1) (b : BasisEl S2) :
    sliceEl (S1 := S1) w b ∈ fiberSG (ULift.up (WithZero.coe S1)) :=
  AddSubgroup.sum_mem _ fun a _ => by
    rcases f2_eq_zero_or_one (w.coeff (ULift.up ⟨S1 * S2, basisMul a b⟩)) with h | h
    · simp [h]
    · rw [h, one_smul]; exact el_mem_fiber S1 a

private lemma sum_sliceEl_eq {S1 S2 : Shape} {w : El1}
    (hw : w ∈ fiberSG (ULift.up (WithZero.coe (S1 * S2)))) :
    ∑ b : BasisEl S2, sliceEl (S1 := S1) w b * el S2 b = w := by
  have hw' := congrArg Subtype.val ((fiberEquiv (S1 * S2)).left_inv ⟨w, hw⟩)
  change ∑ c : BasisEl (S1 * S2), w.coeff (ULift.up ⟨S1 * S2, c⟩) • el (S1 * S2) c = w at hw'
  conv_rhs => rw [← hw']
  rw [← Fintype.sum_equiv (basisMulEquiv S1 S2)
    (fun p => w.coeff (ULift.up ⟨S1 * S2, basisMul p.1 p.2⟩) • el (S1 * S2) (basisMul p.1 p.2))
    (fun c => w.coeff (ULift.up ⟨S1 * S2, c⟩) • el (S1 * S2) c) (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [sliceEl, Finset.sum_mul, smul_mul_assoc, el_mul]

private lemma sum_mul_el_eq_zero_iff {S1 S2 : Shape} {v : BasisEl S2 → El1}
    (hv : ∀ b, v b ∈ fiberSG (ULift.up (WithZero.coe S1))) :
    (∑ b : BasisEl S2, v b * el S2 b = 0) ↔ ∀ b, v b = 0 := by
  constructor
  · intro h b
    have hsub : (⟨v b, hv b⟩ : toSubmod (fiberSG (ULift.up (WithZero.coe S1)))) = 0 := by
      apply (fiberEquiv S1).injective
      funext a
      have hcoeff : (∑ b' : BasisEl S2, v b' * el S2 b').coeff
          (ULift.up ⟨S1 * S2, basisMul a b⟩) = 0 := by
        rw [h]; rfl
      rw [coeff_finset_sum] at hcoeff
      have hterm : ∀ b' : BasisEl S2,
          (v b' * el S2 b').coeff (ULift.up ⟨S1 * S2, basisMul a b⟩) =
          if b' = b then (v b).coeff (ULift.up ⟨S1, a⟩) else 0 := by
        intro b'
        have hvb' : v b' = ∑ a' : BasisEl S1, (v b').coeff (ULift.up ⟨S1, a'⟩) • el S1 a' :=
          congrArg Subtype.val ((fiberEquiv S1).left_inv ⟨v b', hv b'⟩).symm
        rw [hvb', Finset.sum_mul, coeff_finset_sum]
        by_cases hbb : b' = b
        · subst hbb
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single a]
          · rw [smul_mul_assoc, el_mul]; simp [el]
          · intro a' _ ha'
            rw [smul_mul_assoc, el_mul]
            have hne : (ULift.up ⟨S1 * S2, basisMul a' b'⟩ : BM1) ≠
                ULift.up ⟨S1 * S2, basisMul a b'⟩ := by
              intro heq
              have h1 := congrArg ULift.down heq
              have h2 : basisMul a' b' = basisMul a b' := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
              exact ha' (by simpa [basisLeft_mul] using congrArg basisLeft h2)
            simp [el, Finsupp.single_eq_of_ne hne.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · simp only [hbb, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro a' _
          rw [smul_mul_assoc, el_mul]
          have hne : (ULift.up ⟨S1 * S2, basisMul a' b'⟩ : BM1) ≠
              ULift.up ⟨S1 * S2, basisMul a b⟩ := by
            intro heq
            have h1 := congrArg ULift.down heq
            have h2 : basisMul a' b' = basisMul a b := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
            exact hbb (by simpa [basisRight_mul] using congrArg basisRight h2)
          simp [el, Finsupp.single_eq_of_ne hne.symm]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
      exact hcoeff
    exact congrArg Subtype.val hsub
  · intro h; simp [h]

private instance : G0.Biexact where
  flat X f g hfg := by
    refine ⟨by change f.tgt * X = g.src * X; rw [hfg.mid], ?_⟩
    cases X with | up x =>
    cases x with
    | zero =>
      have hf0 : (f * Ob.id (C := G0) (0 : G0.Ob)).im = ⊥ := by
        apply Cut.sg_injective; apply le_antisymm _ bot_le
        rintro _ ⟨u, _, rfl⟩
        have hmem := (f * Ob.id (C := G0) (0 : G0.Ob)).good.2 u
        have h0 : (f * Ob.id (C := G0) (0 : G0.Ob)).tgt = 0 := by change f.tgt * 0 = 0; exact mul_zero _
        rw [h0] at hmem; exact hmem
      have hg0 : (g * Ob.id (C := G0) (0 : G0.Ob)).ker = ⊥ := by
        apply Cut.sg_injective; apply le_antisymm _ bot_le
        intro u hu
        have hmem := hu.1
        have h0 : (g * Ob.id (C := G0) (0 : G0.Ob)).src = 0 := by change g.src * 0 = 0; exact mul_zero _
        rw [h0] at hmem; exact hmem
      change (f * Ob.id (C := G0) (0 : G0.Ob)).im = (g * Ob.id (C := G0) (0 : G0.Ob)).ker
      rw [hf0, hg0]
    | coe SX =>
      let X0 : G0.Ob := ULift.up (WithZero.coe SX)
      cases hB : g.src with | up xb =>
      cases xb with
      | zero =>
        have hf0 : (f * Ob.id (C := G0) X0).im = ⊥ := by
          apply Cut.sg_injective; apply le_antisymm _ bot_le
          rintro _ ⟨u, _, rfl⟩
          have hmem := (f * Ob.id (C := G0) X0).good.2 u
          have h0 : (f * Ob.id (C := G0) X0).tgt = 0 := by
            change f.tgt * X0 = 0; rw [hfg.mid, hB]; exact zero_mul _
          rw [h0] at hmem; exact hmem
        have hg0 : (g * Ob.id (C := G0) X0).ker = ⊥ := by
          apply Cut.sg_injective; apply le_antisymm _ bot_le
          intro u hu
          have hmem := hu.1
          have h0 : (g * Ob.id (C := G0) X0).src = 0 := by
            change g.src * X0 = 0; rw [hB]; exact zero_mul _
          rw [h0] at hmem; exact hmem
        change (f * Ob.id (C := G0) X0).im = (g * Ob.id (C := G0) X0).ker
        rw [hf0, hg0]
      | coe SB =>
        apply Cut.sg_injective; ext w
        cases hC : g.tgt with | up xc =>
        have hA_im : ∀ y ∈ fiberSG (ULift.up (WithZero.coe SB)),
            (∃ u ∈ fiberSG f.src, f.run u = y) ↔ g.run y = 0 := by
          intro y hy
          have h1 : y ∈ f.im.sg ↔ y ∈ g.ker.sg := by rw [hfg.eq]
          have hbot : ∀ z : El1, z ∈ (⊥ : G0.Cut).sg ↔ z = 0 := fun _ => AddSubgroup.mem_bot
          simpa [Arr.im, Arr.ker, Arr.map, Arr.comap, Ob.full, hB, hy, hbot] using h1
        have hXid : ∀ b : BasisEl SX, (Ob.id (C := G0) X0).run (el SX b) = el SX b :=
          fun b => pr_self_fiber X0 (el_mem_fiber SX b)
        change w ∈ (f * Ob.id (C := G0) X0).im.sg ↔ w ∈ (g * Ob.id (C := G0) X0).ker.sg
        constructor
        · rintro ⟨u, hu, rfl⟩
          refine ⟨?_, ?_⟩
          · have hmem : (f * Ob.id (C := G0) X0).run u ∈ fiberSG (f.tgt * X0) :=
              (f * Ob.id (C := G0) X0).good.2 u
            change (f * Ob.id (C := G0) X0).run u ∈ fiberSG (g.src * X0)
            rwa [← hfg.mid]
          · change arrMulRun g (Ob.id (C := G0) X0) (arrMulRun f (Ob.id (C := G0) X0) u) = 0
            have hu0 : u ∈ fiberSG (f.src * X0) := hu
            cases hA : f.src with | up xa =>
            cases xa with
            | zero =>
              have h0 : f.src * X0 = 0 := by rw [hA]; exact zero_mul _
              rw [h0] at hu0
              have h0' : u = 0 := hu0
              simp [h0']
            | coe SA =>
              have hu' : u ∈ fiberSG (ULift.up (WithZero.coe (SA * SX))) := by
                change u ∈ fiberSG (f.src * ULift.up (WithZero.coe SX)) at hu0
                rw [hA] at hu0
                exact hu0
              rw [← sum_sliceEl_eq hu', map_sum, map_sum]
              apply Finset.sum_eq_zero; intro b _
              rw [arrMulRun_mul f (Ob.id (C := G0) X0) (by rw [hA]; exact sliceEl_mem u b) (el_mem_fiber SX b),
                  hXid b,
                  arrMulRun_mul g (Ob.id (C := G0) X0) (hfg.mid ▸ f.good.2 _) (el_mem_fiber SX b), hXid b]
              have hgf : g.run (f.run (sliceEl u b)) = 0 :=
                (hA_im _ (hB ▸ hfg.mid ▸ f.good.2 _)).mp ⟨sliceEl u b, by rw [hA]; exact sliceEl_mem u b, rfl⟩
              rw [hgf, zero_mul]
        · rintro ⟨hw, hgw⟩
          have hw' : w ∈ fiberSG (ULift.up (WithZero.coe (SB * SX))) := by
            have hw0 : w ∈ fiberSG (g.src * ULift.up (WithZero.coe SX)) := hw
            rw [hB] at hw0
            exact hw0
          have hslices : ∀ b : BasisEl SX, g.run (sliceEl (S1 := SB) w b) = 0 := by
            cases xc with
            | zero =>
              intro b
              have hmem := g.good.2 (sliceEl (S1 := SB) w b)
              rw [hC] at hmem; exact hmem
            | coe SC =>
              have hgw' : ∑ b : BasisEl SX, g.run (sliceEl (S1 := SB) w b) * el SX b = 0 := by
                have h0 : arrMulRun g (Ob.id (C := G0) X0) w = 0 := hgw
                rw [← sum_sliceEl_eq hw', map_sum] at h0
                have hterm : ∀ b : BasisEl SX,
                    arrMulRun g (Ob.id (C := G0) X0) (sliceEl (S1 := SB) w b * el SX b) =
                    g.run (sliceEl (S1 := SB) w b) * el SX b := fun b => by
                  rw [arrMulRun_mul g (Ob.id (C := G0) X0) (by rw [hB]; exact sliceEl_mem w b)
                    (el_mem_fiber SX b), hXid b]
                simp_rw [hterm] at h0
                exact h0
              exact (sum_mul_el_eq_zero_iff (fun b => hC ▸ g.good.2 _)).mp hgw'
          have hex : ∀ b : BasisEl SX, ∃ u ∈ fiberSG f.src, f.run u = sliceEl (S1 := SB) w b :=
            fun b => (hA_im _ (sliceEl_mem w b)).mpr (hslices b)
          choose u hu hfu using hex
          refine ⟨∑ b : BasisEl SX, u b * el SX b,
            AddSubgroup.sum_mem _ fun b _ => mul_mem_fiber (hu b) (el_mem_fiber SX b), ?_⟩
          change arrMulRun f (Ob.id (C := G0) X0) (∑ b : BasisEl SX, u b * el SX b) = w
          rw [map_sum]
          have hterm : ∀ b : BasisEl SX,
              arrMulRun f (Ob.id (C := G0) X0) (u b * el SX b) = sliceEl (S1 := SB) w b * el SX b := fun b => by
            rw [arrMulRun_mul f (Ob.id (C := G0) X0) (hu b) (el_mem_fiber SX b), hfu b, hXid b]
          simp_rw [hterm]
          exact sum_sliceEl_eq hw'

/-! ### 9. Rectangle for G0 -/

private def mulSG (U V : AddSubgroup El1) : AddSubgroup El1 :=
  AddSubgroup.closure { z : El1 | ∃ u ∈ U, ∃ v ∈ V, z = u * v }

private lemma mul_mem_mulSG {U V : AddSubgroup El1} {u v : El1} (hu : u ∈ U) (hv : v ∈ V) :
    u * v ∈ mulSG U V :=
  AddSubgroup.subset_closure ⟨u, hu, v, hv, rfl⟩

private lemma mulSG_le_iff {U V W : AddSubgroup El1} :
    mulSG U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, u * v ∈ W := by
  unfold mulSG
  rw [AddSubgroup.closure_le]
  constructor
  · intro h u hu v hv; exact h ⟨u, hu, v, hv, rfl⟩
  · rintro h _ ⟨u, hu, v, hv, rfl⟩; exact h u hu v hv

private lemma mulSG_assoc (U V W : AddSubgroup El1) :
    mulSG (mulSG U V) W = mulSG U (mulSG V W) := by
  apply le_antisymm
  · rw [mulSG_le_iff]
    intro x hx w hw
    induction hx using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨u, hu, v, hv, rfl⟩
      rw [mul_assoc]; exact mul_mem_mulSG hu (mul_mem_mulSG hv hw)
    | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
  · rw [mulSG_le_iff]
    intro u hu y hy
    induction hy using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨v, hv, w, hw, rfl⟩
      rw [← mul_assoc]; exact mul_mem_mulSG (mul_mem_mulSG hu hv) hw
    | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [mul_neg]; exact AddSubgroup.neg_mem _ ha

private lemma mulSG_one_mul (U : AddSubgroup El1) : mulSG (fiberSG (1 : Ob1)) U = U := by
  apply le_antisymm
  · rw [mulSG_le_iff]
    intro x hx u hu
    have hx' : x = x.coeff (ULift.up ⟨1, basisOne⟩) • (1 : El1) := by
      have h0 : x = ∑ a : BasisEl 1, x.coeff (ULift.up ⟨1, a⟩) • el 1 a :=
        congrArg Subtype.val ((fiberEquiv 1).left_inv ⟨x, hx⟩).symm
      rw [Fintype.sum_eq_single basisOne] at h0
      · exact h0
      · intro a ha
        exfalso; apply ha
        apply BasisEl.ext; funext r
        exact forall₂_nil_right (a.ok r)
    rw [hx']
    rcases f2_eq_zero_or_one (x.coeff (ULift.up ⟨1, basisOne⟩)) with h | h
    · simp [h, U.zero_mem]
    · simp [h, hu]
  · intro u hu
    have h1 : (1 : El1) ∈ fiberSG (1 : Ob1) := el_mem_fiber 1 basisOne
    simpa [one_mul] using mul_mem_mulSG h1 hu

private lemma mulSG_mul_one (U : AddSubgroup El1) : mulSG U (fiberSG (1 : Ob1)) = U := by
  apply le_antisymm
  · rw [mulSG_le_iff]
    intro u hu x hx
    have hx' : x = x.coeff (ULift.up ⟨1, basisOne⟩) • (1 : El1) := by
      have h0 : x = ∑ a : BasisEl 1, x.coeff (ULift.up ⟨1, a⟩) • el 1 a :=
        congrArg Subtype.val ((fiberEquiv 1).left_inv ⟨x, hx⟩).symm
      rw [Fintype.sum_eq_single basisOne] at h0
      · exact h0
      · intro a ha
        exfalso; apply ha
        apply BasisEl.ext; funext r
        exact forall₂_nil_right (a.ok r)
    rw [hx']
    rcases f2_eq_zero_or_one (x.coeff (ULift.up ⟨1, basisOne⟩)) with h | h
    · simp [h, U.zero_mem]
    · simp [h, hu]
  · intro u hu
    have h1 : (1 : El1) ∈ fiberSG (1 : Ob1) := el_mem_fiber 1 basisOne
    simpa [mul_one] using mul_mem_mulSG hu h1

private lemma adm_mulSG {U V : AddSubgroup El1} (hU : admProp U) (hV : admProp V) :
    admProp (mulSG U V) := by
  classical
  rcases hU.2 with ⟨sU, hsU⟩
  rcases hV.2 with ⟨sV, hsV⟩
  refine ⟨fun Z e he => ?_, ⟨sU.biUnion fun X => sV.image fun Y => X * Y, fun e he => ?_⟩⟩
  · induction he using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨u, hu, v, hv, rfl⟩
      rw [← sum_pr_of_bound (hsU u hu), ← sum_pr_of_bound (hsV v hv), Finset.sum_mul]
      simp only [Finset.mul_sum, map_sum]
      refine AddSubgroup.sum_mem _ fun X _ => AddSubgroup.sum_mem _ fun Y _ => ?_
      by_cases hZ : Z = X * Y
      · subst hZ
        rw [pr_self_fiber _ (mul_mem_fiber (pr_mem_fiber X u) (pr_mem_fiber Y v))]
        exact mul_mem_mulSG (hU.1 X u hu) (hV.1 Y v hv)
      · rw [pr_ne_fiber hZ (mul_mem_fiber (pr_mem_fiber X u) (pr_mem_fiber Y v))]
        exact AddSubgroup.zero_mem _
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
  · induction he using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨u, hu, v, hv, rfl⟩
      intro m hm
      rcases coeff_mul_ne_zero (Finsupp.mem_support_iff.mp hm) with ⟨a, ha, b, hb, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨ULift.up (WithZero.coe a.down.1), hsU u hu a ha, ?_⟩
      refine Finset.mem_image.mpr ⟨ULift.up (WithZero.coe b.down.1), hsV v hv b hb, rfl⟩
    | zero => intro m hm; simp at hm
    | add a b _ _ ha hb =>
      intro m hm
      rw [MonoidAlgebra.coeff_add] at hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
      · exact ha m h
      · exact hb m h
    | neg a _ ha =>
      intro m hm
      rw [MonoidAlgebra.coeff_neg, Finsupp.support_neg] at hm
      exact ha m hm

private instance : Monoid G0.Cut where
  one := (1 : G0.Ob).full
  mul U V := ⟨mulSG U.sg V.sg, adm_mulSG U.adm V.adm⟩
  mul_assoc U V W := Cut.sg_injective (mulSG_assoc U.sg V.sg W.sg)
  one_mul U := Cut.sg_injective (mulSG_one_mul U.sg)
  mul_one U := Cut.sg_injective (mulSG_mul_one U.sg)

private instance : G0.Rectangle where
  full_one := rfl
  full_mul X Y := by
    apply Cut.sg_injective; apply le_antisymm
    · cases X with | up x1 =>
      cases Y with | up x2 =>
      cases x1 with
      | zero =>
        change fiberSG (0 : Ob1) ≤ mulSG _ _
        exact bot_le
      | coe S1 =>
        cases x2 with
        | zero =>
          change fiberSG (0 : Ob1) ≤ mulSG _ _
          exact bot_le
        | coe S2 =>
          intro w hw
          have hw' : w = ∑ c : BasisEl (S1 * S2), w.coeff (ULift.up ⟨S1 * S2, c⟩) • el (S1 * S2) c :=
            congrArg Subtype.val ((fiberEquiv (S1 * S2)).left_inv ⟨w, hw⟩).symm
          rw [hw']
          refine AddSubgroup.sum_mem _ fun c _ => ?_
          rcases f2_eq_zero_or_one (w.coeff (ULift.up ⟨S1 * S2, c⟩)) with h | h
          · simp [h]
          · rw [h, one_smul, ← basisMul_left_right c, ← el_mul]
            exact mul_mem_mulSG (el_mem_fiber S1 (basisLeft c)) (el_mem_fiber S2 (basisRight c))
    · change mulSG (fiberSG X) (fiberSG Y) ≤ fiberSG (X * Y)
      rw [mulSG_le_iff]
      intro u hu v hv
      exact mul_mem_fiber hu hv
  bot_mul U := by
    apply Cut.sg_injective; apply le_antisymm _ bot_le
    change mulSG ⊥ U.sg ≤ ⊥
    rw [mulSG_le_iff]
    intro u hu v _
    have h0 : u = 0 := hu
    simp [h0]
  mul_bot U := by
    apply Cut.sg_injective; apply le_antisymm _ bot_le
    change mulSG U.sg ⊥ ≤ ⊥
    rw [mulSG_le_iff]
    intro u _ v hv
    have h0 : v = 0 := hv
    simp [h0]
  sup_mul U V W := by
    apply Cut.sg_injective; apply le_antisymm
    · change mulSG (U.sg ⊔ V.sg) W.sg ≤ mulSG U.sg W.sg ⊔ mulSG V.sg W.sg
      rw [mulSG_le_iff]
      intro x hx w hw
      rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [add_mul]
      exact AddSubgroup.mem_sup.mpr ⟨_, mul_mem_mulSG hu hw, _, mul_mem_mulSG hv hw, rfl⟩
    · refine sup_le ?_ ?_
      · change mulSG U.sg W.sg ≤ mulSG (U.sg ⊔ V.sg) W.sg
        rw [mulSG_le_iff]; intro u hu w hw
        exact mul_mem_mulSG (AddSubgroup.mem_sup_left hu) hw
      · change mulSG V.sg W.sg ≤ mulSG (U.sg ⊔ V.sg) W.sg
        rw [mulSG_le_iff]; intro v hv w hw
        exact mul_mem_mulSG (AddSubgroup.mem_sup_right hv) hw
  mul_sup U V W := by
    apply Cut.sg_injective; apply le_antisymm
    · change mulSG U.sg (V.sg ⊔ W.sg) ≤ mulSG U.sg V.sg ⊔ mulSG U.sg W.sg
      rw [mulSG_le_iff]
      intro u hu x hx
      rcases AddSubgroup.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
      rw [mul_add]
      exact AddSubgroup.mem_sup.mpr ⟨_, mul_mem_mulSG hu hv, _, mul_mem_mulSG hu hw, rfl⟩
    · refine sup_le ?_ ?_
      · change mulSG U.sg V.sg ≤ mulSG U.sg (V.sg ⊔ W.sg)
        rw [mulSG_le_iff]; intro u hu v hv
        exact mul_mem_mulSG hu (AddSubgroup.mem_sup_left hv)
      · change mulSG U.sg W.sg ≤ mulSG U.sg (V.sg ⊔ W.sg)
        rw [mulSG_le_iff]; intro u hu w hw
        exact mul_mem_mulSG hu (AddSubgroup.mem_sup_right hw)
  map_mul {f g U V} hU hV := by
    apply Cut.sg_injective; apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      induction hz using AddSubgroup.closure_induction with
      | mem _ h =>
        rcases h with ⟨u, hu, v, hv, rfl⟩
        change arrMulRun f g (u * v) ∈ mulSG _ _
        rw [arrMulRun_mul f g (hU hu) (hV hv)]
        exact mul_mem_mulSG (AddSubgroup.mem_map.mpr ⟨u, hu, rfl⟩)
          (AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩)
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
      | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
    · change mulSG (U.sg.map f.run) (V.sg.map g.run) ≤ (mulSG U.sg V.sg).map (arrMulRun f g)
      rw [mulSG_le_iff]
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      refine AddSubgroup.mem_map.mpr ⟨u * v, mul_mem_mulSG hu hv, ?_⟩
      exact arrMulRun_mul f g (hU hu) (hV hv)
  map_swap {X Y U V} hU hV := by
    apply Cut.sg_injective; apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      induction hz using AddSubgroup.closure_induction with
      | mem _ h =>
        rcases h with ⟨u, hu, v, hv, rfl⟩
        change braidRun X Y (u * v) ∈ mulSG V.sg U.sg
        rw [braidRun_mul X Y (hU hu) (hV hv)]
        exact mul_mem_mulSG hv hu
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
      | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
    · change mulSG V.sg U.sg ≤ (mulSG U.sg V.sg).map (braidRun X Y)
      rw [mulSG_le_iff]
      intro v hv u hu
      refine AddSubgroup.mem_map.mpr ⟨u * v, mul_mem_mulSG hu hv, ?_⟩
      exact braidRun_mul X Y (hU hu) (hV hv)

/-! ### 10. Tag for G0 -/

private def tagOb (X : G0.Ob) (r : ℝ) : G0.Ob :=
  match obDim X with
  | 0 => ULift.up 0
  | 1 => ULift.up 1
  | k + 2 => ULift.up (WithZero.coe (singleShape r (k + 2) (by omega)))

private lemma obDim_tagOb (X : G0.Ob) (r : ℝ) : obDim (tagOb X r) = obDim X := by
  unfold tagOb
  match h : obDim X with
  | 0 => rfl
  | 1 => exact card_basisEl_one
  | k + 2 => exact card_basisEl_single r (k + 2) (by omega)

private def tagEnter (X : G0.Ob) (r : ℝ) : G0.Arr :=
  let e : toSubmod (fiberSG X) ≃ₗ[F2] toSubmod (fiberSG (tagOb X r)) :=
    Classical.choice (linearEquiv_of_dim_eq (obDim_tagOb X r).symm)
  ⟨X, tagOb X r, mkArrHom X (tagOb X r) e.toLinearMap, mkArrHom_mem X (tagOb X r) e.toLinearMap⟩

private lemma tagEnter_iso (X : G0.Ob) (r : ℝ) : (tagEnter X r).Iso := by
  let e : toSubmod (fiberSG X) ≃ₗ[F2] toSubmod (fiberSG (tagOb X r)) :=
    Classical.choice (linearEquiv_of_dim_eq (obDim_tagOb X r).symm)
  refine ⟨?_, ?_⟩
  · apply Cut.sg_injective; apply le_antisymm _ bot_le
    intro x hx
    have h0 : (e (prSub X x)).1 = 0 := hx.2
    have h1 : prSub X x = 0 := e.injective (by rw [map_zero]; exact Subtype.ext h0)
    have h2 : prHom X x = 0 := congrArg Subtype.val h1
    rw [pr_self_fiber X hx.1] at h2
    exact h2
  · apply Cut.sg_injective; ext y
    change (∃ x ∈ fiberSG X, (e (prSub X x)).1 = y) ↔ y ∈ fiberSG (tagOb X r)
    constructor
    · rintro ⟨x, _, rfl⟩; exact (e (prSub X x)).2
    · intro hy
      let x := e.symm ⟨y, hy⟩
      refine ⟨x.1, x.2, ?_⟩
      rw [prSub_self X x]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

private lemma singleShape_comm {r s : ℝ} (hrs : r ≠ s) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    singleShape r m hm * singleShape s n hn = singleShape s n hn * singleShape r m hm := by
  apply Shape.ext; funext t
  change (singleShape r m hm).f t ++ (singleShape s n hn).f t =
         (singleShape s n hn).f t ++ (singleShape r m hm).f t
  by_cases htr : t = r
  · subst htr; simp [singleShape, hrs]
  · by_cases hts : t = s
    · subst hts; simp [singleShape, hrs.symm]
    · simp [singleShape, htr, hts]

private lemma basisMul_single_comm {r s : ℝ} (hrs : r ≠ s) {m n : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n}
    (a : BasisEl (singleShape r m hm)) (b : BasisEl (singleShape s n hn)) :
    el (singleShape s n hn * singleShape r m hm) (basisMul b a) =
    el (singleShape r m hm * singleShape s n hn) (basisMul a b) := by
  have hS := singleShape_comm hrs m n hm hn
  unfold el
  congr 1; apply congrArg ULift.up
  refine Sigma.ext hS.symm (BasisEl.heq_of_u_eq hS.symm (funext fun t => ?_))
  by_cases htr : t = r
  · subst htr
    have hb : b.u t = [] := forall₂_nil_right (by simpa [singleShape, hrs] using b.ok t)
    simp [basisMul, hb]
  · have ha : a.u t = [] := forall₂_nil_right (by simpa [singleShape, htr] using a.ok t)
    simp [basisMul, ha]

private instance : G0.Tag where
  tagged := tagOb
  enter := tagEnter
  enter_on _ _ := ⟨rfl, rfl⟩
  enter_iso := tagEnter_iso
  apart X Y {r s} hrs := by
    change braidArr (tagOb X r) (tagOb Y s) = Ob.id (C := G0) (tagOb X r * tagOb Y s)
    cases hX : obDim X with
    | zero =>
      have htX : tagOb X r = 0 := by simp [tagOb, hX]; rfl
      rw [htX]
      refine arr_ext rfl (by change tagOb Y s * 0 = 0 * tagOb Y s; simp) fun S _ hS => ?_
      have hS' : (0 : Ob1) * tagOb Y s = ULift.up (WithZero.coe S) := hS
      rw [zero_mul] at hS'
      exact absurd (congrArg ULift.down hS') (by simp)
    | succ nX =>
      cases nX with
      | zero =>
        have htX : tagOb X r = 1 := by simp [tagOb, hX]; rfl
        rw [htX]
        refine arr_ext rfl (by change tagOb Y s * 1 = 1 * tagOb Y s; simp) fun S a hS => ?_
        have hYeq : tagOb Y s = ULift.up (WithZero.coe S) := by
          have hS' : (1 : Ob1) * tagOb Y s = ULift.up (WithZero.coe S) := hS
          simpa using hS'
        rw [hYeq]
        have ha : el S a = el 1 basisOne * el S a := by
          rw [el_mul]
          exact congrArg (fun x => MonoidAlgebra.single (ULift.up x) (1 : F2)) (one_mul (⟨S, a⟩ : BM)).symm
        change braidRun (1 : Ob1) (ULift.up (WithZero.coe S)) (el S a) =
          prHom ((1 : Ob1) * ULift.up (WithZero.coe S)) (el S a)
        rw [ha, braidRun_mul (1 : Ob1) (ULift.up (WithZero.coe S))
          (el_mem_fiber 1 basisOne) (el_mem_fiber S a)]
        have hmem : el 1 basisOne * el S a ∈ fiberSG ((1 : Ob1) * ULift.up (WithZero.coe S)) :=
          mul_mem_fiber (X := (1 : Ob1)) (Y := ULift.up (WithZero.coe S))
            (el_mem_fiber 1 basisOne) (el_mem_fiber S a)
        rw [pr_self_fiber ((1 : Ob1) * ULift.up (WithZero.coe S)) hmem]
        change el S a * (1 : El1) = (1 : El1) * el S a
        simp
      | succ k =>
        let Sx := singleShape r (k + 2) (by omega)
        let Ox : Ob1 := ULift.up (WithZero.coe Sx)
        have htX : tagOb X r = Ox := by simp [tagOb, hX, Ox, Sx]
        cases hY : obDim Y with
        | zero =>
          have htY : tagOb Y s = 0 := by simp [tagOb, hY]; rfl
          rw [htY]
          refine arr_ext rfl (by change 0 * tagOb X r = tagOb X r * 0; simp) fun S _ hS => ?_
          have hS' : tagOb X r * (0 : Ob1) = ULift.up (WithZero.coe S) := hS
          rw [mul_zero] at hS'
          exact absurd (congrArg ULift.down hS') (by simp)
        | succ nY =>
          cases nY with
          | zero =>
            have htY : tagOb Y s = 1 := by simp [tagOb, hY]; rfl
            rw [htX, htY]
            refine arr_ext rfl (by change (1 : Ob1) * Ox = Ox * (1 : Ob1); simp) fun S a hS => ?_
            have hS' : Ox * (1 : Ob1) = ULift.up (WithZero.coe S) := hS
            rw [mul_one] at hS'
            have hSX : Sx = S := WithZero.coe_inj.mp (congrArg ULift.down hS')
            subst hSX
            have ha : el Sx a = el Sx a * el 1 basisOne := by
              rw [el_mul]
              exact congrArg (fun x => MonoidAlgebra.single (ULift.up x) (1 : F2)) (mul_one (⟨Sx, a⟩ : BM)).symm
            change braidRun Ox (1 : Ob1) (el Sx a) = prHom (Ox * (1 : Ob1)) (el Sx a)
            rw [ha, braidRun_mul Ox (1 : Ob1) (el_mem_fiber Sx a) (el_mem_fiber 1 basisOne)]
            have hmem : el Sx a * el 1 basisOne ∈ fiberSG (Ox * (1 : Ob1)) :=
              mul_mem_fiber (X := Ox) (Y := (1 : Ob1)) (el_mem_fiber Sx a) (el_mem_fiber 1 basisOne)
            rw [pr_self_fiber (Ox * (1 : Ob1)) hmem]
            change (1 : El1) * el Sx a = el Sx a * (1 : El1)
            simp
          | succ l =>
            let Sy := singleShape s (l + 2) (by omega)
            let Oy : Ob1 := ULift.up (WithZero.coe Sy)
            have htY : tagOb Y s = Oy := by simp [tagOb, hY, Oy, Sy]
            rw [htX, htY]
            have hS : Sx * Sy = Sy * Sx := singleShape_comm hrs (k + 2) (l + 2) (by omega) (by omega)
            refine arr_ext rfl (by
              change ULift.up (WithZero.coe (Sy * Sx)) = ULift.up (WithZero.coe (Sx * Sy))
              rw [hS]) fun S a hS0 => ?_
            have hSeq : Sx * Sy = S := WithZero.coe_inj.mp (congrArg ULift.down hS0)
            subst hSeq
            let a1 := basisLeft a
            let a2 := basisRight a
            rw [← basisMul_left_right a]
            change braidRun Ox Oy (el (Sx * Sy) (basisMul a1 a2)) =
              prHom (Ox * Oy) (el (Sx * Sy) (basisMul a1 a2))
            rw [braidRun_el Sx Sy a1 a2,
                pr_self_fiber (Ox * Oy) (el_mem_fiber (Sx * Sy) (basisMul a1 a2)),
                basisMul_single_comm hrs a1 a2]

/-! ### 11. Length, Ranked, ProductLength for G0 -/

private def cutDim (U : G0.Cut) : ℕ := Module.finrank F2 (toSubmod U.sg)

private instance : G0.Length where
  eval U := (cutDim U : ℝ)
  zero := by
    have hbot : toSubmod (⊥ : G0.Cut).sg = ⊥ := rfl
    change ((Module.finrank F2 (toSubmod (⊥ : G0.Cut).sg) : ℕ) : ℝ) = 0
    rw [hbot, finrank_bot]
    simp
  val U V := by
    have : Module.Finite F2 (toSubmod U.sg) := finiteDim_adm U.adm
    have : Module.Finite F2 (toSubmod V.sg) := finiteDim_adm V.adm
    have h := Submodule.finrank_sup_add_finrank_inf_eq (toSubmod U.sg) (toSubmod V.sg)
    have hinf : toSubmod (U ⊓ V).sg = toSubmod U.sg ⊓ toSubmod V.sg := rfl
    have hsup : toSubmod (U ⊔ V).sg = toSubmod U.sg ⊔ toSubmod V.sg := by
      ext x
      change x ∈ U.sg ⊔ V.sg ↔ x ∈ toSubmod U.sg ⊔ toSubmod V.sg
      rw [AddSubgroup.mem_sup, Submodule.mem_sup]; rfl
    change ((Module.finrank F2 (toSubmod (U ⊓ V).sg) : ℕ) : ℝ) +
      ((Module.finrank F2 (toSubmod (U ⊔ V).sg) : ℕ) : ℝ) =
      ((Module.finrank F2 (toSubmod U.sg) : ℕ) : ℝ) +
      ((Module.finrank F2 (toSubmod V.sg) : ℕ) : ℝ)
    rw [hinf, hsup]
    exact_mod_cast (add_comm _ _).trans h
  map f {U} hU := by
    have : Module.Finite F2 (toSubmod U.sg) := finiteDim_adm U.adm
    let L : toSubmod U.sg →ₗ[F2] El1 := (toLinMap f.run).comp (toSubmod U.sg).subtype
    have h := LinearMap.finrank_range_add_finrank_ker L
    have hrange : LinearMap.range L = toSubmod (f.map U).sg := by
      ext y
      simp only [LinearMap.mem_range, L, LinearMap.comp_apply, Submodule.coe_subtype]
      change (∃ x : toSubmod U.sg, f.run x.1 = y) ↔ y ∈ U.sg.map f.run
      rw [AddSubgroup.mem_map]
      exact ⟨fun ⟨⟨x, hx⟩, hxy⟩ => ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩⟩
    have hker : Module.finrank F2 (LinearMap.ker L) =
        Module.finrank F2 (toSubmod (U ⊓ f.ker).sg) := by
      let e : LinearMap.ker L ≃ₗ[F2] toSubmod (U ⊓ f.ker).sg := {
        toFun := fun ⟨⟨x, hxU⟩, hfx⟩ => ⟨x, ⟨hxU, ⟨hU hxU, hfx⟩⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, hx.1⟩, hx.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
      exact e.finrank_eq
    change ((Module.finrank F2 (toSubmod (f.map U).sg) : ℕ) : ℝ) +
      ((Module.finrank F2 (toSubmod (U ⊓ f.ker).sg) : ℕ) : ℝ) =
      ((Module.finrank F2 (toSubmod U.sg) : ℕ) : ℝ)
    rw [← hrange, ← hker]
    exact_mod_cast h
  mono U V hUV := by
    have : Module.Finite F2 (toSubmod V.sg) := finiteDim_adm V.adm
    change ((Module.finrank F2 (toSubmod U.sg) : ℕ) : ℝ) ≤
           ((Module.finrank F2 (toSubmod V.sg) : ℕ) : ℝ)
    exact_mod_cast Submodule.finrank_mono (show toSubmod U.sg ≤ toSubmod V.sg from hUV)

private instance : G0.Ranked where
  strict U V hUV := by
    have : Module.Finite F2 (toSubmod V.sg) := finiteDim_adm V.adm
    have hlt : toSubmod U.sg < toSubmod V.sg := lt_of_le_of_ne hUV.le fun heq =>
      hUV.ne (Cut.sg_injective (AddSubgroup.ext fun x => by
        change x ∈ toSubmod U.sg ↔ x ∈ toSubmod V.sg; rw [heq]))
    change ((Module.finrank F2 (toSubmod U.sg) : ℕ) : ℝ) <
           ((Module.finrank F2 (toSubmod V.sg) : ℕ) : ℝ)
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt hlt

private lemma submod_coe_sum {U : Submodule F2 El1} {ι : Type*} (s : Finset ι) (f : ι → U) :
    (∑ i ∈ s, f i : U).1 = ∑ i ∈ s, (f i).1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private instance : G0.ProductLength where
  len_one := by
    change ((Module.finrank F2 (toSubmod (fiberSG (1 : Ob1))) : ℕ) : ℝ) = 1
    rw [finrank_fiber]
    change ((Fintype.card (BasisEl 1) : ℕ) : ℝ) = 1
    rw [card_basisEl_one]; norm_num
  len_mul {X Y U V} hU hV := by
    cases X with | up x1 =>
    cases Y with | up x2 =>
    cases x1 with
    | zero =>
      have hUb : U = ⊥ := le_bot_iff.mp hU
      subst hUb; simp [Rectangle.bot_mul]
    | coe S1 =>
      cases x2 with
      | zero =>
        have hVb : V = ⊥ := le_bot_iff.mp hV
        subst hVb; simp [Rectangle.mul_bot]
      | coe S2 =>
        have : Module.Finite F2 (toSubmod U.sg) := finiteDim_adm U.adm
        have : Module.Finite F2 (toSubmod V.sg) := finiteDim_adm V.adm
        have : Module.Finite F2 (toSubmod (U * V).sg) := finiteDim_adm (U * V).adm
        let bU := Module.finBasis F2 (toSubmod U.sg)
        let bV := Module.finBasis F2 (toSubmod V.sg)
        let p := Module.finrank F2 (toSubmod U.sg)
        let q := Module.finrank F2 (toSubmod V.sg)
        let fam : Fin p × Fin q → toSubmod (U * V).sg :=
          fun ij => ⟨(bU ij.1).1 * (bV ij.2).1, mul_mem_mulSG (bU ij.1).2 (bV ij.2).2⟩
        have hli : LinearIndependent F2 fam := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum : ∑ i : Fin p, ∑ j : Fin q, c (i, j) • ((bU i).1 * (bV j).1) = 0 := by
            have h0 := congrArg Subtype.val hc
            rw [Fintype.sum_prod_type] at h0
            simp only [submod_coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at h0
            exact h0
          have h1 : ∀ a : BasisEl S1, ∑ j : Fin q,
              (∑ i : Fin p, c (i, j) * (bU i).1.coeff (ULift.up ⟨S1, a⟩)) • (bV j).1 = 0 := by
            intro a
            have hmem : ∑ j : Fin q,
                (∑ i : Fin p, c (i, j) * (bU i).1.coeff (ULift.up ⟨S1, a⟩)) • (bV j).1 ∈
                toSubmod (fiberSG (ULift.up (WithZero.coe S2))) :=
              Submodule.sum_mem (toSubmod (fiberSG (ULift.up (WithZero.coe S2)))) fun j _ =>
                Submodule.smul_mem _ _ (show (bV j).1 ∈ toSubmod (fiberSG (ULift.up (WithZero.coe S2))) from hV (bV j).2)
            have hsub : (⟨_, hmem⟩ : toSubmod (fiberSG (ULift.up (WithZero.coe S2)))) = 0 := by
              apply (fiberEquiv S2).injective
              funext b
              have hcoeff : (∑ i : Fin p, ∑ j : Fin q, c (i, j) • ((bU i).1 * (bV j).1)).coeff
                  (ULift.up ⟨S1 * S2, basisMul a b⟩) = 0 := by rw [hsum]; rfl
              have hmul_coeff : ∀ (u v : El1), u ∈ fiberSG (ULift.up (WithZero.coe S1)) →
                  v ∈ fiberSG (ULift.up (WithZero.coe S2)) →
                  (u * v).coeff (ULift.up ⟨S1 * S2, basisMul a b⟩) =
                  u.coeff (ULift.up ⟨S1, a⟩) * v.coeff (ULift.up ⟨S2, b⟩) := by
                intro u v hu hv
                have hu' : u = ∑ a' : BasisEl S1, u.coeff (ULift.up ⟨S1, a'⟩) • el S1 a' :=
                  congrArg Subtype.val ((fiberEquiv S1).left_inv ⟨u, hu⟩).symm
                have hv' : v = ∑ b' : BasisEl S2, v.coeff (ULift.up ⟨S2, b'⟩) • el S2 b' :=
                  congrArg Subtype.val ((fiberEquiv S2).left_inv ⟨v, hv⟩).symm
                conv_lhs => rw [hu', hv']
                rw [Finset.sum_mul, coeff_finset_sum]
                rw [Finset.sum_eq_single a]
                · rw [Finset.mul_sum, coeff_finset_sum, Finset.sum_eq_single b]
                  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, el_mul]; simp [el]
                  · intro b' _ hb'
                    rw [smul_mul_assoc, mul_smul_comm, smul_smul, el_mul]
                    have hne : (ULift.up ⟨S1 * S2, basisMul a b'⟩ : BM1) ≠
                        ULift.up ⟨S1 * S2, basisMul a b⟩ := fun heq =>
                      hb' (by
                        have h2 : basisMul a b' = basisMul a b :=
                          eq_of_heq (Sigma.mk.inj_iff.mp (congrArg ULift.down heq)).2
                        simpa [basisRight_mul] using congrArg basisRight h2)
                    simp [el, Finsupp.single_eq_of_ne hne.symm]
                  · intro hb; exact absurd (Finset.mem_univ b) hb
                · intro a' _ ha'
                  rw [Finset.mul_sum, coeff_finset_sum]
                  apply Finset.sum_eq_zero; intro b' _
                  rw [smul_mul_assoc, mul_smul_comm, smul_smul, el_mul]
                  have hne : (ULift.up ⟨S1 * S2, basisMul a' b'⟩ : BM1) ≠
                      ULift.up ⟨S1 * S2, basisMul a b⟩ := fun heq =>
                    ha' (by
                      have h2 : basisMul a' b' = basisMul a b :=
                        eq_of_heq (Sigma.mk.inj_iff.mp (congrArg ULift.down heq)).2
                      simpa [basisLeft_mul] using congrArg basisLeft h2)
                  simp [el, Finsupp.single_eq_of_ne hne.symm]
                · intro ha; exact absurd (Finset.mem_univ a) ha
              change (∑ j : Fin q,
                (∑ i : Fin p, c (i, j) * (bU i).1.coeff (ULift.up ⟨S1, a⟩)) • (bV j).1).coeff
                (ULift.up ⟨S2, b⟩) = 0
              rw [coeff_finset_sum]
              simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              rw [coeff_finset_sum] at hcoeff
              simp only [coeff_finset_sum, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
                smul_eq_mul] at hcoeff
              have hrewrite : ∀ i : Fin p, ∀ j : Fin q,
                  c (i, j) * ((bU i).1 * (bV j).1).coeff (ULift.up ⟨S1 * S2, basisMul a b⟩) =
                  c (i, j) * (bU i).1.coeff (ULift.up ⟨S1, a⟩) *
                    (bV j).1.coeff (ULift.up ⟨S2, b⟩) := by
                intro i j
                rw [hmul_coeff _ _ (hU (bU i).2) (hV (bV j).2), mul_assoc]
              simpa [hrewrite] using hcoeff
            exact congrArg Subtype.val hsub
          have h2 : ∀ a : BasisEl S1, ∀ j : Fin q,
              ∑ i : Fin p, c (i, j) * (bU i).1.coeff (ULift.up ⟨S1, a⟩) = 0 := by
            intro a j
            have hlin := Fintype.linearIndependent_iff.mp bV.linearIndependent
              (fun j => ∑ i : Fin p, c (i, j) * (bU i).1.coeff (ULift.up ⟨S1, a⟩))
              (Subtype.ext (by simpa [submod_coe_sum, SetLike.val_smul] using h1 a))
            exact hlin j
          intro ⟨i, j⟩
          have h3 : ∑ i' : Fin p, c (i', j) • (bU i') = 0 := by
            apply Subtype.ext
            have hmem : (∑ i' : Fin p, c (i', j) • (bU i')).1 ∈
                toSubmod (fiberSG (ULift.up (WithZero.coe S1))) :=
              hU (∑ i' : Fin p, c (i', j) • (bU i')).2
            have hsub : (⟨_, hmem⟩ : toSubmod (fiberSG (ULift.up (WithZero.coe S1)))) = 0 := by
              apply (fiberEquiv S1).injective
              funext a
              change (∑ i' : Fin p, c (i', j) • (bU i')).1.coeff (ULift.up ⟨S1, a⟩) = 0
              simp only [submod_coe_sum, SetLike.val_smul, coeff_finset_sum,
                MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
              exact h2 a j
            exact congrArg (fun x : toSubmod (fiberSG (ULift.up (WithZero.coe S1))) => x.1) hsub
          exact Fintype.linearIndependent_iff.mp bU.linearIndependent (fun i' => c (i', j)) h3 i
        have hspan : Submodule.span F2 (Set.range fam) = ⊤ := by
          have hall : ∀ z (hz : z ∈ (U * V).sg),
              (⟨z, hz⟩ : toSubmod (U * V).sg) ∈ Submodule.span F2 (Set.range fam) := by
            intro z hz
            induction hz using AddSubgroup.closure_induction with
            | mem _ h =>
              rcases h with ⟨u, hu, v, hv, rfl⟩
              have hu' : (⟨u, hu⟩ : toSubmod U.sg) = ∑ i : Fin p, bU.repr ⟨u, hu⟩ i • bU i :=
                (bU.sum_repr ⟨u, hu⟩).symm
              have hv' : (⟨v, hv⟩ : toSubmod V.sg) = ∑ j : Fin q, bV.repr ⟨v, hv⟩ j • bV j :=
                (bV.sum_repr ⟨v, hv⟩).symm
              have hmul : (⟨u * v, mul_mem_mulSG hu hv⟩ : toSubmod (U * V).sg) =
                  ∑ i : Fin p, ∑ j : Fin q,
                    (bU.repr ⟨u, hu⟩ i * bV.repr ⟨v, hv⟩ j) • fam (i, j) := by
                apply Subtype.ext
                have hu1 : u = ∑ i : Fin p, bU.repr ⟨u, hu⟩ i • (bU i).1 := by
                  have h := congrArg Subtype.val hu'
                  rw [submod_coe_sum] at h
                  exact h
                have hv1 : v = ∑ j : Fin q, bV.repr ⟨v, hv⟩ j • (bV j).1 := by
                  have h := congrArg Subtype.val hv'
                  rw [submod_coe_sum] at h
                  exact h
                change u * v = (∑ i : Fin p, ∑ j : Fin q,
                  (bU.repr ⟨u, hu⟩ i * bV.repr ⟨v, hv⟩ j) • fam (i, j)).1
                simp only [submod_coe_sum, SetLike.val_smul]
                conv_lhs => rw [hu1, hv1]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                change (bU.repr ⟨u, hu⟩ i • (bU i).1) * (bV.repr ⟨v, hv⟩ j • (bV j).1) =
                  (bU.repr ⟨u, hu⟩ i * bV.repr ⟨v, hv⟩ j) • ((bU i).1 * (bV j).1)
                rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
              rw [hmul]
              refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
            | zero => exact Submodule.zero_mem _
            | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
            | neg a _ ha => exact Submodule.neg_mem _ ha
          rw [eq_top_iff]
          rintro ⟨z, hz⟩ _
          exact hall z hz
        let B := Module.Basis.mk hli (le_of_eq hspan.symm)
        have hfr : Module.finrank F2 (toSubmod (U * V).sg) = p * q := by
          rw [Module.finrank_eq_card_basis B, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        change ((Module.finrank F2 (toSubmod (U * V).sg) : ℕ) : ℝ) =
          ((p : ℕ) : ℝ) * ((q : ℕ) : ℝ)
        rw [hfr]; push_cast; rfl

/-! ### 12. Trivial Coh model W0 over G0 -/

private def idMap : G0.Map G0 where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := X
  arr f := f
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

private instance : idMap.Total := ⟨fun _ => trivial⟩

private instance : idMap.PP where
  cut U := U
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf _ _ _ _ _ _ := rfl
  map _ _ _ _ _ := rfl
  comap _ _ _ _ _ := rfl

private instance : idMap.Sym where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := (1 : G0.Ob).id
  split X Y := (X * Y).id
  unit_on := ⟨rfl, rfl⟩
  split_on _ _ := ⟨rfl, rfl⟩
  unit_iso := by
    refine ⟨?_, ?_⟩
    · apply Cut.sg_injective; apply le_antisymm _ bot_le
      intro x hx
      have h : prHom (1 : Ob1) x = 0 := hx.2
      rw [pr_self_fiber (1 : Ob1) hx.1] at h
      exact h
    · apply Cut.sg_injective; ext y
      simp only [Arr.im, Arr.map, Ob.id, Ob.full, AddSubgroup.mem_map]
      exact ⟨fun ⟨x, _, h⟩ => h ▸ pr_mem_fiber _ x, fun hy => ⟨y, hy, pr_self_fiber _ hy⟩⟩
  split_iso X Y _ _ := by
    refine ⟨?_, ?_⟩
    · apply Cut.sg_injective; apply le_antisymm _ bot_le
      intro x hx
      have h : prHom (X * Y) x = 0 := hx.2
      rw [pr_self_fiber (X * Y) hx.1] at h
      exact h
    · apply Cut.sg_injective; ext y
      simp only [Arr.im, Arr.map, Ob.id, Ob.full, AddSubgroup.mem_map]
      exact ⟨fun ⟨x, _, h⟩ => h ▸ pr_mem_fiber _ x, fun hy => ⟨y, hy, pr_self_fiber _ hy⟩⟩
  split_one_mul X _ := by
    refine arr_ext (by change (1 : Ob1) * X = X; exact one_mul X)
      (by change (1 : Ob1) * X = X; exact one_mul X) fun S a hS => ?_
    have hX : X = ULift.up (WithZero.coe S) := by
      have hS' : (1 : Ob1) * X = ULift.up (WithZero.coe S) := hS
      rwa [one_mul] at hS'
    subst hX
    let Xs : Ob1 := ULift.up (WithZero.coe S)
    change arrMulRun (Ob.id (C := G0) (1 : Ob1)) (Ob.id (C := G0) Xs)
      (prHom ((1 : Ob1) * Xs) (el S a)) = prHom Xs (el S a)
    have hmem : el S a ∈ fiberSG ((1 : Ob1) * Xs) := by rw [one_mul]; exact el_mem_fiber S a
    rw [pr_self_fiber ((1 : Ob1) * Xs) hmem]
    have hmul := congrArg Arr.run (arrMul_one_mul (Ob.id (C := G0) Xs))
    exact congrArg (fun f => f (el S a)) hmul
  split_mul_one X _ := by
    refine arr_ext (by change X * (1 : Ob1) = X; exact mul_one X)
      (by change X * (1 : Ob1) = X; exact mul_one X) fun S a hS => ?_
    have hX : X = ULift.up (WithZero.coe S) := by
      have hS' : X * (1 : Ob1) = ULift.up (WithZero.coe S) := hS
      rwa [mul_one] at hS'
    subst hX
    let Xs : Ob1 := ULift.up (WithZero.coe S)
    change arrMulRun (Ob.id (C := G0) Xs) (Ob.id (C := G0) (1 : Ob1))
      (prHom (Xs * (1 : Ob1)) (el S a)) = prHom Xs (el S a)
    have hmem : el S a ∈ fiberSG (Xs * (1 : Ob1)) := by rw [mul_one]; exact el_mem_fiber S a
    rw [pr_self_fiber (Xs * (1 : Ob1)) hmem]
    have hmul := congrArg Arr.run (arrMul_mul_one (Ob.id (C := G0) Xs))
    exact congrArg (fun f => f (el S a)) hmul
  split_assoc X Y Z _ _ _ := by
    refine arr_ext (mul_assoc X Y Z) (mul_assoc X Y Z) fun S a hS => ?_
    have hXYZ : (X * Y) * Z = ULift.up (WithZero.coe S) := hS
    have h1 : (Ob.id (C := G0) (X * Y)) * (Ob.id (C := G0) Z) = Ob.id (C := G0) ((X * Y) * Z) :=
      (Tensor.id_mul (X * Y) Z).symm
    have h2 : (Ob.id (C := G0) X) * (Ob.id (C := G0) (Y * Z)) = Ob.id (C := G0) (X * (Y * Z)) :=
      (Tensor.id_mul X (Y * Z)).symm
    change ((Ob.id (C := G0) (X * Y)) * (Ob.id (C := G0) Z)).run (prHom ((X * Y) * Z) (el S a)) =
           ((Ob.id (C := G0) X) * (Ob.id (C := G0) (Y * Z))).run (prHom (X * (Y * Z)) (el S a))
    rw [h1, h2, hXYZ, ← mul_assoc, hXYZ]
  natural f g _ _ _ _ := by
    refine arr_ext rfl rfl fun S a _ => ?_
    change (f * g).run (prHom (f * g).src (el S a)) = prHom (f * g).tgt ((f * g).run (el S a))
    rw [(f * g).good.1, pr_self_fiber (f * g).tgt ((f * g).good.2 _)]
  swap X Y _ _ := by
    refine arr_ext rfl rfl fun S a _ => ?_
    change (X.swap Y).run (prHom (X.swap Y).src (el S a)) = prHom (X.swap Y).tgt ((X.swap Y).run (el S a))
    rw [(X.swap Y).good.1, pr_self_fiber (X.swap Y).tgt ((X.swap Y).good.2 _)]

private instance : G0.RightExact where
  epi X {f} hf := by
    apply Cut.sg_injective; apply le_antisymm
    · rintro _ ⟨u, _, rfl⟩; exact (f * X.id).good.2 u
    · intro w hw
      have hfm : f.im = f.tgt.full := hf
      cases X with | up x =>
      cases x with
      | zero =>
        have h0 : f.tgt * (0 : G0.Ob) = 0 := mul_zero _
        change w ∈ fiberSG (f.tgt * (0 : G0.Ob)) at hw
        rw [h0] at hw
        have h0' : w = 0 := hw
        rw [h0']; exact AddSubgroup.zero_mem _
      | coe SX =>
        let X0 : G0.Ob := ULift.up (WithZero.coe SX)
        have hw0 : w ∈ fiberSG (f.tgt * X0) := hw
        cases hB : f.tgt with | up xb =>
        cases xb with
        | zero =>
          have h0 : f.tgt * X0 = 0 := by rw [hB]; exact zero_mul _
          rw [h0] at hw0
          have h0' : w = 0 := hw0
          rw [h0']; exact AddSubgroup.zero_mem _
        | coe SB =>
          have hw' : w ∈ fiberSG (ULift.up (WithZero.coe (SB * SX))) := by
            change w ∈ fiberSG (f.tgt * ULift.up (WithZero.coe SX)) at hw0
            rw [hB] at hw0
            exact hw0
          have hex : ∀ b : BasisEl SX, ∃ u ∈ fiberSG f.src, f.run u = sliceEl (S1 := SB) w b := by
            intro b
            have hmem : sliceEl (S1 := SB) w b ∈ f.im.sg := by
              rw [hfm, Ob.full, hB]; exact sliceEl_mem w b
            exact AddSubgroup.mem_map.mp hmem
          choose u hu hfu using hex
          refine ⟨∑ b : BasisEl SX, u b * el SX b,
            AddSubgroup.sum_mem _ fun b _ => mul_mem_fiber (hu b) (el_mem_fiber SX b), ?_⟩
          change arrMulRun f (Ob.id (C := G0) X0) (∑ b : BasisEl SX, u b * el SX b) = w
          rw [map_sum]
          have hterm : ∀ b : BasisEl SX,
              arrMulRun f (Ob.id (C := G0) X0) (u b * el SX b) = sliceEl (S1 := SB) w b * el SX b := fun b => by
            rw [arrMulRun_mul f (Ob.id (C := G0) X0) (hu b) (el_mem_fiber SX b), hfu b]
            have hXid : (Ob.id (C := G0) X0).run (el SX b) = el SX b :=
              pr_self_fiber X0 (el_mem_fiber SX b)
            rw [hXid]
          simp_rw [hterm]
          exact sum_sliceEl_eq hw'
  exact X {f g} hfg _ := Biexact.flat X hfg

private def zeroCharge : G0.Charge where
  eval _ := 0
  zero := rfl
  val _ _ := by ring
  map _ _ _ := by ring

private def W0 : Coh where
  G := G0
  ov := {
    C := G0
    η := idMap
    charge := zeroCharge
    Bundle := fun _ => True
    bundle_iff := fun _ => ⟨fun _ _ _ h => h, fun _ => trivial⟩
    pos := fun A hrk hne => by
      exfalso; apply hne
      have hdim : obDim A = 0 := by
        have h : (obDim A : ℝ) = 0 := by
          rw [← finrank_fiber A]; exact hrk
        exact_mod_cast h
      have hA : A = 0 := (obDim_eq_zero_iff A).mp hdim
      rw [hA]; exact Cut.sg_injective rfl
    torsion := fun A => ⟨⊥, bot_le, rfl, trivial⟩
    cover := fun A => ⟨A.id, rfl, trivial, by
      apply Cut.sg_injective; ext y
      simp only [Arr.im, Arr.map, Ob.id, Ob.full, AddSubgroup.mem_map]
      exact ⟨fun ⟨x, _, h⟩ => h ▸ pr_mem_fiber A x, fun hy => ⟨y, hy, pr_self_fiber A hy⟩⟩⟩
    one := trivial
    mul := fun _ _ => trivial
    flat := fun _ => Biexact.flat _
    d_mul := fun _ _ => by simp [Charge.obj, zeroCharge]
  }

/-! ### 13. Trivial QGroup and counterexample CoreAction -/

private def G1 : QGroup where
  carrier := {1}
  norm_eq_one' := by rintro q rfl; simp
  isClosed' := isClosed_singleton
  one_mem' := rfl
  mul_mem' := by rintro p q rfl rfl; simp
  inv_mem' := by rintro q rfl; simp

private lemma one_ne_bot_W0 : (1 : W0.G.Cut) ≠ ⊥ := by
  intro h
  have hlen : len (1 : W0.G.Cut) = len (⊥ : W0.G.Cut) := congrArg len h
  rw [ProductLength.len_one, Cut.len_bot] at hlen
  norm_num at hlen

private lemma tau_one_ne_one : Z.tau (G := G1) 1 ≠ 1 := by
  intro h
  have ht := congrArg Z.t h
  simp [Z.tau] at ht

private lemma tau_two_ne_one : (Z.tau (G := G1) 1) * (Z.tau (G := G1) 1) ≠ 1 := by
  intro h
  have ht := congrArg Z.t h
  simp [Z.tau] at ht


/-! ### 14. Constant-orbit Basic CoreAction on W0 -/

private lemma W0_neutral (A : W0.C.Ob) : W0.Neutral A := by
  refine ⟨trivial, ?_, ?_⟩
  · change (0 : ℝ) = 0 * W0.r A
    rw [zero_mul]
  · intro X _
    change (0 : ℝ) ≤ 0 * len X
    rw [zero_mul]

private lemma W0_reg {A : W0.C.Ob} {X : W0.G.Cut} (hX : X ≤ A.full) : W0.Reg A X :=
  ⟨⟨trivial, hX⟩, ⟨X, hX, rfl⟩⟩

private lemma W0_chargeDist_eq_zero {A : W0.C.Ob} {X : W0.G.Cut} (hX : X ≤ A.full) :
    W0.chargeDist A X = 0 := by
  unfold Coh.chargeDist
  have hdeg : ∀ Y : W0.G.Cut, W0.deg A Y = 0 := fun _ => rfl
  have hmem : (0 : ℝ) ∈ (fun Y => dist X Y - W0.deg A Y) '' {Y | W0.Reg A Y} :=
    ⟨X, W0_reg hX, by simp [hdeg]⟩
  have hlb : ∀ r ∈ (fun Y => dist X Y - W0.deg A Y) '' {Y | W0.Reg A Y}, (0 : ℝ) ≤ r := by
    rintro _ ⟨Y, _, rfl⟩
    simp [hdeg, dist_nonneg]
  exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem) (le_csInf ⟨0, hmem⟩ hlb)

def Φ0 : CoreAction W0 G1 where
  Orbit A x := ∃ X : W0.G.Cut, X ≤ A.full ∧ x = fun _ => X

instance instBasicΦ0 : Φ0.Basic where
  neutral _ := W0_neutral _
  visible := by
    rintro A _ ⟨X, hX, rfl⟩ _
    exact ⟨⟨trivial, hX⟩, subset_closure (W0_reg hX)⟩
  continuous := by
    rintro _ _ ⟨_, _, rfl⟩
    exact continuous_const
  cheap := by
    rintro A _ ⟨X, hX, rfl⟩
    change Filter.Tendsto (fun _ : Z G1 => W0.chargeDist A X) Z.early (nhds 0)
    rw [W0_chargeDist_eq_zero hX]
    exact tendsto_const_nhds
  length := by
    rintro _ _ ⟨_, _, rfl⟩ _
    rfl
  early := by
    rintro _ _ Y ⟨X, _, rfl⟩ _
    have : Nonempty (Z G1) := ⟨1⟩
    change Filter.Tendsto (fun _ : Z G1 => len (X ⊓ Y)) Z.early (nhds (⨅ _ : Z G1, len (X ⊓ Y)))
    rw [ciInf_const]
    exact tendsto_const_nhds
  closed A := by
    have heq : {X : W0.G.Cut | Φ0.Core A X} = {X : W0.G.Cut | X ≤ A.full} := by
      ext X
      constructor
      · rintro ⟨⟨x, ⟨X', hX', rfl⟩, h1⟩⟩
        exact h1 ▸ hX'
      · intro hX
        exact ⟨⟨fun _ => X, ⟨X, hX, rfl⟩, rfl⟩⟩
    rw [heq]
    exact isClosed_le continuous_id continuous_const
  shift := by
    rintro _ _ ⟨X, hX, rfl⟩ _
    exact ⟨X, hX, rfl⟩
  clear := by
    intro A X h
    exact ⟨X, h.le, rfl⟩
  inf := by
    rintro _ _ _ ⟨X, hX, rfl⟩ ⟨Y, _, rfl⟩
    exact ⟨X ⊓ Y, inf_le_of_left_le hX, rfl⟩
  sup := by
    rintro _ _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X ⊔ Y, sup_le hX hY, rfl⟩
  mul := by
    rintro A B _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    refine ⟨X * Y, ?_, rfl⟩
    rw [Rectangle.full_mul A B]
    let X' : G0.Cut := X
    let Y' : G0.Cut := Y
    let A' : G0.Ob := A
    let B' : G0.Ob := B
    change mulSG X'.sg Y'.sg ≤ mulSG A'.full.sg B'.full.sg
    rw [mulSG_le_iff]
    intro u hu v hv
    exact mul_mem_mulSG (hX hu) (hY hv)
  map := by
    rintro A B _ f ⟨X, _, rfl⟩ hf _
    refine ⟨f.map X, ?_, rfl⟩
    have ht : f.tgt = B := hf.on.tgt
    rintro _ ⟨u, _, rfl⟩
    have hmem : f.run u ∈ f.tgt.full := f.good.2 u
    rwa [ht] at hmem
  comap := by
    rintro A B _ f ⟨Y, _, rfl⟩ hf _
    refine ⟨f.comap Y, ?_, rfl⟩
    have hs : f.src = A := hf.on.src
    intro u hu
    have hmem : u ∈ f.src.full := hu.1
    rwa [hs] at hmem

end RefuteC08OrbitModel

theorem Conjectures.Cuts.Refute76b51855aaecb35d7844553d : ¬ (∀ {W : Conjectures.Bsd.SeedC03.Coh} {G : Conjectures.Bsd.SeedC07.QGroup} (Φ : Conjectures.Bsd.SeedC08.CoreAction W G) [Φ.Basic] {A : W.C.Ob} {x y : Conjectures.Bsd.SeedC07.Z G → W.G.Cut} {z : Conjectures.Bsd.SeedC07.Z G}, (x z ≤ y z ↔ x 1 ≤ y 1)) := by
  classical
  intro hAll
  let W := RefuteC08OrbitModel.W0
  let G := RefuteC08OrbitModel.G1
  let x : Conjectures.Bsd.SeedC07.Z G → W.G.Cut := fun z => if z = 1 then ⊥ else 1
  let y : Conjectures.Bsd.SeedC07.Z G → W.G.Cut := fun _ => ⊥
  let z := Conjectures.Bsd.SeedC07.Z.tau (G := G) 1
  have hiff := hAll RefuteC08OrbitModel.Φ0 (A := (1 : W.C.Ob)) (x := x) (y := y) (z := z)
  have hx1 : x 1 = ⊥ := by simp [x]
  have hxz : x z = 1 := ite_eq_right_iff.mpr fun h => absurd h RefuteC08OrbitModel.tau_one_ne_one
  have hle : x z ≤ y z := hiff.mpr (by rw [hx1])
  rw [hxz] at hle
  exact RefuteC08OrbitModel.one_ne_bot_W0 (le_bot_iff.mp hle)
