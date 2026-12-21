import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

-- Inspired by the public task brief, the Lai and Zhang duality approach,
-- and the precolored boundary argument of Thomassen.
-- The separation argument below uses only the rotation and parity of cuts.

namespace Plane
open Finset
abbrev K := ZMod 5
def ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
  ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
def IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
  (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
def BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
  ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
def Z5Conn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∀ β : V → K, (∑ v : V, β v) = (0 : K) →
    ∃ f : E → K, (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI V E t h f v = β v
def Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
  (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
def ThreeEC (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (Cut V E t h S).card
def PlMap (V E : Type) [Fintype V] [Fintype E] (t h : E → V) : Prop :=
  let ep : E × Bool → V := fun d => if d.2 then h d.1 else t d.1
  let α : Equiv.Perm (E × Bool) := Equiv.prodCongr (Equiv.refl E) (Equiv.swap false true)
  ∃ (σ : Equiv.Perm (E × Bool)) (nf : ℕ) (face : E × Bool → Fin nf),
    (∀ d : E × Bool, ep (σ d) = ep d) ∧
    (∀ v : V, ∃ d : E × Bool, ep d = v) ∧
    (∀ d₁ d₂ : E × Bool, ep d₁ = ep d₂ → ∃ k : ℕ, (σ ^ k) d₁ = d₂) ∧
    (∀ d₁ d₂ : E × Bool, Relation.ReflTransGen (fun x y => σ x = y ∨ α x = y) d₁ d₂) ∧
    Function.Surjective face ∧
    (∀ d₁ d₂ : E × Bool, (face d₁ = face d₂ ↔ ∃ k : ℕ, ((α * σ) ^ k) d₁ = d₂)) ∧
    (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (nf : ℤ) = 2

abbrev Bit := ZMod 2
abbrev flipD {E : Type} : Equiv.Perm (E × Bool) :=
  Equiv.prodCongr (Equiv.refl E) (Equiv.swap false true)
def ep {V E : Type} (t h : E → V) (d : E × Bool) := if d.2 then h d.1 else t d.1
def adj {D E : Type} (f : E × Bool → D) (x y : D) : Prop :=
  ∃ d, f d = x ∧ f (flipD d) = y
def inside {D : Type} (G : D → D → Prop) (A : Finset D) (x y : D) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ G u v) x y
def blob {D : Type} (G : D → D → Prop) (A : Finset D) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, inside G A x y
def rim {D : Type} (G : D → D → Prop) (A : Finset D) (x : D) : Prop :=
  ∃ y ∈ A, G x y
open Classical in
def sepProp {D : Type} [DecidableEq D] (G : D → D → Prop) : Prop :=
  ∀ A U : Finset D, blob G A → Disjoint A U →
  ∀ x ∈ U, rim G A x →
  3 ≤ (U.filter (fun y => G x y ∧ rim G A y)).card →
    ∃ y ∈ U, G x y ∧ rim G A y ∧
      ∃ a ∈ (U.erase x).erase y, ∃ b ∈ (U.erase x).erase y,
        ¬ inside G ((U.erase x).erase y) a b
end Plane

namespace Plane
open Finset
def Emb {V E : Type} [Fintype V] [Fintype E] (t h : E → V)
    (σ : Equiv.Perm (E × Bool)) {m : ℕ} (f : E × Bool → Fin m) : Prop :=
    (∀ d, ep t h (σ d) = ep t h d) ∧
    (∀ v, ∃ d, ep t h d = v) ∧
    (∀ d₁ d₂, ep t h d₁ = ep t h d₂ → ∃ k : ℕ, (σ ^ k) d₁ = d₂) ∧
    (∀ d₁ d₂, Relation.ReflTransGen (fun x y => σ x = y ∨ flipD x = y) d₁ d₂) ∧
    Function.Surjective f ∧
    (∀ d₁ d₂, f d₁ = f d₂ ↔ ∃ k : ℕ, ((flipD (E := E) * σ) ^ k) d₁ = d₂) ∧
    (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (m : ℤ) = 2
def BD {E : Type} [Fintype E] {m : ℕ} (f : E × Bool → Fin m) (b : E → Bit) (x : Fin m) : Bit :=
  ∑ e, ((if f (e,false) = x then b e else 0) - (if f (e,true) = x then b e else 0))
def ExactD {V E : Type} [Fintype E] (t h : E → V) {m : ℕ} (f : E × Bool → Fin m) : Prop :=
  ∀ b : E → Bit, (∀ x, BD f b x = 0) → ∃ z : V → Bit, ∀ e, b e = z (t e) - z (h e)
def SimpleD {E : Type} {m : ℕ} (f : E × Bool → Fin m) : Prop :=
  (∀ d, f d ≠ f (flipD d)) ∧ (∀ d e, f d = f e → f (flipD d) = f (flipD e) → d = e)
def ColorD {D : Type} (G : D → D → Prop) : Prop :=
  ∀ w : D → D → K, (∀ x y, G x y → w x y = -w y x) →
    ∃ c : D → K, ∀ x y, G x y → c x - c y ≠ w x y
end Plane


namespace Plane
open Finset

private theorem pxFlip {E : Type} (d : E × Bool) : flipD (flipD d) = d := by
  rcases d with ⟨e, _ | _⟩ <;> rfl

private theorem pxAdd {E : Type} [Fintype E] {m : ℕ} (f : E × Bool → Fin m)
    (a b : E → Bit) (x : Fin m) :
    BD f (fun e => a e + b e) x = BD f a x + BD f b x := by
  unfold BD
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ht : f (e,false) = x <;> by_cases hh : f (e,true) = x <;>
    simp [ht, hh, add_comm]

private theorem pxUnit {E : Type} [Fintype E] [DecidableEq E] {m : ℕ}
    (f : E × Bool → Fin m) (d : E × Bool) (a : Bit) :
    ∃ b : E → Bit, ∀ x, BD f b x =
      (if f d = x then a else 0) - (if f (flipD d) = x then a else 0) := by
  rcases d with ⟨e, c⟩
  have single (u : Bit) (x : Fin m) : BD f (fun j => if j = e then u else 0) x =
      (if f (e,false) = x then u else 0) - (if f (e,true) = x then u else 0) := by
    unfold BD
    rw [sum_eq_single e]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  cases c
  · exact ⟨_, single a⟩
  · refine ⟨fun j => if j = e then -a else 0, fun x => ?_⟩
    rw [single]
    change _ = _ - (if f (e,false) = x then a else 0)
    by_cases ht : f (e,false) = x <;> by_cases hh : f (e,true) = x <;>
      simp [ht, hh]

private theorem pxPath {E : Type} [Fintype E] [DecidableEq E] {m : ℕ}
    (σ : Equiv.Perm (E × Bool)) (f : E × Bool → Fin m)
    (hf : ∀ d, f (flipD (σ d)) = f d) (a : Bit) (d₀ d₁ : E × Bool)
    (hp : Relation.ReflTransGen (fun u v => σ u = v ∨ flipD u = v) d₀ d₁) :
    ∃ b : E → Bit, ∀ x, BD f b x =
      (if f d₀ = x then a else 0) - (if f d₁ = x then a else 0) := by
  induction hp with
  | refl => exact ⟨fun _ => 0, fun x => by simp [BD]⟩
  | @tail d d' _ hs ih =>
    have step : ∃ b : E → Bit, ∀ x, BD f b x =
        (if f d = x then a else 0) - (if f d' = x then a else 0) := by
      rcases hs with rfl | rfl
      · simpa only [pxFlip, hf] using pxUnit f (flipD (σ d)) a
      · exact pxUnit f d a
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := step
    exact ⟨fun e => b e + c e, fun x => by rw [pxAdd, hb, hc, sub_add_sub_cancel]⟩

private theorem pxBoundary {E : Type} [Fintype E] [DecidableEq E] {m : ℕ}
    (σ : Equiv.Perm (E × Bool)) (f : E × Bool → Fin m)
    (hf : ∀ d, f (flipD (σ d)) = f d)
    (hp : ∀ d d', Relation.ReflTransGen (fun u v => σ u = v ∨ flipD u = v) d d')
    (hs : Function.Surjective f) (d₀ : E × Bool) (β : Fin m → Bit) :
    ∃ b : E → Bit, ∀ x, x ≠ f d₀ → BD f b x = β x := by
  have aux (i : Fin m) : ∃ b : E → Bit, ∀ x, BD f b x =
      (if i = x then β i else 0) - (if f d₀ = x then β i else 0) := by
    obtain ⟨d, hd⟩ := hs i
    simpa only [hd] using pxPath σ f hf (β i) d d₀ (hp d d₀)
  choose g hg using aux
  refine ⟨fun e => ∑ i, g i e, ?_⟩
  intro x hx
  have hsum : BD f (fun e => ∑ i, g i e) x = ∑ i, BD f (g i) x := by
    unfold BD
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    by_cases ht : f (e,false) = x <;> by_cases hh : f (e,true) = x <;> simp [ht, hh]
  rw [hsum]
  simp [hg, Ne.symm hx]

private theorem pxGrad {V E : Type} [Fintype E] {m : ℕ} (t h : E → V)
    (σ : Equiv.Perm (E × Bool)) (f : E × Bool → Fin m)
    (he : ∀ d, ep t h (σ d) = ep t h d) (hf : ∀ d, f (flipD (σ d)) = f d)
    (z : V → Bit) (x : Fin m) :
    BD f (fun e => z (t e) - z (h e)) x = 0 := by
  let A := fun d : E × Bool => if f d = x then z (ep t h d) else 0
  let B := fun d : E × Bool => if f d = x then z (ep t h (flipD d)) else 0
  have htel : (∑ d, A d) = ∑ d, B d := by
    rw [← Equiv.sum_comp (flipD * σ : Equiv.Perm (E × Bool)) B]
    apply sum_congr rfl
    intro d _
    simp only [A, B, Equiv.Perm.mul_apply, hf, pxFlip, he]
  rw [← sub_eq_zero] at htel
  rw [← sum_sub_distrib, Fintype.sum_prod_type] at htel
  refine Eq.trans ?_ htel
  unfold BD
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  change _ = ((if f (e,true) = x then z (h e) else 0) -
      (if f (e,true) = x then z (t e) else 0)) +
    ((if f (e,false) = x then z (t e) else 0) -
      (if f (e,false) = x then z (h e) else 0))
  by_cases ht : f (e,false) = x <;> by_cases hh : f (e,true) = x <;>
    simp [ht, hh]

private theorem pxConstant {V E : Type} (t h : E → V) (σ : Equiv.Perm (E × Bool))
    (he : ∀ d, ep t h (σ d) = ep t h d)
    (hs : ∀ v, ∃ d, ep t h d = v)
    (hp : ∀ d d', Relation.ReflTransGen (fun u v => σ u = v ∨ flipD u = v) d d')
    (d₀ : E × Bool) (z w : V → Bit) (hb : z (ep t h d₀) = w (ep t h d₀))
    (hzw : ∀ e, z (t e) - z (h e) = w (t e) - w (h e)) : z = w := by
  have same (d : E × Bool) (hd : z (ep t h d) = w (ep t h d)) :
      z (ep t h (flipD d)) = w (ep t h (flipD d)) := by
    rcases d with ⟨e, _ | _⟩
    · change z (t e) = w (t e) at hd
      change z (h e) = w (h e)
      have eq := hzw e
      rw [hd] at eq
      exact sub_right_inj.mp eq
    · change z (h e) = w (h e) at hd
      change z (t e) = w (t e)
      have eq := hzw e
      rw [hd] at eq
      exact sub_left_inj.mp eq
  funext v
  obtain ⟨d, rfl⟩ := hs v
  have path := hp d₀ d
  induction path with
  | refl => exact hb
  | tail _ hx ih =>
    rcases hx with rfl | rfl
    · rwa [he]
    · exact same _ ih

-- 保留一个根点值和一个根面值，把欧拉式直接化为两边有限函数空间等势。
theorem exactD {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (σ : Equiv.Perm (E × Bool)) {m : ℕ} (f : E × Bool → Fin m)
    (he : Emb t h σ f) : ExactD t h f := by
  classical
  intro b hb
  rcases isEmpty_or_nonempty E with hE | hnE
  · exact ⟨fun _ => 0, fun e => (hE.false e).elim⟩
  let e₀ : E := Classical.choice hnE
  obtain ⟨hep, hv, _, hp, hs, hor, heuler⟩ := he
  have hf (d) : f (flipD (σ d)) = f d := by
    symm
    apply (hor _ _).mpr
    exact ⟨1, by rw [pow_one]; rfl⟩
  let d₀ := (e₀, false)
  choose g hg using pxBoundary σ f hf hp hs d₀
  let grad := fun (z : V → Bit) (e : E) => z (t e) - z (h e)
  let Φ : (V → Bit) × (Fin m → Bit) → (E → Bit) × (Bit × Bit) := fun p =>
    (fun e => grad p.1 e + g p.2 e, p.1 (ep t h d₀), p.2 (f d₀))
  have hΦ (z : V → Bit) (β : Fin m → Bit) (x : Fin m) (hx : x ≠ f d₀) :
      BD f (Φ (z, β)).1 x = β x := by
    change BD f (fun e => (z (t e) - z (h e)) + g β e) x = _
    rw [pxAdd, pxGrad t h σ f hep hf, hg β x hx, zero_add]
  have hinj : Function.Injective Φ := by
    rintro ⟨z, β⟩ ⟨w, γ⟩ heq
    have hw : (Φ (z, β)).1 = (Φ (w, γ)).1 := congrArg Prod.fst heq
    have heqβ : β = γ := by
      funext x
      by_cases hx : x = f d₀
      · subst x
        exact congrArg (fun p => p.2.2) heq
      · rw [← hΦ z β x hx, ← hΦ w γ x hx, hw]
    subst γ
    have heqz : z = w := by
      apply pxConstant t h σ hep hv hp d₀ z w (congrArg (fun p => p.2.1) heq)
      intro e
      exact add_right_cancel (show grad z e + g β e = grad w e + g β e from congrFun hw e)
    rw [heqz]
  have hcard : Fintype.card ((V → Bit) × (Fin m → Bit)) =
      Fintype.card ((E → Bit) × (Bit × Bit)) := by
    have heq : Fintype.card V + m = Fintype.card E + 2 := by omega
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_add, heq, pow_add, pow_two]
  have hsurj := ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2
  -- g 只是按边界逐个选择的原像，允许 g 0 非零。
  obtain ⟨⟨z, β⟩, heq⟩ := hsurj (fun e => b e + g 0 e, 0, 0)
  have hw : (Φ (z, β)).1 = (fun e => b e + g 0 e) := congrArg Prod.fst heq
  have hzero : β = 0 := by
    funext x
    by_cases hx : x = f d₀
    · subst x
      exact congrArg (fun p => p.2.2) heq
    · rw [← hΦ z β x hx, hw, pxAdd, hb, hg 0 x hx, zero_add]
  subst β
  refine ⟨z, fun e => ?_⟩
  exact add_right_cancel (show b e + g 0 e = grad z e + g 0 e from (congrFun hw e).symm)

end Plane
namespace Plane
open Finset

section DualSimple

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}

private theorem psNoSmall (t h : E → V) (f : E × Bool → Fin m)
    (h3 : ThreeEC V E t h) (hex : ExactD t h f)
    (b : E → Bit) (e j : E) (hb : b e ≠ 0) (hs : ∀ i, i ≠ e → i ≠ j → b i = 0)
    (hc : ∀ x, BD f b x = 0) : False := by
  obtain ⟨z, hz⟩ := hex b hc
  let S := univ.filter (fun v => z v = z (t e))
  have ht : t e ∈ S := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hh : h e ∉ S := by
    intro hm
    apply hb
    rw [hz, (mem_filter.mp hm).2, sub_self]
  have hcut := h3 S ⟨_, ht⟩ ⟨_, mem_sdiff.mpr ⟨mem_univ _, hh⟩⟩
  have hsub : Cut V E t h S ⊆ {e,j} := by
    intro i hi
    rw [mem_insert, mem_singleton]
    by_cases he : i = e
    · exact Or.inl he
    by_cases hj : i = j
    · exact Or.inr hj
    have heq := sub_eq_zero.mp ((hz i).symm.trans (hs i he hj))
    apply False.elim
    apply (mem_filter.mp hi).2
    simp [S, heq]
  have hle := hcut.trans ((card_le_card hsub).trans (card_insert_le _ _))
  rw [card_singleton] at hle
  omega

private def psDart (d : E × Bool) (e : E) : Bit :=
  if e = d.1 then (if d.2 then -1 else 1) else 0

omit [Fintype E] in
private theorem psDart_ne (d : E × Bool) : psDart d d.1 ≠ 0 := by
  rcases d with ⟨e, _ | _⟩ <;> simp [psDart]

private theorem psDart_bd (f : E × Bool → Fin m) (d : E × Bool) (x : Fin m) :
    BD f (psDart d) x =
      (if f d = x then 1 else 0) - (if f (flipD d) = x then 1 else 0) := by
  unfold BD
  rw [sum_eq_single d.1]
  · rcases d with ⟨e, _ | _⟩
    · change _ = (if f (e,false) = x then 1 else 0) - (if f (e,true) = x then 1 else 0)
      simp [psDart]
    · change _ = (if f (e,true) = x then 1 else 0) - (if f (e,false) = x then 1 else 0)
      by_cases ht : f (e,true) = x <;> by_cases hf : f (e,false) = x <;>
        simp [psDart, ht, hf]
  · intro e _ he
    simp [psDart, he]
  · simp

omit [DecidableEq E] in
private theorem psBDSub (f : E × Bool → Fin m) (a b : E → Bit) (x : Fin m) :
    BD f (fun e => a e - b e) x = BD f a x - BD f b x := by
  unfold BD
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rw [sub_sub_sub_comm (if f (e,false) = x then a e else 0)]
  by_cases ht : f (e,true) = x <;> by_cases hf : f (e,false) = x <;>
    simp [ht, hf]

end DualSimple

theorem simpleD {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (σ : Equiv.Perm (E × Bool)) {m : ℕ} (f : E × Bool → Fin m)
    (_he : Emb t h σ f) (h3 : ThreeEC V E t h) (hex : ExactD t h f) : SimpleD f := by
  have hloop : ∀ d, f d ≠ f (flipD d) := by
    intro d hd
    refine psNoSmall t h f h3 hex (psDart d) d.1 d.1 (psDart_ne d) ?_ ?_
    · intro i hi _
      simp [psDart, hi]
    · intro x
      rw [psDart_bd, hd, sub_self]
  refine ⟨hloop, ?_⟩
  intro d e hs ht
  by_cases hd : d.1 = e.1
  · rcases d with ⟨i, b⟩
    rcases e with ⟨j, c⟩
    change i = j at hd
    subst j
    cases b <;> cases c
    · rfl
    · exact False.elim (hloop (i,false) hs)
    · exact False.elim (hloop (i,true) hs)
    · rfl
  apply False.elim
  refine psNoSmall t h f h3 hex (fun i => psDart d i - psDart e i) d.1 e.1 ?_ ?_ ?_
  · have hz : psDart e d.1 = 0 := by simp [psDart, hd]
    rw [hz, sub_zero]
    exact psDart_ne d
  · intro i hi hj
    simp [psDart, hi, hj]
  · intro x
    rw [psBDSub, psDart_bd, psDart_bd, hs, ht, sub_self]

end Plane
namespace Plane
open Finset

section FlowD

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}

-- Face differences give circulations with arbitrary abelian coefficients.
omit [DecidableEq E] in
private theorem pfFace {A : Type} [AddCommGroup A] (t h : E → V)
    (σ : Equiv.Perm (E × Bool)) (f : E × Bool → Fin m) (he : Emb t h σ f)
    (c : Fin m → A) (x : V) :
    (∑ e, ((if t e = x then c (f (e,false)) - c (f (e,true)) else 0) -
      (if h e = x then c (f (e,false)) - c (f (e,true)) else 0))) = 0 := by
  let b := fun d => if ep t h d = x then c (f d) else 0
  let g := fun d => if ep t h d = x then c (f (flipD d)) else 0
  have hbg : ∀ d, g (σ d) = b d := by
    intro d
    have hf : f d = f (flipD (σ d)) :=
      (he.2.2.2.2.2.1 _ _).mpr ⟨1, by rw [pow_one]; rfl⟩
    unfold g b
    rw [he.1, ← hf]
  have hz : (∑ d, (b d - g d)) = 0 := by
    rw [sum_sub_distrib, ← Equiv.sum_comp σ g]
    simp_rw [hbg]
    rw [sub_self]
  rw [Fintype.sum_prod_type] at hz
  apply Eq.trans _ hz
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  change _ = ((if h e = x then c (f (e,true)) else 0) -
      (if h e = x then c (f (e,false)) else 0)) +
    ((if t e = x then c (f (e,false)) else 0) - (if t e = x then c (f (e,true)) else 0))
  by_cases ht : t e = x <;> by_cases hh : h e = x <;>
    simp [ht, hh, sub_add_sub_cancel]

omit [Fintype V] [DecidableEq E] in
private theorem pfAdd (t h : E → V) (a b : E → K) (x : V) :
    BI V E t h (fun e => a e + b e) x = BI V E t h a x + BI V E t h b x := by
  unfold BI
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ht : t e = x <;> by_cases hh : h e = x <;> simp [ht, hh, add_comm]

omit [Fintype V] in
private theorem pfSingle (t h : E → V) (d : E × Bool) (a : K) :
    ∃ b : E → K, ∀ x, BI V E t h b x =
      (if ep t h d = x then a else 0) - (if ep t h (flipD d) = x then a else 0) := by
  rcases d with ⟨e, i⟩
  have hsingle (u : K) (x : V) : BI V E t h (fun j => if j = e then u else 0) x =
      (if t e = x then u else 0) - (if h e = x then u else 0) := by
    unfold BI
    rw [sum_eq_single e]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  cases i
  · exact ⟨_, hsingle a⟩
  · refine ⟨fun j => if j = e then -a else 0, fun x => ?_⟩
    rw [hsingle]
    change _ = (if h e = x then a else 0) - (if t e = x then a else 0)
    by_cases ht : t e = x <;> by_cases hh : h e = x <;> simp [ht, hh]

private theorem pfPath (t h : E → V) (σ : Equiv.Perm (E × Bool))
    (f : E × Bool → Fin m) (he : Emb t h σ f) (a : K) (u v : V) :
    ∃ b : E → K, ∀ x, BI V E t h b x =
      (if u = x then a else 0) - (if v = x then a else 0) := by
  obtain ⟨d, rfl⟩ := he.2.1 u
  obtain ⟨d', rfl⟩ := he.2.1 v
  have hp := he.2.2.2.1 d d'
  induction hp with
  | refl => exact ⟨fun _ => 0, fun x => by simp [BI]⟩
  | tail _ hs ih =>
    rcases hs with (rfl | rfl)
    · simpa only [he.1] using ih
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := pfSingle t h _ a
    refine ⟨fun e => b e + c e, fun x => ?_⟩
    rw [pfAdd, hb, hc, sub_add_sub_cancel]

private theorem pfInitial (t h : E → V) (σ : Equiv.Perm (E × Bool))
    (f : E × Bool → Fin m) (he : Emb t h σ f) (β : V → K) (hβ : (∑ x, β x) = 0) :
    ∃ b : E → K, ∀ x, BI V E t h b x = β x := by
  by_cases hv : Nonempty V
  · obtain ⟨v⟩ := hv
    choose g hg using fun i => pfPath t h σ f he (β i) i v
    refine ⟨fun e => ∑ i, g i e, ?_⟩
    intro x
    have hsum : BI V E t h (fun e => ∑ i, g i e) x = ∑ i, BI V E t h (g i) x := by
      unfold BI
      symm
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      by_cases ht : t e = x <;> by_cases hh : h e = x <;> simp [ht, hh]
    rw [hsum]
    by_cases hx : v = x <;> simp [hg, hx, sum_sub_distrib, hβ]
  · exact ⟨fun _ => 0, fun x => False.elim (hv ⟨x⟩)⟩

end FlowD

private theorem pfColor {E : Type} {m : ℕ} (f : E × Bool → Fin m)
    (hs : SimpleD f) (hc : ColorD (adj f)) (b : E → K) :
    ∃ c : Fin m → K, ∀ e, c (f (e,false)) - c (f (e,true)) ≠ -b e := by
  classical
  let a := fun d : E × Bool => if d.2 then b d.1 else -b d.1
  let w := fun x y => if h : adj f x y then a h.choose else 0
  have hw : ∀ d, w (f d) (f (flipD d)) = a d := by
    intro d
    have hd : adj f (f d) (f (flipD d)) := ⟨d, rfl, rfl⟩
    have hu : hd.choose = d := hs.2 _ _ hd.choose_spec.1 hd.choose_spec.2
    unfold w
    rw [dite_eq_left hd, hu]
  have hanti : ∀ x y, adj f x y → w x y = -w y x := by
    rintro _ _ ⟨d, rfl, rfl⟩
    have hflip : flipD (flipD d) = d := by rcases d with ⟨e, _ | _⟩ <;> rfl
    have hw' := hw (flipD d)
    rw [hflip] at hw'
    rw [hw, hw']
    rcases d with ⟨e, _ | _⟩
    · rfl
    · exact (neg_neg (b e)).symm
  obtain ⟨c, hc'⟩ := hc w hanti
  refine ⟨c, fun e => ?_⟩
  have hne := hc' _ _ ⟨(e,false), rfl, rfl⟩
  rw [hw] at hne
  exact hne

theorem flowD {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (σ : Equiv.Perm (E × Bool)) {m : ℕ} (f : E × Bool → Fin m)
    (he : Emb t h σ f) (_h3 : ThreeEC V E t h) (hs : SimpleD f) (hc : ColorD (adj f)) :
    Z5Conn V E t h ∧ ∃ r : E → ℤ, IntGood V E t h r := by
  constructor
  · intro β hβ
    obtain ⟨b, hb⟩ := pfInitial t h σ f he β hβ
    obtain ⟨c, hne⟩ := pfColor f hs hc b
    let a := fun e => c (f (e,false)) - c (f (e,true))
    refine ⟨fun e => a e + b e, fun e hz => hne e (eq_neg_of_add_eq_zero_left hz), ?_⟩
    intro x
    have ha : BI V E t h a x = 0 := pfFace t h σ f he c x
    rw [pfAdd, ha, hb, zero_add]
  · obtain ⟨c, hc'⟩ := hc (fun _ _ => 0) (fun _ _ _ => by rw [neg_zero])
    let z := fun i => ((c i).val : ℤ)
    refine ⟨fun e => z (f (e,false)) - z (f (e,true)), ?_, pfFace t h σ f he z⟩
    intro e
    have hne : c (f (e,false)) - c (f (e,true)) ≠ 0 := hc' _ _ ⟨(e,false), rfl, rfl⟩
    have hval : (c (f (e,false))).val ≠ (c (f (e,true))).val :=
      fun hv => hne (sub_eq_zero.mpr (ZMod.val_injective 5 hv))
    have hlo := ZMod.val_lt (c (f (e,false)))
    have hhi := ZMod.val_lt (c (f (e,true)))
    simp only [z, abs_eq_max_neg, le_max_iff, max_le_iff]
    omega

end Plane

namespace Plane
open Finset

variable {V E : Type} {m : ℕ} {f : E × Bool → Fin m}

theorem psFlip (d : E × Bool) : flipD (flipD d) = d := by
  rcases d with ⟨e,_|_⟩ <;> rfl

theorem psFst (d : E × Bool) : (flipD d).1 = d.1 := rfl

theorem psOther {d e : E × Bool} (he : d.1 = e.1) : d = e ∨ d = flipD e := by
  rcases d with ⟨a,_|_⟩ <;> rcases e with ⟨b,_|_⟩ <;> change a = b at he <;> subst a <;>
    first | exact Or.inl rfl | exact Or.inr rfl

theorem psSymm (x y : Fin m) (h : adj f x y) : adj f y x := by
  obtain ⟨d,rfl,rfl⟩ := h
  exact ⟨flipD d,rfl,by rw [psFlip]⟩

def psUnit [DecidableEq E] (d : E × Bool) (e : E) : Bit :=
  if e = d.1 then (if d.2 then -1 else 1) else 0

def psDel (u : Fin m) (x : Fin m) : Bit := if u = x then 1 else 0

variable [Fintype E] [DecidableEq E]

theorem psDelta (f : E × Bool → Fin m) (d : E × Bool) (x : Fin m) :
    BD f (psUnit d) x = psDel (f d) x - psDel (f (flipD d)) x := by
  unfold BD
  rw [sum_eq_single d.1]
  · rcases d with ⟨e,_|_⟩
    · simp [psUnit,psDel,show flipD (e,false) = (e,true) from rfl]
    · simp only [psUnit,psDel,show flipD (e,true) = (e,false) from rfl]
      split_ifs <;> abel
  · intro e _ hn
    simp [psUnit,hn]
  · simp

omit [DecidableEq E] in
theorem psPlus (b c : E → Bit) (x : Fin m) :
    BD f (fun e => b e + c e) x = BD f b x + BD f c x := by
  unfold BD
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp [sub_eq_add_neg,add_comm]

omit [DecidableEq E] in
theorem psMinus (b c : E → Bit) (x : Fin m) :
    BD f (fun e => b e - c e) x = BD f b x - BD f c x := by
  unfold BD
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp [sub_eq_add_neg,add_comm]

theorem psPath {W : Finset (Fin m)} {u v : Fin m} (hp : inside (adj f) W u v) :
    ∃ b : E → Bit, (∀ x, BD f b x = psDel u x - psDel v x) ∧
      ∀ d : E × Bool, f d ∉ W → b d.1 = 0 := by
  unfold inside at hp
  induction hp with
  | refl => exact ⟨fun _ => 0,fun x => by simp [BD],fun _ _ => rfl⟩
  | tail _ step ih =>
    obtain ⟨b,hb,hout⟩ := ih
    obtain ⟨hx,hy,d,hd,he⟩ := step
    refine ⟨fun e => b e + psUnit d e, fun x => ?_, fun a ha => ?_⟩
    · rw [psPlus,hb,psDelta,hd,he]
      abel
    · have hn : a.1 ≠ d.1 := by
        intro heq
        rcases psOther heq with rfl|rfl
        · exact ha (hd.symm ▸ hx)
        · exact ha (he.symm ▸ hy)
      dsimp only
      rw [hout a ha]
      simp [psUnit,hn]

variable {t h : E → V} {σ : Equiv.Perm (E × Bool)}

omit [Fintype E] [DecidableEq E] in
theorem psAdjClosed {A : Finset (Fin m)} (ha : blob (adj f) A)
    {u v : Fin m} (hu : u ∈ A) (hv : rim (adj f) A v) :
    inside (adj f) (insert v A) u v := by
  obtain ⟨w,hw,hwv⟩ := hv
  have hi := ha u hu w hw
  have hg : inside (adj f) (insert v A) u w := by
    unfold inside at *
    clear hw hwv
    induction hi with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨mem_insert_of_mem he.1,mem_insert_of_mem he.2.1,he.2.2⟩
  exact Relation.ReflTransGen.tail hg ⟨mem_insert_of_mem hw,mem_insert_self _ _,psSymm _ _ hwv⟩

theorem psCut (hex : ExactD t h f) (hs : SimpleD f)
    {A : Finset (Fin m)} (ha : blob (adj f) A)
    (d b : E × Bool) (hf : f b = f d) (hx : f d ∉ A)
    (hd : f (flipD d) ∈ A)
    (hb : f (flipD b) ∉ A) (hr : rim (adj f) A (f (flipD b))) :
    ∃ z : V → Bit,
      z (t b.1) ≠ z (h b.1) ∧
      (∀ a : E × Bool, f a = f d → a ≠ d → a ≠ b → z (t a.1) = z (h a.1)) ∧
      (∀ a : E × Bool, f a ≠ f d → f a ≠ f (flipD b) → f a ∉ A → z (t a.1) = z (h a.1)) := by
  obtain ⟨p,hp,hout⟩ := psPath (psAdjClosed ha hd hr)
  let g := fun e => (p e + psUnit d e) - psUnit b e
  have hg (x) : BD f g x = 0 := by
    unfold g
    rw [psMinus, psPlus, psDelta, psDelta, hp, hf]
    abel
  obtain ⟨z,hz⟩ := hex g hg
  have hxb : f d ≠ f (flipD b) := by rw [← hf]; exact hs.1 b
  have hub (a : E × Bool) (hfa : f a = f d) : p a.1 = 0 :=
    hout a (by rw [hfa]; exact fun i => (mem_insert.mp i).elim hxb hx)
  have hne (a e : E × Bool) (h1 : f a = f e) (hn : a ≠ e) : a.1 ≠ e.1 := by
    intro he
    rcases psOther he with rfl|rfl
    · exact hn rfl
    · exact hs.1 e h1.symm
  refine ⟨z, ?_, fun a hfa h1 h2 => ?_, fun a h1 h2 h3 => ?_⟩
  · have hbd : b ≠ d := by rintro rfl; contradiction
    rw [← sub_ne_zero, ← hz]
    unfold g
    rw [hub b hf]
    simp [psUnit,hne b d hf hbd]
  · rw [← sub_eq_zero,← hz]
    unfold g
    rw [hub a hfa]
    simp [psUnit,hne a d hfa h1,hne a b (hfa.trans hf.symm) h2]
  · have hnd : a.1 ≠ d.1 := by
      intro he
      rcases psOther he with rfl|rfl
      · exact h1 rfl
      · exact h3 hd
    have hnb : a.1 ≠ b.1 := by
      intro he
      rcases psOther he with rfl|rfl
      · exact h1 hf
      · exact h2 rfl
    rw [← sub_eq_zero,← hz]
    unfold g
    rw [hout a (fun i => (mem_insert.mp i).elim h2 h3)]
    simp [psUnit,hnd,hnb]

end Plane

namespace Plane
open Finset

theorem psSeq {L : Type} (P : Equiv.Perm L) (d : L) (a b c : ℕ)
    (hmin : ∀ i < c, (P ^ i) d ≠ (P ^ c) d)
    (ha : a < b) (hb : b < c)
    (z : L → Bit)
    (cut : ∀ x : L, (∃ i : ℕ, (P^i) d = x) → x ≠ d →
      (z x ≠ z (P.symm x) ↔ x = (P ^ b) d)) :
    z ((P ^ a) d) ≠ z ((P ^ c) d) := by
  have hi (k : ℕ) (hk : k ≤ c) (i : ℕ) (h : i < k) : (P ^ i) d ≠ (P ^ k) d := by
    intro he
    apply hmin (c-k+i) (by omega)
    calc
      _ = (P ^ (c-k)) ((P ^ i) d) := by rw [pow_add]; rfl
      _ = (P ^ (c-k)) ((P ^ k) d) := by rw [he]
      _ = (P ^ c) d := by
        change (P ^ (c-k) * P ^ k) d = _
        rw [← pow_add,Nat.sub_add_cancel hk]
  have hstep (i : ℕ) (hic : i < c) :
      (z ((P ^ (i+1)) d) ≠ z ((P ^ i) d) ↔ i+1 = b) := by
    have hn : (P ^ (i+1)) d ≠ d := by
      simpa using (hi (i+1) hic 0 (by omega)).symm
    have hs := cut _ ⟨i+1,rfl⟩ hn
    have hi' : P.symm ((P ^ (i+1)) d) = (P ^ i) d := by
      rw [pow_succ']
      exact P.symm_apply_apply _
    rw [hi'] at hs
    rw [hs]
    constructor
    · intro he
      rcases lt_trichotomy (i+1) b with h|h|h
      · exact (hi b hb.le (i+1) h he).elim
      · exact h
      · exact (hi (i+1) hic b h he.symm).elim
    · intro he
      rw [he]
  have hz (i : ℕ) (hic : i ≤ c) :
      (i < b → z ((P ^ i) d) = z d) ∧ (b ≤ i → z ((P ^ i) d) ≠ z d) := by
    induction i with
    | zero => exact ⟨fun _ => by simp,fun h => by omega⟩
    | succ i ih =>
      have he := ih (by omega)
      have hs := hstep i hic
      by_cases hi : i+1 = b
      · exact ⟨fun h => by omega, fun _ => by rw [← he.1 (by omega)]; exact hs.mpr hi⟩
      · have hh : z ((P ^ (i+1)) d) = z ((P ^ i) d) :=
          not_not.mp (fun hne => hi (hs.mp hne))
        rw [hh]
        exact ⟨fun h => he.1 (by omega),fun h => he.2 (by omega)⟩
  rw [(hz a (by omega)).1 ha]
  exact ((hz c le_rfl).2 hb.le).symm

variable {V E : Type} [Fintype V] [Fintype E] {m : ℕ} {f : E × Bool → Fin m}
  {t h : E → V} {σ : Equiv.Perm (E × Bool)}

theorem psEq (he : Emb t h σ f) (z : V → Bit) (a : E × Bool) :
    z (ep t h a) = z (ep t h ((flipD (E := E) * σ).symm a)) ↔
    z (t a.1) = z (h a.1) := by
  have hu := he.1 ((flipD (E := E) * σ).symm a)
  have hq : σ ((flipD (E := E) * σ).symm a) = flipD a := by
    apply (flipD (E := E)).injective
    rw [psFlip]
    exact (flipD (E := E) * σ).apply_symm_apply _
  rw [hq] at hu
  rw [← hu]
  rcases a with ⟨e,_|_⟩
  · exact Iff.rfl
  · exact eq_comm

theorem psAlong (he : Emb t h σ f) (z : V → Bit) (u : Fin m)
    (hu : ∀ a : E × Bool, f a = u → z (t a.1) = z (h a.1))
    (a b : E × Bool) (ha : f a = u) (hb : f b = u) :
    z (ep t h a) = z (ep t h b) := by
  let P := flipD (E := E) * σ
  have hface : ∀ x y, f x = f y ↔ ∃ k : ℕ, (P ^ k) x = y := he.2.2.2.2.2.1
  obtain ⟨k,rfl⟩ := (hface a b).mp (ha.trans hb.symm)
  clear hb
  induction k with
  | zero => rfl
  | succ k ih =>
    have hf : f ((P ^ (k+1)) a) = u :=
      ((hface _ _).mpr ⟨k+1,rfl⟩).symm.trans ha
    have hx := (psEq he z _).mpr (hu _ hf)
    have heq : P.symm ((P ^ (k+1)) a) = (P ^ k) a := by
      rw [pow_succ']
      exact P.symm_apply_apply _
    rw [← hx.symm,heq]
    exact ih

theorem psConnected (he : Emb t h σ f) (z : V → Bit) (W : Finset (Fin m))
    (hz : ∀ a : E × Bool, f a ∈ W → z (t a.1) = z (h a.1))
    (a b : E × Bool) (ha : f a ∈ W) (_hb : f b ∈ W)
    (hp : inside (adj f) W (f a) (f b)) : z (ep t h a) = z (ep t h b) := by
  have hu (x) (hx : x ∈ W) := psAlong he z x (fun d hd => hz d (hd.symm ▸ hx))
  suffices hs : ∀ y, inside (adj f) W (f a) y →
      ∀ d, f d = y → z (ep t h a) = z (ep t h d) from hs _ hp b rfl
  intro y hi
  unfold inside at hi
  induction hi with
  | refl => exact fun d hd => hu (f a) ha a d rfl hd
  | tail _ step ih =>
    obtain ⟨hx,hy,e,he1,he2⟩ := step
    intro d hd
    have ht : z (ep t h e) = z (ep t h (flipD e)) := by
      have hg := hz e (he1.symm ▸ hx)
      rcases e with ⟨e,_|_⟩
      · exact hg
      · exact hg.symm
    exact (ih e he1).trans (ht.trans (hu _ hy _ _ he2 hd))

end Plane


namespace Plane
open Finset

theorem psOrder {D : Type} [DecidableEq D] (T : Finset D) (r : D → ℕ)
    (ht : 3 ≤ T.card) (hi : Function.Injective r) :
    ∃ a b c : D, r a < r b ∧ r b < r c ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T := by
  have hn := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨a,ha,hmin⟩ := exists_min_image T r hn
  obtain ⟨c,hc,hmax⟩ := exists_max_image T r hn
  have he : ((T.erase a).erase c).Nonempty := by
    apply card_pos.mp
    by_cases hca : c ∈ T.erase a
    · rw [card_erase_of_mem hca,card_erase_of_mem ha]
      omega
    · rw [erase_eq_of_notMem hca,card_erase_of_mem ha]
      omega
  obtain ⟨b,hb⟩ := he
  obtain ⟨hbc,hb⟩ := mem_erase.mp hb
  obtain ⟨hba,hb⟩ := mem_erase.mp hb
  exact ⟨a,b,c, lt_of_le_of_ne (hmin b hb) (fun hh => hba (hi hh.symm)),
    lt_of_le_of_ne (hmax b hb) (fun hh => hbc (hi hh)),ha,hb,hc⟩

theorem psSame {V E : Type} {t h : E → V} (z : V → Bit) (d : E × Bool)
    (hd : z (t d.1) = z (h d.1)) :
    z (ep t h d) = z (ep t h (flipD d)) := by
  rcases d with ⟨e,_|_⟩
  · exact hd
  · exact hd.symm

theorem psSeparate {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (t h : E → V) (σ : Equiv.Perm (E × Bool)) {m : ℕ} (f : E × Bool → Fin m)
    (he : Emb t h σ f) (hs : SimpleD f) (hex : ExactD t h f) :
    sepProp (adj f) := by
  classical
  intro A U ha hd x hx hr ht
  obtain ⟨u,hu,d,hdx,hdu⟩ := hr
  subst x
  subst u
  let S := U.filter (fun y => adj f (f d) y ∧ rim (adj f) A y)
  have hS (y : S) := mem_filter.mp y.property
  have had (y : S) : ∃ p, f p = f d ∧ f (flipD p) = y.1 := (hS y).2.1
  choose e he0 he1 using had
  let P := flipD (E := E) * σ
  have hface : ∀ x y, f x = f y ↔ ∃ k : ℕ, (P ^ k) x = y := he.2.2.2.2.2.1
  have hh (y : S) := (hface d (e y)).mp (he0 y).symm
  let r : S → ℕ := fun y => Nat.find (hh y)
  have hre (y : S) : (P ^ r y) d = e y := Nat.find_spec (hh y)
  have hrank (y : S) : f (flipD ((P ^ r y) d)) = y.1 := by rw [hre,he1]
  have hi : Function.Injective r := by
    intro a b hab
    apply Subtype.ext
    rw [← hrank a,hab,hrank b]
  have hcard : 3 ≤ (univ : Finset S).card := by
    rw [card_univ,Fintype.card_coe]
    exact ht
  obtain ⟨a,b,c,hab,hbc,_⟩ := psOrder univ r hcard hi
  have ho (y : S) : y.1 ∉ A := fun h => disjoint_left.mp hd h (hS y).1
  have hx0 : f d ∉ A := fun h => disjoint_left.mp hd h hx
  have hy (y : S) : y.1 ≠ f d := by
    rw [← he1 y,← he0 y]
    exact (hs.1 _).symm
  obtain ⟨z,hz,hface0,hrest⟩ :=
    psCut hex hs ha d (e b) (he0 b) hx0 hu (by rw [he1];exact ho b)
      (by rw [he1]; exact (hS b).2.2)
  let W := (U.erase (f d)).erase b.val
  have wa : a.val ∈ W :=
    mem_erase.mpr ⟨fun hab' => hab.ne (congrArg r (Subtype.ext hab')),
      mem_erase.mpr ⟨hy a,(hS a).1⟩⟩
  have wc : c.val ∈ W :=
    mem_erase.mpr ⟨fun hcb' => hbc.ne (congrArg r (Subtype.ext hcb'.symm)),
      mem_erase.mpr ⟨hy c,(hS c).1⟩⟩
  refine ⟨b.val,(hS b).1,(hS b).2.1,(hS b).2.2,a.val,wa,c.val,wc,?_⟩
  intro hp
  have hf (p : E × Bool) (hw : f p ∈ W) : z (t p.1) = z (h p.1) := by
    obtain ⟨hpb,hpw⟩ := mem_erase.mp hw
    obtain ⟨hpd,hpU⟩ := mem_erase.mp hpw
    apply hrest p hpd
    · rw [he1]
      exact hpb
    · exact fun ht => disjoint_left.mp hd ht hpU
  have hseq : z (ep t h (e a)) ≠ z (ep t h (e c)) := by
    rw [← hre,← hre]
    apply psSeq P d (r a) (r b) (r c) _ hab hbc (fun w => z (ep t h w))
    · intro p hreach hne
      have hpd := ((hface d p).mpr hreach).symm
      rw [hre,ne_eq,psEq he]
      exact ⟨fun hn => by_contra fun h => hn (hface0 p hpd hne h),
        fun heq => by rw [heq];exact hz⟩
    · intro k hk heq
      exact Nat.find_min (hh c) hk (heq.trans (hre c))
  have hwa : f (flipD (e a)) ∈ W := by rw [he1]; exact wa
  have hwc : f (flipD (e c)) ∈ W := by rw [he1]; exact wc
  have heq := psConnected he z W hf _ _ hwa hwc (by rw [he1,he1];exact hp)
  have hza := psSame (t := t) (h := h) z (e a) (hf (flipD (e a)) hwa)
  have hzc := psSame (t := t) (h := h) z (e c) (hf (flipD (e c)) hwc)
  exact hseq (hza.trans (heq.trans hzc.symm))

end Plane

namespace Plane
open Finset
section Color
variable {D : Type} [DecidableEq D] {G : D → D → Prop} {w : D → D → K}
    {A U P Q : Finset D} {L : D → Finset K} {F : D → Prop} {q : D → K}

structure PcLaw (G : D → D → Prop) (w : D → D → K) : Prop where
  ir : ∀ x, ¬ G x x
  sy : ∀ x y, G x y → G y x
  skew : ∀ x y, G x y → w x y = -w y x

omit [DecidableEq D] in
theorem PcLaw.rev (H : PcLaw G w) {x y : D} {a b : K} (h : G x y)
    (hne : a - b ≠ w x y) : b - a ≠ w y x := by
  intro he
  apply hne
  rw [H.skew x y h, ← he, neg_sub]

structure PcFrame (G : D → D → Prop) (w : D → D → K)
    (A U : Finset D) (L : D → Finset K) (F : D → Prop) (q : D → K) : Prop where
  bd : ∀ x ∈ U, F x → rim G A x
  pair : ∀ x ∈ U, F x → ∀ y ∈ U, F y → x ≠ y → G x y ∧ q x - q y ≠ w x y
  size : ∀ x ∈ U, ¬ F x → 3 ≤ (L x).card ∧ (¬ rim G A x → 5 ≤ (L x).card)

structure PcPaint (G : D → D → Prop) (w : D → D → K)
    (U : Finset D) (L : D → Finset K) (F : D → Prop) (q c : D → K) : Prop where
  fix : ∀ x ∈ U, F x → c x = q x
  mem : ∀ x ∈ U, ¬ F x → c x ∈ L x
  edge : ∀ x ∈ U, ∀ y ∈ U, G x y → c x - c y ≠ w x y

def PcIH (G : D → D → Prop) (w : D → D → K) (U : Finset D) : Prop :=
  ∀ (B W : Finset D), W.card < U.card → blob G B → Disjoint B W →
  ∀ (l : D → Finset K) (f : D → Prop) (p : D → K), PcFrame G w B W l f p →
    ∃ c : D → K, PcPaint G w W l f p c

omit [DecidableEq D] in
theorem pcInside {x y : D} (h : inside G A x y) (hs : A ⊆ U) : inside G U x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail ⟨hs hxy.1, hs hxy.2.1, hxy.2.2⟩

theorem pcBlob (H : PcLaw G w) (ha : blob G A) (x : D) (hx : rim G A x) :
    blob G (insert x A) := by
  obtain ⟨z, hz, hxz⟩ := hx
  have hi : A ⊆ insert x A := subset_insert x A
  have hz' : z ∈ insert x A := hi hz
  have hx' : x ∈ insert x A := mem_insert_self _ _
  have h1 : inside G (insert x A) x z := Relation.ReflTransGen.single ⟨hx', hz', hxz⟩
  have h2 : inside G (insert x A) z x :=
    Relation.ReflTransGen.single ⟨hz', hx', H.sy x z hxz⟩
  intro i hi' j hj'
  rcases mem_insert.mp hi' with rfl | hi0 <;> rcases mem_insert.mp hj' with rfl | hj0
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.trans h1 (pcInside (ha z hz j hj0) hi)
  · exact Relation.ReflTransGen.trans (pcInside (ha i hi0 z hz) hi) h2
  · exact pcInside (ha i hi0 j hj0) hi

theorem pcJoin (ih : PcIH G w U) (ha : blob G A) (hd : Disjoint A U)
    (h : PcFrame G w A U L F q) (hp : P ⊆ U) (hp' : P.card < U.card)
    (hq : Q ⊆ U) (hq' : Q.card < U.card)
    (cov : ∀ x ∈ U, x ∈ P ∨ x ∈ Q)
    (ecov : ∀ x ∈ U, ∀ y ∈ U, G x y → (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q))
    (bd : ∀ x ∈ P, x ∈ Q → rim G A x)
    (cl : ∀ x ∈ P, x ∈ Q → ∀ y ∈ P, y ∈ Q → x ≠ y → G x y)
    (pf : ∀ x ∈ U, F x → x ∈ P) : ∃ c, PcPaint G w U L F q c := by
  have h1 : PcFrame G w A P L F q :=
    ⟨fun x hx => h.bd x (hp hx),
      fun x hx fx y hy => h.pair x (hp hx) fx y (hp hy),
      fun x hx => h.size x (hp hx)⟩
  obtain ⟨c, hc⟩ := ih A P hp' ha (hd.mono_right hp) L F q h1
  have h2 : PcFrame G w A Q L (fun x => x ∈ P) c := by
    refine ⟨fun x hx fx => bd x fx hx, ?_, ?_⟩
    · intro x hx fx y hy fy hn
      have e := cl x fx hx y fy hy hn
      exact ⟨e, hc.edge x fx y fy e⟩
    · exact fun x hx fx => h.size x (hq hx) (fun hh => fx (pf x (hq hx) hh))
  obtain ⟨d, hd'⟩ := ih A Q hq' ha (hd.mono_right hq) L _ c h2
  let z := fun x => if x ∈ P then c x else d x
  have zp (x : D) (hx : x ∈ P) : z x = c x := by simp [z, hx]
  have zq (x : D) (hx : x ∈ Q) : z x = d x := by
    by_cases hy : x ∈ P
    · exact (zp x hy).trans (hd'.fix x hx hy).symm
    · simp [z, hy]
  refine ⟨z, ?_, ?_, ?_⟩
  · intro x hx fx
    exact (zp x (pf x hx fx)).trans (hc.fix x (pf x hx fx) fx)
  · intro x hx fx
    by_cases hy : x ∈ P
    · rw [zp x hy]
      exact hc.mem x hy fx
    · have hq0 := (cov x hx).resolve_left hy
      rw [zq x hq0]
      exact hd'.mem x hq0 hy
  · intro x hx y hy e
    rcases ecov x hx y hy e with ⟨px, py⟩ | ⟨qx, qy⟩
    · rw [zp x px, zp y py]
      exact hc.edge x px y py e
    · rw [zq x qx, zq y qy]
      exact hd'.edge x qx y qy e

theorem pcSplit (H : PcLaw G w) (ih : PcIH G w U) (ha : blob G A) (hd : Disjoint A U)
    (h : PcFrame G w A U L F q) {x y a b : D}
    (hx : rim G A x) (hy : rim G A y) (hxy : G x y)
    (ha' : a ∈ (U.erase x).erase y) (hb' : b ∈ (U.erase x).erase y)
    (hn : ¬inside G ((U.erase x).erase y) a b) :
    ∃ c, PcPaint G w U L F q c := by
  classical
  let W := (U.erase x).erase y
  let R := fun i => inside G W a i
  let P := U.filter (fun i => i ∉ W ∨ R i)
  let Q := U.filter (fun i => i ∉ W ∨ ¬ R i)
  have hp : P ⊆ U := filter_subset _ _
  have hq : Q ⊆ U := filter_subset _ _
  have hp' : P.card < U.card := by
    apply card_lt_card
    refine ⟨hp, fun hu => ?_⟩
    have h1 := (mem_filter.mp (hu (mem_of_mem_erase (mem_of_mem_erase hb')))).2
    exact hn (h1.resolve_left (not_not.mpr hb'))
  have hq' : Q.card < U.card := by
    apply card_lt_card
    refine ⟨hq, fun hu => ?_⟩
    have h1 := (mem_filter.mp (hu (mem_of_mem_erase (mem_of_mem_erase ha')))).2
    exact (h1.resolve_left (not_not.mpr ha')) Relation.ReflTransGen.refl
  have cov (i : D) (hi : i ∈ U) : i ∈ P ∨ i ∈ Q := by
    by_cases hr : R i
    · exact Or.inl (mem_filter.mpr ⟨hi, Or.inr hr⟩)
    · exact Or.inr (mem_filter.mpr ⟨hi, Or.inr hr⟩)
  have noCross (i : D) (hi : i ∈ U) (j : D) (hj : j ∈ U)
      (g : G i j) (ni : i ∉ Q) (nj : j ∉ P) : False := by
    have iW : i ∈ W := by
      by_contra hh
      exact ni (mem_filter.mpr ⟨hi, Or.inl hh⟩)
    have jW : j ∈ W := by
      by_contra hh
      exact nj (mem_filter.mpr ⟨hj, Or.inl hh⟩)
    have ri : R i := by
      by_contra hh
      exact ni (mem_filter.mpr ⟨hi, Or.inr hh⟩)
    exact nj (mem_filter.mpr ⟨hj, Or.inr (Relation.ReflTransGen.tail ri ⟨iW, jW, g⟩)⟩)
  have ecov (i : D) (hi : i ∈ U) (j : D) (hj : j ∈ U) (g : G i j) :
      (i ∈ P ∧ j ∈ P) ∨ (i ∈ Q ∧ j ∈ Q) := by
    by_cases ni : i ∈ Q
    · by_cases nj : j ∈ Q
      · exact Or.inr ⟨ni, nj⟩
      · exact Or.inl ⟨Classical.byContradiction fun hh => noCross j hj i hi (H.sy i j g) nj hh,
          (cov j hj).resolve_right nj⟩
    · exact Or.inl ⟨(cov i hi).resolve_right ni, Classical.byContradiction fun hh => noCross i hi j hj g ni hh⟩
  have both (i : D) (pi : i ∈ P) (qi : i ∈ Q) : i = x ∨ i = y := by
    have hi : i ∉ W := by
      intro iw
      exact ((mem_filter.mp qi).2.resolve_left (not_not.mpr iw))
        ((mem_filter.mp pi).2.resolve_left (not_not.mpr iw))
    by_cases he : i = x
    · exact Or.inl he
    · exact Or.inr (Classical.byContradiction fun hn' =>
        hi (mem_erase.mpr ⟨hn', mem_erase.mpr ⟨he, hp pi⟩⟩))
  have bd (i : D) (pi : i ∈ P) (qi : i ∈ Q) : rim G A i := by
    rcases both i pi qi with rfl | rfl
    · exact hx
    · exact hy
  have cl (i : D) (pi : i ∈ P) (qi : i ∈ Q) (j : D) (pj : j ∈ P) (qj : j ∈ Q)
      (ne : i ≠ j) : G i j := by
    rcases both i pi qi with rfl | rfl <;> rcases both j pj qj with rfl | rfl
    · exact (ne rfl).elim
    · exact hxy
    · exact H.sy _ _ hxy
    · exact (ne rfl).elim
  by_cases pf : ∀ i ∈ U, F i → i ∈ P
  · exact pcJoin ih ha hd h hp hp' hq hq' cov ecov bd cl pf
  · push Not at pf
    obtain ⟨x₀, hx₀, fx₀, np⟩ := pf
    refine pcJoin ih ha hd h hq hq' hp hp' (fun i hi => (cov i hi).symm)
      (fun i hi j hj g => (ecov i hi j hj g).symm) (fun i qi pi => bd i pi qi)
      (fun i qi pi j qj pj => cl i pi qi j pj qj) ?_
    intro i hi fi
    by_cases ne : i = x₀
    · subst i
      exact (cov x₀ hx₀).resolve_left np
    · have g := (h.pair i hi fi x₀ hx₀ fx₀ ne).1
      exact ((ecov i hi x₀ hx₀ g).resolve_left (fun hh => np hh.2)).1

open Classical in
noncomputable def pcR (G : D → D → Prop) (A U : Finset D) (x : D) :=
  U.filter (fun y => G x y ∧ rim G A y)

open Classical in
omit [DecidableEq D] in
theorem pcRmem {x y : D} : y ∈ pcR G A U x ↔ y ∈ U ∧ G x y ∧ rim G A y :=
  mem_filter

open Classical in
structure PcChoice (G : D → D → Prop) (w : D → D → K) (A U : Finset D)
    (L : D → Finset K) (F : D → Prop) (q : D → K) (x : D) (C : Finset K) : Prop where
  few : C.card ≤ 2
  more : ((pcR G A U x).filter fun y => ¬F y).card < C.card
  fix : ∀ a ∈ C, F x → a = q x
  mem : ∀ a ∈ C, ¬ F x → a ∈ L x
  edge : ∀ a ∈ C, ∀ y ∈ pcR G A U x, F y → a - q y ≠ w x y

open Classical in
omit [DecidableEq D] in
theorem pcSelect (h : PcFrame G w A U L F q) {x : D} (hx : x ∈ U) (nx : ¬F x)
    (hn : (pcR G A U x).card ≤ 2)
    (hn' : ((pcR G A U x).filter (fun y => ¬F y)).card ≤ 1) :
    ∃ C, PcChoice G w A U L F q x C := by
  let R := pcR G A U x
  let T := R.filter F
  let S := R.filter (fun y => ¬F y)
  let bad := T.image (fun y => w x y + q y)
  have ht : T.card + S.card = R.card := card_filter_add_card_filter_not F
  have he : bad.card ≤ T.card := card_image_le
  have hl : S.card + 1 ≤ (L x \ bad).card := by
    have hlen := (h.size x hx nx).1
    have hsub := le_card_sdiff bad (L x)
    change R.card ≤ 2 at hn
    omega
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq hl
  change S.card ≤ 1 at hn'
  refine ⟨C, by omega, show S.card < C.card by omega, fun _ _ hh => (nx hh).elim,
    fun _ ha _ => (mem_sdiff.mp (hC ha)).1, ?_⟩
  intro a ha y hy fy heq
  exact (mem_sdiff.mp (hC ha)).2
    (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, fy⟩, (sub_eq_iff_eq_add.mp heq).symm⟩)

theorem pcDrop (H : PcLaw G w) (ih : PcIH G w U) (h : PcFrame G w A U L F q)
    {x : D} (hx : x ∈ U) {B : Finset D} (hb : blob G B) (hd : Disjoint B (U.erase x))
    (hxB : x ∈ B) (hkeep : ∀ y ∈ U, rim G A y → rim G B y)
    {C : Finset K} (ch : PcChoice G w A U L F q x C) :
    ∃ c, PcPaint G w U L F q c := by
  classical
  let bad := fun y => C.image (fun a => a - w x y)
  let M := fun y => if G x y ∧ ¬rim G A y then L y \ bad y else L y
  have frm : PcFrame G w B (U.erase x) M F q := by
    refine ⟨fun y hy fy => hkeep y (mem_of_mem_erase hy) (h.bd y (mem_of_mem_erase hy) fy),
      fun i hi fi j hj => h.pair i (mem_of_mem_erase hi) fi j (mem_of_mem_erase hj), ?_⟩
    intro y hy fy
    have uy := mem_of_mem_erase hy
    obtain ⟨hlen, hdeep⟩ := h.size y uy fy
    dsimp only [M]
    split
    · rename_i hcy
      have hl := hdeep hcy.2
      have hle : (bad y).card ≤ 2 := card_image_le.trans ch.few
      have hsub := le_card_sdiff (bad y) (L y)
      exact ⟨by omega, fun hn => (hn ⟨x, hxB, H.sy x y hcy.1⟩).elim⟩
    · exact ⟨hlen, fun hn => hdeep (fun hcy => hn (hkeep y uy hcy))⟩
  obtain ⟨c, hc⟩ := ih B (U.erase x) (card_erase_lt_of_mem hx) hb hd M F q frm
  let S := (pcR G A U x).filter (fun y => ¬F y)
  let X := S.image (fun y => w x y + c y)
  have hlt : X.card < C.card := lt_of_le_of_lt card_image_le ch.more
  obtain ⟨a, ha, na⟩ : ∃ a ∈ C, a ∉ X := by
    by_contra! hh
    exact hlt.not_ge (card_le_card (fun _ hy => hh _ hy))
  have avoid (y : D) (hy : y ∈ U) (g : G x y) : a - c y ≠ w x y := by
    have hy' : y ∈ U.erase x := mem_erase.mpr ⟨fun he => H.ir x (he ▸ g), hy⟩
    by_cases hr : rim G A y
    · have hR := pcRmem.mpr ⟨hy, g, hr⟩
      by_cases fy : F y
      · rw [hc.fix y hy' fy]
        exact ch.edge a ha y hR fy
      · intro he
        exact na (mem_image.mpr ⟨y, mem_filter.mpr ⟨hR, fy⟩, (sub_eq_iff_eq_add.mp he).symm⟩)
    · have fy : ¬F y := fun hh => hr (h.bd y hy hh)
      have hm := hc.mem y hy' fy
      have nh := And.intro g hr
      simp only [M, ite_eq_left nh] at hm
      intro he
      exact (mem_sdiff.mp hm).2 (mem_image.mpr ⟨a, ha, sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))⟩)
  let z := fun i => if i = x then a else c i
  have zx : z x = a := by simp [z]
  have zc (i : D) (hi : i ≠ x) : z i = c i := by simp [z, hi]
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i hi fi
    by_cases he : i = x
    · subst i
      exact zx.trans (ch.fix a ha fi)
    · exact (zc i he).trans (hc.fix i (mem_erase.mpr ⟨he, hi⟩) fi)
  · intro i hi fi
    by_cases he : i = x
    · subst i
      rw [zx]
      exact ch.mem a ha fi
    · rw [zc i he]
      have hm := hc.mem i (mem_erase.mpr ⟨he, hi⟩) fi
      dsimp only [M] at hm
      split at hm
      · exact (mem_sdiff.mp hm).1
      · exact hm
  · intro i hi j hj g
    by_cases ei : i = x
    · subst i
      rw [zx, zc j (fun he => H.ir x (he ▸ g))]
      exact avoid j hj g
    · rw [zc i ei]
      by_cases ej : j = x
      · subst j
        rw [zx]
        exact H.rev (H.sy i x g) (avoid i hi (H.sy i x g))
      · rw [zc j ej]
        exact hc.edge i (mem_erase.mpr ⟨ei, hi⟩) j (mem_erase.mpr ⟨ej, hj⟩) g

theorem pcDropRim (H : PcLaw G w) (ih : PcIH G w U) (ha : blob G A) (hd : Disjoint A U)
    (h : PcFrame G w A U L F q) {x : D} (hx : x ∈ U) (rx : rim G A x)
    {C : Finset K} (ch : PcChoice G w A U L F q x C) :
    ∃ c, PcPaint G w U L F q c := by
  have hd' : Disjoint (insert x A) (U.erase x) := by
    refine disjoint_left.mpr (fun i hi hj => ?_)
    rcases mem_insert.mp hi with rfl | hi
    · exact (mem_erase.mp hj).1 rfl
    · exact disjoint_left.mp hd hi (mem_of_mem_erase hj)
  refine pcDrop H ih h hx (pcBlob H ha x rx) hd' (mem_insert_self _ _) ?_ ch
  rintro y _ ⟨z, hz, e⟩
  exact ⟨z, mem_insert_of_mem hz, e⟩

theorem pcAnchor (H : PcLaw G w) (ih : PcIH G w U) (ha : blob G A) (hd : Disjoint A U)
    (hn : ∀ y ∈ U, rim G A y → (pcR G A U y).card ≤ 2)
    (h : PcFrame G w A U L F q) {x : D} (hx : x ∈ U) (fx : F x) :
    ∃ c, PcPaint G w U L F q c := by
  classical
  have rx := h.bd x hx fx
  by_cases ex : ∃ y ∈ pcR G A U x, ¬F y
  · obtain ⟨y, hy, ny⟩ := ex
    obtain ⟨uy, g, ry⟩ := pcRmem.mp hy
    have hlen := hn y uy ry
    have hx' : x ∈ pcR G A U y := pcRmem.mpr ⟨hx, H.sy x y g, rx⟩
    have hm : 0 < ((pcR G A U y).filter F).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx', fx⟩⟩
    have he : ((pcR G A U y).filter F).card +
        ((pcR G A U y).filter (fun z => ¬F z)).card = (pcR G A U y).card :=
      card_filter_add_card_filter_not F
    obtain ⟨_, ch⟩ := pcSelect h uy ny hlen (by omega)
    exact pcDropRim H ih ha hd h uy ry ch
  · have hm : ((pcR G A U x).filter (fun y => ¬F y)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact ex ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
    have ch : PcChoice G w A U L F q x {q x} := by
      refine ⟨by simp, by rw [hm]; simp, fun _ ha _ => mem_singleton.mp ha,
        fun _ _ n => (n fx).elim, ?_⟩
      intro a ha y hy fy
      rw [mem_singleton.mp ha]
      obtain ⟨uy, g, _⟩ := pcRmem.mp hy
      exact (h.pair x hx fx y uy fy (fun he => H.ir y (he ▸ g))).2
    exact pcDropRim H ih ha hd h hx rx ch

theorem pcSparse (H : PcLaw G w) (ih : PcIH G w U) (ha : blob G A) (hd : Disjoint A U)
    (hn : ∀ y ∈ U, rim G A y → (pcR G A U y).card ≤ 2)
    (h : PcFrame G w A U L F q) : ∃ c, PcPaint G w U L F q c := by
  classical
  by_cases hf : ∃ x ∈ U, F x
  · obtain ⟨x, hx, fx⟩ := hf
    exact pcAnchor H ih ha hd hn h hx fx
  have nf (x : D) (hx : x ∈ U) : ¬F x := fun fx => hf ⟨x, hx, fx⟩
  by_cases hr : ∃ x ∈ U, rim G A x
  · obtain ⟨x, hx, rx⟩ := hr
    have hl := (h.size x hx (nf x hx)).1
    obtain ⟨a, ha'⟩ := card_pos.mp (show 0 < (L x).card by omega)
    have hh : PcFrame G w A U L (fun y => y = x) (fun _ => a) := by
      refine ⟨fun y _ he => he.symm ▸ rx, ?_, fun y hy _ => h.size y hy (nf y hy)⟩
      intro i _ ei j _ ej ne
      exact (ne (ei.trans ej.symm)).elim
    obtain ⟨c, hc⟩ := pcAnchor H ih ha hd hn hh hx rfl
    refine ⟨c, fun y hy fy => (nf y hy fy).elim, ?_, hc.edge⟩
    intro y hy _
    by_cases he : y = x
    · subst y
      rw [hc.fix x hx rfl]
      exact ha'
    · exact hc.mem y hy he
  · have no (y : D) (hy : y ∈ U) : ¬rim G A y := fun ry => hr ⟨y, hy, ry⟩
    by_cases hu : U.Nonempty
    · obtain ⟨x, hx⟩ := hu
      have hem : pcR G A U x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        exact no y (pcRmem.mp hy).1 (pcRmem.mp hy).2.2
      obtain ⟨_, ch⟩ := pcSelect h hx (nf x hx) (by simp [hem]) (by simp [hem])
      have hb : blob G {x} := by
        intro i hi j hj
        rw [mem_singleton.mp hi, mem_singleton.mp hj]
        exact Relation.ReflTransGen.refl
      exact pcDrop H ih h hx hb (by simp) (mem_singleton_self x)
        (fun y hy ry => (no y hy ry).elim) ch
    · have he : U = ∅ := not_nonempty_iff_eq_empty.mp hu
      subst U
      exact ⟨q, by constructor <;> simp⟩

theorem pcGeneral (H : PcLaw G w) (sp : sepProp G) (ha : blob G A) (hd : Disjoint A U)
    (h : PcFrame G w A U L F q) : ∃ c, PcPaint G w U L F q c := by
  classical
  generalize he : U.card = n
  induction n using Nat.strong_induction_on generalizing A U L F q with
  | ind n ih =>
    have hi : PcIH G w U := by
      intro B W hw hb hd' l f p hf
      exact ih W.card (hw.trans_eq he) hb hd' hf rfl
    by_cases hn : ∀ y ∈ U, rim G A y → (pcR G A U y).card ≤ 2
    · exact pcSparse H hi ha hd hn h
    · push Not at hn
      obtain ⟨x, hx, rx, hlen⟩ := hn
      obtain ⟨y, _, e, ry, a, ia, b, ib, hn'⟩ := sp A U ha hd x hx rx hlen
      exact pcSplit H hi ha hd h rx ry e ia ib hn'

theorem fiveColor (D : Type) [Fintype D] [DecidableEq D] (G : D → D → Prop)
    (gi : ∀ x, ¬ G x x) (gs : ∀ x y, G x y → G y x) (sp : sepProp G)
    (w : D → D → K) (hw : ∀ x y, G x y → w x y = -w y x) :
    ∃ c : D → K, ∀ x y, G x y → c x - c y ≠ w x y := by
  have H : PcLaw G w := ⟨gi, gs, hw⟩
  have hh : PcFrame G w ∅ univ (fun _ => univ) (fun _ => False) (fun _ => 0) := by
    refine ⟨fun _ _ hf => hf.elim, fun _ _ hf => hf.elim, ?_⟩
    intro i _ _
    simp [K, ZMod.card]
  obtain ⟨c, hc⟩ := pcGeneral H sp (by simp [blob]) (by simp) hh
  exact ⟨c, fun x y => hc.edge x (mem_univ x) y (mem_univ y)⟩

end Color
end Plane

theorem Conjectures.FiveFlow.PlanarThreeEcZ5Connectivity : (by
  classical
  let K : Type := ZMod 5
  let ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
  let IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Z5Conn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ β : V → K, (∑ v : V, β v) = (0 : K) →
      ∃ f : E → K, (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI V E t h f v = β v
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let ThreeEC (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (Cut V E t h S).card
  let PlMap (V E : Type) [Fintype V] [Fintype E] (t h : E → V) : Prop :=
    let ep : E × Bool → V := fun d => if d.2 then h d.1 else t d.1
    let α : Equiv.Perm (E × Bool) := Equiv.prodCongr (Equiv.refl E) (Equiv.swap false true)
    ∃ (σ : Equiv.Perm (E × Bool)) (nf : ℕ) (face : E × Bool → Fin nf),
      (∀ d : E × Bool, ep (σ d) = ep d) ∧
      (∀ v : V, ∃ d : E × Bool, ep d = v) ∧
      (∀ d₁ d₂ : E × Bool, ep d₁ = ep d₂ → ∃ k : ℕ, (σ ^ k) d₁ = d₂) ∧
      (∀ d₁ d₂ : E × Bool, Relation.ReflTransGen (fun x y => σ x = y ∨ α x = y) d₁ d₂) ∧
      Function.Surjective face ∧
      (∀ d₁ d₂ : E × Bool, (face d₁ = face d₂ ↔ ∃ k : ℕ, ((α * σ) ^ k) d₁ = d₂)) ∧
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (nf : ℤ) = 2
  exact
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      ThreeEC V E t h → PlMap V E t h →
      Z5Conn V E t h ∧ ∃ r : E → ℤ, IntGood V E t h r) := by
  dsimp only
  intro V E _ _ _ _ t h h3 hp
  change Plane.ThreeEC V E t h at h3
  change Plane.PlMap V E t h at hp
  obtain ⟨σ,m,f,he⟩ := hp
  change Plane.Emb t h σ f at he
  have heq := Plane.exactD t h σ f he
  have hs := Plane.simpleD t h σ f he h3 heq
  have sep := Plane.psSeparate t h σ f he hs heq
  have gi : ∀ x, ¬ Plane.adj f x x := by
    rintro x ⟨d,hd,he'⟩
    exact hs.1 d (hd.trans he'.symm)
  have col : Plane.ColorD (Plane.adj f) :=
    Plane.fiveColor (Fin m) (Plane.adj f) gi (Plane.psSymm) sep
  exact Plane.flowD t h σ f he h3 hs col
