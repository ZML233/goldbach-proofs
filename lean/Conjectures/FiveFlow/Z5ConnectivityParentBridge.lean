import Conjectures.FiveFlow.Z5ConnectivityContractionAndThetaClosure
import Conjectures.FiveFlow.PlanarThreeEcZ5Connectivity
import Conjectures.FiveFlow.NashWilliamsTutteAndJaegerFourEcElimination
import Conjectures.FiveFlow.IntegerModularEquivalence
import Conjectures.FiveFlow.CyclicSixCubicEndpoint
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

-- We use the five previously verified modules listed in the task brief.
-- Short binary circulations are handled by avoiding at most four scalars,
-- and all fibers of the quotient are repaired while retaining all crossing values.


namespace BridgeZ
open Finset
abbrev K : Type := ZMod 5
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
def KEC (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → r ≤ (Cut V E t h S).card
def Circ2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
def GirthGe (V E : Type) [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      r ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
def IsCDTheta (V E : Type) (t h : E → V) : Prop :=
    ∃ (u v : V) (k : ℕ) (a : Fin k → ℕ)
      (pe : ∀ i : Fin k, Fin (a i) → E)
      (pv : ∀ i : Fin k, Fin (a i + 1) → V),
      u ≠ v ∧ 2 ≤ k ∧ (∀ i, 1 ≤ a i ∧ a i ≤ 4) ∧ 4 ≤ (∑ i : Fin k, (4 - a i)) ∧
      (∀ i, pv i 0 = u ∧ pv i (Fin.last (a i)) = v) ∧
      (∀ (i : Fin k) (r : Fin (a i)),
        (t (pe i r) = pv i r.castSucc ∧ h (pe i r) = pv i r.succ) ∨
        (h (pe i r) = pv i r.castSucc ∧ t (pe i r) = pv i r.succ)) ∧
      Function.Injective (fun p : Σ i : Fin k, Fin (a i) => pe p.1 p.2) ∧
      (∀ (i : Fin k) (r : Fin (a i + 1)), 0 < r.val → r.val < a i → pv i r ≠ u ∧ pv i r ≠ v) ∧
      (∀ (i₁ i₂ : Fin k) (r₁ : Fin (a i₁ + 1)) (r₂ : Fin (a i₂ + 1)),
        0 < r₁.val → r₁.val < a i₁ → 0 < r₂.val → r₂.val < a i₂ →
        pv i₁ r₁ = pv i₂ r₂ → i₁ = i₂ ∧ r₁.val = r₂.val) ∧
      (∀ w : V, ∃ (i : Fin k) (r : Fin (a i + 1)), pv i r = w)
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
def Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
def Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)

end BridgeZ

namespace BridgeZ
open Finset

theorem passCuts {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q] (t h : E → V) (q : V → Q)
    (surj : Function.Surjective q) (p : E → Prop) [DecidablePred p]
    (keep : ∀ e, q (t e) ≠ q (h e) → p e) (hc : KEC V E 3 t h) :
    KEC Q {e : E // p e} 3 (fun e => q (t e.1)) (fun e => q (h e.1)) := by
  rintro A ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨x,rfl⟩ := surj a
  obtain ⟨y,rfl⟩ := surj b
  let S := univ.filter fun v => q v ∈ A
  let C := Cut Q {e : E // p e} (fun e => q (t e.1)) (fun e => q (h e.1)) A
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,ha⟩
  have hy : y ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,fun z =>
    (mem_sdiff.mp hb).2 (mem_filter.mp z).2⟩
  apply (hc S ⟨x,hx⟩ ⟨y,hy⟩).trans
  suffices sub : Cut V E t h S ⊆ C.image Subtype.val from
    (card_le_card sub).trans card_image_le
  intro e he
  have ne : ¬ (q (t e) ∈ A ↔ q (h e) ∈ A) := by
    simpa [Cut,S] using he
  have ep : p e := keep e (by intro z; exact ne (by rw [z]))
  exact mem_image.mpr ⟨⟨e,ep⟩,mem_filter.mpr ⟨mem_univ _,ne⟩,rfl⟩

theorem tiny {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (hc : ¬ 2 ≤ Fintype.card V) : Z5Conn V E t h := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  intro b hb
  refine ⟨fun _ => 1, fun _ => (show (1 : K) ≠ 0 by decide), ?_⟩
  intro x
  have hu : (univ : Finset V) = {x} := by
    ext y; simp [Subsingleton.elim y x]
  rw [hu, sum_singleton] at hb
  rw [hb]
  apply sum_eq_zero
  intro e _
  rw [Subsingleton.elim (t e) (h e), sub_self]

theorem collapseCard {V : Type} [Fintype V] [DecidableEq V] (S : Finset V)
    (hs : 2 ≤ S.card) : Fintype.card (Option {v : V // v ∉ S}) < Fintype.card V := by
  rw [Fintype.card_option, Fintype.card_subtype_compl (fun v => v ∈ S), Fintype.card_coe]
  have := card_le_univ S
  omega

end BridgeZ

namespace BridgeZ
open Finset

def Core : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        2 ≤ Fintype.card V →
        (∀ e : E, t e ≠ h e) →
        (∀ e₁ e₂ : E, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂) →
        KEC V E 3 t h →
        GirthGe V E 5 t h →
        (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          IsCDTheta {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
        (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          2 ≤ S.card ∧
          KEC {v : V // v ∈ S} {e : E // e ∈ H} 3
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∧
          PlMap {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
        Z5Conn V E t h

end BridgeZ

namespace BridgeZ
open Finset

theorem bsAdd {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (f g : E → K) (x : V) :
    BI V E t h (fun e => f e + g e) x =
      BI V E t h f x + BI V E t h g x := by
  unfold BI
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ht : t e = x <;> by_cases hh : h e = x <;> simp [ht, hh, add_comm]

theorem bsSum {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (g : V → E → K) (x : V) :
    BI V E t h (fun e => ∑ i, g i e) x =
      ∑ i, BI V E t h (g i) x := by
  unfold BI
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases ht : t e = x <;> by_cases hh : h e = x <;> simp [ht, hh]

theorem bsSingle {V E : Type} [Fintype E] [DecidableEq V]
    [DecidableEq E] (t h : E → V) (T : Finset E) (e : E) (he : e ∈ T) (a : K) :
    ∃ g : E → K, (∀ j, j ∉ T → g j = 0) ∧ ∀ x,
      BI V E t h g x = (if t e = x then a else 0) - (if h e = x then a else 0) := by
  refine ⟨fun j => if j = e then a else 0, ?_, ?_⟩
  · intro j hj
    simp [ne_of_mem_of_not_mem he hj |>.symm]
  · intro x
    unfold BI
    rw [sum_eq_single e]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

def bsLinked {V E : Type} (t h : E → V) (T : Finset E) (u v : V) :=
  Relation.ReflTransGen (fun x y => ∃ e ∈ T, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)) u v

theorem bsPath {V E : Type} [Fintype E] [DecidableEq V]
    [DecidableEq E] (t h : E → V) (T : Finset E) (u v : V) (a : K)
    (p : bsLinked t h T u v) :
    ∃ g : E → K, (∀ j, j ∉ T → g j = 0) ∧ ∀ x,
      BI V E t h g x = (if u = x then a else 0) - (if v = x then a else 0) := by
  unfold bsLinked at p
  induction p with
  | refl => exact ⟨fun _ => 0, fun _ _ => rfl, fun x => by simp [BI]⟩
  | @tail b c _ hc ih =>
    obtain ⟨e, he, hor⟩ := hc
    have step : ∃ g : E → K, (∀ j, j ∉ T → g j = 0) ∧ ∀ x,
        BI V E t h g x = (if b = x then a else 0) - (if c = x then a else 0) := by
      rcases hor with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · simpa only [ht, hh] using bsSingle t h T e he a
      · obtain ⟨g, hg, hB⟩ := bsSingle t h T e he (-a)
        refine ⟨g, hg, fun x => ?_⟩
        rw [hB, ht, hh]
        by_cases hx : b = x <;> by_cases hy : c = x <;> simp [hx, hy]
    obtain ⟨f, hf, hB⟩ := ih
    obtain ⟨g, hg, hC⟩ := step
    refine ⟨fun j => f j + g j, fun j hj => by simp only [hf j hj, hg j hj, add_zero], fun x => ?_⟩
    rw [bsAdd, hB, hC, sub_add_sub_cancel]


section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem bsReach (t h : E → V) (c : KEC V E 2 t h) (T : Finset E)
    (ht : (univ \ T).card ≤ 1) (u v : V) : bsLinked t h T u v := by
  classical
  let S := univ.filter (bsLinked t h T u)
  have hmem (x : V) : x ∈ S ↔ bsLinked t h T u x := by simp [S]
  by_contra hn
  have hv : v ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, fun hh => hn ((hmem v).mp hh)⟩
  have hc := c S ⟨u, (hmem u).mpr Relation.ReflTransGen.refl⟩ ⟨v, hv⟩
  have hs : Cut V E t h S ⊆ univ \ T := by
    intro j hj
    refine mem_sdiff.mpr ⟨mem_univ _, fun he => (mem_filter.mp hj).2 ?_⟩
    rw [hmem, hmem]
    exact ⟨fun hp => Relation.ReflTransGen.tail hp ⟨j, he, Or.inl ⟨rfl, rfl⟩⟩,
      fun hp => Relation.ReflTransGen.tail hp ⟨j, he, Or.inr ⟨rfl, rfl⟩⟩⟩
  exact (show ¬2 ≤ 1 by decide) (hc.trans ((card_le_card hs).trans ht))

theorem bsInitial (t h : E → V) (c : KEC V E 2 t h)
    (β : V → K) (hβ : (∑ x, β x) = 0) : ∃ f, ∀ x, BI V E t h f x = β x := by
  by_cases hne : Nonempty V
  · obtain ⟨v⟩ := hne
    choose g _ hg using fun i =>
      bsPath t h univ i v (β i) (bsReach t h c univ (by simp) i v)
    refine ⟨fun e => ∑ i, g i e, fun x => ?_⟩
    rw [bsSum]
    by_cases hx : v = x <;> simp [hg, hx, sum_sub_distrib, hβ]
  · exact ⟨fun _ => 0, fun x => (hne ⟨x⟩).elim⟩

theorem bsCycle (t h : E → V) (c : KEC V E 2 t h) (e : E) :
    ∃ g, g e = 1 ∧ ∀ x, BI V E t h g x = 0 := by
  have hh : (univ \ (univ.erase e)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp at hi hj
    exact hi.trans hj.symm
  obtain ⟨g, hg, hb⟩ := bsPath t h (univ.erase e) (h e) (t e) 1
    (bsReach t h c _ hh _ _)
  let d : E → K := fun i => if i = e then 1 else 0
  refine ⟨fun i => g i + d i, ?_, fun x => ?_⟩
  · simp [hg e (by simp), d]
  · have hd : BI V E t h d x = (if t e = x then 1 else 0) - (if h e = x then 1 else 0) := by
      unfold BI
      rw [sum_eq_single e]
      · simp [d]
      · intro i _ hi
        simp [d, hi]
      · simp
    rw [bsAdd, hb, hd, sub_add_sub_cancel, sub_self]

omit [Fintype V] [DecidableEq E] in
theorem bsMul (t h : E → V) (a : K) (g : E → K) (x : V) :
    BI V E t h (fun i => a * g i) x = a * BI V E t h g x := by
  let p : K →+ K := { toFun := fun z => a * z, map_zero' := mul_zero a, map_add' := mul_add a }
  change BI V E t h (fun i => a * g i) x = p (BI V E t h g x)
  unfold BI
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  by_cases ht : t i = x <;> by_cases hh : h i = x <;> simp [ht, hh, p]

omit [DecidableEq E] in
theorem bsAvoid (f g : E → K) (b : Fintype.card E < 5) :
    ∃ a : K, ∀ i : E, g i ≠ 0 → f i + a * g i ≠ 0 := by
  classical
  let r : E → K := fun i => if h : ∃ a, f i + a * g i = 0 then h.choose else 0
  have hsmall : (univ.image r).card < (univ : Finset K).card := by
    rw [card_univ, ZMod.card]
    exact lt_of_le_of_lt card_image_le (by simpa only [card_univ] using b)
  obtain ⟨a, ha⟩ : ∃ a : K, a ∉ univ.image r := by
    by_contra! hh
    exact hsmall.not_ge (card_le_card (fun i _ => hh i))
  refine ⟨a, fun i hi hh => ha (mem_image.mpr ⟨i, mem_univ _, ?_⟩)⟩
  have ex : ∃ a, f i + a * g i = 0 := ⟨a, hh⟩
  unfold r
  rw [dite_eq_left ex]
  have cancel : ∀ x y z : K, z ≠ 0 → x * z = y * z → x = y := by decide
  exact cancel _ _ _ hi (add_left_cancel (ex.choose_spec.trans hh.symm))

theorem smallConn (t h : E → V) (c : KEC V E 2 t h) (b : Fintype.card E < 5) :
    Z5Conn V E t h := by
  intro β hβ
  have aux (S : Finset E) : ∃ f, (∀ i ∈ S, f i ≠ 0) ∧ ∀ x, BI V E t h f x = β x := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨f, hf⟩ := bsInitial t h c β hβ
      exact ⟨f, by simp, hf⟩
    | @insert e S _ ih =>
      obtain ⟨f, hf, hb⟩ := ih
      obtain ⟨g, hg, hz⟩ := bsCycle t h c e
      obtain ⟨a, ha⟩ := bsAvoid f g b
      refine ⟨fun i => f i + a * g i, ?_, fun x => ?_⟩
      · intro i hi
        by_cases hn : g i = 0
        · have hs : i ∈ S := (mem_insert.mp hi).resolve_left (by
            intro he
            subst i
            exact (show (1 : K) ≠ 0 by decide) (hg.symm.trans hn))
          simp only [hn, mul_zero, add_zero]
          exact hf i hs
        · exact ha i hn
      · rw [bsAdd, bsMul, hz, mul_zero, add_zero, hb]
  obtain ⟨f, hf, hb⟩ := aux univ
  exact ⟨f, fun i => hf i (mem_univ _), hb⟩

end
end BridgeZ

namespace BridgeZ
open Finset

theorem simple {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (g : GirthGe V E 5 t h) :
    ∀ e₁ e₂ : E, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨
      (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂ := by
  intro e₁ e₂ he
  by_contra hn
  let P : Finset E := {e₁, e₂}
  let w := fun e => if e ∈ P then (1 : ZMod 2) else 0
  have hw : Circ2 V E t h w := by
    have even : ∀ z : ZMod 2, z + z = 0 := by decide
    intro v
    rw [← sum_subset (subset_univ P)]
    · have h₁ : w e₁ = 1 := by simp [w, P]
      have h₂ : w e₂ = 1 := by simp [w, P]
      unfold P
      rw [sum_pair hn, h₁, h₂]
      rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rw [ht, hh, even]
      · rw [ht, hh, add_comm (if h e₂ = v then (1 : ZMod 2) else 0)
          (if t e₂ = v then (1 : ZMod 2) else 0), even]
    · intro e _ heP
      simp [w, heP]
  have h5 := g w hw ⟨e₁, by simp [w, P]⟩
  have heq : (univ.filter fun e => w e ≠ 0) = P := by
    ext e
    by_cases heP : e ∈ P <;> simp [w, heP]
  rw [heq, show P.card = 2 by simp [P, hn]] at h5
  omega

end BridgeZ

namespace BridgeZ
open Finset

private theorem beCross {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (g : E → ZMod 2) (hg : Circ2 V E t h g) (B : Finset V)
    (i : E) (hi : g i ≠ 0) (hcross : ¬ (t i ∈ B ↔ h i ∈ B)) :
    ∃ j, j ≠ i ∧ g j ≠ 0 ∧ ¬ (t j ∈ B ↔ h j ∈ B) := by
  have hz : (∑ v ∈ B, ∑ e, ((if t e = v then g e else 0) +
      (if h e = v then g e else 0))) = 0 := sum_eq_zero (fun v _ => hg v)
  rw [sum_comm] at hz
  simp only [sum_add_distrib, sum_ite_eq] at hz
  rw [← sum_add_distrib] at hz
  by_contra hn
  rw [sum_eq_single i] at hz
  · by_cases ht : t i ∈ B <;> by_cases hh : h i ∈ B <;>
      simp [ht, hh, hi] at hcross hz
  · intro j _ hj
    by_cases hjg : g j = 0
    · simp [hjg]
    have heq : t j ∈ B ↔ h j ∈ B := by
      by_contra hne
      exact hn ⟨j, hj, hjg, hne⟩
    simp only [heq]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  · simp

theorem extract {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (nl : ∀ e, t e ≠ h e) (bad : ¬ GirthGe V E 5 t h) :
    ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      2 ≤ S.card ∧ H.card < 5 ∧ KEC {v : V // v ∈ S} {e : E // e ∈ H} 2
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) := by
  classical
  obtain ⟨g, hbad⟩ := not_forall.mp bad
  obtain ⟨hg, hbad⟩ := not_imp.mp hbad
  obtain ⟨⟨e, he⟩, hsmall⟩ := not_imp.mp hbad
  let closed := fun B : Finset V => ∀ i, g i ≠ 0 → (t i ∈ B ↔ h i ∈ B)
  let S := univ.filter (fun v => ∀ B : Finset V, t e ∈ B → closed B → v ∈ B)
  have hs (i : E) (hi : g i ≠ 0) : t i ∈ S ↔ h i ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨fun h₁ B ht hc => (hc i hi).mp (h₁ B ht hc),
      fun h₂ B ht hc => (hc i hi).mpr (h₂ B ht hc)⟩
  let H := univ.filter (fun i => g i ≠ 0 ∧ t i ∈ S)
  have hH : ∀ i ∈ H, t i ∈ S ∧ h i ∈ S := by
    intro i hi
    obtain ⟨hi', ht⟩ := (mem_filter.mp hi).2
    exact ⟨ht, (hs i hi').mp ht⟩
  refine ⟨S, H, hH, ?_, ?_, ?_⟩
  · have ht : t e ∈ S := mem_filter.mpr ⟨mem_univ _, fun _ ht _ => ht⟩
    exact one_lt_card.mpr ⟨_, ht, _, (hs e he).mp ht, nl e⟩
  · apply lt_of_le_of_lt _ (lt_of_not_ge hsmall)
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
  intro A hx hy
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  let B : Finset V := A.image (fun v => v.val)
  have hm (v : {v : V // v ∈ S}) : v.val ∈ B ↔ v ∈ A := by
    constructor
    · intro hv
      obtain ⟨w, hw, heq⟩ := mem_image.mp hv
      exact (Subtype.ext heq : w = v) ▸ hw
    · exact fun hv => mem_image.mpr ⟨v, hv, rfl⟩
  have hsome : ∃ i, g i ≠ 0 ∧ ¬ (t i ∈ B ↔ h i ∈ B) := by
    by_contra hn
    have hc : closed B := by
      intro i hi
      by_contra hne
      exact hn ⟨i, hi, hne⟩
    by_cases ht : t e ∈ B
    · have hb := (mem_filter.mp y.2).2 B ht hc
      exact (mem_sdiff.mp hy).2 ((hm y).mp hb)
    · have hc' : closed (univ \ B) := by
        intro i hi
        simp [hc i hi]
      have hb := (mem_filter.mp x.2).2 (univ \ B) (mem_sdiff.mpr ⟨mem_univ _, ht⟩) hc'
      exact (mem_sdiff.mp hb).2 ((hm x).mpr hx)
  have lift (i : E) (hi : g i ≠ 0) (hc : ¬ (t i ∈ B ↔ h i ∈ B)) :
      ∃ j ∈ Cut {v : V // v ∈ S} {e : E // e ∈ H}
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) A,
        j.val = i := by
    have hsub : B ⊆ S := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := mem_image.mp hv
      exact w.2
    have ht : t i ∈ S := by
      by_contra hne
      exact hc ⟨fun hv => False.elim (hne (hsub hv)),
        fun hv => False.elim (hne ((hs i hi).mpr (hsub hv)))⟩
    have hiH : i ∈ H := mem_filter.mpr ⟨mem_univ _, hi, ht⟩
    refine ⟨⟨i, hiH⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [← hm, ← hm]
    exact hc
  obtain ⟨i, hi, hci⟩ := hsome
  obtain ⟨j, hji, hj, hcj⟩ := beCross t h g hg B i hi hci
  obtain ⟨i', hi', rfl⟩ := lift i hi hci
  obtain ⟨j', hj', rfl⟩ := lift j hj hcj
  exact one_lt_card.mpr ⟨_, hj', _, hi', fun heq => hji (congrArg Subtype.val heq)⟩

end BridgeZ

namespace BridgeZ
open Finset

def Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
def Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
def HasCycle (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Prop :=
    ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 V E t h g
def CycConn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, HasCycle V E t h S →
      HasCycle V E t h ((Finset.univ : Finset V) \ S) → k ≤ (Cut V E t h S).card

private def bcInside {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (S : Finset V) : Finset E :=
  univ.filter (fun e => t e ∈ S ∧ h e ∈ S)

private theorem bcDegree {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (S : Finset V) (cu : Cubic V E t h) :
    S.card * 3 = (bcInside t h S).card * 2 + (Cut V E t h S).card := by
  unfold Cubic at cu
  have aux (p : E → V) :
      (∑ x ∈ S, (univ.filter (fun e => p e = x)).card) =
        ∑ e, if p e ∈ S then 1 else 0 := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [sum_ite_eq]
  calc
    S.card * 3 = ∑ x ∈ S, Deg V E t h x := by simp [cu, smul_eq_mul]
    _ = _ := by
      unfold Deg bcInside Cut
      rw [sum_add_distrib, aux t, aux h, ← sum_add_distrib,
        card_filter, card_filter, Nat.mul_two, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [ht, hh]

private def bcBd {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (g : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e : E, ((if t e = v then g e else 0) + (if h e = v then g e else 0))

private theorem bcCycle {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (t h : E → V) (S : Finset V) (hs : S.Nonempty)
    (hc : S.card ≤ (bcInside t h S).card) : HasCycle V E t h S := by
  obtain ⟨u, hu⟩ := hs
  let I := bcInside t h S
  let extn := fun (a : ↥I → ZMod 2) (e : E) => if he : e ∈ I then a ⟨e, he⟩ else 0
  let F : (↥I → ZMod 2) → (↥(S.erase u) → ZMod 2) :=
    fun a x => bcBd t h (extn a) x.val
  have hn : ¬ Function.Injective F := by
    intro hi
    have hcard := Fintype.card_le_of_injective F hi
    simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card, card_erase_of_mem hu] at hcard
    have hle := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp hcard
    have hpos := card_pos.mpr (show S.Nonempty from ⟨u, hu⟩)
    change S.card ≤ I.card at hc
    omega
  have pair : ∃ a b, F a = F b ∧ a ≠ b := by
    by_contra h
    exact hn fun a b eq => Classical.byContradiction (fun ne => h ⟨a, b, eq, ne⟩)
  obtain ⟨a, b, hab, hne⟩ := pair
  let g := fun e => extn a e - extn b e
  have supp (e) (he : g e ≠ 0) : t e ∈ S ∧ h e ∈ S := by
    by_cases hi : e ∈ I
    · exact (mem_filter.mp hi).2
    · exact (he (by simp [g, extn, hi])).elim
  refine ⟨g, ?_, supp, ?_⟩
  · by_contra hg
    apply hne
    funext e
    have hh : g e.val = 0 := Classical.byContradiction (fun ne => hg ⟨e.val, ne⟩)
    simpa [g, extn, e.property] using sub_eq_zero.mp hh
  · have hz (v : V) (hv : v ≠ u) : bcBd t h g v = 0 := by
      by_cases hin : v ∈ S
      · have eq : bcBd t h (extn a) v = bcBd t h (extn b) v :=
          congrFun hab ⟨v, mem_erase.mpr ⟨hv, hin⟩⟩
        rw [← sub_eq_zero] at eq
        refine Eq.trans ?_ eq
        unfold bcBd
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro e _
        by_cases ht : t e = v <;> by_cases hh : h e = v <;>
          simp [g, ht, hh, sub_add_sub_comm]
      · apply sum_eq_zero
        intro e _
        by_cases he : g e = 0
        · simp [he]
        · obtain ⟨ht, hh⟩ := supp e he
          simp [ne_of_mem_of_not_mem ht hin, ne_of_mem_of_not_mem hh hin]
    have htotal : (∑ v, bcBd t h g v) = 0 := by
      have even : ∀ z : ZMod 2, z + z = 0 := by decide
      unfold bcBd
      rw [sum_comm]
      simp [sum_add_distrib, even]
    intro v
    change bcBd t h g v = 0
    by_cases hv : v = u
    · subst v
      rwa [sum_eq_single u (fun w _ hw => hz w hw) (by simp)] at htotal
    · exact hz v hv

theorem cubicKEC {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (cu : Cubic V E t h) (cy : CycConn V E 6 t h) : KEC V E 3 t h := by
  intro S hs ht
  by_contra hn
  have cyc (T : Finset V) (hT : T.Nonempty) (he : (Cut V E t h T).card < 3) :
      HasCycle V E t h T := by
    apply bcCycle t h T hT
    have hp := card_pos.mpr hT
    have hd := bcDegree t h T cu
    omega
  have heq : Cut V E t h (univ \ S) = Cut V E t h S := by
    ext e
    by_cases h₁ : t e ∈ S <;> by_cases h₂ : h e ∈ S <;> simp [Cut, h₁, h₂]
  have low := lt_of_not_ge hn
  have hx := cy S (cyc S hs low) (cyc _ ht (by rw [heq]; exact low))
  omega

end BridgeZ

namespace BridgeZ
open Finset

theorem fiberLift {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q] (t h : E → V) (q : V → Q)
    (hf : ∀ x : Q, let Sx := Finset.univ.filter (fun v : V => q v = x)
      Sx.card = 1 ∨ ∃ (H : Finset E) (hH : ∀ e ∈ H, t e ∈ Sx ∧ h e ∈ Sx),
        Z5Conn {v : V // v ∈ Sx} {e : E // e ∈ H}
          (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩))
    (g : {e : E // q (t e) ≠ q (h e)} → K) (hg : ∀ e, g e ≠ 0)
    (hz : ∀ x, BI Q {e : E // q (t e) ≠ q (h e)}
      (fun e => q (t e.1)) (fun e => q (h e.1)) g x = 0) :
    ∃ f : E → K, (∀ e, f e ≠ 0) ∧ ∀ x, BI V E t h f x = 0 := by
  let S := fun x => univ.filter (fun v : V => q v = x)
  let link := fun (f : E → K) => ∀ e : {e : E // q (t e) ≠ q (h e)}, f e.1 = g e
  let b : E → K := fun e => if he : q (t e) ≠ q (h e) then g ⟨e, he⟩ else 1
  have hb : link b := fun e => dite_eq_left e.2
  have hnb (e : E) : b e ≠ 0 := by
    unfold b
    split
    · apply hg
    · decide
  have hsum (f : E → K) (hl : link f) (x : Q) : (∑ v ∈ S x, BI V E t h f v) = 0 := by
    unfold BI
    rw [sum_comm]
    simp only [sum_sub_distrib, sum_ite_eq, S, mem_filter, mem_univ, true_and]
    have hh := hz x
    unfold BI at hh
    rw [sum_sub_distrib] at hh
    rw [← sum_sub_distrib, ← Fintype.sum_subtype_add_sum_subtype (fun e => q (t e) ≠ q (h e))]
    rw [sum_eq_zero (s := (univ : Finset {e : E // ¬ q (t e) ≠ q (h e)})) (by
      intro e _
      rw [not_not.mp e.2, sub_self]), add_zero]
    unfold link at hl
    simp only [hl, sum_sub_distrib]
    exact hh
  have localFlow (x : Q) : ∃ w : E → K, (∀ e, w e ≠ 0) ∧ link w ∧
      ∀ v ∈ S x, BI V E t h w v = 0 := by
    have hfx := hf x
    change (S x).card = 1 ∨ ∃ (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S x ∧ h e ∈ S x),
        Z5Conn {v : V // v ∈ S x} {e : E // e ∈ H}
          (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) at hfx
    rcases hfx with hs | ⟨H, hH, hc⟩
    · refine ⟨b, hnb, hb, ?_⟩
      obtain ⟨v, hv⟩ := card_eq_one.mp hs
      have hz' := hsum b hb x
      rw [hv, sum_singleton] at hz'
      rw [hv]
      simpa using hz'
    have hnot (e : {e : E // q (t e) ≠ q (h e)}) : e.1 ∉ H := by
      intro he
      obtain ⟨ht, hh⟩ := hH _ he
      exact e.2 (((mem_filter.mp ht).2).trans (mem_filter.mp hh).2.symm)
    let c : E → K := fun e => if e ∈ H then 0 else b e
    have hc' : link c := by
      intro e
      simp [c, hnot e, hb e]
    have hsum' : (∑ v : {v : V // v ∈ S x}, -BI V E t h c v.1) = 0 := by
      rw [sum_neg_distrib, ← sum_subtype (S x) (fun _ => Iff.rfl), hsum c hc', neg_zero]
    obtain ⟨r, hr, hbr⟩ := hc _ hsum'
    let w : E → K := fun e => if he : e ∈ H then r ⟨e,he⟩ else b e
    refine ⟨w, ?_, ?_, ?_⟩
    · intro e
      unfold w
      split
      · apply hr
      · apply hnb
    · intro e
      simp [w, hnot e, hb e]
    intro v hv
    have hd : BI V E t h w v - BI V E t h c v = -BI V E t h c v := by
      have ha := hbr ⟨v,hv⟩
      rw [← ha]
      unfold BI
      rw [← sum_sub_distrib, ← Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ H)]
      rw [sum_eq_zero (s := (univ : Finset {e : E // e ∉ H})) (by
        intro e _
        simp [w,c,e.2]), add_zero]
      rw [Subsingleton.elim (Subtype.fintype (fun e => e ∈ H)) (Finset.Subtype.fintype H)]
      apply sum_congr rfl
      intro e _
      simp [w,c,e.2,Subtype.ext_iff]
    exact sub_left_inj.mp (hd.trans (zero_sub _).symm)
  choose w hn hl hw using localFlow
  refine ⟨fun e => w (q (t e)) e, fun e => hn _ _, ?_⟩
  intro v
  have hv : v ∈ S (q v) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [← hw _ _ hv]
  unfold BI
  apply sum_congr rfl
  intro e _
  have he : w (q (t e)) e = w (q (h e)) e := by
    by_cases hq : q (t e) = q (h e)
    · rw [hq]
    exact (hl _ ⟨e,hq⟩).trans (hl _ ⟨e,hq⟩).symm
  congr 1
  · by_cases ht : t e = v <;> simp [ht]
  · by_cases hh : h e = v
    · simp [he, hh]
    · simp [hh]

end BridgeZ

open BridgeZ Finset

theorem Conjectures.FiveFlow.Z5ConnectivityParentBridge : (by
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
  let KEC (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → r ≤ (Cut V E t h S).card
  let Circ2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let GirthGe (V E : Type) [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      r ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let IsCDTheta (V E : Type) (t h : E → V) : Prop :=
    ∃ (u v : V) (k : ℕ) (a : Fin k → ℕ)
      (pe : ∀ i : Fin k, Fin (a i) → E)
      (pv : ∀ i : Fin k, Fin (a i + 1) → V),
      u ≠ v ∧ 2 ≤ k ∧ (∀ i, 1 ≤ a i ∧ a i ≤ 4) ∧ 4 ≤ (∑ i : Fin k, (4 - a i)) ∧
      (∀ i, pv i 0 = u ∧ pv i (Fin.last (a i)) = v) ∧
      (∀ (i : Fin k) (r : Fin (a i)),
        (t (pe i r) = pv i r.castSucc ∧ h (pe i r) = pv i r.succ) ∨
        (h (pe i r) = pv i r.castSucc ∧ t (pe i r) = pv i r.succ)) ∧
      Function.Injective (fun p : Σ i : Fin k, Fin (a i) => pe p.1 p.2) ∧
      (∀ (i : Fin k) (r : Fin (a i + 1)), 0 < r.val → r.val < a i → pv i r ≠ u ∧ pv i r ≠ v) ∧
      (∀ (i₁ i₂ : Fin k) (r₁ : Fin (a i₁ + 1)) (r₂ : Fin (a i₂ + 1)),
        0 < r₁.val → r₁.val < a i₁ → 0 < r₂.val → r₂.val < a i₂ →
        pv i₁ r₁ = pv i₂ r₂ → i₁ = i₂ ∧ r₁.val = r₂.val) ∧
      (∀ w : V, ∃ (i : Fin k) (r : Fin (a i + 1)), pv i r = w)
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
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  exact
    ((∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        2 ≤ Fintype.card V →
        (∀ e : E, t e ≠ h e) →
        (∀ e₁ e₂ : E, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂) →
        KEC V E 3 t h →
        GirthGe V E 5 t h →
        (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          IsCDTheta {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
        (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          2 ≤ S.card ∧
          KEC {v : V // v ∈ S} {e : E // e ∈ H} 3
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∧
          PlMap {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
        Z5Conn V E t h) →
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r) ∧
    (∀ (V E Q : Type) [Fintype V] [Fintype E] [Fintype Q] [DecidableEq V] [DecidableEq E]
      [DecidableEq Q] (t h : E → V) (q : V → Q),
      Function.Surjective q →
      (∀ x : Q,
        let Sx : Finset V := Finset.univ.filter (fun v : V => q v = x)
        Sx.card = 1 ∨
        ∃ (H : Finset E) (hH : ∀ e ∈ H, t e ∈ Sx ∧ h e ∈ Sx),
          IsCDTheta {v : V // v ∈ Sx} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∨
          (KEC {v : V // v ∈ Sx} {e : E // e ∈ H} 3
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∧
           PlMap {v : V // v ∈ Sx} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩))) →
      KEC Q {e : E // q (t e) ≠ q (h e)} 4 (fun e => q (t e.1)) (fun e => q (h e.1)) →
      ∃ r : E → ℤ, IntGood V E t h r)) := by
  classical
  have mainF := Conjectures.FiveFlow.Z5ConnectivityContractionAndThetaClosure
  have plan := Conjectures.FiveFlow.PlanarThreeEcZ5Connectivity
  have elim4 := Conjectures.FiveFlow.NashWilliamsTutteAndJaegerFourEcElimination
  have modI := Conjectures.FiveFlow.IntegerModularEquivalence
  have endpoint := Conjectures.FiveFlow.CyclicSixCubicEndpoint
  dsimp only at mainF
  dsimp only
  have all3 (core : BridgeZ.Core) (n : ℕ) (V E : Type) [Fintype V] [Fintype E]
      [DecidableEq V] [DecidableEq E] (t h : E → V)
      (sz : Fintype.card V ≤ n) (hc : KEC V E 3 t h) : Z5Conn V E t h := by
    induction n using Nat.strong_induction_on generalizing V E with
    | ind n ih =>
      by_cases hv : 2 ≤ Fintype.card V
      · refine ((mainF.1 V E t h).1).mpr ?_
        have cc := passCuts t h id Function.surjective_id (fun e => t e ≠ h e)
          (fun _ hne => hne) hc
        suffices aux : ∀ (D : Type) [Fintype D] [DecidableEq D] (l r : D → V),
            (∀ d, l d ≠ r d) → KEC V D 3 l r → Z5Conn V D l r from
          aux {e : E // t e ≠ h e} (fun e => t e.1) (fun e => h e.1) (fun e => e.2) cc
        intro D _ _ l r nl ec
        have step (S : Finset V) (H : Finset D) (hH : ∀ e ∈ H, l e ∈ S ∧ r e ∈ S)
            (s2 : 2 ≤ S.card)
            (con : Z5Conn {v : V // v ∈ S} {e : D // e ∈ H}
              (fun e => ⟨l e.1, (hH e.1 e.2).1⟩) (fun e => ⟨r e.1, (hH e.1 e.2).2⟩)) :
            Z5Conn V D l r := by
          have hs : S.Nonempty := card_pos.mp (by omega)
          refine ((mainF.2.1 V D l r S H hs hH con).1).mpr ?_
          let Q := Option {v : V // v ∉ S}
          let q : V → Q := fun v => if hv : v ∈ S then none else some ⟨v,hv⟩
          have qs : Function.Surjective q := by
            rintro (_ | x)
            · obtain ⟨x,hx⟩ := hs
              exact ⟨x, dite_eq_left hx⟩
            · exact ⟨x.1,dite_eq_right x.2⟩
          have eq := passCuts l r q qs (fun e => ¬ (l e ∈ S ∧ r e ∈ S)) (by
            rintro e he ⟨hl,hr⟩
            apply he
            simp [q,hl,hr]) ec
          exact ih (Fintype.card Q) (lt_of_lt_of_le (collapseCard S s2) sz)
            Q {e : D // ¬ (l e ∈ S ∧ r e ∈ S)} (fun e => q (l e.1))
              (fun e => q (r e.1)) le_rfl eq
        by_contra bad
        have gi : GirthGe V D 5 l r := by
          by_contra neg
          obtain ⟨S,H,hH,s2,b,c⟩ := BridgeZ.extract l r nl neg
          exact bad (step S H hH s2 (smallConn _ _ c (by rw [Fintype.card_coe]; exact b)))
        apply bad
        refine core V D l r hv nl (BridgeZ.simple l r gi) ec gi ?_ ?_
        · rintro ⟨S,H,hH,th⟩
          have s2 : 2 ≤ S.card := by
            obtain ⟨u,v,_,_,_,_,uv,_⟩ := th
            exact one_lt_card.mpr ⟨u.1,u.2,v.1,v.2,fun w => uv (Subtype.ext w)⟩
          exact bad (step S H hH s2 (mainF.2.2.1 _ _ _ _ th))
        · rintro ⟨S,H,hH,s2,co,em⟩
          exact bad (step S H hH s2 (plan _ _ _ _ co em).1)
      · exact BridgeZ.tiny t h hv
  constructor
  · intro core
    apply endpoint
    intro V E _ _ _ _ t h _ cu cy _
    have hc := cubicKEC t h cu cy
    obtain ⟨f,hf,hz⟩ := all3 core (Fintype.card V) V E t h le_rfl hc (fun _ => 0) (by simp)
    exact ⟨f,hz,hf⟩
  · intro V E Q _ _ _ _ _ _ t h q _ fib ec
    let D := {e : E // q (t e) ≠ q (h e)}
    let l : D → Q := fun e => q (t e.1)
    let r : D → Q := fun e => q (h e.1)
    have fl := elim4.2.2 Q D l r ec
    obtain ⟨g,hz,hg⟩ := (modI Q D l r).mp fl
    apply (modI V E t h).mpr
    suffices lift : ∃ f : E → K, (∀ e, f e ≠ 0) ∧ ∀ x, BI V E t h f x = 0 by
      obtain ⟨f,hf,hh⟩ := lift
      exact ⟨f,hh,hf⟩
    refine fiberLift t h q ?_ g hg hz
    intro x
    rcases fib x with single | ⟨H,hH,theta | ⟨c,p⟩⟩
    · exact Or.inl single
    · exact Or.inr ⟨H,hH,mainF.2.2.1 _ _ _ _ theta⟩
    · exact Or.inr ⟨H,hH,(plan _ _ _ _ c p).1⟩
