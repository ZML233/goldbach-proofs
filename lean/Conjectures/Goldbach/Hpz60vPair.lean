import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

private def err (A B : Finset ℂ) (f g h : ℂ → ℂ) : ℂ :=
  (∑ x ∈ A, f x * h x) - ∑ y ∈ B, g y * h y

private def tst {α : Type*} (R : Finset α) (u : α → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  z^k * ∏ i ∈ R, (z-u i)

private theorem errLinear (A B : Finset ℂ) (f g q p : ℂ → ℂ) (u : ℂ) :
    err A B f g (fun z => q z - u*p z) = err A B f g q - u*err A B f g p := by
  have h (S : Finset ℂ) (w : ℂ → ℂ) :
      (∑ z ∈ S, w z*(q z-u*p z)) = (∑ z ∈ S, w z*q z) - u*(∑ z ∈ S, w z*p z) := by
    calc
      (∑ z ∈ S, w z*(q z-u*p z)) = ∑ z ∈ S, (w z*q z-u*(w z*p z)) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum]
  unfold err
  rw [h,h]
  ring

private theorem tstGrow {α : Type*} [DecidableEq α] {R : Finset α} {i : α} (hi : i ∉ R)
    (u : α → ℂ) (k : ℕ) :
    tst (insert i R) u k = fun z => tst R u (k+1) z - u i*tst R u k z := by
  funext z
  unfold tst
  rw [prod_insert hi,pow_succ]
  ring

private theorem productError {α : Type*} (R : Finset α) (u : α → ℂ)
    {A B : Finset ℂ} {f g : ℂ → ℂ} {eps : ℝ} {D : ℕ}
    (_heps : 0 ≤ eps) (hmon : ∀ k ≤ D, ‖err A B f g (fun z => z^k)‖ ≤ eps)
    (hR : ∀ i ∈ R, ‖u i‖ ≤ 1) :
    ∀ k, k+R.card ≤ D → ‖err A B f g (tst R u k)‖ ≤ eps*2^R.card := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro k hk
    have hb : k ≤ D := by simpa using hk
    have ht : tst (∅ : Finset α) u k = (fun z : ℂ => z^k) := by
      funext z
      simp [tst]
    simp only [ht, card_empty, pow_zero, mul_one]
    exact hmon k hb
  | @insert i R hi ih =>
    intro k hk
    rw [card_insert_of_notMem hi] at hk ⊢
    have hR' : ∀ j ∈ R, ‖u j‖ ≤ 1 := fun j hj => hR j (mem_insert_of_mem hj)
    have h₁ := ih hR' (k+1) (by omega)
    have h₂ := ih hR' k (by omega)
    have h₃ := hR i (mem_insert_self _ _)
    rw [tstGrow hi,errLinear]
    calc
      ‖err A B f g (tst R u (k+1)) - u i * err A B f g (tst R u k)‖ ≤
          ‖err A B f g (tst R u (k+1))‖ + ‖u i * err A B f g (tst R u k)‖ :=
        norm_sub_le _ _
      _ ≤ eps*2^R.card + 1*(eps*2^R.card) := by
        rw [norm_mul]
        exact add_le_add h₁ (mul_le_mul h₃ h₂ (norm_nonneg _) zero_le_one)
      _ = _ := by rw [pow_succ]; ring

private theorem productLower {α : Type*} (R : Finset α) (u : α → ℂ) (x : ℂ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ R, r ≤ ‖x-u i‖) :
    r^R.card ≤ ‖tst R u 0 x‖ := by
  classical
  unfold tst
  simp only [pow_zero, one_mul]
  induction R using Finset.induction_on with
  | empty => simp
  | @insert i R hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,prod_insert hi,norm_mul,mul_comm]
    exact mul_le_mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))
      (pow_nonneg hr _) (norm_nonneg _)


private theorem vanishTest {α : Type*} (R : Finset α) (u : α → ℂ) {i : α} (hi : i ∈ R) :
    tst R u 0 (u i) = 0 := by
  have h : (∏ j ∈ R, (u i - u j)) = 0 := prod_eq_zero hi (sub_self _)
  simp only [tst,h,mul_zero]

private theorem findNear {A B : Finset ℂ} {f g : ℂ → ℂ} {eps r m : ℝ}
    (heps : 0 ≤ eps) (hA : ∀ x ∈ A, ‖x‖ ≤ 1) (hB : ∀ y ∈ B, ‖y‖ ≤ 1)
    (hcard : A.card = B.card) (hr : 0 < r) (hm : 0 < m)
    (hf : ∀ x ∈ A, m ≤ ‖f x‖)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*r ≤ ‖x-y‖)
    (herror : ∀ k ≤ 2*A.card-1, ‖err A B f g (fun z => z^k)‖ ≤ eps)
    (hstrict : eps*2^(2*A.card-1) < m*r^(2*A.card-1))
    {x : ℂ} (hx : x ∈ A) : ∃ y ∈ B, ‖x-y‖ < r := by
  classical
  by_contra hbad
  let R := (A.erase x).disjSum B
  let u : ℂ ⊕ ℂ → ℂ := Sum.elim id id
  have hRc : R.card = 2*A.card-1 := by
    have hErase := card_erase_add_one hx
    rw [show R.card = (A.erase x).card + B.card from card_disjSum (A.erase x) B]
    omega
  have hunit : ∀ i ∈ R, ‖u i‖ ≤ 1 := by
    intro i hi
    cases i with
    | inl a => exact hA a (mem_of_mem_erase (inl_mem_disjSum.mp hi))
    | inr b => exact hB b (inr_mem_disjSum.mp hi)
  have hroot : ∀ i ∈ R, r ≤ ‖x-u i‖ := by
    intro i hi
    cases i with
    | inl a =>
      have ha := inl_mem_disjSum.mp hi
      exact (by linarith : r ≤ 2*r).trans
        (hsep x hx a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm)
    | inr b =>
      exact le_of_not_gt fun hh => hbad ⟨b,inr_mem_disjSum.mp hi,hh⟩
  have hbZero : (∑ y ∈ B, g y * tst R u 0 y) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have hmem : Sum.inr y ∈ (A.erase x).disjSum B := inr_mem_disjSum.mpr hy
    have ht := vanishTest R u (show Sum.inr y ∈ R from hmem)
    change tst R u 0 y = 0 at ht
    rw [ht,mul_zero]
  have haOnly : (∑ a ∈ A, f a * tst R u 0 a) = f x * tst R u 0 x := by
    refine sum_eq_single x (fun a ha hn => ?_) (fun hn => (hn hx).elim)
    have hmem : Sum.inl a ∈ (A.erase x).disjSum B := inl_mem_disjSum.mpr (mem_erase.mpr ⟨hn,ha⟩)
    have ht := vanishTest R u (show Sum.inl a ∈ R from hmem)
    change tst R u 0 a = 0 at ht
    rw [ht,mul_zero]
  have hu := productError R u heps herror hunit 0 (by rw [zero_add,hRc])
  have herr : err A B f g (tst R u 0) = f x * tst R u 0 x := by
    unfold err
    rw [haOnly,hbZero,sub_zero]
  rw [hRc,herr,norm_mul] at hu
  have hrprod := productLower R u x hr.le hroot
  rw [hRc] at hrprod
  have hlo := mul_le_mul (hf x hx) hrprod (pow_nonneg hr.le _) (norm_nonneg _)
  exact (not_le_of_gt hstrict) (hlo.trans hu)

private theorem pairFromNear {A B : Finset ℂ} {r : ℝ} (hc : A.card = B.card)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*r ≤ ‖x-y‖)
    (hne : ∀ x ∈ A, ∃ y ∈ B, ‖x-y‖ < r) :
    ∃ π : ℂ → ℂ, Set.BijOn π (↑A : Set ℂ) (↑B : Set ℂ) ∧ ∀ x ∈ A, ‖x-π x‖ < r := by
  classical
  let π : ℂ → ℂ := fun x => if hx : x ∈ A then Classical.choose (hne x hx) else 0
  have hπ (x : ℂ) (hx : x ∈ A) : π x ∈ B ∧ ‖x-π x‖ < r := by
    have h := Classical.choose_spec (hne x hx)
    simpa only [π,dite_eq_left hx] using h
  have hInj : Set.InjOn π (↑A : Set ℂ) := by
    intro x hx y hy heq
    by_contra hn
    have hp := hsep x hx y hy hn
    have hl := (hπ x hx).2
    have hr := (hπ y hy).2
    have ht := norm_add_le (x-π x) (π y-y)
    rw [show (x-π x)+(π y-y) = x-y by rw [heq]; ring, norm_sub_rev (π y) y] at ht
    linarith only [hp,hl,hr,ht]
  let F : (↥A) → (↥B) := fun x => ⟨π x,(hπ x x.2).1⟩
  have hF : Function.Injective F := by
    intro x y h
    exact Subtype.ext (hInj x.2 y.2 (congrArg Subtype.val h))
  have hN : Fintype.card (↥A) = Fintype.card (↥B) := by simpa using hc
  have hS := ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hF,hN⟩).2
  refine ⟨π,⟨fun x hx => (hπ x hx).1,hInj,?_⟩,fun x hx => (hπ x hx).2⟩
  intro y hy
  obtain ⟨x,hx⟩ := hS ⟨y,hy⟩
  exact ⟨x,x.2,congrArg Subtype.val hx⟩


theorem Conjectures.Goldbach.Hpz60vPair : (by
  classical
  exact
    ∀ (A B : Finset ℂ) (f g : ℂ → ℂ) (ε : ℝ),
      0 ≤ ε →
      let E := fun h : ℂ → ℂ => (∑ x ∈ A, f x * h x) - ∑ y ∈ B, g y * h y
      (∀ x ∈ A, ‖x‖ ≤ 1) → (∀ y ∈ B, ‖y‖ ≤ 1) →
      A.card = B.card →
      ∀ r m : ℝ, 0 < r → 0 < m →
      (∀ x ∈ A, m ≤ ‖f x‖) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*r ≤ ‖x-y‖) →
      let D := 2*A.card - 1
      (∀ k : ℕ, k ≤ D → ‖E (fun z => z^k)‖ ≤ ε) →
      ε * 2^D < m * r^D →
      ∃ π : ℂ → ℂ, Set.BijOn π (↑A : Set ℂ) (↑B : Set ℂ) ∧ ∀ x ∈ A, ‖x-π x‖ < r) := by
  intro A B f g eps heps
  dsimp only
  intro hA hB hc r m hr hm hf hsep
  intro herror hstrict
  apply pairFromNear hc hsep
  intro x hx
  exact findNear heps hA hB hc hr hm hf hsep herror hstrict hx
