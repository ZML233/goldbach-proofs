import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Field.ZMod

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic

namespace ArTwo19
open Finset
private theorem null (Q : Finset ℕ) (H : Finset ℕ) (A : ℕ → ℕ → ZMod 2)
    (h : H.card < Q.card) :
    ∃ d : ℕ → ZMod 2, (∃ q ∈ Q, d q ≠ 0) ∧ ∀ V ∈ H, ∑ q ∈ Q, A V q * d q = 0 := by
  classical
  let M : Matrix (↥H) (↥Q) (ZMod 2) := Matrix.of fun V q => A V.val q.val
  have hi : ¬ Function.Injective M.mulVecLin := by
    intro hi
    have e := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at e
    exact h.not_ge e
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨x,y,he,hne⟩ := hi
  let u := x-y
  have hz : M.mulVecLin u = 0 := by rw [show u = x-y from rfl, map_sub, he, sub_self]
  let d := fun q : ℕ => if hq : q ∈ Q then u ⟨q,hq⟩ else 0
  have hd (q : ↥Q) : d q.val = u q := by simp [d,q.property]
  refine ⟨d, ?_, ?_⟩
  · by_contra! h0
    apply hne
    apply sub_eq_zero.mp
    funext q
    exact (hd q).symm.trans (h0 q q.property)
  · intro V hV
    rw [← Finset.sum_attach]
    simp only [hd]
    exact congrFun hz ⟨V,hV⟩

private lemma par (P : Finset ℕ) (a : ℕ → ℕ) :
    (∑ i ∈ P, a i) % 2 = 0 ↔ ∑ i ∈ P, (a i : ZMod 2) = 0 := by
  rw [← Nat.even_iff, ← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]

private theorem missing (H I : Finset ℕ) (A : ℕ → ℕ → ℕ) (h : H.card < I.card) :
    ∃ W ⊆ I, W ≠ ∅ ∧ ∀ r ∈ H, (∑ j ∈ W, A r j) % 2 = 0 := by
  obtain ⟨d,⟨u,hu,hdu⟩,hz⟩ := null I H (fun r j => (A r j : ZMod 2)) h
  let W := I.filter (fun j => d j ≠ 0)
  refine ⟨W,filter_subset _ _,nonempty_iff_ne_empty.mp ⟨u,mem_filter.mpr ⟨hu,hdu⟩⟩,?_⟩
  intro r hr
  rw [par, show W = I.filter (fun j => d j ≠ 0) from rfl, sum_filter]
  refine Eq.trans (sum_congr rfl ?_) (hz r hr)
  intro j _
  by_cases hd : d j = 0
  · simp [hd]
  · have hh := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hd
    simp [hh]

private theorem recover (U W : Finset ℕ) (A : ℕ → ℕ → ℕ) (r : ℕ) (hr : r ∈ U)
    (hcol : ∀ j ∈ W, (∑ t ∈ U, A t j) % 2 = 0)
    (hrow : ∀ t ∈ U, t ≠ r → (∑ j ∈ W, A t j) % 2 = 0) :
    (∑ j ∈ W, A r j) % 2 = 0 := by
  rw [par]
  have all : (∑ t ∈ U, ∑ j ∈ W, (A t j : ZMod 2)) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero (fun j hj => (par U _).mp (hcol j hj))
  rw [sum_eq_single_of_mem r hr (fun t ht hne => (par W _).mp (hrow t ht hne))] at all
  exact all
end ArTwo19
open Finset ArTwo19


theorem Conjectures.TriangleLogSaving.ArCut2 : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q then (0 : ℕ) else 1
let m := fun n => (rows n).card
let I := fun n => Finset.range (m n)
let K := fun n => (I n).powerset.filter fun V =>
  ∀ q ∈ rows n, (∑ j ∈ V, bit q j) % 2 = 0
let L := fun n => (rows n).powerset.filter fun U =>
  ∀ j ∈ I n, (∑ q ∈ U, bit q j) % 2 = 0
let pos := fun (n : ℕ) (F : Finset ℕ) (q : ℕ) => if q ∈ F then n - q else q
let full := fun n F => ∀ W ∈ (I n).powerset,
  (∀ q ∈ rows n, (∑ j ∈ W, bit (pos n F q) j) % 2 = 0) → W = ∅
∀ (n : ℕ) (V U : Finset ℕ),
  (K n).card = 2 → V ∈ K n → V ≠ ∅ → U ∈ L n → U ≠ ∅ →
  ∀ q ∈ rows n,
    full n {q} ↔ (q ∈ U ∧ (∑ j ∈ V, bit (n - q) j) % 2 = 1)) := by

  classical
  intro rows bit m I K L pos full n V U hK hv hvn hu hun q hq
  have hs : U ⊆ rows n := mem_powerset.mp (mem_filter.mp hu).1
  have hc : ∀ j ∈ I n, (∑ t ∈ U, bit t j) % 2 = 0 := (mem_filter.mp hu).2
  have hp : V ∈ (I n).powerset := (mem_filter.mp hv).1
  have hr : ∀ t ∈ rows n, (∑ j ∈ V, bit t j) % 2 = 0 := (mem_filter.mp hv).2
  have same (t : ℕ) (ht : t ≠ q) : pos n {q} t = t := by simp [pos,ht]
  have flip : pos n {q} q = n-q := by simp [pos]
  constructor
  · intro hf
    constructor
    · by_contra hqu
      obtain ⟨r,hr'⟩ := nonempty_iff_ne_empty.mpr hun
      have lt : ((rows n).erase r).card < (I n).card := by
        rw [show (I n).card = (rows n).card from card_range _]
        exact card_erase_lt_of_mem (hs hr')
      obtain ⟨W,hw,hne,hrow⟩ := missing ((rows n).erase r) (I n)
        (fun t j => bit (pos n {q} t) j) lt
      apply hne
      apply hf W (mem_powerset.mpr hw)
      intro t ht
      by_cases e : t = r
      · subst t
        rw [same r (fun h => hqu (h ▸ hr'))]
        apply recover U W bit r hr' (fun j hj => hc j (hw hj))
        intro t ht htr
        have row := hrow t (mem_erase.mpr ⟨htr,hs ht⟩)
        rw [same t (fun h => hqu (h ▸ ht))] at row
        exact row
      · exact hrow t (mem_erase.mpr ⟨e,ht⟩)
    · by_contra hbad
      apply hvn
      apply hf V hp
      intro t ht
      by_cases h : t = q
      · subst t; rw [flip]; omega
      · rw [same t h]; exact hr t ht
  · rintro ⟨hqU,hodd⟩ W hw hrow
    have hkw : W ∈ K n := by
      refine mem_filter.mpr ⟨hw,?_⟩
      intro t ht
      by_cases h : t = q
      · subst t
        apply recover U W bit q hqU (fun j hj => hc j (mem_powerset.mp hw hj))
        intro t ht hne
        have row := hrow t (hs ht)
        rw [same t hne] at row
        exact row
      · have row := hrow t ht
        rw [same t h] at row
        exact row
    have hke : ∅ ∈ K n := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
    have eq : ({V,∅} : Finset (Finset ℕ)) = K n := by
      apply eq_of_subset_of_card_le
      · intro W hW
        rcases mem_insert.mp hW with rfl|e
        · exact hv
        · exact (mem_singleton.mp e).symm ▸ hke
      · simp [hK,hvn]
    rw [← eq,mem_insert,mem_singleton] at hkw
    rcases hkw with rfl|done
    · have row := hrow q hq
      rw [flip] at row
      omega
    · exact done
