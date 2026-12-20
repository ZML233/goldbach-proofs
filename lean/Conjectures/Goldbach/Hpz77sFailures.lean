import Mathlib
import Conjectures.Goldbach.Hpz77sCut
import Conjectures.Goldbach.Hpz77sSplit

open Finset

/- Source: hpz77s-failures, POSITION-BOX-AVERAGES.md, section 1.
   The named Cut and Split results are from the verified Goldbach library.
   We compare the robust optimum to the prescribed total and then trim it. -/
namespace Hpz77sFailures

variable {m n d k z : ℕ}

lemma trim {α : Type} [Fintype α] (x : α → ℕ) {b : ℕ} (hb : b ≤ ∑ a, x a) :
    ∃ y : α → ℕ, (∀ a, y a ≤ x a) ∧ (∑ a, y a) = b := by
  classical
  let U := ((univ : Finset α) ×ˢ range (∑ a, x a)).filter (fun p => p.2 < x p.1)
  have hcap (a : α) : x a ≤ ∑ b, x b := single_le_sum (fun b _ => Nat.zero_le (x b)) (mem_univ a)
  have hu : U.card = ∑ a, x a := by
    unfold U
    rw [Finset.card_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    have he : (range (∑ b, x b)).filter (fun t => t < x a) = range (x a) := by
      ext j
      simp only [mem_filter,mem_range]
      have := hcap a
      omega
    rw [← Finset.card_filter, he, card_range]
  obtain ⟨V,hV,hb'⟩ := exists_subset_card_eq (hb.trans_eq hu.symm)
  let y := fun a => (V.filter (fun p => p.1 = a)).card
  refine ⟨y,?_,?_⟩
  · intro a
    have hs : (V.filter (fun p => p.1 = a)).image Prod.snd ⊆ range (x a) := by
      intro i hi
      obtain ⟨⟨j,t⟩,h,rfl⟩ := mem_image.mp hi
      obtain ⟨h,he⟩ := mem_filter.mp h
      change j = a at he
      subst j
      exact mem_range.mpr (mem_filter.mp (hV h)).2
    have hin : Set.InjOn Prod.snd (↑(V.filter (fun p => p.1 = a)) : Set (α × ℕ)) := by
      rintro ⟨j,s⟩ hj ⟨l,t⟩ hl he
      have hj' : j = a := (mem_filter.mp hj).2
      have hl' : l = a := (mem_filter.mp hl).2
      change s = t at he
      subst j l s
      rfl
    unfold y
    rw [← card_image_of_injOn hin]
    exact (card_le_card hs).trans_eq (card_range _)
  · unfold y
    rw [← card_eq_sum_card_fiberwise (f := Prod.fst) (s := V) (t := univ)
      (fun _ _ => mem_univ _)]
    exact hb'

def useCount (L : Fin d → Finset (Fin m × Fin n)) (p : Fin m × Fin n) : ℕ :=
  (univ.filter (fun t => p ∈ L t)).card

lemma count_total (L : Fin d → Finset (Fin m × Fin n)) (h : ∀ t, (L t).card = k) :
    (∑ p, useCount L p) = d*k := by
  unfold useCount
  simp only [Finset.card_filter]
  rw [sum_comm]
  simp [h]

lemma count_bound {α : Type} [Fintype α] [DecidableEq α]
    (L : Fin d → Finset (Fin m × Fin n)) (v : α → Fin m × Fin n)
    (h : ∀ t, ∀ i j, v i ∈ L t → v j ∈ L t → i = j) :
    (∑ i, useCount L (v i)) ≤ d := by
  unfold useCount
  simp only [Finset.card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _t : Fin d, 1 := by
      refine sum_le_sum fun t _ => ?_
      rw [← Finset.card_filter]
      exact card_le_one.mpr fun i hi j hj => h t i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    _ = d := by simp

def value (c : Fin m × Fin n → ℕ) (d z : ℕ) (A : Finset (Fin m)) (B : Finset (Fin n)) :=
  d*(A.card+B.card) + (range ((∑ p, c p)+1)).sup
    (fun h => (∑ p ∈ Aᶜ ×ˢ Bᶜ, min h (c p)) - z*h)

lemma witness (c : Fin m × Fin n → ℕ) (A : Finset (Fin m)) (B : Finset (Fin n))
    (hk : A.card+B.card < k) :
    d*k ≤ value c d z A B ↔
      ∃ h : ℕ, z*h + d*(k-(A.card+B.card)) ≤ ∑ p ∈ Aᶜ ×ˢ Bᶜ, min h (c p) := by
  let H := ∑ p, c p
  let v := fun h => (∑ p ∈ Aᶜ ×ˢ Bᶜ, min h (c p)) - z*h
  have he : d*k = d*(A.card+B.card) + d*(k-(A.card+B.card)) := by
    rw [← mul_add, Nat.add_sub_of_le hk.le]
  unfold value
  rw [he, Nat.add_le_add_iff_left]
  change d*(k-(A.card+B.card)) ≤ (range (H+1)).sup v ↔ _
  constructor
  · intro h
    by_cases h0 : d*(k-(A.card+B.card)) = 0
    · exact ⟨0,by simp [h0]⟩
    obtain ⟨a,_,ha⟩ := exists_mem_eq_sup (range (H+1)) ⟨0,by simp⟩ v
    rw [ha] at h
    unfold v at h
    exact ⟨a,by omega⟩
  · rintro ⟨a,ha⟩
    have hcap (p : Fin m × Fin n) : c p ≤ H :=
      single_le_sum (fun i _ => Nat.zero_le (c i)) (mem_univ p)
    have hs : (∑ p ∈ Aᶜ ×ˢ Bᶜ, min (min a H) (c p)) = ∑ p ∈ Aᶜ ×ˢ Bᶜ, min a (c p) := by
      exact sum_congr rfl fun p _ => by rw [min_assoc,min_eq_right (hcap p)]
    apply le_trans _ (le_sup (f := v) (mem_range.mpr (Nat.lt_succ_of_le (min_le_right a H))))
    unfold v
    rw [hs]
    have hz := Nat.mul_le_mul_left z (min_le_left a H)
    omega

end Hpz77sFailures

open Hpz77sFailures

theorem Conjectures.Goldbach.Hpz77sFailures : (by
  classical
  exact
    ∀ (m n d k z : ℕ) (c : Fin m × Fin n → ℕ),
      ((∀ D : Finset (Fin m × Fin n), D.card ≤ z →
        ∃ L : Fin d → Finset (Fin m × Fin n),
          (∀ t, Disjoint (L t) D ∧ (L t).card = k ∧
            Set.InjOn Prod.fst (↑(L t) : Set (Fin m × Fin n)) ∧
            Set.InjOn Prod.snd (↑(L t) : Set (Fin m × Fin n))) ∧
          ∀ p, (Finset.univ.filter fun t => p ∈ L t).card ≤ c p) ↔
       (∀ (A : Finset (Fin m)) (B : Finset (Fin n)), A.card+B.card < k →
         ∃ h : ℕ, z*h + d*(k-(A.card+B.card)) ≤
           ∑ p ∈ Aᶜ ×ˢ Bᶜ, min h (c p)))) := by
  classical
  intro m n d k z c
  obtain ⟨A,B,hmin,hlower,D,hD,hupper⟩ := Conjectures.Goldbach.Hpz77sCut m n d z c
  constructor
  · intro all U V huv
    obtain ⟨L,hL,hc⟩ := all D hD
    have htotal := count_total L (k := k) (fun t => (hL t).2.1)
    have hrow (i : Fin m) : (∑ j, useCount L (i,j)) ≤ d := by
      apply count_bound L (fun j => (i,j))
      intro t j j' hj hj'
      exact congrArg Prod.snd ((hL t).2.2.1 hj hj' rfl)
    have hcol (j : Fin n) : (∑ i, useCount L (i,j)) ≤ d := by
      apply count_bound L (fun i => (i,j))
      intro t i i' hi hi'
      exact congrArg Prod.fst ((hL t).2.2.2 hi hi' rfl)
    have havoid (p : Fin m × Fin n) (hp : p ∈ D) : useCount L p = 0 := by
      unfold useCount
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t _ ht => disjoint_left.mp (hL t).1 ht hp)
    apply (witness c U V huv).mp
    rw [← htotal]
    exact (hupper (useCount L) ⟨fun p => ⟨hc p,havoid p⟩,hrow,hcol⟩).trans (hmin U V)
  · intro cuts Z hz
    have hv : d*k ≤ value c d z A B := by
      by_cases h : A.card+B.card < k
      · exact (witness c A B h).mpr (cuts A B h)
      · exact (Nat.mul_le_mul_left d (le_of_not_gt h)).trans (Nat.le_add_right _ _)
    obtain ⟨x,⟨hcap,hr,hc⟩,hx⟩ := hlower Z hz
    obtain ⟨y,hy,ht⟩ := trim x (hv.trans hx)
    obtain ⟨L,hL,hcount⟩ := Conjectures.Goldbach.Hpz77sSplit m n d k y ht
      (fun i => (sum_le_sum (fun j _ => hy (i,j))).trans (hr i))
      (fun j => (sum_le_sum (fun i _ => hy (i,j))).trans (hc j))
    refine ⟨L,fun t => ⟨disjoint_left.mpr ?_,hL t⟩,
      fun p => (hcount p).le.trans ((hy p).trans (hcap p).1)⟩
    intro p hp hpZ
    have hpos : 0 < (univ.filter (fun s => p ∈ L s)).card :=
      card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    rw [hcount] at hpos
    exact (Nat.not_lt_of_ge ((hy p).trans_eq ((hcap p).2 hpZ))) hpos
