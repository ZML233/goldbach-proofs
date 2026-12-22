import Conjectures.TriangleLogSaving.Jz11.Frame
import Conjectures.TriangleLogSaving.Jz08

namespace Switch29
open Finset
open Puncture (I)
open TLS02 (D label)
open BalancedCuts (read Half Cross)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
lemma nested : ∀ i j : Fin 175, label i = label j → (R i ∩ R j).Nonempty →
    R i ⊆ R j ∨ R j ⊆ R i := by decide +kernel

lemma parent {i} (hi : i ∈ I) : R i ⊆ TLS02.R (label i) := by
  rw [← TLS02.tab (TLS02.parent_in i)]
  exact (basics ⟨_,mem_range.mp hi⟩).2.2.2

lemma no_four : BalancedCuts.FourFree D H := by
  rintro ⟨W,hw,hn,m,pos,bal⟩
  let A := I.filter fun i => R i ∈ W
  have sub : A ⊆ I := filter_subset _ _
  have img : A.image R = W := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr fun i h => (mem_filter.mp h).2
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_powerset.mp hw hu)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hu⟩)
  have half (i) (hi : i ∈ A) : Half D m (R i) :=
    ⟨inside i (sub hi),bal _ (mem_filter.mp hi).2⟩
  have outside (i j) (a : i ∈ A) (b : j ∈ A) : R i ≠ D \ R j := by
    intro h
    have l := (basics ⟨i,mem_range.mp (sub a)⟩).2.2.1
    have r := (basics ⟨j,mem_range.mp (sub b)⟩).2.2.1
    have n : (R i).card = D.card - (R j).card := by rw [h,card_sdiff_of_subset (inside _ (sub b))]
    have sizeD : D.card = 171 := card_range _
    dsimp only at l r
    omega
  have meet (i) (a : i ∈ A) (j) (b : j ∈ A) : (R i ∩ R j).Nonempty := by
    obtain ⟨x,hx,hy⟩ := BalancedCuts.meets pos (half i a) (half j b) (outside i j a b)
    exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  have leEq (i) (a : i ∈ A) (j) (b : j ∈ A) (h : R i ⊆ R j) : i = j := by
    refine distinct (sub a) (sub b) (Subset.antisymm h ?_)
    by_contra hn'
    have hne : (R j \ R i).Nonempty := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hn')
    have lt : 0 < ∑ x ∈ R j \ R i, m x :=
      sum_pos (fun x hx => pos x (inside j (sub b) (mem_sdiff.mp hx).1)) hne
    linarith only [(half i a).2,(half j b).2,lt,sum_sdiff (f:=m) h]
  have inj : Set.InjOn label (A : Set ℕ) := by
    intro i a j b e
    rcases nested ⟨i,mem_range.mp (sub a)⟩ ⟨j,mem_range.mp (sub b)⟩ e (meet i a j b) with h|h
    · exact leEq i a j b h
    exact (leEq j b i a h).symm
  have fam : TLS02.Family (A.image label) := by
    constructor
    · exact image_subset_iff.mpr fun i _ => TLS02.parent_in i
    · intro p hp q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      obtain ⟨x,hx⟩ := meet i hi j hj
      obtain ⟨a,b⟩ := mem_inter.mp hx
      exact not_disjoint_iff.mpr ⟨x,parent (sub hi) a,parent (sub hj) b⟩
    · intro p hp q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      simp only [label,Nat.mod_mod,imp_self]
  have n := fam.bound
  rw [card_image_of_injOn inj] at n
  have low : W.card ≤ A.card := img ▸ card_image_le
  omega
end Switch29
