import Conjectures.TriangleLogSaving.Je09.Parity

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS09
open Finset

/- The two extra parts may coexist in a block. Their lengths are
bounded independently of the number of ordinary blocks. -/
def threshold (N : ℕ) := 1120*(N+1120)+3354

lemma lengths {N n s : ℕ} (he : Even s) (h : threshold N ≤ s) (hs : s ≤ n) :
    ∃ L : Layout, N ≤ L.K ∧ L.u < 560 ∧ L.v < 1120 ∧
      (pts L).card = n ∧ ∃ m, (marked L m).card = s := by
  obtain ⟨w,hw⟩ := he
  let u := (187*w) % 560
  let a := (187*w) / 560
  let m := 3*a-w
  let v := (n-s) % 1120
  let b := (n-s) / 1120
  have h1 : u + 560*a = 187*w := Nat.mod_add_div ..
  have h2 : v + 1120*b = n-s := Nat.mod_add_div ..
  have hu : u < 560 := Nat.mod_lt _ (by decide)
  have hv : v < 1120 := Nat.mod_lt _ (by decide)
  unfold threshold at h
  have hm : 1120*m + 6*u = s := by unfold m; omega
  have hl : N + 1120 ≤ m := by omega
  let L : Layout := ⟨m+b,u,v,by omega,by omega,by omega⟩
  have hK : L.K = m+b := rfl
  refine ⟨L,by omega,hu,hv,?_,m,?_⟩
  · rw [card_pts]
    change 1120*(m+b)+6*u+v = n
    omega
  · exact (card_marked L (m := m) (show u ≤ m by omega) (by omega)).trans hm

lemma onto_of_size (A : Finset Pos) (B : Finset ℕ) (he : A.card = B.card) :
    ∃ f : Pos → ℕ, A.image f = B := by
  let e := Finset.equivOfCardEq he
  let f (z : Pos) := if h : z ∈ A then (e ⟨z,h⟩).val else 0
  have hf (z : Pos) (hz : z ∈ A) : f z = (e ⟨z,hz⟩).val := dite_eq_left hz
  refine ⟨f,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [hf x hx]
    exact (e ⟨x,hx⟩).property
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact mem_image.mpr ⟨x.val,x.property,(hf _ x.property).trans (congrArg Subtype.val hx)⟩

lemma relabel {P A : Finset Pos} {D S : Finset ℕ} (hA : A ⊆ P) (hS : S ⊆ D)
    (hP : P.card = D.card) (h : A.card = S.card) :
    ∃ f : Pos → ℕ, Set.InjOn f (P : Set Pos) ∧ P.image f = D ∧ A.image f = S := by
  obtain ⟨g,hg⟩ := onto_of_size A S h
  obtain ⟨k,hk⟩ := onto_of_size (P \ A) (D \ S) (by
    rw [card_sdiff_of_subset hA,card_sdiff_of_subset hS,hP,h])
  let f := fun z => if z ∈ A then g z else k z
  have h₁ : A.image f = S :=
    (image_congr (show ∀ z ∈ A, f z = g z from fun _ hz => ite_eq_left hz)).trans hg
  have h₂ : (P \ A).image f = D \ S :=
    (image_congr (show ∀ z ∈ P \ A, f z = k z from fun _ hz =>
      ite_eq_right (mem_sdiff.mp hz).2)).trans hk
  have eq : P.image f = D := by
    calc
      _ = ((P \ A) ∪ A).image f := by rw [sdiff_union_of_subset hA]
      _ = D := by rw [image_union,h₁,h₂,sdiff_union_of_subset hS]
  exact ⟨f,injOn_of_card_image_eq (by rw [eq,hP]),eq,h₁⟩

def code (L : Layout) (f : Pos → ℕ) (a : Pos) := (region L a).image f

variable {L : Layout} {f : Pos → ℕ} {D S : Finset ℕ}

lemma mapped {z : Pos} (hf : Set.InjOn f (pts L : Set Pos)) (hz : z ∈ pts L) (a : Pos) :
    f z ∈ code L f a ↔ z ∈ region L a := by
  refine ⟨?_,mem_image_of_mem _⟩
  intro hh
  obtain ⟨x,hx,he⟩ := mem_image.mp hh
  exact hf (region_sub _ _ hx) hz he ▸ hx

lemma code_inj (hf : Set.InjOn f (pts L : Set Pos)) :
    Set.InjOn (code L f) (readers L : Set Pos) := by
  intro a ha b hb he
  apply region_inj L ha hb
  ext z
  by_cases hz : z ∈ pts L
  · rw [← mapped hf hz a,← mapped hf hz b,he]
  · exact iff_of_false (fun h => hz (region_sub _ _ h)) (fun h => hz (region_sub _ _ h))

lemma code_inside (hD : (pts L).image f = D) (a : Pos) : code L f a ∈ D.powerset := by
  rw [mem_powerset,← hD]
  exact image_subset_image (region_sub L a)

lemma code_even (hf : Set.InjOn f (pts L : Set Pos)) {m : ℕ} (hs : (marked L m).image f = S)
    {a : Pos} (ha : a ∈ readers L) : Even (code L f a ∩ S).card := by
  have hinj : Set.InjOn f ((region L a : Set Pos) ∪ (marked L m : Set Pos)) :=
    hf.mono (fun _ hz => hz.elim (fun h => region_sub L a h) (fun h => mark_sub L m h))
  rw [code,← hs,← image_inter_of_injOn _ _ hinj,
    card_image_of_injOn (hf.mono (show ((region L a ∩ marked L m : Finset Pos) : Set Pos) ⊆
      pts L from fun _ hx => region_sub L a (mem_inter.mp hx).1))]
  exact even_region ha m

end TLS09
