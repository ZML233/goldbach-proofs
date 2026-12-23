import Mathlib

namespace D5Peel
open Finset
open scoped Classical
noncomputable section

def star {V E : Type} (g:E→Sym2 V) (S:Finset E) (x:V) := S.filter fun e=>x∈g e
abbrev Has {V E : Type} (g:E→Sym2 V) (S:Finset E) (x y:V) := ∃ e∈S, g e=s(x,y)
abbrev Adj {V E : Type} (g:E→Sym2 V) (e h:E) := e≠h ∧ ∃ x, x∈g e ∧ x∈g h
abbrev Paint {V E : Type} (g:E→Sym2 V) (S:Finset E) (L:E→Finset ℕ) :=
  ∃ c:E→ℕ, (∀e∈S,∀ f∈S,Adj g e f→c e≠c f) ∧ ∀e∈S,c e∈L e
def deg {n m : ℕ} (u v:Fin m→Fin n) (x:Fin n) :=
  (univ.filter fun i => x=u i ∨ x=v i).card
def touch {n m : ℕ} (u v:Fin m→Fin n) (i j:Fin m) :=
  u i=u j ∨ u i=v j ∨ v i=u j ∨ v i=v j
abbrev Colourable {n m : ℕ} (u v:Fin m→Fin n) (w:Fin m→ℕ) :=
  ∀ L:Fin m→Finset ℕ, (∀ i,w i < (L i).card) →
  ∃ c:Fin m→ℕ, (∀ i,c i∈L i) ∧ ∀ i j, i≠j→touch u v i j→c i≠c j

variable {V E : Type} {g:E→Sym2 V} {S:Finset E} {m n:ℕ} {u v:Fin m→Fin n}
variable {cap:Fin n→ℕ} {w:Fin m→ℕ}

/- The boundary-budget argument is adapted from the Apache-2.0 SixPeel patch
of carl-joseph-lee, commit fc693447ed1cd9711b22b37951b73274d7e831eb.
Here the patch may be any finite list of distinct unoriented edges. -/
theorem peel (f:Fin n↪V) (nonempty:0 < m)
    (distinct : ∀i j,s(u i,v i)=s(u j,v j)→i=j)
    (edgeExists:∀i,Has g S (f (u i)) (f (v i)))
    (capacity:∀x,(star g S (f x)).card≤cap x)
    (margin:∀i,w i+cap (u i)+cap (v i) < 6+deg u v (u i)+deg u v (v i))
    (colorable:Colourable u v w) (L:E→Finset ℕ) (exactL:∀e∈S,(L e).card=6)
    (ind:∀ T⊆S,T.card < S.card→Paint g T L) : Paint g S L := by
  classical
  choose a mem eq using edgeExists
  have ai : Function.Injective a := by
    intro i j h
    apply distinct
    have e := (eq i).symm.trans ((congrArg g h).trans (eq j))
    exact Sym2.eq_iff.mpr (by simpa only [f.injective.eq_iff] using Sym2.eq_iff.mp e)
  let C := univ.image a
  let R := S \ C
  have sub : C ⊆ S := by intro e he; obtain ⟨i,_,rfl⟩:=mem_image.mp he; exact mem i
  have less : R.card < S.card := by
    have h := card_sdiff_add_card_eq_card sub
    have pos : 0 < C.card := card_pos.mpr ⟨_,mem_image_of_mem a (mem_univ (⟨0,nonempty⟩:Fin m))⟩
    dsimp only [R]; omega
  obtain ⟨old,proper,allowed⟩ := ind R sdiff_subset less
  let used (x:Fin n) := (star g R (f x)).image old
  let free (i:Fin m) := L (a i) \ (used (u i) ∪ used (v i))
  have bound (x:Fin n) : (used x).card + deg u v x ≤ cap x := by
    let P := univ.filter fun i=>x=u i ∨ x=v i
    let A := P.image a
    have size : A.card = deg u v x := card_image_of_injective P ai
    have subA : A ⊆ star g S (f x) := by
      intro e he
      obtain ⟨i,hi,rfl⟩:=mem_image.mp he
      refine mem_filter.mpr ⟨mem i,?_⟩
      rw [eq,Sym2.mem_iff]
      simpa only [f.injective.eq_iff] using (mem_filter.mp hi).2
    have sr : star g R (f x) ⊆ star g S (f x) \ A := by
      intro e he
      obtain ⟨hm,hx⟩:=mem_filter.mp he
      obtain ⟨hs,hc⟩:=mem_sdiff.mp hm
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,hx⟩,fun hh=>hc (image_mono a (filter_subset _ _) hh)⟩
    have h1 : (used x).card ≤ (star g R (f x)).card := card_image_le
    have h2 := card_le_card sr
    have h3 := card_sdiff_add_card_eq_card subA
    have h4 := capacity x
    omega
  have room (i) : w i < (free i).card := by
    let U:=used (u i) ∪ used (v i)
    have c1 : 6 ≤ (free i).card + U.card := by
      change 6 ≤ (L (a i) \ U).card + U.card
      rw [card_sdiff_add_card, ←exactL (a i) (mem i)]
      exact card_le_card subset_union_left
    have c2 : U.card ≤ (used (u i)).card + (used (v i)).card := card_union_le _ _
    have c3:=bound (u i);have c4:=bound (v i);have c5:=margin i
    omega
  obtain ⟨col,good,sep⟩:=colorable free room
  have both {i j} (ad:Adj g (a i) (a j)) : col i≠col j := by
    obtain ⟨ne,z,hi,hj⟩:=ad
    apply sep i j (fun h=>ne (congrArg a h))
    rw [eq,Sym2.mem_iff] at hi hj
    rcases hi with z1|z1 <;> rw [z1] at hj <;> simp only [f.injective.eq_iff] at hj
    · exact hj.imp_right Or.inl
    · exact .inr (.inr hj)
  have avoid {i e} (he:e∈R) (ad:Adj g (a i) e) : col i≠old e := by
    obtain ⟨_,z,hi,hz⟩:=ad
    have gg := (mem_sdiff.mp (good i)).2
    rw [eq,Sym2.mem_iff] at hi
    rintro h
    apply gg
    rw [h,mem_union]
    rcases hi with rfl|rfl
    · exact .inl (mem_image_of_mem _ (mem_filter.mpr ⟨he,hz⟩))
    · exact .inr (mem_image_of_mem _ (mem_filter.mpr ⟨he,hz⟩))
  have pick {e} (h:e∈C) : ∃ i,a i=e := by obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact ⟨i,rfl⟩
  let c (e:E) := if h:e∈C then col (pick h).choose else old e
  have inside (i) : c (a i)=col i := by
    have h:a i∈C := mem_image_of_mem a (mem_univ i)
    simp only [c,dif_pos h];exact congrArg col (ai (pick h).choose_spec)
  have outside {e} (he:e∈R) : c e=old e := dif_neg (mem_sdiff.mp he).2
  have cases {e} (he:e∈S) : (∃i,a i=e) ∨ e∈R := by
    by_cases h:e∈C
    · exact .inl (pick h)
    · exact .inr (mem_sdiff.mpr ⟨he,h⟩)
  refine ⟨c,?_,?_⟩
  · intro e he j hj ad
    rcases cases he with ⟨i,rfl⟩|ei <;> rcases cases hj with ⟨k,rfl⟩|ej
    · rw [inside,inside];exact both ad
    · rw [inside,outside ej];exact avoid ej ad
    · rw [outside ei,inside];exact (avoid ei ⟨ad.1.symm,ad.2.imp (fun _ z=>z.symm)⟩).symm
    · rw [outside ei,outside ej];exact proper _ ei _ ej ad
  · intro e he
    rcases cases he with ⟨i,rfl⟩|ee
    · rw [inside];exact (mem_sdiff.mp (good i)).1
    · rw [outside ee];exact allowed _ ee
end
end D5Peel
