import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Quiet

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Net
open HamOdd.Thin HamOdd.Place Sat
variable {Q I : Type} {P : Perm Q} {U : Finset Q} {e f g r : Q}
  {p : I → Perm Q} {a : I → Q}

lemma gap_unique (h : Gap P U e f) (k : Gap P U e g) (hf : f ∈ U) (hg : g ∈ U) : f=g := by
  obtain ⟨i,ei,hi⟩ := h
  obtain ⟨j,ej,hj⟩ := k
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (hj i lt (ei.symm ▸ hf)).elim
  · exact ei.symm.trans ej
  · exact (hi j gt (ej.symm ▸ hg)).elim

lemma gap_one (P : Perm Q) (U : Finset Q) (r : Q) : Gap P U r (P r) :=
  ⟨0,rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩

variable [Fintype Q]
lemma no_six (hp : P.IsCycleOn Set.univ) (hQ : 9 ≤ Fintype.card Q)
    (big : 7 ≤ U.card) {s} (hr : r ∈ U) (hpr : P r ∈ U) (hs : s ∈ U) (hps : P s ∈ U)
    (he : e ∈ U) (hf : f ∈ U)
    (a : Gap P U e r) (b : Gap P U (P r) f)
    (c : Gap P U f s) (d : Gap P U (P s) e) : False := by
  obtain ⟨L,o⟩ := ordered_exists hp (by omega) hr hpr
  let Z := r :: P r :: L
  have h : 7 ≤ Z.length := by simp only [Z,List.length_cons]; have := o.len; omega
  have mem (j : ℕ) (hj : j ≤ 6) : Z[j] ∈ U :=
    (o.mem _).mp (List.getElem_mem (by omega : j < Z.length))
  have go (j : ℕ) (hj : j < 6) : Gap P U Z[j] Z[j+1] :=
    next_gap hp o.sorted o.mem (i:=j) (by change j+1 < Z.length; omega)
  have e2 : Z[2]=f := gap_unique (go 1 (by decide)) b (mem 2 (by decide)) hf
  have e3 : Z[3]=s := gap_unique (go 2 (by decide)) (e2.symm ▸ c) (mem 3 (by decide)) hs
  have e4 : Z[4]=P s := gap_unique (go 3 (by decide)) (by rw [e3]; exact gap_one _ _ _) (mem 4 (by decide)) hps
  have e5 : Z[5]=e := gap_unique (go 4 (by decide)) (e4.symm ▸ d) (mem 5 (by decide)) he
  have e6 : Z[6]=r := gap_unique (go 5 (by decide)) (e5.symm ▸ a) (mem 6 (by decide)) hr
  have srt : Z.Pairwise (fun u v => HamOdd.place P r u < HamOdd.place P r v) := o.sorted
  have lt := List.pairwise_iff_getElem.mp srt 0 6 (by omega) (by omega) (by decide)
  rw [e6] at lt
  exact (lt_irrefl _ lt)

variable [Fintype I]
def edgePair (P : Perm Q) (U : Finset Q) (x z r : Q) :=
  r ∈ U ∧ P r ∈ U ∧ ∃ e ∈ U, ∃ f ∈ U, Incident P e x ∧ Incident P f z ∧
    Gap P U e r ∧ Gap P U (P r) f

def badRoot (P : Perm Q) (U : Finset Q) (x z r : Q) :=
  edgePair P U x z r ∨ edgePair P U z x r

lemma bad_unique (hp : P.IsCycleOn Set.univ) (hQ : 9 ≤ Fintype.card Q)
    (big : 7 ≤ U.card) (D : Layout P p a U) (i) :
    ∀ s t, badRoot P U (a i) (p i (p i (a i))) s →
      badRoot P U (a i) (p i (p i (a i))) t → s=t := by
  have same {x z s t} (m : markedCol p a x)
      (h : edgePair P U x z s) (k : edgePair P U x z t) : s=t := by
    obtain ⟨hs,_,e,he,_,_,ie,_,g,_⟩ := h
    obtain ⟨ht,_,u,hu,_,_,iu,_,b,_⟩ := k
    obtain rfl := D.sparse _ m _ he _ hu ie iu
    exact gap_unique g b hs ht
  have rev {x z s t} (m : markedCol p a x) (n : markedCol p a z)
      (h : edgePair P U x z s) (k : edgePair P U z x t) : False := by
    obtain ⟨hs,ps,e,he,f,hf,ie,jf,g,b⟩ := h
    obtain ⟨ht,pt,u,hu,v,hv,ju,iv,c,d⟩ := k
    obtain rfl := D.sparse _ m _ he _ hv ie iv
    obtain rfl := D.sparse _ n _ hf _ hu jf ju
    exact no_six hp hQ big hs ps ht pt he hf g b c d
  have x := markA p a i
  have z : markedCol p a (p i (p i (a i))) := ⟨i,mem_univ _,.inr (.inr rfl)⟩
  rintro s t (b|b) (c|c)
  · exact same x b c
  · exact (rev x z b c).elim
  · exact (rev z x b c).elim
  exact same z b c

def off (P : Perm Q) (r : Q) (x : Q) := x=r ∨ x=P r ∨ x=P (P r)

structure Reserve (P : Perm Q) (p : I → Perm Q) (a : I → Q) (U : Finset Q) (r : Q) : Prop where
  clean : ∀ i x, off P r x → ¬area (p i) (a i) true x
  ends : ∀ i, ¬badRoot P U (a i) (p i (p i (a i))) r
  buffer : 3 ≤ Fintype.card I → ∀ i, r ≠ P (a i) ∧ P (P r) ≠ P.symm (a i)

lemma reserve_cost (k : ℕ) (h : 2 ≤ k) :
    (if 3 ≤ k then 15 else 13) * k < 3^(k+1) := by
  rcases h.eq_or_lt with e|gt
  · subst k; decide
  have h3 : 3 ≤ k := gt
  clear gt h
  rw [if_pos h3]
  induction k,h3 using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

lemma reserve (hp : P.IsCycleOn Set.univ) (hk : 2 ≤ Fintype.card I)
    (hQ : 9 ≤ Fintype.card Q) (hn : 3^(Fintype.card I+1) ≤ Fintype.card Q)
    (big : 7 ≤ U.card) (D : Layout P p a U) :
    ∃ r, Reserve P p a U r := by
  classical
  let bad (i) := univ.filter (badRoot P U (a i) (p i (p i (a i))))
  have bound (i) : (bad i).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun s hs t ht => bad_unique hp hQ big D i s t (mem_filter.mp hs).2 (mem_filter.mp ht).2
  let around (i) := if 3 ≤ Fintype.card I then
    ({P (a i),P.symm (P.symm (P.symm (a i)))} : Finset Q) else ∅
  let pool (i) := (Place.four (p i) (a i)).biUnion (win P) ∪ bad i ∪ around i
  have charge (i) : (pool i).card ≤ if 3 ≤ Fintype.card I then 15 else 13 := by
    have t : (Place.four (p i) (a i)).card ≤ 4 := List.toFinset_card_le _
    have b := cost_union (Place.four (p i) (a i)) (win P) 3 (win_card _)
    have s := card_union_le ((Place.four (p i) (a i)).biUnion (win P)) (bad i)
    have g := bound i
    unfold pool around
    split
    · have a' := card_insert_le (P (a i)) ({P.symm (P.symm (P.symm (a i)))} : Finset Q)
      rw [card_singleton] at a'
      exact (card_union_le _ _).trans (by omega)
    rw [union_empty]
    omega
  have l := cost_union univ pool _ charge
  rw [card_univ] at l
  obtain ⟨r,hr⟩ := fresh (lt_of_le_of_lt l ((reserve_cost _ hk).trans_le hn))
  have good (i) := not_or.mp (mt mem_union.mpr
    (show r ∉ pool i from fun h => hr (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)))
  refine ⟨r,?_,?_,?_⟩
  · intro i x hx h
    apply (not_or.mp (mt mem_union.mpr (good i).1)).1
    exact mem_biUnion.mpr ⟨x,Place.mem_four.mpr h,(win_mem P r x).mpr
      (by unfold off at hx; grind only)⟩
  · exact fun i h => (not_or.mp (mt mem_union.mpr (good i).1)).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  intro h i
  have no := (good i).2
  simp only [around,if_pos h,mem_insert,mem_singleton,not_or] at no
  exact ⟨no.1,fun e => no.2 (P.eq_symm_apply.mpr (P.eq_symm_apply.mpr e))⟩

end Net

end EvenLift
