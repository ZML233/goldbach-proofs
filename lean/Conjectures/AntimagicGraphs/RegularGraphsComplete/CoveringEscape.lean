import Conjectures.AntimagicGraphs.RegularGraphsComplete.LastLinkProfile

namespace AntimagicResearch.RegularEven

open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (R : X → Y → Prop) [DecidableRel R]

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
private theorem load_two {S : Finset X} {y : Y} {a b : X}
    (hab : a≠b) (ha : a∈S) (hb : b∈S) (hra : R a y) (hrb : R b y) :
    2 ≤ load R S y := by
  have he : ({a,b} : Finset X) ⊆ S.filter (fun x=>R x y) := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ mem_filter.mpr ⟨ha,hra⟩
    · exact (mem_singleton.mp h).symm ▸ mem_filter.mpr ⟨hb,hrb⟩
  have h := card_le_card he
  simpa [hab,load] using h

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
private theorem load_three {S : Finset X} {y : Y} {a b c : X}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (hra : R a y) (hrb : R b y) (hrc : R c y) :
    3 ≤ load R S y := by
  have he : ({a,b,c} : Finset X) ⊆ S.filter (fun x=>R x y) := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ mem_filter.mpr ⟨ha,hra⟩
    rcases mem_insert.mp h with h|h
    · exact h.symm ▸ mem_filter.mpr ⟨hb,hrb⟩
    · exact (mem_singleton.mp h).symm ▸ mem_filter.mpr ⟨hc,hrc⟩
  have h := card_le_card he
  rw [card_insert_of_notMem (by simp [hab,hac]),card_insert_of_notMem (by simp [hbc]),
    card_singleton] at h
  exact h

omit [Fintype X] [DecidableEq X] in
private theorem third_neighbor (x : X) (h : 3 ≤ (leftNeighbors R x).card) (a b : Y) :
    ∃ z : Y, R x z ∧ z≠a ∧ z≠b := by
  classical
  by_contra! hno
  have hsub : leftNeighbors R x ⊆ {a,b} := by
    intro y hy
    have h := hno y (mem_filter.mp hy).2
    by_cases he : y=a
    · simp [he]
    · simp [h he]
  have hp : ({a,b} : Finset Y).card ≤ 2 := (card_insert_le a ({b} : Finset Y)).trans (by simp)
  have hu := (card_le_card hsub).trans hp
  omega

omit [Fintype X] [DecidableEq X] in
private theorem memN {T : Finset X} {y : Y} :
    y ∈ neighborUnion R T ↔ ∃ u∈T, R u y := by simp [neighborUnion,leftNeighbors]

/-- The escape property of the covering-pair construction. The last
center of a longest alternating chain has a third right neighbor; its
owner cannot be an earlier center, by the certified last-slot profile. -/
theorem maximal_escape (ld : ∀ u : X, 3≤(leftNeighbors R u).card)
    {S : Finset X} (F : LinkPack R S)
    (hMax : ∀ T, LinkPack R T → (neighborUnion R T).card ≤ (neighborUnion R S).card)
    (hMin : ∀ T, LinkPack R T → (neighborUnion R T).card = (neighborUnion R S).card →
       excess R S ≤ excess R T)
    {a : Y} (ha : load R S a=0) {x : X} (hxa : R x a) :
    ∃ v : Y, R x v ∧ 2≤load R S v := by
  classical
  have haN : a ∉ neighborUnion R S := by
    intro hs
    obtain ⟨u,hu,hr⟩ := (memN R).mp hs
    exact (card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,hr⟩⟩).ne' ha
  have hx : x∉S := fun h=>haN ((memN R).mpr ⟨x,h,hxa⟩)
  have haF : a ∉ Set.range F.endpoints := fun ⟨i,hi⟩=>
    haN ((memN R).mpr ⟨i.1.val,i.1.prop,hi ▸ F.adjacent i⟩)
  by_contra! hbad
  have hsp (z : Y) (hz : R x z) : load R S z≤1 := by have h := hbad z hz; omega
  have forbid : ¬Nonempty (LinkPack R (insert x S)) := by
    rintro ⟨Q⟩
    have hsub : neighborUnion R S ⊆ neighborUnion R (insert x S) := by
      intro z hz
      obtain ⟨u,hu,hr⟩ := (memN R).mp hz
      exact (memN R).mpr ⟨u,mem_insert_of_mem hu,hr⟩
    have ha' : a ∈ neighborUnion R (insert x S) := (memN R).mpr ⟨x,mem_insert_self _ _,hxa⟩
    have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun e=>haN (e.symm ▸ ha')⟩)
    exact hl.not_ge (hMax _ Q)
  obtain ⟨a₀,ha₀,ha₀a,_⟩ := third_neighbor R x (ld x) a a
  have ha₀F : a₀ ∈ Set.range F.endpoints := by
    by_contra h
    exact forbid ⟨F.insertCenter R ha₀a h haF ha₀ hxa⟩
  obtain ⟨i,hi⟩ := ha₀F
  obtain ⟨n,⟨C⟩,hLong⟩ := longest_link_chain F x i (hi.symm ▸ ha₀)
  let last := Fin.last n
  let j := C.slot last
  let t := j.1
  obtain ⟨z,hzt,hzj,hzm⟩ := third_neighbor R t.val (ld t.val) (F.endpoints j)
    (F.endpoints (j.1,!j.2))
  have az : a≠z := fun e=>haN ((memN R).mpr ⟨t.val,t.prop,e.symm ▸ hzt⟩)
  have hzF : z ∈ Set.range F.endpoints := by
    by_contra h
    exact forbid (C.extend_free F x haF h az hxa hzt)
  obtain ⟨k,hk⟩ := hzF
  have last_profile := last_slot_profile R F hx ha hxa hsp hMax hMin C
  have newCenter : ∀ l : Fin (n+1), (C.slot l).1 ≠ k.1 := by
    intro l hl
    have hs : k.2=(C.slot l).2 ∨ k.2= !(C.slot l).2 := by
      cases k.2 <;> cases (C.slot l).2 <;> simp
    have hn : l ≠ last := by
      intro h
      subst l
      rcases hs with hs|hs
      · have he : k=j := Prod.ext hl.symm hs
        exact hzj (hk.symm.trans (congrArg (fun q : S × Bool=>F.endpoints q) he))
      · have he : k=(j.1,!j.2) := Prod.ext hl.symm hs
        exact hzm (hk.symm.trans (congrArg (fun q : S × Bool=>F.endpoints q) he))
    have hc : k.1.val≠t.val := fun h=> hn (C.distinct (hl.trans (Subtype.ext h)))
    have hz₂ : 2≤load R S z := load_two R hc k.1.prop t.prop (hk ▸ F.adjacent k) hzt
    rcases hs with hs|hs
    · have he : F.endpoints (C.slot l)=z :=
        (congrArg (fun q : S × Bool=>F.endpoints q) (Prod.ext hl.symm hs)).symm.trans hk
      cases l using Fin.cases with
      | zero =>
        have hp := hsp z (he ▸ C.start)
        omega
      | succ r =>
        have hop := C.hop r
        rw [he] at hop
        have distinct_val {i j : Fin (n+1)} (h : i≠j) :
            (C.slot i).1.val≠(C.slot j).1.val := fun hh=>h (C.distinct (Subtype.ext hh))
        have he₁ : r.castSucc ≠ r.succ := by
          intro h
          have hh := congrArg Fin.val h
          simp at hh
        have hp : 3≤load R S z := load_three R
          (distinct_val he₁) (distinct_val (Fin.castSucc_lt_last r).ne) (distinct_val hn)
          (C.slot r.castSucc).1.prop (C.slot r.succ).1.prop t.prop hop
          (he ▸ F.adjacent (C.slot r.succ)) hzt
        have htop := last_profile.2 z hzt
        omega
    · have H : k=((C.slot l).1,!(C.slot l).2) := Prod.ext hl.symm hs
      have hzEq : F.endpoints ((C.slot l).1,!(C.slot l).2)=z :=
        (congrArg (fun q : S × Bool=>F.endpoints q) H).symm.trans hk
      let D := C.take F x (show l.val≤n by have h:=l.isLt; omega)
      have hB := (last_slot_profile R F hx ha hxa hsp hMax hMin D).1
      have hd : D.slot (Fin.last l.val) = C.slot l := by
        change C.slot ((Fin.last l.val).castLE _) = C.slot l
        congr 1
      rw [hd,hzEq] at hB
      omega
  let C' := C.snoc F x k newCenter (hk.symm ▸ hzt)
  exact (Nat.not_succ_le_self n) (hLong (n+1) ⟨C'⟩)

private def emptyPack : LinkPack R (∅ : Finset X) where
  endpoints := ⟨fun i=> (notMem_empty i.1.val i.1.prop).elim, fun i _ _=>(notMem_empty i.1.val i.1.prop).elim⟩
  adjacent := fun i=>(notMem_empty i.1.val i.1.prop).elim

/-- Lexicographic extremal family: maximize covered right neighbors, then
minimize their excess load over two. -/
theorem exists_extremal_links :
    ∃ (S : Finset X) (_ : LinkPack R S),
      (∀ T, LinkPack R T → (neighborUnion R T).card ≤ (neighborUnion R S).card) ∧
      (∀ T, LinkPack R T → (neighborUnion R T).card = (neighborUnion R S).card →
        excess R S≤excess R T) := by
  classical
  let P (m : ℕ) := ∃ (T : Finset X) (_ : LinkPack R T), (neighborUnion R T).card=m
  have h0 : P 0 := ⟨∅,emptyPack R,by simp [neighborUnion]⟩
  let m := Nat.findGreatest P (Fintype.card Y)
  obtain ⟨S,F,hm⟩ := Nat.findGreatest_spec (P:=P) (Nat.zero_le (Fintype.card Y)) h0
  have hMax (T : Finset X) (Q : LinkPack R T) : (neighborUnion R T).card ≤ m :=
    Nat.le_findGreatest (Finset.card_le_univ _) ⟨T,Q,rfl⟩
  let Q (e : ℕ) := ∃ (T : Finset X) (_ : LinkPack R T),
      (neighborUnion R T).card=m ∧ excess R T=e
  have Qex : ∃ e, Q e := ⟨excess R S,S,F,hm,rfl⟩
  obtain ⟨T,FT,hT,he⟩ := Nat.find_spec Qex
  refine ⟨T,FT,?_,?_⟩
  · intro U F'
    exact (hMax U F').trans_eq hT.symm
  · intro U F' hU
    rw [he]
    exact Nat.find_min' Qex ⟨U,F',hU.trans hT,rfl⟩

/-- The Chang–Liang–Pan–Zhu covering-pair lemma on the degree-`d` left
part. Left vertices of lesser degree can be removed before application. -/
theorem exists_covering_pair {d : ℕ} (hd : 3≤d)
    (ld : ∀ x : X, (leftNeighbors R x).card=d)
    (rd : ∀ y : Y, load R univ y ≤ d+1) :
    ∃ (S : Finset X) (_ : LinkPack R S) (f : {x : X // x∉S} ↪ Y),
      ∀ x, R x.val (f x) := by
  classical
  obtain ⟨S,F,hMax,hMin⟩ := exists_extremal_links (X:=X) (Y:=Y) R
  have hs := maximal_separate R F hMax
  have he : ∀ ⦃u : Y⦄, load R S u=0 → ∀ ⦃x : X⦄, R x u →
      ∃ v : Y, R x v ∧ 2≤load R S v :=
    fun u hu x hx => maximal_escape R (fun x=> (ld x).symm ▸ hd) F hMax hMin hu hx
  let B : {x : X // x∉S} → Finset Y := fun x=>leftNeighbors R x.val
  have hh (U : Finset {x : X // x∉S}) : U.card ≤ (U.biUnion B).card := by
    let Z := U.image Subtype.val
    have hz : Disjoint Z S := Finset.disjoint_left.mpr (by
      intro z hm hz
      rcases mem_image.mp hm with ⟨u,_,rfl⟩
      exact u.prop hz)
    have hc := hall_count R (by omega) ld rd S hs he Z hz
    have hZ : Z.card=U.card := card_image_of_injective _ Subtype.val_injective
    have hB : neighborUnion R Z = U.biUnion B := by
      ext y
      constructor
      · intro hm
        obtain ⟨z,hz,hr⟩ := (memN R).mp hm
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ y,hr⟩⟩
      · intro hm
        obtain ⟨u,hu,hr⟩ := mem_biUnion.mp hm
        exact (memN R).mpr ⟨u.val,mem_image_of_mem _ hu,(mem_filter.mp hr).2⟩
    rwa [hZ,hB] at hc
  obtain ⟨f,hi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective B).mp hh
  exact ⟨S,F,⟨f,hi⟩,fun x=>(mem_filter.mp (hf x)).2⟩

end AntimagicResearch.RegularEven
