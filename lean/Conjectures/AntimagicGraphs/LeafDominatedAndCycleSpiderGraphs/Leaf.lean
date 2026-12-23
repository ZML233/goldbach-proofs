import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs.LeafRank
import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs.LeafGeom

namespace LeafCyclePeel
open Finset SimpleGraph AntimagicCSE
noncomputable section

theorem leaf_case {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcon : G.Connected) (hcard : 3≤Fintype.card V)
    (hd : ∀ v,2≤G.degree v → ∃u,G.Adj v u ∧ G.degree u=1) : IsAntimagicG G := by
  classical
  let I := {x : V // 2≤G.degree x}
  have pick (i : I) : ∃y,G.Adj i.val y ∧ G.degree y=1 := hd i.val i.property
  choose a adj deg using pick
  let r (i : I) := s(i.val,a i)
  have remem (i : I) : r i∈G.edgeSet := adj i
  have rleaf (i : I) : leafEdge G (r i) := ⟨a i,by simp [r],deg i⟩
  have rinc (i : I) : r i∈G.incidenceFinset i.val :=
    mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr (adj i))
  have uniqueAt (i j : I) (h : i.val∈r j) : i=j := by
    rcases Sym2.mem_iff.mp h with e|e
    · exact Subtype.ext e
    · have d:=deg j; rw [←e] at d
      have h₂:=i.property
      omega
  have ri : Function.Injective r := by
    intro i j e
    apply uniqueAt i j
    rw [←e]; simp [r]
  let tag (x : Sym2 V) : ℕ := if leafEdge G x then 0 else 1
  obtain ⟨f,b0,sort⟩ := rankLabel G.edgeFinset tag
  have bij : Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
    simpa only [coe_edgeFinset] using b0
  have fri : Function.Injective (f ∘ r) := fun i j e=> ri (bij.injOn (remem i) (remem j) e)
  let partialSum (i : I) := ∑ e∈(G.incidenceFinset i.val).erase (r i),f e
  obtain ⟨p,t,pt,pid,inj⟩ := reserveOrder r ri partialSum f fri
  have pb : Set.BijOn p G.edgeSet G.edgeSet := by
    refine ⟨?_,p.injective.injOn,?_⟩
    · intro x hx
      by_cases he : x∈Set.range r
      · obtain ⟨i,rfl⟩:=he; rw [pt]; exact remem _
      · simpa only [pid _ he] using hx
    · intro x hx
      by_cases he : x∈Set.range r
      · obtain ⟨i,rfl⟩:=he
        exact ⟨r (t.symm i),remem _,by rw [pt,t.apply_symm_apply]⟩
      · exact ⟨x,hx,pid x he⟩
  have leafP (x) : leafEdge G (p x) ↔ leafEdge G x := by
    by_cases he : x∈Set.range r
    · obtain ⟨i,rfl⟩:=he
      rw [pt]; exact iff_of_true (rleaf _) (rleaf _)
    · rw [pid _ he]
  let F := f ∘ p
  have totalBij : Set.BijOn F G.edgeSet (Set.Icc 1 G.edgeFinset.card) := bij.comp pb
  have Fpos (e) (he : e∈G.edgeSet) : 0<F e := (totalBij.mapsTo he).1
  have order : ∀ e∈G.edgeSet,∀ d∈G.edgeSet,leafEdge G e→¬leafEdge G d→F e<F d := by
    intro e he d hd' leld notleaf
    apply sort (p e) (mem_edgeFinset.mpr (pb.mapsTo he)) (p d) (mem_edgeFinset.mpr (pb.mapsTo hd'))
    simp [tag,(leafP e).mpr leld,show ¬leafEdge G (p d) from fun h=>notleaf ((leafP d).mp h)]
  have sum_inner (i : I) : vsum G F i.val=partialSum i+f (p (r i)) := by
    unfold vsum partialSum
    rw [←Finset.sum_erase_add _ F (rinc i)]
    apply congrArg (fun k=>k+f (p (r i)))
    apply Finset.sum_congr rfl
    intro e he
    have hni : e∉Set.range r := by
      rintro ⟨j,rfl⟩
      have im := (mem_incidenceFinset.mp (mem_of_mem_erase he)).2
      have eq:=uniqueAt i j im
      exact (ne_of_mem_erase he) (congrArg r eq.symm)
    exact congrArg f (pid e hni)
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨F,totalBij,?_⟩
  intro x y eq
  have xp:=hcon.preconnected.degree_pos_of_nontrivial x
  have yp:=hcon.preconnected.degree_pos_of_nontrivial y
  by_cases xx : 2≤G.degree x
  · by_cases yy : 2≤G.degree y
    · let i : I:=⟨x,xx⟩
      let j : I:=⟨y,yy⟩
      have st : partialSum i+f (p (r i))=partialSum j+f (p (r j)) :=
        (sum_inner i).symm.trans (eq.trans (sum_inner j))
      exact congrArg Subtype.val (inj st)
    · exact False.elim ((leaf_inner_separate G hcon hcard F Fpos order xx (by omega : G.degree y=1)).ne eq.symm)
  · by_cases yy : 2≤G.degree y
    · exact False.elim ((leaf_inner_separate G hcon hcard F Fpos order yy (by omega : G.degree x=1)).ne eq)
    · exact leaf_leaf_separate G hcon hcard F totalBij.injOn (by omega) (by omega) eq
end
end LeafCyclePeel
