import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.Defs

namespace AntimagicResearch
open SimpleGraph Finset
open scoped BigOperators
noncomputable section

private def symCode {T : Type} [LinearOrder T] : Sym2 T → T ×ₗ T :=
  Sym2.lift ⟨fun x y => toLex (min x y,max x y),fun x y=>by
    change toLex (min x y,max x y) = toLex (min y x,max y x)
    rw [min_comm x y,max_comm x y]⟩

@[simp] private theorem symCode_mk {T : Type} [LinearOrder T] (x y : T) :
    symCode s(x,y) = toLex (min x y,max x y) := rfl

private theorem symCode_injective {T : Type} [LinearOrder T] :
    Function.Injective (symCode (T:=T)) := by
  intro p q
  induction p using Sym2.inductionOn with
  | _ a b =>
    induction q using Sym2.inductionOn with
    | _ c d =>
      simp only [symCode_mk]
      intro he
      change (min a b,max a b)=(min c d,max c d) at he
      apply Sym2.eq_iff.mpr
      rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd
      · rw [min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd] at he
        exact Or.inl (Prod.mk.inj he)
      · rw [min_eq_left hab,max_eq_right hab,min_eq_right hcd,max_eq_left hcd] at he
        exact Or.inr (Prod.mk.inj he)
      · rw [min_eq_right hab,max_eq_left hab,min_eq_left hcd,max_eq_right hcd] at he
        exact Or.inr ⟨(Prod.mk.inj he).2,(Prod.mk.inj he).1⟩
      · rw [min_eq_right hab,max_eq_left hab,min_eq_right hcd,max_eq_left hcd] at he
        exact Or.inl ⟨(Prod.mk.inj he).2,(Prod.mk.inj he).1⟩

private theorem symCode_lt {T : Type} [LinearOrder T] {a b : T} (h : a < b) (x : T) :
    symCode s(a,x) < symCode s(b,x) := by
  rw [symCode_mk,symCode_mk,Prod.Lex.toLex_lt_toLex]
  by_cases hx : x ≤ a
  · have hy := hx.trans h.le
    exact Or.inr ⟨by simp [min_eq_right hx,min_eq_right hy],
      by simpa only [max_eq_left hx,max_eq_left hy] using h⟩
  · have hx' := lt_of_not_ge hx
    by_cases hy : x ≤ b
    · exact Or.inl (by simpa only [min_eq_left hx'.le,min_eq_right hy] using hx')
    · exact Or.inl (by simpa only [min_eq_left hx'.le,min_eq_left (lt_of_not_ge hy).le] using h)

private theorem fin_val_add_one_bij (m : ℕ) :
    Set.BijOn (fun i : Fin m => i.val+1) Set.univ (Set.Icc 1 m) := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    have h := i.isLt
    change 1 ≤ i.val+1 ∧ i.val+1 ≤ m
    exact ⟨by omega,by omega⟩
  · intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro k hk
    have hl := hk.1
    have hu := hk.2
    exact ⟨⟨k-1,by omega⟩,Set.mem_univ _,by change k-1+1=k; omega⟩

section Ranks
variable {V T : Type} [Fintype V] [DecidableEq V] [LinearOrder T]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private def codeRange (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → T) : Finset T :=
  G.edgeFinset.image c

private def codeEquiv (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → T)
    (hc : Function.Injective c) : G.edgeSet ≃ codeRange G c :=
  Equiv.ofBijective
    (fun e => ⟨c e.val,mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.mpr e.property)⟩)
    ⟨fun _ _ h=>Subtype.ext (hc (congrArg Subtype.val h)),
      fun t=>by
        obtain ⟨e,he,ht⟩ := mem_image.mp t.property
        exact ⟨⟨e,SimpleGraph.mem_edgeFinset.mp he⟩,Subtype.ext ht⟩⟩

private def orderedEdges (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → T)
    (hc : Function.Injective c) : Fin (codeRange G c).card ≃ G.edgeSet :=
  ((codeRange G c).orderIsoOfFin rfl).toEquiv.trans (codeEquiv G c hc).symm

private def orderedLabel (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → T)
    (hc : Function.Injective c) : Sym2 V → ℕ :=
  edgeLabel (orderedEdges G c hc) (fun i=>i.val+1)

private theorem orderedLabel_bij (c : Sym2 V → T) (hc : Function.Injective c) :
    Set.BijOn (orderedLabel G c hc) G.edgeSet (Set.Icc 1 G.edgeFinset.card) :=
  edgeLabel_bij _ _ (fin_val_add_one_bij _)

omit [DecidableEq V] in
private theorem orderedLabel_lt (c : Sym2 V → T) (hc : Function.Injective c)
    {x y : Sym2 V} (hx : x ∈ G.edgeSet) (hy : y ∈ G.edgeSet) (h : c x < c y) :
    orderedLabel G c hc x < orderedLabel G c hc y := by
  unfold orderedLabel edgeLabel
  rw [dite_eq_left hx,dite_eq_left hy]
  exact Nat.add_lt_add_right (((codeRange G c).orderIsoOfFin rfl).symm.strictMono
    (show (codeEquiv G c hc ⟨x,hx⟩) < (codeEquiv G c hc ⟨y,hy⟩) from h)) 1

end Ranks

section Complete
variable {n : ℕ}
private abbrev K (n : ℕ) := (⊤ : SimpleGraph (Fin n))

private theorem complete_sum (f : Sym2 (Fin n) → ℕ) (v : Fin n) :
    (∑ e ∈ (K n).incidenceFinset v,f e) =
      ∑ w ∈ (univ.erase v), f s(v,w) := by
  have eq : (K n).incidenceFinset v = (univ.erase v).image (fun w=>s(v,w)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_incidenceFinset,SimpleGraph.mk'_mem_incidenceSet_iff, SimpleGraph.top_adj,
        mem_image]
      constructor
      · rintro ⟨h,rfl|rfl⟩
        · exact ⟨b,by simp [h.symm],rfl⟩
        · exact ⟨a,by simp [h],Sym2.eq_swap⟩
      · rintro ⟨w,hw,eq⟩
        have h := (mem_erase.mp hw).1
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨h.symm,Or.inl rfl⟩
        · exact ⟨h,Or.inr rfl⟩
  rw [eq,Finset.sum_image]
  intro x _ y _ h
  exact Sym2.congr_right.mp h

/-- Lexicographic ranks of the sorted endpoints produce strictly increasing
incident totals on the complete graph (as soon as there is a third vertex). -/
theorem complete_antimagic (n : ℕ) (hn : 3 ≤ n) : IsAntimagic (K n) := by
  classical
  let code : Sym2 (Fin n) → Fin n ×ₗ Fin n := symCode
  let f : Sym2 (Fin n)→ℕ := orderedLabel (K n) code symCode_injective
  refine ⟨f,orderedLabel_bij code symCode_injective,?_⟩
  apply StrictMono.injective
  intro i j hij
  change (∑ e ∈ (K n).incidenceFinset i,f e) < ∑ e ∈ (K n).incidenceFinset j,f e
  rw [complete_sum f i,complete_sum f j]
  let T := (univ.erase i).erase j
  have hji : j ∈ (univ : Finset (Fin n)).erase i := by simp [hij.ne.symm]
  have hij' : i ∈ (univ : Finset (Fin n)).erase j := by simp [hij.ne]
  have e₁ : (∑ w ∈ univ.erase i,f s(i,w)) =
      f s(i,j)+∑ w ∈ T,f s(i,w) :=
    (Finset.add_sum_erase _ _ hji).symm
  have hre : (univ.erase j).erase i = T := by
    ext x
    simp only [T,mem_erase]
    tauto
  have e₂ : (∑ w ∈ univ.erase j,f s(j,w)) =
      f s(i,j)+∑ w ∈ T,f s(j,w) := by
    rw [← Finset.add_sum_erase _ _ hij',show s(j,i)=s(i,j) from Sym2.eq_swap,
      hre]
  rw [e₁,e₂]
  apply Nat.add_lt_add_left
  have hh (w : Fin n) (hw : w ∈ T) : f s(i,w) < f s(j,w) := by
    have h₁ := (mem_erase.mp (mem_erase.mp hw).2).1
    have h₂ := (mem_erase.mp hw).1
    exact orderedLabel_lt code symCode_injective
      ((SimpleGraph.top_adj i w).mpr h₁.symm)
      ((SimpleGraph.top_adj j w).mpr h₂.symm)
      (symCode_lt hij w)
  have hCard : T.card = n-2 := by
    simp only [T,Finset.card_erase_of_mem hji,Finset.card_erase_of_mem (mem_univ i),
      Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  exact Finset.sum_lt_sum (fun w hw=>le_of_lt (hh w hw)) ⟨w,hw,hh w hw⟩
end Complete

section Star
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem star_center_incidence (r : V) :
    (starGraph r).incidenceFinset r = (starGraph r).edgeFinset := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [SimpleGraph.mem_incidenceFinset,SimpleGraph.mk'_mem_incidenceSet_iff,
      SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.starGraph_adj]
    tauto

private theorem star_leaf_incidence (r v : V) (hv : v ≠ r) :
    (starGraph r).incidenceFinset v = {s(r,v)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [SimpleGraph.mem_incidenceFinset,SimpleGraph.mk'_mem_incidenceSet_iff,
      SimpleGraph.starGraph_adj,Finset.mem_singleton,Sym2.eq_iff]
    grind

/-- Every positive bijective edge labeling of a star with at least two edges
separates its leaves, and has strictly larger center sum. -/
theorem star_antimagic (r : V) (hV : 3 ≤ Fintype.card V) : IsAntimagic (starGraph r) := by
  classical
  let e := Fintype.equivFin V
  let code : Sym2 V→ Fin (Fintype.card V) ×ₗ Fin (Fintype.card V) :=
    symCode ∘ Sym2.map e
  have hc : Function.Injective code := symCode_injective.comp (Sym2.map.injective e.injective)
  let f : Sym2 V→ℕ := orderedLabel (starGraph r) code hc
  have hb : Set.BijOn f (starGraph r).edgeSet (Set.Icc 1 (starGraph r).edgeFinset.card) :=
    orderedLabel_bij code hc
  refine ⟨f,hb,?_⟩
  have edge (v : V) (hv : v≠r) : s(r,v) ∈ (starGraph r).edgeSet :=
    starGraph_center_adj hv.symm
  let S := (starGraph r).edgeFinset
  have strict_root (v : V) (hv : v ≠ r) :
      f s(r,v) < ∑ x ∈ (starGraph r).incidenceFinset r,f x := by
    rw [star_center_incidence]
    have hn : ({r,v}:Finset V).card < (univ : Finset V).card := by
      rw [Finset.card_pair hv.symm,Finset.card_univ]
      omega
    obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
    have hwr : w≠r := fun eq=>hw (by simp [eq])
    have hwv : w≠v := fun eq=>hw (by simp [eq])
    have he : s(r,v)∈S := SimpleGraph.mem_edgeFinset.mpr (edge v hv)
    have hew : s(r,w)∈S := SimpleGraph.mem_edgeFinset.mpr (edge w hwr)
    have hne : s(r,w) ≠ s(r,v) := fun eq=>hwv (Sym2.congr_right.mp eq)
    have hpos : 0 < f s(r,w) := by have q := (hb.mapsTo (edge w hwr)).1; omega
    let g (x : Sym2 V) : ℕ := if x=s(r,v) then f x else 0
    have hf : (∑ x ∈ S,g x) = f s(r,v) := by simp [g,he]
    rw [← hf]
    exact Finset.sum_lt_sum (fun x hx=>by dsimp [g]; split <;> simp)
      ⟨s(r,w),hew,by simpa [g,hne] using hpos⟩
  intro u v hsum
  change (∑ e ∈ (starGraph r).incidenceFinset u,f e) =
    (∑ e ∈ (starGraph r).incidenceFinset v,f e) at hsum
  by_cases hu : u=r <;> by_cases hv : v=r
  · exact hu.trans hv.symm
  · subst u
    rw [star_leaf_incidence r v hv,Finset.sum_singleton] at hsum
    exact False.elim ((ne_of_lt (strict_root v hv)) hsum.symm)
  · subst v
    rw [star_leaf_incidence r u hu,Finset.sum_singleton] at hsum
    exact False.elim ((ne_of_lt (strict_root u hu)) hsum)
  · rw [star_leaf_incidence r u hu,star_leaf_incidence r v hv,Finset.sum_singleton,
      Finset.sum_singleton] at hsum
    exact Sym2.congr_right.mp (hb.injOn (edge u hu) (edge v hv) hsum)
end Star

end
end AntimagicResearch
