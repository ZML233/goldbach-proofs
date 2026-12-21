import Conjectures.AntimagicGraphs.RegularGraphsComplete.CrossBlocks

namespace AntimagicResearch.Regular
open SimpleGraph

theorem rank_on_window {E : Type*} [Fintype E] (f : E → ℕ) (s l : ℕ)
    (hcount : s+Fintype.card E=l+1)
    (hmap : ∀ e, f e ∈ Set.Icc s l) (hinj : Function.Injective f)
    (hsurj : ∀ k ∈ Set.Icc s l, ∃ e,f e=k) :
    ∃ r : E ≃ Fin (Fintype.card E), ∀ e, s+(r e).val=f e := by
  let g (e : E) : Fin (Fintype.card E) := ⟨f e-s,by
    have H := hmap e
    have l := H.1
    have u := H.2
    omega⟩
  have g_eq (e : E) : s+(g e).val=f e := by
    have H := (hmap e).1
    dsimp [g]
    omega
  have hb : Function.Bijective g := by
    refine ⟨?_,?_⟩
    · intro a b h
      exact hinj ((g_eq a).symm.trans ((congrArg (fun x : Fin _ => s+x.val) h).trans (g_eq b)))
    · intro i
      obtain ⟨e,he⟩ := hsurj (s+i.val) ⟨by omega,by have H := i.isLt; omega⟩
      exact ⟨e,Fin.ext (by have H := g_eq e; omega)⟩
  exact ⟨Equiv.ofBijective g hb,g_eq⟩

theorem extend_buckets {K J : Type*} (R : K → Type*) [∀ k,Nonempty (R k)]
    (ι : J ↪ K) (c : ∀ j, R (ι j)) : ∃ f : ∀ k,R k, ∀ j,f (ι j)=c j := by
  classical
  let f (k : K) : R k := if h : ∃ j,ι j=k then h.choose_spec ▸ c h.choose
    else Classical.choice inferInstance
  refine ⟨f,?_⟩
  intro j
  dsimp only [f]
  let e : ∃ x,ι x=ι j := ⟨j,rfl⟩
  rw [dif_pos e]
  apply eq_of_heq
  apply (eqRec_heq _ _).trans
  have Hj : e.choose=j := ι.injective e.choose_spec
  have H (a b : J) (h : a=b) : HEq (c a) (c b) := by subst b; rfl
  exact H e.choose j Hj

namespace LayerParents
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} (P : LayerParents G root)

theorem size_rest (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V) :
    blockSize (stage G root hC P.tag) (restKey (V:=V) i) = (P.restEdges i).card := by
  simpa only [blockSize,Fintype.card_coe] using Fintype.card_congr (P.restEquiv hC i hi)

theorem rank_on_rest (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V) (F : Sym2 V → ℕ)
    (hF : Set.BijOn F (↑(P.restEdges i) : Set (Sym2 V))
       (Set.Icc (blockFirst (stage G root hC P.tag) (restKey (V:=V) i))
         (edgePrefix (blockSize (stage G root hC P.tag)) (restKey (V:=V) i)+
           blockSize (stage G root hC P.tag) (restKey (V:=V) i)))) :
    ∃ r : Fiber (stage G root hC P.tag) (restKey (V:=V) i) ≃
          Fin (blockSize (stage G root hC P.tag) (restKey (V:=V) i)),
      ∀ e, blockFirst (stage G root hC P.tag) (restKey (V:=V) i)+(r e).val=F e.val.val := by
  let owner := stage G root hC P.tag
  let k := restKey (V:=V) i
  let X := Fiber owner k
  let f (e : X) := F e.val.val
  have hm (e : X) : e.val.val∈P.restEdges i :=
    P.mem_restEdges.mpr ((P.stage_rest_iff hC e.val i hi).mp e.prop)
  refine rank_on_window f (blockFirst owner k) (edgePrefix (blockSize owner) k+blockSize owner k) ?_ ?_ ?_ ?_
  · change (edgePrefix (blockSize owner) k+1)+blockSize owner k =
      edgePrefix (blockSize owner) k+blockSize owner k+1
    omega
  · exact fun e => hF.mapsTo (hm e)
  · intro a b h
    exact Subtype.ext (Subtype.ext (hF.injOn (hm a) (hm b) h))
  · intro j hj
    obtain ⟨e,he,H⟩ := hF.surjOn hj
    let w : X := (P.restEquiv hC i hi).symm ⟨e,he⟩
    exact ⟨w,H⟩

theorem restKey_inj (i j : ℕ) (hi : i+1 ≤ Fintype.card V) (hj : j+1 ≤ Fintype.card V)
    (h : restKey (V:=V) i=restKey j) : i=j := by
  have he := congrArg Fin.val h
  change 3*(Fintype.card V-(i+1))+1=3*(Fintype.card V-(j+1))+1 at he
  omega

theorem restKey_ne_sigmaKey (i j : ℕ) : restKey (V:=V) i ≠ sigmaKey j := by
  intro h
  have H := congrArg Fin.val h
  change 3*(Fintype.card V-(i+1))+1=3*(Fintype.card V-j)+2 at H
  omega

theorem full_label_on_rest (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V)
    (F : Sym2 V → ℕ) (r : LocalRanks (stage G root hC P.tag))
    (h : ∀ e : Fiber (stage G root hC P.tag) (restKey (V:=V) i),
      blockFirst (stage G root hC P.tag) (restKey (V:=V) i)+(r _ e).val=F e.val.val) :
    Set.EqOn F (fullLabelOf G (stage G root hC P.tag) r) (↑(P.restEdges i) : Set (Sym2 V)) := by
  intro e he
  let x := (P.restEquiv hC i hi).symm ⟨e,he⟩
  have h' := h x
  change F x.val.val=fullLabelOf G _ r x.val.val
  rw [fullLabelOf_edge,labelAt,global_rank_fiber _ _ x,← h']
  unfold blockFirst
  omega

end LayerParents
end AntimagicResearch.Regular
