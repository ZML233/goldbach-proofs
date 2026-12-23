import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees
open SimpleGraph Finset AntimagicCSE
open scoped Classical
namespace LeafCyclePeel

theorem iso_weight {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e:G≃g H) (f:Sym2 V→ℕ) (w:W) :
    vsum H (fun x=>f (Sym2.map e.symm x)) w = vsum G f (e.symm w) := by
  rw [vsum_eq_sum_neighborFinset,vsum_eq_sum_neighborFinset]
  apply Finset.sum_bij (fun x _=>e.symm x)
  · intro x hx;exact (G.mem_neighborFinset _ _).mpr (e.symm.map_adj_iff.mpr ((H.mem_neighborFinset _ _).mp hx))
  · intro x _ y _ h;exact e.symm.injective h
  · intro v hv; exact ⟨e v,(H.mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr ((G.mem_neighborFinset _ _).mp hv)),by simp⟩
  · intro _ _;rfl

/- The path ordering uses the public Apache-2.0 tree-enumeration lemma of
wquietshadow (commit cacca5f751f794bb83e35cd2e4634e69cf93ce21). -/
theorem tree_peak {V:Type} [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj]
    (tree:H.IsTree) (c:V) (high:2≤H.degree c) (low:∀v,v≠c→H.degree v≤2) :
    ∃f, IsStrongLabel H f ∧ ∀ v,v≠c→vsum H f v < vsum H f c := by
  classical
  let n := (univ:Finset V).card
  have hn : 3≤n := by have h:=H.degree_lt_card_verts c; simpa [n] using (show 3≤Fintype.card V by omega)
  by_cases fork:3≤H.degree c
  · have su : (univ.filter fun v => 3≤H.degree v) ⊆ {c} := by
      intro x hx;by_contra ne
      have ax := (mem_filter.mp hx).2
      have dx:=low x (by simpa using ne)
      omega
    obtain ⟨f,lab⟩:=spider_strongly_antimagic n V H (by simp [n]) tree hn
      ((card_le_card su).trans (by simp))
    exact ⟨f,lab,fun x ne => lab.2.2 _ _ (by have := low x ne;omega)⟩
  · have deg (x:V):H.degree x≤2 := by by_cases h:x=c;subst x;omega; exact low x h
    have filter (x:V): univ.filter (H.Adj x)=H.neighborFinset x := by ext;simp [SimpleGraph.mem_neighborFinset]
    have sumB : 2*n ≤ (∑ x:V,(univ.filter (H.Adj x)).card)+2 := by
      simp_rw [filter,SimpleGraph.card_neighborFinset_eq_degree]
      have sum:=H.sum_degrees_eq_twice_card_edges
      have num:=tree.card_edgeFinset
      simp only [n,card_univ] at hn ⊢;omega
    obtain ⟨π,inj,_,sur,adj⟩:=path_enum_of_induced_tree tree.2 univ
      (card_pos.mp (show 0<n by omega)) (fun v _=>by rw [filter,SimpleGraph.card_neighborFinset_eq_degree];exact deg v) sumB
    let e:AntimagicCSE.pathGraph n ≃g H := {
      toEquiv := Equiv.ofBijective π ⟨inj,fun v=>sur v (mem_univ _)⟩
      map_rel_iff' := fun {i j}=>adj i j }
    let k:=e.symm c
    have inside : 1≤k.val ∧ k.val≤n-2 := by
      by_contra bad
      have endp : k.val=0 ∨ k.val=n-1 := by have:=k.isLt;omega
      have singleton : (H.neighborFinset c).card≤1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        have px : (AntimagicCSE.pathGraph n).Adj k (e.symm x):=e.symm.map_adj_iff.mpr ((H.mem_neighborFinset _ _).mp hx)
        have py : (AntimagicCSE.pathGraph n).Adj k (e.symm y):=e.symm.map_adj_iff.mpr ((H.mem_neighborFinset _ _).mp hy)
        apply e.symm.injective; apply Fin.ext
        change k.val+1=(e.symm x).val ∨ (e.symm x).val+1=k.val at px
        change k.val+1=(e.symm y).val ∨ (e.symm y).val+1=k.val at py
        have ax:=(e.symm x).isLt;have ay:=(e.symm y).isLt;omega
      rw [SimpleGraph.card_neighborFinset_eq_degree] at singleton;omega
    obtain ⟨lab,ok,best⟩:=pathGraph_strong_max n hn k inside.1 inside.2
    refine ⟨_,isStrongLabel_of_iso e ok,fun x ne=>?_⟩
    rw [iso_weight,iso_weight]; exact best _ (e.symm.injective.ne ne)
end LeafCyclePeel
