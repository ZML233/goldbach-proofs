import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Eight

open scoped Classical
noncomputable section
namespace D5
variable {V E : Type} {g : E → Sym2 V} {S : Finset E}

lemma realize {x y : Fin 8} (ne : ¬forbid x y) : ∃e∈usable, join8 e=s(x,y) := by
  have hn : x≠y := fun h => ne (by subst y;rfl)
  rcases lt_or_gt_of_ne hn with h|h
  · let e : E8 := ⟨(x,y),h⟩
    exact ⟨e,by simpa [usable,pm,e,forbid] using ne,rfl⟩
  · let e : E8 := ⟨(y,x),h⟩
    exact ⟨e,by simpa [usable,pm,e,forbid,eq_comm] using ne,Sym2.eq_swap⟩

lemma paint (solve : ColorHost) (hs : simple g S) (L:E→Finset ℕ) (hx : Exact S L)
    (q : ↥(act g S) ↪ Fin 8)
    (nf : ∀x y:↥(act g S), has g S x.val y.val → ¬forbid (q x) (q y)) : Sol g S L := by
  classical
  let l (e : ↥S) : ↥(act g S) := ⟨(g e.val).out.1,act_mem g S e.property (Sym2.out_fst_mem _)⟩
  let r (e : ↥S) : ↥(act g S) := ⟨(g e.val).out.2,act_mem g S e.property (Sym2.out_snd_mem _)⟩
  have edge (e:↥S) : g e.val = s((l e).val,(r e).val) := (Sym2.mk_fst_out_snd_out _).symm
  have lift (e:↥S) := realize (nf (l e) (r e) ⟨e.val,e.property,edge e⟩)
  choose p pmem pairs using lift
  have pinj : Function.Injective p := by
    intro a b eq
    have h := Sym2.eq_iff.mp ((pairs a).symm.trans ((congrArg join8 eq).trans (pairs b)))
    apply Subtype.ext;apply unique g S hs a.property b.property
    rw [edge a,edge b,Sym2.eq_iff]
    rcases h with h|h
    · exact Or.inl ⟨congrArg Subtype.val (q.injective h.1),congrArg Subtype.val (q.injective h.2)⟩
    · exact Or.inr ⟨congrArg Subtype.val (q.injective h.1),congrArg Subtype.val (q.injective h.2)⟩
  have inc (a:↥S) (x:↥(act g S)) (mem:x.val∈g a.val) : q x∈join8 (p a) := by
    rw [edge a,Sym2.mem_iff] at mem
    rw [pairs,Sym2.mem_iff]
    exact mem.imp (fun e=>congrArg q (Subtype.ext e)) (fun e=>congrArg q (Subtype.ext e))
  have lists (e:E8) : ∃ T : Finset ℕ, T.card=6 ∧ ∀f:↥S, p f=e → T=L f.val := by
    by_cases h : ∃f, p f=e
    · obtain ⟨f,rfl⟩:=h
      exact ⟨L f.val,hx f.val f.property,fun j hj=>by rw [pinj hj]⟩
    · exact ⟨Finset.range 6,by simp,fun f hf=>(h ⟨f,hf⟩).elim⟩
  choose T size matchL using lists
  obtain ⟨c,good,fit⟩ := solve T (fun e _ => size e)
  let col (e:E) := if h:e∈S then c (p ⟨e,h⟩) else 0
  refine ⟨col,?_,?_⟩
  · rintro e he f hf ⟨ne,x,hx',hy'⟩
    let xv : ↥(act g S) := ⟨x,act_mem g S he hx'⟩
    simp only [col,dif_pos he,dif_pos hf]
    exact good (p ⟨e,he⟩) (pmem _) (p ⟨f,hf⟩) (pmem _)
      ⟨pinj.ne (fun h=>ne (congrArg Subtype.val h)),q xv,inc ⟨e,he⟩ xv hx',inc ⟨f,hf⟩ xv hy'⟩
  · intro e he
    simp only [col,dif_pos he]
    have h := fit (p ⟨e,he⟩) (pmem _)
    rwa [matchL _ ⟨e,he⟩ rfl] at h

end D5
