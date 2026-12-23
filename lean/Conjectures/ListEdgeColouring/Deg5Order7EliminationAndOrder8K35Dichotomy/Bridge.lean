import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Labels
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies

open scoped Classical
noncomputable section
namespace D5

theorem host : ColorHost := by
  classical
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have odd : Odd 7 := by decide
  have K := (Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies 7 odd).2.1
    (Fin 8) E8 join8 join_loop Finset.univ (Function.Embedding.refl (Fin 8))
    (by
      intro e he
      dsimp only
      refine ⟨?_,(complete8reg e).2⟩
      convert (complete8reg e).1 using 2
      ext z
      simp only [Finset.mem_filter]) complete8act
  intro L hL
  have K' := K.2.2 pm pm_perfect L
  dsimp only at K'
  have sets : Finset.univ \ pm = usable := by ext; simp [usable]
  convert K' (fun e he => hL e (by simpa only [usable,Finset.mem_sdiff] using he)) using 1
  unfold Sol Adj
  simp only [usable,Finset.mem_sdiff]

abbrev B7 := ∀ (H:SimpleGraph (Fin 7)) [DecidableRel H.Adj],
  (∀i,1≤H.degree i) → (∀i,H.degree i≤3) →
  (∀i j,i≠j → ¬H.Adj i j → H.degree i+H.degree j≤4) →
  ∃f:Fin 6↪Fin 7,H.Adj (f 0) (f 1) ∧ H.Adj (f 2) (f 3) ∧ H.Adj (f 4) (f 5)
abbrev B8 := ∀ (H:SimpleGraph (Fin 8)) [DecidableRel H.Adj],
  (∀i,2≤H.degree i) → (∀i,H.degree i≤4) →
  (∀i j,i≠j → ¬H.Adj i j → H.degree i+H.degree j≤6) →
  (∃f:Fin 8↪Fin 8,H.Adj (f 0) (f 1) ∧ H.Adj (f 2) (f 3) ∧ H.Adj (f 4) (f 5) ∧ H.Adj (f 6) (f 7)) ∨
  ∃A:Finset (Fin 8), A.card=3 ∧ ∀a∈A,∀b,b∉A → ¬H.Adj a b

variable {V E : Type} {g : E → Sym2 V} {S : Finset E}

lemma structural (b7:B7) (b8:B8) (hl : Loop g) (hs : simple g S)
    (max : ∀x,(star g S x).card≤5)
    (large : ∀e∈S,∀x y,g e=s(x,y) → 8≤(star g S x).card+(star g S y).card) :
    ((act g S).card=7 → match3 (g:=g) (S:=S)) ∧
    ((act g S).card=8 → match4 (g:=g) (S:=S) ∨ cut35 (g:=g) (S:=S)) := by
  classical
  constructor
  · intro hc
    let o : Fin 7 ≃ ↥(act g S) := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
    let emb := o.toEmbedding.trans (Function.Embedding.subtype (· ∈ act g S))
    obtain ⟨lo,hi,sum⟩:=complement_conditions g S o hl hs max large
    obtain ⟨f,h01,h23,h45⟩:=b7 (graph g S o hl)ᶜ lo hi sum
    exact ⟨f.trans emb,fun i=>(o (f i)).property,h01.2,h23.2,h45.2⟩
  · intro hc
    let o : Fin 8 ≃ ↥(act g S) := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
    let emb := o.toEmbedding.trans (Function.Embedding.subtype (· ∈ act g S))
    obtain ⟨lo,hi,sum⟩:=complement_conditions g S o hl hs max large
    rcases b8 (graph g S o hl)ᶜ lo hi sum with ⟨f,h01,h23,h45,h67⟩|⟨A,card,cut⟩
    · exact Or.inl ⟨f.trans emb,fun i=>(o (f i)).property,h01.2,h23.2,h45.2,h67.2⟩
    · right
      refine ⟨A.map emb,?_,by simpa using card,?_⟩
      · intro v hv;obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hv;exact (o i).property
      · intro a ha b hb
        obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ha
        let p : ↥(act g S) := ⟨b,(Finset.mem_sdiff.mp hb).1⟩
        let j := o.symm p
        have jp : emb j=b := congrArg Subtype.val (o.apply_symm_apply p)
        have hj : j∉A := fun h=>(Finset.mem_sdiff.mp hb).2 (jp ▸ Finset.mem_map.mpr ⟨j,h,rfl⟩)
        have ne : i≠j := fun e=>hj (e ▸ hi)
        have yes : (graph g S o hl).Adj i j :=
          Classical.byContradiction (fun h => cut i hi j hj ⟨ne,h⟩)
        rw [←jp]
        exact yes

end D5
