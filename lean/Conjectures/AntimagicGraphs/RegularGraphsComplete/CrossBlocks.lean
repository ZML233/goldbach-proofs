import Conjectures.AntimagicGraphs.RegularGraphsComplete.ParentStages

namespace AntimagicResearch.Regular
open SimpleGraph Finset

section Interval
variable {E : Type*} [Fintype E] {n : ℕ} (owner : E → Fin n)

noncomputable def blockFirst (i : Fin n) : ℕ := edgePrefix (blockSize owner) i+1

noncomputable def blockLast (i : Fin n) : ℕ :=
  edgePrefix (blockSize owner) i+max 1 (blockSize owner i)

theorem block_nonempty_range (i : Fin n) : blockFirst owner i ≤ blockLast owner i := by
  unfold blockFirst blockLast
  omega

theorem range_label (r : LocalRanks owner) (e : E) :
    blockFirst owner (owner e) ≤ labelAt owner r e ∧ labelAt owner r e ≤ blockLast owner (owner e) := by
  unfold blockFirst blockLast labelAt
  rw [global_rank_val]
  have h := (r (owner e) ⟨e,rfl⟩).isLt
  omega

theorem label_before_block (r : LocalRanks owner) (e : E) {i : Fin n} (h : owner e < i) :
    labelAt owner r e < blockFirst owner i := by
  unfold labelAt blockFirst
  rw [global_rank_val]
  have h1 := prefix_sep (blockSize owner) h
  have h2 := (r (owner e) ⟨e,rfl⟩).isLt
  omega

theorem label_after_block (r : LocalRanks owner) (e : E) {i : Fin n} (h : i < owner e) :
    blockLast owner i ≤ labelAt owner r e := by
  unfold labelAt blockLast
  rw [global_rank_val]
  have h1 := prefix_sep (blockSize owner) h
  omega
end Interval

namespace LayerParents

variable {V : Type} [Fintype V] {G : SimpleGraph V} {root : V} (P : LayerParents G root)

theorem tag_one (e : Sym2 V) : P.tag e=1 ↔ ¬P.Marked e ∧ ∃ j,edgePart G root e=Sum.inr j := by
  classical
  unfold tag
  by_cases hm : P.Marked e
  · simp [hm]
  · simp only [hm,if_false,not_false_eq_true,true_and]
    cases hp : edgePart G root e <;> simp [hp]

def restKey (i : ℕ) : Fin (3*(Fintype.card V+1)) :=
  ⟨3*(Fintype.card V-(i+1))+1,by have H := Nat.sub_le (Fintype.card V) (i+1); omega⟩

theorem edgePart_cross_of_subtype (hC : G.Connected) (e : G.edgeSet) (j : ℕ) :
    edgePart G root e.val=Sum.inr j ↔ e.val∈(cross G root j).edgeSet := by
  obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
  change s(u,v)=e.val at he
  have h : G.Adj u v := by
    have hf := e.prop
    rw [← he] at hf
    exact hf
  rw [← he,edgePart_cross G root hC h]
  rfl

theorem stage_rest_iff (hC : G.Connected) (e : G.edgeSet) (i : ℕ) (hi : i+1 ≤ Fintype.card V) :
    stage G root hC P.tag e=restKey (V:=V) i ↔
      e.val∈(cross G root i).edgeSet ∧ ¬P.Marked e.val := by
  constructor
  · intro h
    have H := congrArg Fin.val h
    have ht := (P.tag e.val).isLt
    have hn := topLayer_lt_card G root hC e.val
    change 3*(Fintype.card V-topLayer G root e.val)+(P.tag e.val).val =
      3*(Fintype.card V-(i+1))+1 at H
    have htag : P.tag e.val=1 := Fin.ext (by change (P.tag e.val).val=1; omega)
    have he : topLayer G root e.val=i+1 := by omega
    obtain ⟨hmarked,j,hj⟩ := (P.tag_one e.val).mp htag
    have hj' := (edgePart_cross_of_subtype hC e j).mp hj
    have H' := topLayer_cross G root j hj'
    have Ej : j=i := by omega
    exact ⟨Ej ▸ hj',hmarked⟩
  · rintro ⟨h,hn⟩
    have ht := topLayer_cross G root i h
    have ht' := (P.tag_one e.val).mpr ⟨hn,i,(edgePart_cross_of_subtype hC e i).mpr h⟩
    apply Fin.ext
    change 3*(Fintype.card V-topLayer G root e.val)+(P.tag e.val).val = _
    rw [ht,ht']
    rfl

variable [DecidableEq V] [DecidableRel G.Adj]

noncomputable def restEdges (i : ℕ) : Finset (Sym2 V) := by
  classical exact (cross G root i).edgeFinset.filter (fun e => ¬P.Marked e)

@[simp] theorem mem_restEdges {i : ℕ} {e : Sym2 V} :
    e∈P.restEdges i ↔ e∈(cross G root i).edgeSet ∧ ¬P.Marked e := by
  classical simp [restEdges]

noncomputable def restEquiv (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V) :
    Fiber (stage G root hC P.tag) (restKey (V:=V) i) ≃ (P.restEdges i : Type) where
  toFun e := ⟨e.val.val,P.mem_restEdges.mpr ((P.stage_rest_iff hC e.val i hi).mp e.prop)⟩
  invFun e :=
    let hv := P.mem_restEdges.mp e.prop
    let ge : G.edgeSet := ⟨e.val,by
      obtain ⟨⟨a,b⟩,h⟩ := Sym2.mk_surjective e.val
      change s(a,b)=e.val at h
      have K := hv.1
      rw [← h] at K ⊢
      exact ((cross_adj G root i).mp K).1⟩
    ⟨ge,(P.stage_rest_iff hC ge i hi).mpr hv⟩
  left_inv e := Subtype.ext (Subtype.ext rfl)
  right_inv e := Subtype.ext rfl

theorem exists_with_parents (hC : G.Connected) (p :
    ∀ i (u : layer G root (i+1)), {v : V // level G root v=i ∧ G.Adj u.val v}) :
    ∃ P : LayerParents G root, ∀ i (u : layer G root (i+1)), P.up u.val=(p i u).val := by
  classical
  let q (v : V) := if hv : 0 < level G root v then
    (p (level G root v-1) ⟨v,(mem_layer G root).mpr (by omega)⟩).val else root
  have hq (v : V) (hv : v ≠ root) : G.Adj v (q v) ∧ level G root (q v)+1=level G root v := by
    have H : 0 < level G root v := Nat.pos_of_ne_zero ((level_zero_iff G root hC v).not.mpr hv)
    dsimp only [q]
    rw [dif_pos H]
    obtain ⟨l,a⟩ := (p (level G root v-1) ⟨v,(mem_layer G root).mpr (by omega)⟩).prop
    exact ⟨a,by omega⟩
  refine ⟨⟨q,hq⟩,?_⟩
  intro i u
  have Hu := (mem_layer G root).mp u.prop
  have HH : 0 < level G root u.val := by omega
  change q u.val = _
  dsimp only [q]
  rw [dif_pos HH]
  have E : level G root u.val-1=i := by omega
  have raw {a b : ℕ} {u : layer G root (a+1)} {v : layer G root (b+1)} (hab : a=b)
      (hev : u.val=v.val) : (⟨a,u⟩ : Σ k : ℕ, layer G root (k+1)) = ⟨b,v⟩ := by
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext hev)
  let w : layer G root ((level G root u.val-1)+1) := ⟨u.val,(mem_layer G root).mpr (by omega)⟩
  exact congrArg (fun z : Σ k : ℕ, layer G root (k+1) => (p z.1 z.2).val)
    (raw (u:=w) (v:=u) E rfl)

end LayerParents
end AntimagicResearch.Regular
