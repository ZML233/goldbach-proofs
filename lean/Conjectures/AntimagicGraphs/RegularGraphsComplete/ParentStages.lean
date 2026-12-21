import Conjectures.AntimagicGraphs.RegularGraphsComplete.GraphBlocks

namespace AntimagicResearch.Regular
open SimpleGraph Finset

structure LayerParents {V : Type*} (G : SimpleGraph V) (root : V) where
  up : V → V
  steps : ∀ v, v≠root → G.Adj v (up v) ∧ level G root (up v)+1=level G root v

namespace LayerParents
variable {V : Type} [Fintype V] {G : SimpleGraph V} {root : V} (P : LayerParents G root)

def selected (v : V) (hv : v≠root) : G.edgeSet := ⟨s(v,P.up v),(P.steps v hv).1⟩

def Marked (e : Sym2 V) : Prop := ∃ v, v≠root ∧ e=s(v,P.up v)

noncomputable def tag (e : Sym2 V) : Fin 3 := by
  classical
  exact if P.Marked e then 2 else
    match edgePart G root e with
    | .inl _ => 0
    | .inr _ => 1

theorem tag_two (e : Sym2 V) : P.tag e=2 ↔ P.Marked e := by
  classical
  unfold tag
  split
  · simp_all
  · cases edgePart G root e <;> simp_all

theorem selected_top (v : V) (hv : v≠root) :
    topLayer G root (P.selected v hv).val = level G root v := by
  unfold selected
  rw [topLayer_apply,max_eq_left]
  have h := (P.steps v hv).2
  omega

theorem selected_tag (v : V) (hv : v≠root) : P.tag (P.selected v hv).val=2 :=
  (P.tag_two _).mpr ⟨v,hv,rfl⟩

def sigmaKey (i : ℕ) : Fin (3*(Fintype.card V+1)) :=
  ⟨3*(Fintype.card V-i)+2,by have H := Nat.sub_le (Fintype.card V) i; omega⟩

theorem selected_stage (hC : G.Connected) (v : V) (hv : v≠root) :
    stage G root hC P.tag (P.selected v hv) = sigmaKey (V:=V) (level G root v) := by
  apply Fin.ext
  change 3*(Fintype.card V-topLayer G root (P.selected v hv).val)+(P.tag (P.selected v hv).val).val = _
  rw [P.selected_top v hv,P.selected_tag v hv]
  rfl

theorem selected_of_stage (hC : G.Connected) {e : G.edgeSet} {i : ℕ} (hi : i≤Fintype.card V)
    (h : stage G root hC P.tag e = sigmaKey (V:=V) i) :
    ∃ (v : V) (hv : v≠root), level G root v=i ∧ e=P.selected v hv := by
  have he := congrArg Fin.val h
  change 3*(Fintype.card V-topLayer G root e.val)+(P.tag e.val).val =
    3*(Fintype.card V-i)+2 at he
  have hbound := topLayer_lt_card G root hC e.val
  have tagLt := (P.tag e.val).isLt
  have ht : P.tag e.val=2 := Fin.ext (by change (P.tag e.val).val=2; omega)
  have htop : topLayer G root e.val=i := by omega
  obtain ⟨v,hv,hraw⟩ := (P.tag_two e.val).mp ht
  have hE : e=P.selected v hv := Subtype.ext hraw
  rw [hE,P.selected_top] at htop
  exact ⟨v,hv,htop,hE⟩

theorem selected_inj {u v : V} (hu : u≠root) (hv : v≠root) (he : P.selected u hu=P.selected v hv) :
    u=v := by
  have h := congrArg Subtype.val he
  change s(u,P.up u)=s(v,P.up v) at h
  rcases Sym2.eq_iff.mp h with ⟨h1,_⟩|⟨h1,h2⟩
  · exact h1
  · have H1 := (P.steps u hu).2
    have H2 := (P.steps v hv).2
    rw [← h1] at H2
    rw [h2] at H1
    omega

noncomputable def layerEquiv (hC : G.Connected) (i : ℕ) (hi : 0 < i)
    (hic : i≤Fintype.card V) :
    (layer G root i : Type _) ≃ Fiber (stage G root hC P.tag) (sigmaKey (V:=V) i) := by
  classical
  let hv (v : layer G root i) : v.val≠root := by
    have h := (mem_layer G root).mp v.prop
    intro E
    rw [E,level_root] at h
    omega
  let f (v : layer G root i) : Fiber (stage G root hC P.tag) (sigmaKey (V:=V) i) :=
    ⟨P.selected v.val (hv v),(P.selected_stage hC _ _).trans
      (congrArg (sigmaKey (V:=V)) ((mem_layer G root).mp v.prop))⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v h
    exact Subtype.ext (P.selected_inj (hv u) (hv v) (congrArg Subtype.val h))
  · intro e
    obtain ⟨v,hv',hvi,he⟩ := P.selected_of_stage hC hic e.prop
    let w : layer G root i := ⟨v,(mem_layer G root).mpr hvi⟩
    exact ⟨w,Subtype.ext he.symm⟩

theorem earlier_nonselected (hC : G.Connected) {v : V} (hv : v≠root) {e : G.edgeSet}
    (hin : v∈e.val) (hne : e≠P.selected v hv) :
    stage G root hC P.tag e < sigmaKey (V:=V) (level G root v) := by
  rw [← P.selected_stage hC v hv]
  by_cases hEq : topLayer G root e.val = topLayer G root (P.selected v hv).val
  · rw [stage_same_height G root hC P.tag hEq,P.selected_tag]
    have hno : P.tag e.val ≠ 2 := by
      intro H
      obtain ⟨u,hu,he⟩ := (P.tag_two e.val).mp H
      have hsel : e=P.selected u hu := Subtype.ext he
      rw [hsel,P.selected_top,P.selected_top] at hEq
      rw [he,Sym2.mem_iff] at hin
      rcases hin with h|h
      · subst u
        exact hne hsel
      · have Hu := (P.steps u hu).2
        rw [← h,hEq] at Hu
        omega
    have ht : (P.tag e.val).val≠2 := fun h => hno (Fin.ext h)
    have H := (P.tag e.val).isLt
    change (P.tag e.val).val < 2
    omega
  · apply stage_of_deeper G root hC P.tag
    rw [P.selected_top]
    rw [P.selected_top] at hEq
    have H := (topLayer_incident G root hC hin).1
    omega

end LayerParents
end AntimagicResearch.Regular
