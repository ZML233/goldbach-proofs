import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenStages
import Conjectures.AntimagicGraphs.RegularGraphsComplete.RestRanks

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular
namespace Scheme

variable {V : Type} [Fintype V] {G : SimpleGraph V} {root : V} (P : Scheme G root)

structure Proper : Prop where
  disjoint : ∀ e∈P.links, ¬P.Marked e
  cross_member : ∀ e∈P.links, ∃ i, e∈(cross G root i).edgeSet

def key (i : ℕ) (t : Fin 4) : Fin (4*(Fintype.card V+1)) :=
  ⟨4*(Fintype.card V-(i+1))+t.val,by
    have h := t.isLt
    have hh := Nat.sub_le (Fintype.card V) (i+1)
    omega⟩

abbrev evenRestKey (i : ℕ) : Fin (4*(Fintype.card V+1)) := key (V:=V) i 1
abbrev linkKey (i : ℕ) : Fin (4*(Fintype.card V+1)) := key (V:=V) i 2

theorem stage_key_iff (hC : G.Connected) (e : G.edgeSet) (i : ℕ) (hi : i+1 ≤ Fintype.card V) (t : Fin 4) :
    stage G root hC P.tag e = key i t ↔ topLayer G root e.val=i+1 ∧ P.tag e.val=t := by
  constructor
  · intro h
    have H := congrArg Fin.val h
    change 4*(Fintype.card V-topLayer G root e.val)+(P.tag e.val).val =
      4*(Fintype.card V-(i+1))+t.val at H
    have hA := (P.tag e.val).isLt
    have hB := t.isLt
    have hC' := topLayer_lt_card G root hC e.val
    exact ⟨by omega,Fin.ext (by omega)⟩
  · intro h
    apply Fin.ext
    change 4*(Fintype.card V-topLayer G root e.val)+(P.tag e.val).val = _
    rw [h.1,h.2]
    rfl

theorem tag_one (e : Sym2 V) :
    P.tag e=1 ↔ ¬P.Marked e ∧ e∉P.links ∧ ∃ j,edgePart G root e=Sum.inr j := by
  classical
  unfold tag
  by_cases hm : P.Marked e
  · simp [hm]
  · by_cases hl : e∈P.links
    · simp [hm,hl]
    · cases h : edgePart G root e <;> simp [hm,hl,h]

theorem tag_two (hP : P.Proper) (e : Sym2 V) : P.tag e=2 ↔ e∈P.links := by
  classical
  unfold tag
  by_cases hm : P.Marked e
  · have h : e∉P.links := fun hl => hP.disjoint e hl hm
    simp [hm,h]
  · by_cases hl : e∈P.links
    · simp [hm,hl]
    · cases h : edgePart G root e <;> simp [hm,hl,h]

theorem stage_rest_iff (hC : G.Connected) (e : G.edgeSet) (i : ℕ) (hi : i+1 ≤ Fintype.card V) :
    stage G root hC P.tag e=evenRestKey (V:=V) i ↔
      e.val∈(cross G root i).edgeSet ∧ ¬P.Marked e.val ∧ e.val∉P.links := by
  rw [P.stage_key_iff hC e i hi,P.tag_one]
  constructor
  · rintro ⟨hTop,hn,hL,j,hj⟩
    have H := (LayerParents.edgePart_cross_of_subtype hC e j).mp hj
    have HT := topLayer_cross G root j H
    have E : j=i := by omega
    exact ⟨E ▸ H,hn,hL⟩
  · rintro ⟨hc,hm,hl⟩
    exact ⟨topLayer_cross G root i hc,hm,hl,i,(LayerParents.edgePart_cross_of_subtype hC e i).mpr hc⟩

theorem stage_link_iff (hP : P.Proper) (hC : G.Connected) (e : G.edgeSet) (i : ℕ)
    (hi : i+1 ≤ Fintype.card V) : stage G root hC P.tag e=linkKey (V:=V) i ↔
      e.val∈(cross G root i).edgeSet ∧ e.val∈P.links := by
  rw [P.stage_key_iff hC e i hi,P.tag_two hP]
  constructor
  · rintro ⟨hTop,hL⟩
    obtain ⟨j,hj⟩ := hP.cross_member e.val hL
    have HT := topLayer_cross G root j hj
    have E : j=i := by omega
    exact ⟨E ▸ hj,hL⟩
  · rintro ⟨hc,hl⟩
    exact ⟨topLayer_cross G root i hc,hl⟩

theorem prefix_next {n : ℕ} (b : Fin n → ℕ) {i j : Fin n} (h : j.val=i.val+1) :
    edgePrefix b j = edgePrefix b i + b i := by
  have H : Iio j = insert i (Iio i) := by
    ext x
    simp only [mem_Iio,mem_insert]
    constructor
    · intro hx
      change x.val < j.val at hx
      rcases lt_or_eq_of_le (show x.val ≤ i.val by omega) with h|h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · intro hx
      change x.val < j.val
      rcases hx with rfl|hx
      · omega
      · change x.val < i.val at hx
        omega
  rw [edgePrefix,H,Finset.sum_insert (by simp),edgePrefix,add_comm]

variable [DecidableEq V] [DecidableRel G.Adj]

theorem prefix_link (hC : G.Connected) (i : ℕ) :
    edgePrefix (blockSize (stage G root hC P.tag)) (linkKey (V:=V) i) =
      edgePrefix (blockSize (stage G root hC P.tag)) (evenRestKey (V:=V) i) +
        blockSize (stage G root hC P.tag) (evenRestKey (V:=V) i) := prefix_next _ rfl

theorem prefix_sigma (hC : G.Connected) (i : ℕ) :
    edgePrefix (blockSize (stage G root hC P.tag)) (sigmaKey (V:=V) (i+1)) =
      edgePrefix (blockSize (stage G root hC P.tag)) (linkKey (V:=V) i) +
        blockSize (stage G root hC P.tag) (linkKey (V:=V) i) := prefix_next _ rfl

noncomputable def evenRestEdges (i : ℕ) : Finset (Sym2 V) := by
  classical exact (cross G root i).edgeFinset.filter fun e => ¬P.Marked e ∧ e∉P.links

noncomputable def linkEdges (i : ℕ) : Finset (Sym2 V) := by
  classical exact (cross G root i).edgeFinset.filter fun e => e∈P.links

@[simp] theorem mem_evenRestEdges {i : ℕ} {e : Sym2 V} :
    e∈P.evenRestEdges i ↔ e∈(cross G root i).edgeSet ∧ ¬P.Marked e ∧ e∉P.links := by
  classical simp [evenRestEdges]

@[simp] theorem mem_linkEdges {i : ℕ} {e : Sym2 V} :
    e∈P.linkEdges i ↔ e∈(cross G root i).edgeSet ∧ e∈P.links := by
  classical simp [linkEdges]

theorem cross_to_edgeSet (i : ℕ) {e : Sym2 V} (h : e∈(cross G root i).edgeSet) :
    e∈G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v => exact ((cross_adj G root i).mp h).1

noncomputable def blockEquiv (owner : G.edgeSet → Fin (4*(Fintype.card V+1))) (k : Fin (4*(Fintype.card V+1)))
    (A : Finset (Sym2 V)) (hA : ∀ e∈A, e∈G.edgeSet)
    (hh : ∀ e : G.edgeSet, owner e=k ↔ e.val∈A) : Fiber owner k ≃ (A : Type) where
  toFun e := ⟨e.val.val,(hh e.val).mp e.prop⟩
  invFun a := ⟨⟨a.val,hA a.val a.prop⟩,(hh _).mpr a.prop⟩
  left_inv e := Subtype.ext (Subtype.ext rfl)
  right_inv e := Subtype.ext rfl

noncomputable def evenRestEquiv (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V) :
    Fiber (stage G root hC P.tag) (evenRestKey (V:=V) i) ≃ (P.evenRestEdges i : Type) :=
  blockEquiv (stage G root hC P.tag) _ _ (fun e he => cross_to_edgeSet i (P.mem_evenRestEdges.mp he).1)
    fun e => (P.stage_rest_iff hC e i hi).trans P.mem_evenRestEdges.symm

noncomputable def linkEquiv (hP : P.Proper) (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V) :
    Fiber (stage G root hC P.tag) (linkKey (V:=V) i) ≃ (P.linkEdges i : Type) :=
  blockEquiv (stage G root hC P.tag) _ _ (fun e he => cross_to_edgeSet i (P.mem_linkEdges.mp he).1)
    fun e => (P.stage_link_iff hP hC e i hi).trans P.mem_linkEdges.symm

end Scheme
end AntimagicResearch.RegularEven
