import Mathlib
/- Each component of a graph of maximum degree two has a spanning path.
Here the missing edge xy joins distinct components because the original
two-coloring and the incidence coloring agree up to sign on each component.
Thus it saves one additional path. -/
namespace WallPathCover
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {a b u v : V}

lemma interior {w : H.Walk a b} (hp : w.IsPath) (hu : u ∈ w.support)
    (ha : u ≠ a) (hb : u ≠ b) :
    ∃ v ∈ w.support, ∃ z ∈ w.support, v ≠ z ∧ H.Adj u v ∧ H.Adj u z := by
  induction w with
  | nil => simp at hu; contradiction
  | @cons a c b e w ih =>
    obtain ⟨ht,hn⟩ := (Walk.cons_isPath_iff e w).mp hp
    have hm : u ∈ w.support := (List.mem_cons.mp hu).resolve_left ha
    by_cases hc : u = c
    · subst u
      have hn' : ¬ w.Nil := Walk.not_nil_of_ne hb
      have hs : w.snd ∈ w.support := Walk.getVert_mem_support w 1
      exact ⟨a,List.mem_cons_self, w.snd,List.mem_cons_of_mem _ hs,
        fun eq => hn (eq.symm ▸ hs), e.symm,Walk.adj_snd hn'⟩
    · obtain ⟨v,hv,z,hz,ne,h1,h2⟩ := ih ht hm hc hb
      exact ⟨v,List.mem_cons_of_mem _ hv,z,List.mem_cons_of_mem _ hz,ne,h1,h2⟩

lemma enclosed {w : H.Walk a b} (hp : w.IsPath)
    (hd : ∀ z, (H.neighborSet z).ncard ≤ 2)
    (hu : u ∈ w.support) (ha : u ≠ a) (hb : u ≠ b) (e : H.Adj u v) :
    v ∈ w.support := by
  obtain ⟨i,hi,j,hj,ne,ei,ej⟩ := interior hp hu ha hb
  by_contra hn
  have vi : v ≠ i := fun eq => hn (eq.symm ▸ hi)
  have vj : v ≠ j := fun eq => hn (eq.symm ▸ hj)
  have h : ({v,i,j} : Set V) ⊆ H.neighborSet u := by
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl
    · exact e
    · exact ei
    · exact ej
  have bad := (Set.ncard_le_ncard h).trans (hd u)
  simp [vi,vj,ne] at bad
end WallPathCover

namespace WallPathCover
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {a b u v : V}

theorem span (hd : ∀ u, (H.neighborSet u).ncard ≤ 2)
    (C : H.ConnectedComponent) :
    ∃ a b : V, ∃ w : H.Walk a b, w.IsPath ∧
      ∀ v, v ∈ w.support ↔ H.connectedComponentMk v = C := by
  classical
  induction C using ConnectedComponent.ind with
  | _ z =>
    let P := fun n => ∃ a b : V, ∃ w : H.Walk a b,
      H.connectedComponentMk a = H.connectedComponentMk z ∧ w.IsPath ∧ w.length = n
    have h0 : P 0 := ⟨z,z,.nil,rfl,Walk.IsPath.nil,rfl⟩
    obtain ⟨a,b,w,hz,hw,he⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) h0
    have bound {i j : V} {p : H.Walk i j} (hi : H.connectedComponentMk i =
        H.connectedComponentMk z) (hp : p.IsPath) : p.length ≤ w.length := by
      rw [he]
      exact Nat.le_findGreatest hp.length_lt.le ⟨i,j,p,hi,hp,rfl⟩
    have closed (u v) (hu : u ∈ w.support) (e : H.Adj u v) : v ∈ w.support := by
      by_cases ha : u = a
      · subst u
        by_contra hn
        have heq := (ConnectedComponent.sound e.symm.reachable).trans hz
        have h := bound heq (hw.cons (h := e.symm) hn)
        simp at h
      by_cases hb : u = b
      · subst u
        by_contra hn
        have h := bound hz (hw.concat hn e)
        simp at h
      exact enclosed hw hd hu ha hb e
    refine ⟨a,b,w,hw,fun v => ⟨fun hv => ?_,fun hv => ?_⟩⟩
    · exact (ConnectedComponent.sound (Walk.reachable_of_mem_support hv w.start_mem_support)).trans hz
    · have hr := (H.reachable_iff_reflTransGen a v).mp (ConnectedComponent.exact (hz.trans hv.symm))
      clear hv
      induction hr with
      | refl => exact w.start_mem_support
      | tail _ e ih => exact closed _ _ ih e
end WallPathCover

namespace WallPathCover
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {a b u v : V}

theorem make_cover (hg : H ≤ G) (hd : ∀ u, (H.neighborSet u).ncard ≤ 2) :
    ∃ F : Finset (Finset V), F.card ≤ Nat.card H.ConnectedComponent ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
      (∀ v : V, ∃ A ∈ F, v ∈ A) ∧
      ∀ A ∈ F, ∃ a b : V, ∃ w : G.Walk a b, w.IsPath ∧ w.support.toFinset = A := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  let f (C : H.ConnectedComponent) := univ.filter fun v : V => H.connectedComponentMk v = C
  refine ⟨univ.image f,?_,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,← card_univ]
    exact card_image_le
  · intro A hA B hB hn
    obtain ⟨C,_,rfl⟩ := mem_image.mp hA
    obtain ⟨D,_,rfl⟩ := mem_image.mp hB
    exact disjoint_left.mpr fun _ ha hb =>
      hn (congrArg f ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  · intro v
    exact ⟨f (H.connectedComponentMk v),mem_image_of_mem _ (mem_univ _),
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · intro A hA
    obtain ⟨C,_,rfl⟩ := mem_image.mp hA
    obtain ⟨a,b,w,hw,hc⟩ := span hd C
    refine ⟨a,b,w.mapLe hg,Walk.IsPath.mapLe hg hw,?_⟩
    ext v
    simp [f,Walk.mapLe,Walk.support_map,hc]
end WallPathCover

namespace WallPathCover
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {a b u v : V}

variable {x y : V} {S : Finset V}
def crosses (H : SimpleGraph V) (S : Finset V) :=
  ∀ a b, H.Adj a b → (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S)

lemma separate (hc : G.Colorable 2) (hHG : H ≤ G) (he : crosses H S)
    (hx : x ∉ S) (hy : y ∉ S) (hxy : G.Adj x y) : ¬ H.Reachable x y := by
  obtain ⟨c⟩ := hc
  have inv (z : V) (hz : H.Reachable x z) : z ∉ S ↔ c z = c x := by
    rw [reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => simp [hx]
    | @tail v w _ e ih =>
      have hc := c.valid (hHG e)
      have flip : c w = c x ↔ c v ≠ c x := by omega
      rw [flip,ne_eq,← ih]
      rcases he _ _ e with h|h <;> simp [h.1,h.2]
  exact fun h => c.valid hxy.symm ((inv y h).mp hy)

lemma size (he : crosses H S) (hr : ∀ a ∈ S, (H.neighborSet a).ncard = 2) :
    H.edgeSet.ncard = 2 * S.card := by
  classical
  have hb : H.IsBipartiteWith (↑S : Set V) (↑(Sᶜ) : Set V) := by
    refine ⟨Set.disjoint_left.mpr (fun _ ha hb => mem_compl.mp hb ha),?_⟩
    intro a b e
    rcases he _ _ e with ⟨h,k⟩|⟨h,k⟩
    · exact .inl ⟨h,mem_compl.mpr k⟩
    · exact .inr ⟨mem_compl.mpr k,h⟩
  have eq : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset,coe_edgeFinset]
  rw [eq,← isBipartiteWith_sum_degrees_eq_card_edges hb]
  calc
    _ = ∑ _v ∈ S, 2 := sum_congr rfl fun v hv => (H.ncard_neighborSet v).symm.trans (hr v hv)
    _ = _ := by simp [Nat.mul_comm]

lemma extra (n : ¬ H.Reachable x y) :
    (H ⊔ edge x y).edgeSet.ncard = H.edgeSet.ncard + 1 := by
  have ne : x ≠ y := by rintro rfl; exact n (Reachable.refl _)
  have hm : s(x,y) ∉ H.edgeSet := fun h => n ((H.mem_edgeSet.mp h).reachable)
  rw [edgeSet_sup,edgeSet_edge_of_ne ne,Set.union_comm,Set.singleton_union,
    Set.ncard_insert_of_notMem hm]

lemma bounded (hx : x ∉ S) (hy : y ∉ S) (hr : ∀ a ∈ S, (H.neighborSet a).ncard = 2)
    (hc : ∀ v ∉ S, (H.neighborSet v).ncard ≤ if v = x ∨ v = y then 1 else 2)
    (u : V) : ((H ⊔ edge x y).neighborSet u).ncard ≤ 2 := by
  by_cases hu : u = x ∨ u = y
  · have hn : u ∉ S := by rcases hu with rfl|rfl <;> assumption
    have deg := hc _ hn
    rw [if_pos hu] at deg
    let z := if u = x then y else x
    have sub : (H ⊔ edge x y).neighborSet u ⊆ insert z (H.neighborSet u) := by
      rintro v (e|e)
      · exact .inr e
      · rw [edge_adj] at e
        left
        unfold z
        split <;> grind
    exact (Set.ncard_mono sub).trans ((Set.ncard_insert_le _ _).trans (by omega))
  · have sub : (H ⊔ edge x y).neighborSet u ⊆ H.neighborSet u := by
      rintro v (e|e)
      · exact e
      · rw [edge_adj] at e
        grind
    apply (Set.ncard_mono sub).trans
    by_cases hm : u ∈ S
    · exact (hr _ hm).le
    · simpa [hu] using hc _ hm
end WallPathCover

open WallPathCover SimpleGraph
theorem Conjectures.WrittenOnTheWall.OzolsPathCover : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Colorable 2 →
    ∀ S : Finset V,
    (G.induce ((↑S : Set V)ᶜ)).IsAcyclic →
    (∀ T : Finset V, (G.induce ((↑T : Set V)ᶜ)).IsAcyclic → S.card ≤ T.card) →
    ∀ x y : V, x ∉ S → y ∉ S → G.Adj x y →
    let cross := fun s h : V => (s ∈ S ∧ h ∉ S) ∨ (h ∈ S ∧ s ∉ S)
    let feasible := fun J : SimpleGraph V =>
      J ≤ G ∧ (∀ s h : V, J.Adj s h → cross s h) ∧
      (∀ s ∈ S, (J.neighborSet s).ncard = 2) ∧
      (∀ h : V, h ∉ S → (J.neighborSet h).ncard ≤ (if h = x ∨ h = y then 1 else 2))
    ∀ J : SimpleGraph V, feasible J → J.IsAcyclic →
      let p := sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
        (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
        (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
        ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}
      p + 2 * S.card + 1 ≤ Fintype.card V) := by
  classical
  intro V _ _ G hc S _ _ x y hx hy hxy cross feasible J hJ ha p
  obtain ⟨hg,he,hr,hd⟩ := hJ
  have sep := separate hc hg he hx hy hxy
  have hTree := IsAcyclic.sup_edge_of_not_reachable sep ha
  have hnum := hTree.ncard_edgeSet_add_card_connectedComponent
  rw [extra sep,size he hr,Nat.card_eq_fintype_card (α := V)] at hnum
  have hle : J ⊔ edge x y ≤ G := sup_le hg (G.edge_le_iff.mpr (.inr hxy))
  obtain ⟨F,hF,hdis,hcover,hpath⟩ := make_cover hle (bounded hx hy hr hd)
  have hb : p ≤ F.card := Nat.sInf_le ⟨F,rfl,hdis,hcover,hpath⟩
  omega
