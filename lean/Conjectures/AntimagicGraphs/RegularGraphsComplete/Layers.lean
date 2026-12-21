import Mathlib

namespace AntimagicResearch.Regular
open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V) (root : V)

noncomputable def level (v : V) : ℕ := G.dist root v

@[simp] theorem level_root : level G root root = 0 := G.dist_self

theorem level_zero_iff (hC : G.Connected) (v : V) : level G root v = 0 ↔ v = root :=
  hC.dist_eq_zero_iff.trans eq_comm

theorem exists_parent (hC : G.Connected) {v : V} (hv : v≠root) :
    ∃ u, G.Adj v u ∧ level G root u+1=level G root v := by
  obtain ⟨p,hp⟩ := hC.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact False.elim (hv rfl)
  | @cons _ u _ hadj q =>
    refine ⟨u,hadj,?_⟩
    unfold level
    have H1 := G.dist_le q
    have H2 := hC.dist_triangle (u:=root) (v:=u) (w:=v)
    simp only [G.dist_eq_one_iff_adj.mpr hadj.symm] at H2
    rw [Walk.length_cons,G.dist_comm (u:=v) (v:=root)] at hp
    rw [G.dist_comm (u:=root) (v:=u)]
    rw [G.dist_comm (u:=root) (v:=u)] at H2
    omega

theorem level_adj (hC : G.Connected) {u v : V} (h : G.Adj u v) :
    level G root u ≤ level G root v+1 ∧ level G root v ≤ level G root u+1 := by
  have H := hC.dist_triangle (u:=root) (v:=u) (w:=v)
  have H' := hC.dist_triangle (u:=root) (v:=v) (w:=u)
  rw [G.dist_eq_one_iff_adj.mpr h] at H
  rw [G.dist_eq_one_iff_adj.mpr h.symm] at H'
  exact ⟨H',H⟩

theorem level_lt_card [Fintype V] (hC : G.Connected) (v : V) :
    level G root v < Fintype.card V := by
  obtain ⟨p,hp⟩ := hC.exists_walk_length_eq_dist root v
  unfold level
  rw [← hp]
  exact (p.isPath_of_length_eq_dist hp).length_lt

noncomputable def layer [Fintype V] (i : ℕ) : Finset V := by
  classical exact univ.filter (fun v => level G root v=i)

@[simp] theorem mem_layer [Fintype V] {i : ℕ} {v : V} :
    v ∈ layer G root i ↔ level G root v=i := by
  classical simp [layer]

theorem layer_disjoint [Fintype V] {i j : ℕ} (hij : i≠j) :
    Disjoint (↑(layer G root i) : Set V) ↑(layer G root j) := by
  rw [Set.disjoint_left]
  intro v h1 h2
  exact hij ((mem_layer G root |>.mp h1).symm.trans (mem_layer G root |>.mp h2))

theorem layer_zero [Fintype V] [DecidableEq V] (hC : G.Connected) :
    layer G root 0 = {root} := by
  ext v
  exact (mem_layer G root).trans ((level_zero_iff G root hC v).trans mem_singleton.symm)

noncomputable def same (i : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ level G root u=i ∧ level G root v=i
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable def cross (i : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((level G root u=i ∧ level G root v=i+1) ∨
    (level G root v=i ∧ level G root u=i+1))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable instance [DecidableRel G.Adj] (i : ℕ) : DecidableRel (same G root i).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ level G root u=i ∧ level G root v=i))

noncomputable instance [DecidableRel G.Adj] (i : ℕ) : DecidableRel (cross G root i).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ ((level G root u=i ∧ level G root v=i+1) ∨
    (level G root v=i ∧ level G root u=i+1))))

theorem same_adj (i : ℕ) {u v : V} : (same G root i).Adj u v ↔
    G.Adj u v ∧ level G root u=i ∧ level G root v=i := Iff.rfl

theorem cross_adj (i : ℕ) {u v : V} : (cross G root i).Adj u v ↔
    G.Adj u v ∧ ((level G root u=i ∧ level G root v=i+1) ∨
      (level G root v=i ∧ level G root u=i+1)) := Iff.rfl

theorem cross_bipart [Fintype V] (i : ℕ) {u v : V} (h : (cross G root i).Adj u v) :
    (u∈layer G root i ∧ v∈layer G root (i+1)) ∨
    (v∈layer G root i ∧ u∈layer G root (i+1)) := by
  simpa only [mem_layer] using ((cross_adj G root i).mp h).2

theorem cross_parent [Fintype V] (hC : G.Connected) (i : ℕ) :
    ∀ u ∈ layer G root (i+1), ∃ v ∈ layer G root i, (cross G root i).Adj u v := by
  intro u hu
  have hi := (mem_layer G root).mp hu
  have hu' : u≠root := by intro E; rw [E,level_root] at hi; omega
  obtain ⟨v,hv,hl⟩ := exists_parent G root hC hu'
  have hvl : level G root v=i := by omega
  exact ⟨v,(mem_layer G root).mpr hvl,(cross_adj G root i).mpr ⟨hv,Or.inr ⟨hvl,hi⟩⟩⟩

theorem neigh_same [Fintype V] [DecidableRel G.Adj] (u : V) :
    (same G root (level G root u)).neighborFinset u =
      (G.neighborFinset u).filter (fun v => level G root v=level G root u) := by
  ext v
  simp [same_adj,Finset.mem_filter]

theorem neigh_below [Fintype V] [DecidableRel G.Adj] (u : V) (i : ℕ)
    (h : level G root u=i+1) (hC : G.Connected) :
    (cross G root i).neighborFinset u =
      (G.neighborFinset u).filter (fun v => level G root v<level G root u) := by
  ext v
  simp only [mem_neighborFinset,Finset.mem_filter,cross_adj,h]
  constructor
  · rintro ⟨ha,(⟨_,_⟩|⟨hl,_⟩)⟩ <;> exact ⟨ha,by omega⟩
  · rintro ⟨ha,hl⟩
    have H := (level_adj G root hC ha).1
    exact ⟨ha,Or.inr ⟨by omega,trivial⟩⟩

theorem neigh_above [Fintype V] [DecidableRel G.Adj] (u : V) (hC : G.Connected) :
    (cross G root (level G root u)).neighborFinset u =
      (G.neighborFinset u).filter (fun v => level G root u<level G root v) := by
  ext v
  simp only [mem_neighborFinset,Finset.mem_filter,cross_adj]
  constructor
  · rintro ⟨ha,(⟨_,hl⟩|⟨_,hl⟩)⟩ <;> exact ⟨ha,by omega⟩
  · rintro ⟨ha,hl⟩
    have H := (level_adj G root hC ha).2
    exact ⟨ha,Or.inl ⟨trivial,by omega⟩⟩

noncomputable def edgePart : Sym2 V → Sum ℕ ℕ :=
  Sym2.lift ⟨fun u v => if level G root u=level G root v then Sum.inl (level G root u)
    else Sum.inr (min (level G root u) (level G root v)),fun u v => by
      dsimp
      by_cases h : level G root u=level G root v
      · simp [h]
      · simp [h,Ne.symm h,min_comm]⟩

theorem edgePart_same {u v : V} (i : ℕ) :
    edgePart G root s(u,v) = Sum.inl i ↔ level G root u=i ∧ level G root v=i := by
  change (if level G root u=level G root v then Sum.inl (level G root u)
    else Sum.inr (min (level G root u) (level G root v))) = Sum.inl i ↔ _
  by_cases h : level G root u=level G root v
  · simp [h]
  · simp [h]
    omega

theorem edgePart_cross (hC : G.Connected) {u v : V} (hadj : G.Adj u v) (i : ℕ) :
    edgePart G root s(u,v) = Sum.inr i ↔ (cross G root i).Adj u v := by
  change (if level G root u=level G root v then Sum.inl (level G root u)
    else Sum.inr (min (level G root u) (level G root v))) = Sum.inr i ↔ _
  have bounds := level_adj G root hC hadj
  rw [cross_adj]
  by_cases h : level G root u=level G root v
  · simp [h,hadj]
    omega
  · simp only [h,if_false,Sum.inr.injEq,hadj,true_and]
    omega

end AntimagicResearch.Regular
