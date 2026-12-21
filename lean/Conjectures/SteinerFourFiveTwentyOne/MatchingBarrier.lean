import Mathlib.Combinatorics.SimpleGraph.Tutte

theorem Conjectures.SteinerFourFiveTwentyOne.MatchingBarrier : (by
    classical
    exact
      ∀ W : Finset (Fin 21), W.card = 12 → ∀ G : SimpleGraph ↥W,
        (∀ x : ↥W, 5 ≤ Nat.card {y : ↥W // G.Adj x y}) →
        (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) →
        ∃ Z : Finset (Fin 21), Z ⊆ W ∧ Z.card = 7 ∧
          ∀ x y : ↥W, x.val ∈ Z → y.val ∈ Z → ¬ G.Adj x y) := by
  classical
  intro W hW G hdeg hmatch
  have hcard : Nat.card ↥W = 12 := by simpa using hW
  obtain ⟨U, hU⟩ := SimpleGraph.exists_isTutteViolator (not_exists.mp hmatch)
    (by rw [hcard]; decide)
  let H := (⊤ : G.Subgraph).deleteVerts U
  let D := H.coe
  change U.ncard < D.oddComponents.ncard at hU
  have hV : Nat.card ↥H.verts + U.ncard = 12 := by
    change H.verts.ncard + U.ncard = 12
    rw [show H.verts = Uᶜ by ext; simp [H]]
    exact (Set.ncard_compl_add_ncard U).trans hcard
  have hpar : Odd D.oddComponents.ncard ↔ Odd (Nat.card ↥H.verts) :=
    SimpleGraph.odd_ncard_oddComponents D
  rw [Nat.odd_iff, Nat.odd_iff] at hpar
  have hadj (x y : H.verts) (h : G.Adj x.val y.val) : D.Adj x y := by
    apply SimpleGraph.Subgraph.Adj.coe
    exact SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨x.prop.1, x.prop.2, y.prop.1, y.prop.2, h⟩
  have hsize (c : D.ConnectedComponent) : 6 ≤ U.ncard + c.supp.ncard := by
    obtain ⟨x, hx⟩ := c.nonempty_supp
    let N : Set ↥W := {y | G.Adj x.val y}
    have hd : 5 ≤ N.ncard := hdeg x.val
    have hs : insert x.val N ⊆ U ∪ (Subtype.val '' c.supp) := by
      rintro y (rfl | hy)
      · exact Or.inr ⟨x, hx, rfl⟩
      by_cases h : y ∈ U
      · exact Or.inl h
      let z : H.verts := ⟨y, Set.mem_univ _, h⟩
      exact Or.inr ⟨z, c.mem_supp_of_adj_mem_supp hx (hadj x z hy), rfl⟩
    have hh := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_insert_of_notMem (show x.val ∉ N from fun h : G.Adj x.val x.val ↦ h.ne rfl),
      Set.ncard_image_of_injective _ Subtype.val_injective] at hh
    omega
  let _ : Fintype D.ConnectedComponent := Fintype.ofFinite _
  have htotal (k : ℕ) (hk : ∀ c ∈ D.oddComponents, k ≤ c.supp.ncard) :
      D.oddComponents.ncard * k ≤ Nat.card ↥H.verts := by
    calc
      _ = ∑ _c ∈ D.oddComponents.toFinset, k := by
        simp [Set.ncard_eq_toFinset_card']
      _ ≤ ∑ c ∈ D.oddComponents.toFinset, c.supp.ncard :=
        Finset.sum_le_sum fun c hc ↦ hk c (Set.mem_toFinset.mp hc)
      _ ≤ ∑ c : D.ConnectedComponent, c.supp.ncard :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = _ := D.sum_connectedComponent_ncard_supp
  have h1 := htotal 1 (fun c hc ↦ (show Odd c.supp.ncard from hc).pos)
  have h7 : D.oddComponents.ncard = 7 := by
    by_cases h0 : U.ncard = 0
    · have h := htotal 7 (by
        intro c hc
        have hh := hsize c
        have ho := Nat.odd_iff.mp (show Odd c.supp.ncard from hc)
        omega)
      omega
    by_cases h2 : U.ncard ≤ 2
    · have h := htotal 5 (by
        intro c hc
        have hh := hsize c
        have ho := Nat.odd_iff.mp (show Odd c.supp.ncard from hc)
        omega)
      omega
    by_cases h4 : U.ncard ≤ 4
    · have h := htotal 3 (by
        intro c hc
        have hh := hsize c
        have ho := Nat.odd_iff.mp (show Odd c.supp.ncard from hc)
        omega)
      omega
    omega
  let R : Set ↥H.verts := Quot.out '' D.oddComponents
  have hR : Set.BijOn D.connectedComponentMk R D.oddComponents :=
    SimpleGraph.ConnectedComponent.Represents.image_out _
  let T : Set ↥W := Subtype.val '' R
  let Z : Set (Fin 21) := Subtype.val '' T
  refine ⟨Z.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := Set.mem_toFinset.mp hx
    exact v.prop
  · rw [← Set.ncard_eq_toFinset_card']
    change (Subtype.val '' (Subtype.val '' R)).ncard = 7
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective, hR.ncard_eq, h7]
  · intro x y hx hy hxy
    have hr (x : ↥W) (h : x.val ∈ Z.toFinset) : x ∈ T := by
      obtain ⟨v, hv, he⟩ := Set.mem_toFinset.mp h
      exact (Subtype.ext he : v = x) ▸ hv
    obtain ⟨a, ha, rfl⟩ := hr x hx
    obtain ⟨b, hb, rfl⟩ := hr y hy
    have eq : a = b := hR.injOn ha hb
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (hadj a b hxy))
    exact hxy.ne (congrArg Subtype.val eq)
