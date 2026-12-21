import Conjectures.AntimagicGraphs.RegularGraphsComplete.LayerSumTransfer

namespace AntimagicResearch.RegularEven.SliceLinks

open Finset SimpleGraph
variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
variable [DecidableEq A] [DecidableEq X] [DecidableEq Y]
variable {R : X → Y → Prop} [DecidableRel R]
variable {host : A ↪ X} (F : SliceLinks R host) (σ : Y → X)

noncomputable def rightFin (y : Y) : Finset X := by
  classical exact univ.filter (fun x=>F.residual σ x y)

@[simp] theorem mem_rightFin (x : X) (y : Y) :
    x∈F.rightFin σ y ↔ F.residual σ x y := by simp [rightFin]

theorem degree_right (y : Y) :
    F.degreeAt σ (.inr y) = (F.rightFin σ y).card := by
  classical
  unfold degreeAt
  rw [←SimpleGraph.card_neighborFinset_eq_degree]
  have h : (F.graph σ).neighborFinset (Sum.inr y) =
      (F.rightFin σ y).image Sum.inl := by
    ext z
    rw [mem_neighborFinset]
    cases z <;> simp [graph,bipGraph]
  rw [h,card_image_of_injective _ Sum.inl_injective]

theorem right_profile (hσ : ∀ y,R (σ y) y)
    (hhost : ∀ a y, R (host a) y → σ y≠host a) (y : Y) :
    letI : Decidable (F.Used y) := Classical.propDecidable _
    F.degreeAt σ (.inr y) = load R univ y-(if F.Used y then 2 else 1) := by
  classical
  rw [F.degree_right]
  let W := (univ : Finset X).filter (fun x=>R x y)
  have hσW : σ y∈W := mem_filter.mpr ⟨mem_univ _,hσ y⟩
  by_cases hu : F.Used y
  · obtain ⟨i,hi⟩ := hu
    have hu' : F.Used y := ⟨i,hi⟩
    have he (x : X) : F.LinkAt x y ↔ host i.1=x := by
      constructor
      · rintro ⟨j,hj,hj'⟩
        have h := F.endpoint.injective (hj'.trans hi.symm)
        rwa [h] at hj
      · intro h
        exact ⟨i,h,hi⟩
    have hr : R (host i.1) y := hi ▸ F.valid i
    have hD : σ y≠host i.1 := hhost i.1 y hr
    have hWi : host i.1∈W := mem_filter.mpr ⟨mem_univ _,hr⟩
    have hW : F.rightFin σ y = (W.erase (σ y)).erase (host i.1) := by
      ext x
      rw [mem_rightFin,residual,he]
      simp only [W,mem_erase,mem_filter,mem_univ,true_and]
      tauto
    rw [hW,card_erase_of_mem (mem_erase.mpr ⟨hD.symm,hWi⟩),card_erase_of_mem hσW,
      ite_eq_left hu']
    change W.card-1-1=W.card-2
    omega
  · have hn (x : X) : ¬ F.LinkAt x y := by
      rintro ⟨i,_,h⟩
      exact hu ⟨i,h⟩
    have hW : F.rightFin σ y = W.erase (σ y) := by
      ext x
      rw [mem_rightFin,residual]
      simp [W,hn,ne_comm,and_comm]
    rw [hW,card_erase_of_mem hσW,ite_eq_right hu]
    rfl

theorem edge_partition (hσ : ∀ y,R (σ y) y)
    (hhost : ∀ a y, R (host a) y → σ y≠host a) (x : X) (y : Y) :
    (R x y ↔ σ y=x ∨ F.LinkAt x y ∨ F.residual σ x y) ∧
    ¬ (σ y=x ∧ F.LinkAt x y) ∧
    ¬ (σ y=x ∧ F.residual σ x y) ∧
    ¬ (F.LinkAt x y ∧ F.residual σ x y) := by
  classical
  have hlink : F.LinkAt x y → R x y := by
    rintro ⟨i,hi,hiy⟩
    exact hiy ▸ hi ▸ F.valid i
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro h
    by_cases hl : F.LinkAt x y
    · exact Or.inr (Or.inl hl)
    · by_cases he : σ y=x
      · exact Or.inl he
      · exact Or.inr (Or.inr ⟨h,he,hl⟩)
  · rintro (h|h|h)
    · exact h ▸ hσ y
    · exact hlink h
    · exact h.1
  · rintro ⟨he,i,hi,hiy⟩
    exact hhost i.1 y (hiy ▸ F.valid i) (he.trans hi.symm)
  · rintro ⟨he,h⟩
    exact h.2.1 he
  · rintro ⟨he,h⟩
    exact h.2.2 he

theorem left_cap (k : ℕ)
    (ld : ∀ x, (leftNeighbors R x).card ≤ 2*k+1)
    (hσ : ∀ y,R (σ y) y)
    (hhost : ∀ a y, R (host a) y → σ y≠host a)
    (hfull : ∀ x, (leftNeighbors R x).card=2*k+1 →
      (∃ a, host a=x) ∨ ∃ y, σ y=x)
    (x : X) : F.degreeAt σ (.inl x)≤2*k := by
  classical
  by_cases hh : (leftNeighbors R x).card=2*k+1
  · rcases hfull x hh with ⟨a,ha⟩|⟨y,hy⟩
    · subst x
      rw [F.center_profile σ a (hhost a),hh]
      omega
    · have hσW : y∈leftNeighbors R x := mem_filter.mpr ⟨mem_univ _,hy ▸ hσ y⟩
      have hs : F.leftFin σ x ⊆ (leftNeighbors R x).erase y := by
        intro z hz
        have hg := (F.mem_leftFin σ x z).mp hz
        exact mem_erase.mpr ⟨fun e=>hg.2.1 (e ▸ hy),mem_filter.mpr ⟨mem_univ _,hg.1⟩⟩
      rw [F.degree_left]
      apply (card_le_card hs).trans
      rw [card_erase_of_mem hσW,hh]
      omega
  · have hs : F.leftFin σ x ⊆ leftNeighbors R x := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,((F.mem_leftFin σ x z).mp hz).1⟩
    have hm := ld x
    rw [F.degree_left]
    exact (card_le_card hs).trans (by omega)

end AntimagicResearch.RegularEven.SliceLinks
