import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Hpt18vResidualStage : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (A B Y : Finset ℕ),
      let R := fun (G : Finset (Finset ℕ)) (P X : Finset ℕ) =>
        let L := (G.image (fun e => e \ P)).filter (fun u => u ⊆ X)
        L.filter (fun u => ∀ v ∈ L, v ⊆ u → u ⊆ v)
      let ok := fun P : Finset ℕ => ∀ e ∈ F, ¬ e ⊆ P
      ((R F A Y = R F B Y) ↔ (∀ U ⊆ Y, (ok (A ∪ U) ↔ ok (B ∪ U)))) ∧
      R (R F A (B ∪ Y)) B Y = R F (A ∪ B) Y) := by
  classical
  intro F A B Y R ok
  let hit := fun (G : Finset (Finset ℕ)) (U : Finset ℕ) => ∃ e ∈ G, e ⊆ U
  have aux (G : Finset (Finset ℕ)) (P X U : Finset ℕ) (hU : U ⊆ X) :
      hit (R G P X) U ↔ hit G (P ∪ U) := by
    let L := (G.image (fun e => e \ P)).filter (fun u => u ⊆ X)
    constructor
    · rintro ⟨v, hv, hvu⟩
      have hvL : v ∈ L := (Finset.mem_filter.mp hv).1
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hvL).1
      refine ⟨e, he, ?_⟩
      intro i hi
      by_cases hp : i ∈ P
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ (hvu (Finset.mem_sdiff.mpr ⟨hi, hp⟩))
    · rintro ⟨e, he, heu⟩
      have hu : e \ P ⊆ U := by
        intro i hi
        obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
        exact (Finset.mem_union.mp (heu hi)).resolve_left hn
      let M := L.filter (fun v => v ⊆ U)
      have hm : M.Nonempty := ⟨e \ P, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (fun e => e \ P) he,
          hu.trans hU⟩, hu⟩⟩
      obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image M Finset.card hm
      obtain ⟨hvL, hvu⟩ := Finset.mem_filter.mp hv
      refine ⟨v, Finset.mem_filter.mpr ⟨hvL, ?_⟩, hvu⟩
      intro z hz hzv
      have hle := hmin z (Finset.mem_filter.mpr ⟨hz, hzv.trans hvu⟩)
      exact (Finset.eq_of_subset_of_card_le hzv hle).symm.subset
  have sub (G : Finset (Finset ℕ)) (P H Q : Finset ℕ)
      (K : Finset (Finset ℕ)) (eq : ∀ U ⊆ H, hit G (P ∪ U) ↔ hit K (Q ∪ U)) :
      R G P H ⊆ R K Q H := by
    intro v hv
    have vh : v ⊆ H := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have h := (aux K Q H v vh).mpr ((eq v vh).mp
      ((aux G P H v vh).mp ⟨v, hv, Finset.Subset.refl _⟩))
    obtain ⟨z, hz, hzv⟩ := h
    have zh := hzv.trans vh
    obtain ⟨u, hu, huz⟩ := (aux G P H z zh).mpr ((eq z zh).mpr
      ((aux K Q H z zh).mp ⟨z, hz, Finset.Subset.refl _⟩))
    have vu := (Finset.mem_filter.mp hv).2 u (Finset.mem_filter.mp hu).1 (huz.trans hzv)
    have ev : z = v := Finset.Subset.antisymm hzv (vu.trans huz)
    rwa [← ev]
  have eqR (G K : Finset (Finset ℕ)) (P Q : Finset ℕ)
      (eq : ∀ U ⊆ Y, hit G (P ∪ U) ↔ hit K (Q ∪ U)) : R G P Y = R K Q Y :=
    Finset.Subset.antisymm (sub G P Y Q K eq) (sub K Q Y P G (fun U h => (eq U h).symm))
  have nh (P : Finset ℕ) : ok P ↔ ¬ hit F P := by
    simp only [ok, hit, not_exists, not_and]
  constructor
  · constructor
    · intro h U hU
      rw [nh, nh, ← aux F A Y U hU, ← aux F B Y U hU, h]
    · intro h
      apply eqR
      intro U hU
      have e := h U hU
      rw [nh, nh, not_iff_not] at e
      exact e
  · apply eqR
    intro U hU
    rw [aux F A (B ∪ Y) (B ∪ U) (Finset.union_subset_union (Finset.Subset.refl _) hU),
      Finset.union_assoc]
