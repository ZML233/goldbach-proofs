import Mathlib

theorem Conjectures.Bsd.ClosureBsdCatSupindepValuation : (by classical exact ∀ {ι L : Type*} [Lattice L] [OrderBot L] {s : Finset ι} {U : ι → L} {x : L} (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0) (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b) (hpos : ∀ a, a ≤ x → a ≠ ⊥ → 0 < v a) (h : ∑ i ∈ s, v (U i) ≤ v (s.sup U)), s.SupIndep U) := by
  classical
  intro ι L _ _ s U x v hx h0 hval hpos h
  have hsubadd : ∀ t : Finset ι, t.sup U ≤ x → v (t.sup U) ≤ ∑ i ∈ t, v (U i) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · intro _; simp [h0]
    · intro a t hat ih ht
      rw [Finset.sup_insert] at ht ⊢
      rw [Finset.sum_insert hat]
      have ha : U a ≤ x := le_trans le_sup_left ht
      have ht' : t.sup U ≤ x := le_trans le_sup_right ht
      have hinf_nonneg : 0 ≤ v (U a ⊓ t.sup U) := by
        by_cases hbot : U a ⊓ t.sup U = ⊥
        · rw [hbot, h0]
        · exact (hpos _ (le_trans inf_le_left ha) hbot).le
      have hv := hval (U a) (t.sup U) ha ht'
      linarith [ih ht']
  have hdisj : ∀ (t : Finset ι) (a : ι), a ∉ t → t.sup U ≤ x → U a ≤ x →
      v (U a) + v (t.sup U) ≤ v (U a ⊔ t.sup U) → Disjoint (U a) (t.sup U) := by
    intro t a _ ht ha hle
    have hv := hval (U a) (t.sup U) ha ht
    have hinf_le : v (U a ⊓ t.sup U) ≤ 0 := by linarith
    rw [disjoint_iff]
    by_contra hne
    exact absurd hinf_le (not_le_of_gt (hpos _ (le_trans inf_le_left ha) hne))
  intro t ht i hi hit
  have hi_le : U i ≤ x := le_trans (Finset.le_sup (f := U) hi) hx
  have ht_le : t.sup U ≤ x := le_trans (Finset.sup_mono ht) hx
  have hsub_ins : insert i t ⊆ s := Finset.insert_subset hi ht
  have h_rest_le : (s \ insert i t).sup U ≤ x := le_trans (Finset.sup_mono Finset.sdiff_subset) hx
  have hs_split : s.sup U = (U i ⊔ t.sup U) ⊔ (s \ insert i t).sup U := by
    have hs_eq : s = insert i t ∪ (s \ insert i t) := (Finset.union_sdiff_of_subset hsub_ins).symm
    conv_lhs => rw [hs_eq]
    rw [Finset.sup_union, Finset.sup_insert]
  have hsum_split : ∑ j ∈ s, v (U j) = (v (U i) + ∑ j ∈ t, v (U j)) + ∑ j ∈ s \ insert i t, v (U j) := by
    have hs_eq : s = insert i t ∪ (s \ insert i t) := (Finset.union_sdiff_of_subset hsub_ins).symm
    conv_lhs => rw [hs_eq]
    rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_insert hit]
  have h1 := hsubadd t ht_le
  have h2 := hsubadd (s \ insert i t) h_rest_le
  have h3 := hval (U i ⊔ t.sup U) ((s \ insert i t).sup U) (sup_le hi_le ht_le) h_rest_le
  have hinf3_nonneg : 0 ≤ v ((U i ⊔ t.sup U) ⊓ (s \ insert i t).sup U) := by
    by_cases hbot : (U i ⊔ t.sup U) ⊓ (s \ insert i t).sup U = ⊥
    · rw [hbot, h0]
    · exact (hpos _ (le_trans inf_le_right h_rest_le) hbot).le
  have hle_ui : v (U i) + v (t.sup U) ≤ v (U i ⊔ t.sup U) := by
    rw [hs_split] at h
    rw [hsum_split] at h
    linarith
  exact hdisj t i hit ht_le hi_le hle_ui
