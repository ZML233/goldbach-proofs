import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Thin

/-!
SPDX-License-Identifier: Apache-2.0

Hereditary Lindelöfness of the space from Tsaban's Announcement 5.1.
A basic open neighborhood imposes finitely many bits. Below a fixed
cutoff these can all be handled by a single member of a countable basis.
-/

open Set Order Topology TopologicalSpace

namespace Refute336HL
noncomputable section

theorem trunc_mem (μ : Ω) (x : TsabanPt) : truncZ μ x.val ∈ Xtot := by
  rcases le_total μ (rank x) with h | h
  · obtain ⟨β, _, hb⟩ := mem_iUnion₂.mp (truncZ_mem_layerLe (mem_layer_rank x) h)
    exact mem_iUnion.mpr ⟨β, hb⟩
  · rw [truncZ_eq_self (ZBelow_mono h (layer_subset_ZBelow _ (mem_layer_rank x)))]
    exact x.mem

def cut (μ : Ω) (x : TsabanPt) : TsabanPt := ⟨truncZ μ x.val, trunc_mem μ x⟩

theorem cut_bit (x : TsabanPt) {a : TsabanPt} {μ : Ω} (ha : rank a < μ) :
    (embedX (cut μ x)).2 a = (embedX x).2 a := by
  classical
  simp only [embedX, decide_eq_decide]
  simp only [memS, cut, truncZ, ha, ↓reduceIte]

/-- Fine basic sets refine the open sets of the actual topology on every
initial part, with the same list of basic sets for the entire part. -/
theorem fine_basic {μ : Ω} {x : TsabanPt} (hx : x.val ∈ ZBelow μ)
    {U : Set TsabanPt} (hu : IsOpen U) (hxu : x ∈ U) :
    ∃ k, x.val ∈ W μ k ∧ ∀ y : TsabanPt, y.val ∈ ZBelow μ → y.val ∈ W μ k → y ∈ U := by
  obtain ⟨V, hV, heq⟩ := isOpen_induced_iff.mp (isOpen_Z_of_isOpen_X hu)
  have hxv : x.val ∈ V := by
    change (⟨x.val, x.mem⟩ : Xtot) ∈ Subtype.val ⁻¹' V
    rw [heq]
    exact hxu
  obtain ⟨k, hk, hs⟩ := exists_W_subset hx hV hxv
  refine ⟨k, hk, fun y hy hyk => ?_⟩
  have hv : (⟨y.val, y.mem⟩ : Xtot) ∈ Subtype.val ⁻¹' V := hs ⟨hyk, hy⟩
  rw [heq] at hv
  exact hv

theorem neighborhood {x : TsabanPt} {U : Set TsabanPt} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ G : Finset TsabanPt, ∀ μ, ∃ k, truncZ μ x.val ∈ W μ k ∧
      ∀ y : TsabanPt, truncZ μ y.val ∈ W μ k →
        (∀ a ∈ high μ G, memS a y ↔ memS a x) → y ∈ U := by
  classical
  obtain ⟨V, hv, rfl⟩ := isInducing_embedX.isOpen_iff.mp hu
  obtain ⟨u, v, hu', hv', hxu, hxv, hprod⟩ :=
    isOpen_prod_iff.mp hv (embedX x).1 (embedX x).2 hx
  obtain ⟨G, t, ht, hs⟩ := isOpen_pi_iff.mp hv' _ hxv
  refine ⟨G, fun μ => ?_⟩
  let L := G.filter (fun a => rank a < μ)
  let Q := embedX ⁻¹' (u ×ˢ (L : Set TsabanPt).pi t)
  have hq : IsOpen Q :=
    (hu'.prod (isOpen_set_pi L.finite_toSet fun a h =>
      (ht a (Finset.mem_filter.mp h).1).1)).preimage isInducing_embedX.continuous
  have hcx : cut μ x ∈ Q := by
    refine ⟨hxu, fun a h => ?_⟩
    obtain ⟨ha, hμ⟩ := Finset.mem_filter.mp h
    rw [cut_bit x hμ]
    exact (ht a ha).2
  obtain ⟨k, hk, hsub⟩ := fine_basic (x := cut μ x) (truncZ_mem_ZBelow μ x.val) hq hcx
  refine ⟨k, hk, fun y hy ha => ?_⟩
  have hcy := hsub (cut μ y) (truncZ_mem_ZBelow μ y.val) hy
  refine hprod ⟨hcy.1, hs fun a hag => ?_⟩
  rcases lt_or_ge (rank a) μ with hlt | hge
  · rw [← cut_bit y hlt]
    exact hcy.2 a (Finset.mem_filter.mpr ⟨hag, hlt⟩)
  · have he : (embedX y).2 a = (embedX x).2 a := by
      simp only [embedX, decide_eq_decide]
      exact ha a (Finset.mem_filter.mpr ⟨hag, hge⟩)
    rw [he]
    exact (ht a hag).2

theorem late_points {x : Ω → TsabanPt} {U : Ω → Set TsabanPt}
    (ho : ∀ ξ, IsOpen (U ξ)) (hu : ∀ ξ, x ξ ∈ U ξ)
    (hsep : ∀ ξ η, ξ < η → x η ∉ U ξ)
    (T : Set Ω) (ht : ¬BddAbove T) (ν : Ω) :
    ∃ η ∈ T, ν < η ∧ ν < rank (x η) := by
  classical
  by_contra! h
  let S := T \ Iic ν
  have hs : ¬BddAbove S := not_bddAbove_diff ht (OmegaOne.countable_Iic ν)
  have hl (ξ) (hξ : ξ ∈ S) : (x ξ).val ∈ ZBelow ν :=
    ZBelow_mono (h ξ hξ.1 (not_le.mp hξ.2)) (layer_subset_ZBelow _ (mem_layer_rank _))
  choose! k hk hsub using fun ξ hξ => fine_basic (hl ξ hξ) (ho ξ) (hu ξ)
  obtain ⟨j, hj⟩ := exists_not_bddAbove_fiber hs k
  obtain ⟨ξ, hξ, _⟩ := not_bddAbove_iff.mp hj ν
  obtain ⟨η, hη, hξη⟩ := not_bddAbove_iff.mp hj ξ
  apply hsep ξ η hξη
  apply hsub ξ hξ.1 _ (hl η hη.1)
  have he : k ξ = k η := (show k ξ = j from hξ.2).trans (show k η = j from hη.2).symm
  rw [he]
  exact hk η hη.1

theorem hereditary : HereditarilyLindelofSpace TsabanPt := by
  classical
  by_contra h
  obtain ⟨x, U, ho, hu, hsep⟩ := exists_rightSeparated_of_not_hereditarilyLindelofSpace' h
  choose G hG using fun ξ => neighborhood (ho ξ) (hu ξ)
  obtain ⟨μ, k, S, hs, hc, hrare⟩ := thin_ranks G
  choose j hj hsub using fun ξ => hG ξ μ
  obtain ⟨q, hq⟩ := exists_not_bddAbove_fiber hs j
  obtain ⟨ξ, hξ, η, hη, hlt, hmatch⟩ := hit_high (μ := μ) (k := k) (S := S ∩ j ⁻¹' {q}) x G hq
    (fun ξ hξ => hc ξ hξ.1)
    (fun ν => by
      apply Set.Countable.mono _ (hrare ν)
      exact fun _ hh => ⟨hh.1.1, hh.2⟩)
    (late_points ho hu hsep)
  apply hsep ξ η hlt
  refine hsub ξ _ ?_ hmatch
  have he : j ξ = j η := (show j ξ = q from hξ.2).trans (show j η = q from hη.2).symm
  rw [he]
  exact hj η

end
end Refute336HL
