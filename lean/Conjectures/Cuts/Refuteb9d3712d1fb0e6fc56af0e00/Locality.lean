import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Space

/-!
SPDX-License-Identifier: Apache-2.0

B. Tsaban, arXiv 2609.08039v4, Announcement 5.1.
Local finiteness at a truncation gives finitely many tests on the fine
coordinates that exclude the exceptional clopen sets near the cut.
-/

open Set Topology TopologicalSpace Order

namespace Refute336HL
noncomputable section

/-- On a fixed basic open set, all sufficiently long truncations below a limit
give exactly the same membership test as truncation at the limit. -/
theorem truncation_test {δ : Ω} (hδ : IsSuccLimit δ) (z : Z) {U : Set Z}
    (hu : IsOpen U) (hz : truncZ δ z ∈ U) :
    ∃ θ < δ, ∀ ν, θ < ν → ν < δ → ∃ k : ℕ, truncZ ν z ∈ W ν k ∧
      ∀ y : Z, truncZ ν y ∈ W ν k → truncZ δ y ∈ U := by
  obtain ⟨u, v, hu', hv, hzu, hzv, huv⟩ :=
    isOpen_prod_iff.mp hu (truncZ δ z).1 (truncZ δ z).2 hz
  obtain ⟨s, t, ht, hsub⟩ := isOpen_pi_iff.mp hv _ hzv
  obtain ⟨θ, hθ, hbound⟩ := exists_gt_of_finite hδ
    (s.finite_toSet.inter_of_left (Iio δ)) (fun _ h => h.2)
  refine ⟨θ, hθ, fun ν hθν hν => ?_⟩
  have heq (y : Z) (β : Ω) (hβ : β ∈ s) : (truncZ ν y).2 β = (truncZ δ y).2 β := by
    by_cases h : β < δ
    · have h' := (hbound β ⟨hβ, h⟩).trans hθν
      simp only [truncZ, h, h', ↓reduceIte]
    · have h' : ¬β < ν := fun hv => h (hv.trans hν)
      simp only [truncZ, h, h', ↓reduceIte]
  have ho : IsOpen (u ×ˢ (s : Set Ω).pi t) :=
    hu'.prod (isOpen_set_pi s.finite_toSet fun β h => (ht β h).1)
  have hm : truncZ ν z ∈ u ×ˢ (s : Set Ω).pi t := by
    refine ⟨hzu, fun β hβ => ?_⟩
    rw [heq z β hβ]
    exact (ht β hβ).2
  obtain ⟨k, hk, hk'⟩ := exists_W_subset (truncZ_mem_ZBelow ν z) ho hm
  refine ⟨k, hk, fun y hy => ?_⟩
  have h := hk' ⟨hy, truncZ_mem_ZBelow ν y⟩
  refine huv ⟨h.1, hsub fun β hβ => ?_⟩
  rw [← heq y β hβ]
  exact h.2 β hβ

def ReadsColor (x : TsabanPt) (γ : Ω) (y : TsabanPt) : Prop :=
  memS y x ↔ y.val ∈ B (rank y) (mooreColor (rank y) γ)

/-- The ordinal used at a stage controls all sufficiently close approximations
of every tuple higher than the chosen limit. -/
def Controls (x : TsabanPt) (γ : Ω) : Prop :=
  rank x ≤ γ ∧ ∀ δ, IsSuccLimit δ → δ < rank x → ∀ a : TsabanPt, δ ≤ rank a →
    ∃ θ < δ, ∀ ν, θ < ν → ν < δ → ∃ k : ℕ, truncZ ν a.val ∈ W ν k ∧
      ∀ y : TsabanPt, ν < rank y → rank y < δ → truncZ ν y.val ∈ W ν k → ReadsColor x γ y

theorem exists_controls (x : TsabanPt) : ∃ γ, Controls x γ := by
  classical
  obtain ⟨_, γ, hxγ, E, hc, hf, _, hx⟩ := layer_subset_genLayer _ (mem_layer_rank x)
  refine ⟨γ, hxγ, fun δ hδ hδx a ha => ?_⟩
  have hz : truncZ δ a.val ∈ layerBelow (rank x) := by
    obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp (truncZ_mem_layerLe (mem_layer_rank a) ha)
    exact mem_iUnion₂.mpr ⟨β, hβ.trans_lt hδx, hb⟩
  obtain ⟨U, hu, hzU, hfin⟩ := hf _ hz
  obtain ⟨θ, hθ, htest⟩ := truncation_test hδ a.val hu hzU
  obtain ⟨μ, hμ, hbad⟩ := exists_gt_of_finite hδ
    ((hfin.image Subtype.val).inter_of_left (Iio δ)) (fun _ h => h.2)
  refine ⟨max θ μ, max_lt hθ hμ, fun ν hν hνδ => ?_⟩
  obtain ⟨k, hak, hk⟩ := htest ν ((le_max_left _ _).trans_lt hν) hνδ
  refine ⟨k, hak, fun y hy hyδ hyk => ?_⟩
  have hyx := hyδ.trans hδx
  have hyU := hk y.val hyk
  rw [truncZ_eq_self (ZBelow_mono hyδ.le (layer_subset_ZBelow _ (mem_layer_rank y)))] at hyU
  have hne : y.val ∉ E (rank y) hyx := by
    intro h
    have hb : rank y < μ := hbad (rank y) ⟨⟨⟨rank y, hyx⟩, ⟨y.val, h, hyU⟩, rfl⟩, hyδ⟩
    exact (lt_asymm hb (((le_max_right _ _).trans_lt hν).trans hy))
  unfold ReadsColor
  rw [memS_iff_of_witness (γ := γ) (E := E) hc hx hyx, or_iff_left hne]

def CoveredBy (ν : Ω) (K : Finset ℕ) (F : Finset TsabanPt) : Prop :=
  ∀ a ∈ F, ∃ k ∈ K, truncZ ν a.val ∈ W ν k

/-- A common test for the entire finite chain. Each member of the chain
gets a finite list of cylinders, sufficient for every point of the tuple. -/
theorem simultaneous_tests {n : ℕ} {δ : Ω} (hδ : IsSuccLimit δ) {θ : Ω} (hθ : θ < δ)
    (x : Fin n → TsabanPt) (γ : Fin n → Ω)
    (hx : ∀ m, Controls (x m) (γ m)) (hr : ∀ m, δ < rank (x m))
    (F : Finset TsabanPt) (hF : ∀ a ∈ F, δ ≤ rank a) :
    ∃ ν < δ, θ < ν ∧ ∃ K : Fin n → Finset ℕ, (∀ m, CoveredBy ν (K m) F) ∧
      ∀ m, ∀ y : TsabanPt, ν < rank y → rank y < δ →
        (∃ k ∈ K m, truncZ ν y.val ∈ W ν k) → ReadsColor (x m) (γ m) y := by
  classical
  choose μ hμ htest using fun p : Fin n × ↥F =>
    (hx p.1).2 δ hδ (hr p.1) p.2.val (hF _ p.2.property)
  obtain ⟨ν, hν, hlarge⟩ := exists_gt_of_finite hδ
    ((finite_range μ).insert θ) (by
      rintro u (rfl | ⟨p, rfl⟩)
      · exact hθ
      · exact hμ p)
  choose k hk hread using fun p => htest p ν (hlarge _ (Or.inr ⟨p, rfl⟩)) hν
  refine ⟨ν, hν, hlarge _ (Or.inl rfl), fun m => Finset.univ.image (fun a : ↥F => k (m, a)),
    fun m a ha => ⟨k (m, ⟨a, ha⟩), Finset.mem_image.mpr
      ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩, hk _⟩, ?_⟩
  rintro m y h1 h2 ⟨j, hj, hy⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
  exact hread (m, a) y h1 h2 hy

end
end Refute336HL
