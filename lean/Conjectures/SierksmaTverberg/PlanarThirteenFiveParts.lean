import Mathlib
import Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.Geometry

-- Proof of planar Sierksma-Tverberg bound (2, 5) = 576.
-- Reduces to general position via FoundationsClosureAndExtremals and applies the
-- 13-point segment-sweeping balance and 27-leaf integer flux branch-and-bound certificate.

namespace SierksmaThirteenBridge

private def toPlaneEquiv : (Fin 2 → ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    match i with
    | ⟨0, _⟩ => exact continuous_fst
    | ⟨1, _⟩ => exact continuous_snd

private def cfgHomeo : (Fin 13 → (Fin 2 → ℝ)) ≃ₜ (Fin 13 → ℝ × ℝ) :=
  Homeomorph.piCongrRight fun _ => toPlaneEquiv.toHomeomorph

private lemma valid_iff (P : Fin 13 → (Fin 2 → ℝ)) (F : Finset (Finset (Fin 13))) :
    (F.card = 5 ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin 13, ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin 2 → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 13)))) ↔
    SierksmaThirteen.Valid (fun i => toPlaneEquiv (P i)) F := by
  let e : (Fin 2 → ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := toPlaneEquiv.toLinearEquiv.toAffineEquiv
  have himg : ∀ B : Finset (Fin 13),
      convexHull ℝ ((fun i => toPlaneEquiv (P i)) '' (B : Set (Fin 13))) =
      e '' (convexHull ℝ (P '' (B : Set (Fin 13)))) := by
    intro B
    change convexHull ℝ ((e ∘ P) '' (B : Set (Fin 13))) = _
    rw [Set.image_comp]
    exact (e.toAffineMap.image_convexHull _).symm
  unfold SierksmaThirteen.Valid SierksmaThirteen.Hit
  constructor
  · rintro ⟨h1, h2, h3, y, hy⟩
    refine ⟨h1, h2, h3, e y, fun B hB => ?_⟩
    rw [himg B]
    exact Set.mem_image_of_mem e (hy B hB)
  · rintro ⟨h1, h2, h3, z, hz⟩
    refine ⟨h1, h2, h3, e.symm z, fun B hB => ?_⟩
    have hz' := hz B hB
    rw [himg B] at hz'
    rcases hz' with ⟨y, hy, hyz⟩
    rwa [← hyz, e.symm_apply_apply]

private lemma count_eq_total (P : Fin 13 → (Fin 2 → ℝ)) :
    Nat.card {F : Finset (Finset (Fin 13)) //
      F.card = 5 ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin 13, ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin 2 → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 13)))} =
    SierksmaThirteen.total (fun i => toPlaneEquiv (P i)) := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun F => valid_iff P F),
    Nat.card_eq_fintype_card, Fintype.card_subtype, SierksmaThirteen.total]

end SierksmaThirteenBridge

theorem Conjectures.SierksmaTverberg.PlanarThirteenFiveParts : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  exact
    ∀ P : Fin 13 → (Fin 2 → ℝ), 576 ≤ TverbergCount 2 5 P) := by
  intro TverbergValid TverbergCount P
  have hclosed : IsClosed {Q : Fin 13 → (Fin 2 → ℝ) |
      576 ≤ Nat.card {F : Finset (Finset (Fin 13)) //
        F.card = 5 ∧ (∀ B ∈ F, B.Nonempty) ∧
        (∀ i : Fin 13, ∃! B, B ∈ F ∧ i ∈ B) ∧
        ∃ y : Fin 2 → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (Q '' (B : Set (Fin 13)))}} := by
    simpa using Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals.2.2.1 2 5 576
  have hdense : Dense {Q : Fin 13 → (Fin 2 → ℝ) |
      SierksmaThirteen.Generic (fun i => SierksmaThirteenBridge.toPlaneEquiv (Q i))} :=
    SierksmaThirteen.dense_generic.preimage SierksmaThirteenBridge.cfgHomeo.isOpenMap
  have hsub : {Q : Fin 13 → (Fin 2 → ℝ) |
      SierksmaThirteen.Generic (fun i => SierksmaThirteenBridge.toPlaneEquiv (Q i))} ⊆
      {Q : Fin 13 → (Fin 2 → ℝ) |
        576 ≤ Nat.card {F : Finset (Finset (Fin 13)) //
          F.card = 5 ∧ (∀ B ∈ F, B.Nonempty) ∧
          (∀ i : Fin 13, ∃! B, B ∈ F ∧ i ∈ B) ∧
          ∃ y : Fin 2 → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (Q '' (B : Set (Fin 13)))}} := by
    intro Q hQ
    change 576 ≤ _
    rw [SierksmaThirteenBridge.count_eq_total Q]
    exact SierksmaThirteen.generic_bound hQ
  have hcl := hclosed.closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at hcl
  exact hcl (Set.mem_univ P)
