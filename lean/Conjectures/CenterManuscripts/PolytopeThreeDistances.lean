import Mathlib
import Conjectures.CenterManuscripts.PolytopeThreeDistances.QThree
import Conjectures.CenterManuscripts.PolytopeThreeDistances.Bridge

theorem Conjectures.CenterManuscripts.PolytopeThreeDistances : (by
  classical
  exact ∀ n : ℕ, 9 ≤ n → let d := 3; let k := 2; let V := Option (Fin 5 ⊕ Fin (n-6)); ∃ (p : V → EuclideanSpace ℝ (Fin d)) (D : Finset ℝ) (G : SimpleGraph V), Function.Injective p ∧ affineSpan ℝ (Set.range p) = ⊤ ∧ (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧ D.card = k ∧ (∀ t ∈ D, 0 < t ∧ ∃ i j, dist (p i) (p j) = t) ∧ (∀ i j, dist (p i) (p j) ∉ D → ∀ t ∈ D, dist (p i) (p j) < t) ∧ (∀ i j, (G.Adj i j ↔ i ≠ j ∧ dist (p i) (p j) ∈ D)) ∧ G.chromaticNumber = ↑(2*k+2 : ℕ) ∧ (∀ i j, i ≠ j → G.Adj (some (.inl i)) (some (.inl j))) ∧ (∀ i j, ¬ G.Adj (some (.inr i)) (some (.inr j))) ∧ (∀ i j, ¬ G.Adj (some (.inl i)) (some (.inr j))) ∧ ∀ i, G.Adj none (some i)) := by

  classical
  intro n hn
  dsimp only
  obtain ⟨p₀, D, hinj, hspan, hext, htop, hchi, hl, hr, hc, hap⟩ := ELVThree.three (n - 6) (by omega)
  have hfin : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]
    norm_num
  let f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ELVThree.euclidEquivOfFinrank _ 3 hfin
  have hchi' : (ELVThree.largeGraph p₀ D).chromaticNumber = ↑(2 * 2 + 2 : ℕ) := by
    simpa using hchi
  obtain ⟨p, hinj', hspan', hext', htop', hiff, hchi'', hgeq⟩ :=
    ELVThree.map_by_linearIsometry f p₀ D 2 hinj hspan hext htop hchi'
  refine ⟨p, D, ELVThree.largeGraph p D, hinj', hspan', hext', htop'.1, htop'.2.1, htop'.2.2, hiff, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hchi''
  · intro i j hij
    exact (hgeq _ _).mpr (hl i j hij)
  · intro i j hAdj
    exact hr i j ((hgeq _ _).mp hAdj)
  · intro i j hAdj
    exact hc i j ((hgeq _ _).mp hAdj)
  · intro i
    exact (hgeq _ _).mpr (hap i)
