import Mathlib

theorem Conjectures.CenterManuscripts.PlaneTorsionPreimage : (
by
  classical
  exact ∀ {P G : Type} [AddCommGroup G] (d : ℕ), 0 < d → ∀ (B : Finset P) (T : Finset G) (φ : P → G) (δ : P → P → G), (∀ x, x ∈ T ↔ x ∈ AddCommGroup.torsion G) → (∀ p ∈ B, φ p ∈ T) → (∀ p ∈ B, ∀ q ∈ B, φ p - φ q = d • δ p q) → (∀ q ∈ B, Set.InjOn (fun p => δ p q) ↑B) → B.card ≤ T.card) := by
  classical
  intro P G _ d hd B T φ δ hT hφ hδ hinj
  have hscale : ∀ x : G, d • x ∈ AddCommGroup.torsion G ↔ x ∈ AddCommGroup.torsion G := by
    intro x
    rw [AddCommGroup.mem_torsion, AddCommGroup.mem_torsion]
    rw [isOfFinAddOrder_iff_nsmul_eq_zero, isOfFinAddOrder_iff_nsmul_eq_zero]
    constructor
    · rintro ⟨n, hnpos, hn⟩
      refine ⟨n * d, Nat.mul_pos hnpos hd, ?_⟩
      calc (n * d) • x = n • (d • x) := by rw [mul_nsmul]; exact smul_comm d n x
        _ = 0 := hn
    · rintro ⟨n, hnpos, hn⟩
      refine ⟨n, hnpos, ?_⟩
      calc n • (d • x) = d • (n • x) := (smul_comm d n x).symm
        _ = 0 := by rw [hn, smul_zero]
  by_cases hB : B.Nonempty
  · rcases hB with ⟨q, hq⟩
    have hmaps : Set.MapsTo (fun p => δ p q) (B : Set P) (T : Set G) := by
      intro p hp
      change δ p q ∈ T
      rw [hT]
      have hφpT : φ p ∈ AddCommGroup.torsion G := (hT (φ p)).mp (hφ p hp)
      have hφqT : φ q ∈ AddCommGroup.torsion G := (hT (φ q)).mp (hφ q hq)
      have hdiffT : φ p - φ q ∈ AddCommGroup.torsion G :=
        (AddCommGroup.torsion G).sub_mem hφpT hφqT
      have hdmem : d • δ p q ∈ AddCommGroup.torsion G := by
        rw [← hδ p hp q hq]
        exact hdiffT
      exact (hscale (δ p q)).mp hdmem
    have hinjB : Set.InjOn (fun p => δ p q) (B : Set P) := hinj q hq
    exact Finset.card_le_card_of_injOn (fun p => δ p q) hmaps hinjB
  · have hB0 : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB)
    omega
