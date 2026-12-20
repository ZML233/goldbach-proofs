import Mathlib
import Conjectures.Vizing.PackingInMinimumDominatingSetBound
import Conjectures.Vizing.SharpPackingProductCorrection

/- Packing conversion adapted from Conjectures.Vizing.TwoCenterPackingDensityAndRemainder
   (Apache-2.0). The two extra vertices of Q cover the remaining vertices. -/

theorem Conjectures.Vizing.TwoCenterThreeHDensityUpgrade : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)) (x y : V),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
      fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
    let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
      fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
    let maxPack : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K r => IsGreatest {m : ℕ | ∃ S : Finset A, S.card = m ∧ pack K S} r
    minD G Finset.univ 4 → minD H Finset.univ h →
    cov (G.boxProd H) D Finset.univ →
    (∀ z : V, ¬ ((x = z ∨ G.Adj x z) ∧ (y = z ∨ G.Adj y z))) →
    minD G (Finset.univ \ (N G x ∪ N G y)) 2 →
    (∀ q : ℕ, maxPack H q → 10 * h ≤ 3 * D.card + 2 * q) ∧ 3 * h ≤ D.card) := by
  classical
  intro V W _ _ _ _ G H h D x y cov minD N pack maxPack hG hH hD hxy hR
  have hne : x ≠ y := by
    intro e
    exact hxy y ⟨Or.inl e, Or.inl rfl⟩
  let B : Finset V := {x, y}
  have hB : B.card = 2 := by simp [B, hne]
  have hpack : pack G B := by
    intro u hu v hv huv
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · rintro ⟨z, hz, hz'⟩
      exact hxy z ⟨hz, hz'⟩
    · rintro ⟨z, hz, hz'⟩
      exact hxy z ⟨hz', hz⟩
    · exact (huv rfl).elim
  obtain ⟨R, hsize, hcover⟩ := hR.1
  let Q := B ∪ R
  have hsub : B ⊆ Q := Finset.subset_union_left
  have hQ : cov G Q Finset.univ := by
    intro v hv
    by_cases hvN : v ∈ N G x ∪ N G y
    · rcases Finset.mem_union.mp hvN with hx | hy
      · refine ⟨x, hsub (by simp [B]), ?_⟩
        exact (Finset.mem_filter.mp hx).2.imp Eq.symm SimpleGraph.Adj.symm
      · refine ⟨y, hsub (by simp [B]), ?_⟩
        exact (Finset.mem_filter.mp hy).2.imp Eq.symm SimpleGraph.Adj.symm
    · obtain ⟨u, hu, huv⟩ := hcover v (Finset.mem_sdiff.mpr ⟨hv, hvN⟩)
      exact ⟨u, Finset.mem_union_right _ hu, huv⟩
  have hfour : Q.card = 4 := by
    refine le_antisymm ?_ (hG.2 ⟨Q, rfl, hQ⟩)
    simpa only [Q, hB, hsize] using Finset.card_union_le B R
  have density (q : ℕ) (hq : maxPack H q) : 10 * h ≤ 3 * D.card + 2 * q := by
    have bound := Conjectures.Vizing.PackingInMinimumDominatingSetBound V W G H
      4 h q Q B D hG hH hq hD hfour hQ hsub hpack
    rw [hB] at bound
    omega
  refine ⟨density, ?_⟩
  have exists_max {A : Type} [Fintype A] (K : SimpleGraph A) : ∃ k, maxPack K k := by
    let family := Finset.univ.filter (pack K)
    have hne' : family.Nonempty := ⟨∅, by simp [family, pack]⟩
    obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image family Finset.card hne'
    refine ⟨S.card, ⟨S, rfl, (Finset.mem_filter.mp hS).2⟩, ?_⟩
    rintro _ ⟨T, rfl, hT⟩
    exact hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)
  obtain ⟨p, hp⟩ := exists_max G
  obtain ⟨q, hq⟩ := exists_max H
  have hp2 : 2 ≤ p := hp.2 ⟨B, hB, hpack⟩
  have disjoint_iff {A : Type} [Fintype A] (K : SimpleGraph A) (S : Finset A) :
      pack K S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (N K a) (N K b) := by
    simp only [pack, N, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [eq_comm, SimpleGraph.adj_comm, not_exists, not_and]
  have sharp := Conjectures.Vizing.SharpPackingProductCorrection V W G H D
    (fun v => hD v (Finset.mem_univ _)) 4 h p q hG hH
    (by simpa only [maxPack, disjoint_iff] using hp)
    (by simpa only [maxPack, disjoint_iff] using hq)
  have hprod := Nat.mul_le_mul_right q hp2
  have hestimate := density q hq
  omega
