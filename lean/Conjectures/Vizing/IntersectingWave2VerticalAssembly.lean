import Mathlib
import Conjectures.Vizing.FractionalReceptionElimination
import Conjectures.Vizing.ClusterTargetAndSplitElimination
import Conjectures.Vizing.DiameterTwoExteriorDegreeSumBound

theorem Conjectures.Vizing.IntersectingWave2VerticalAssembly : (by
  classical
  let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
    fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
  let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
    fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
  let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
    fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
  let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
    fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
  let crit : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∀ u v : A, u ≠ v → ¬ K.Adj u v →
      minD (K ⊔ SimpleGraph.edge u v) Finset.univ (k - 1)
  let fracLe : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∃ (a n : ℕ) (C : Fin n → Finset A), 0 < a ∧ n ≤ a * k ∧
      (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → K.Adj x y) ∧
      ∀ x : A, a ≤ (Finset.univ.filter (fun i => x ∈ C i)).card
  let hasFR : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∃ (a : ℕ) (w : Finset A → ℕ), 0 < a ∧ w ∅ = 0 ∧
      a * k ≤ ∑ T : Finset A, w T ∧
      ∀ X : Finset A,
        (∑ T ∈ Finset.univ.filter (fun T => (∃ v ∈ T, v ∈ X) ∨ cov K X T), w T) ≤ a * X.card
  let hasCluster : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∃ U : Finset A,
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, K.Adj a b → K.Adj b c → a ≠ c → K.Adj a c) ∧ minD K U k
  let hasQuot : {A : Type} → [Fintype A] → SimpleGraph A → Prop :=
    fun {A} _ K => ∃ (m : ℕ), m < Fintype.card A ∧
      ∃ (F : SimpleGraph (Fin m)) (f : A → Fin m),
        minD F Finset.univ 4 ∧ Function.Surjective f ∧
        ∀ X : Finset A, X.card < 4 → ∀ v : Fin m,
          (∀ x : A, f x = v → ∃ u ∈ X, u = x ∨ K.Adj u x) →
          ∃ u ∈ X.image f, u = v ∨ F.Adj u v
  let Target2B1 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected → crit G 4 →
      (∀ u v : V, ∃ z : V, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)) →
      14 ≤ Fintype.card V →
      (∀ u : V, 4 ≤ (Finset.univ.filter (G.Adj u)).card) →
      (∀ u : V, 5 ≤ (Finset.univ \ N G u).card) →
      (∀ u w : V, 3 ≤ (Finset.univ \ (N G u ∪ N G w)).card) →
      (∀ u : V, (∑ w ∈ (Finset.univ \ N G u), (Finset.univ.filter (G.Adj w)).card) +
        3 * (Fintype.card V - 1) ≤ (Fintype.card V - 2) * (Finset.univ \ N G u).card) →
      ¬ hasFR G 4 → ¬ hasCluster G 4 → ¬ hasQuot G →
      H.Connected → crit H h → 4 ≤ h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ hasFR H h → ¬ hasCluster H h → 2 * h + 1 ≤ Fintype.card W →
      1401 * h < 500 * D.card →
      4 * h ≤ D.card
  let Target1B1 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected → crit G 4 →
      (∀ u v : V, ∃ z : V, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)) →
      14 ≤ Fintype.card V →
      (∀ u : V, 4 ≤ (Finset.univ.filter (G.Adj u)).card) →
      (∀ u : V, 5 ≤ (Finset.univ \ N G u).card) →
      (∀ u w : V, 3 ≤ (Finset.univ \ (N G u ∪ N G w)).card) →
      ¬ fracLe G 4 → ¬ hasQuot G →
      H.Connected → crit H h → 4 ≤ h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ fracLe H h → 2 * h + 1 ≤ Fintype.card W →
      1401 * h < 500 * D.card →
      4 * h ≤ D.card
  exact Target2B1 → Target1B1) := by
  classical
  dsimp only
  intro hT2 V W _ _ _ _ G H h D hminG hminH hcovD hconnG hcritG hinter hcardV hdegG
    hout1 hout2 _ hquotG hconnH hcritH hh4 hpackH _ hcardW h1401
  have hdegsum := (Conjectures.Vizing.DiameterTwoExteriorDegreeSumBound V G hminG hinter).1
  dsimp only at hdegsum
  have hDswap_card : (D.image Prod.swap).card = D.card :=
    Finset.card_image_of_injective D Prod.swap_injective
  have hDswap_cov : ∀ p ∈ (Finset.univ : Finset (W × V)),
      ∃ q ∈ D.image Prod.swap, q = p ∨ (H.boxProd G).Adj q p := by
    intro ⟨b, a⟩ _
    rcases hcovD (a, b) (Finset.mem_univ _) with ⟨⟨u, c⟩, huc, heq | hadj⟩
    · refine ⟨(c, u), Finset.mem_image.mpr ⟨(u, c), huc, rfl⟩, Or.inl ?_⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    · refine ⟨(c, u), Finset.mem_image.mpr ⟨(u, c), huc, rfl⟩, Or.inr ?_⟩
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
  by_cases hFR_G : ∃ (a : ℕ) (w : Finset V → ℕ), 0 < a ∧ w ∅ = 0 ∧
      a * 4 ≤ ∑ T : Finset V, w T ∧
      ∀ X : Finset V,
        (∑ T ∈ Finset.univ.filter (fun T =>
          (∃ v ∈ T, v ∈ X) ∨ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ G.Adj u v), w T) ≤ a * X.card
  · rcases hFR_G with ⟨a, w, ha, hw0, htot, hrow⟩
    have hfr := Conjectures.Vizing.FractionalReceptionElimination V W G H 4 h a w D
    dsimp only at hfr
    exact hfr ha hw0 htot (by convert hrow) hminH hcovD
  by_cases hCl_G : ∃ U : Finset V,
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c) ∧
      IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ ∀ v ∈ U, ∃ u ∈ S, u = v ∨ G.Adj u v} 4
  · rcases hCl_G with ⟨U, hnoP3, hminU⟩
    have hcl := Conjectures.Vizing.ClusterTargetAndSplitElimination V W G H 4 h D
    dsimp only at hcl
    exact (hcl hminH hcovD).1 U hnoP3 hminU
  by_cases hFR_H : ∃ (a : ℕ) (w : Finset W → ℕ), 0 < a ∧ w ∅ = 0 ∧
      a * h ≤ ∑ T : Finset W, w T ∧
      ∀ X : Finset W,
        (∑ T ∈ Finset.univ.filter (fun T =>
          (∃ v ∈ T, v ∈ X) ∨ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ H.Adj u v), w T) ≤ a * X.card
  · rcases hFR_H with ⟨a, w, ha, hw0, htot, hrow⟩
    have hfr := Conjectures.Vizing.FractionalReceptionElimination W V H G h 4 a w (D.image Prod.swap)
    dsimp only at hfr
    have hle := hfr ha hw0 htot (by convert hrow) hminG hDswap_cov
    rw [hDswap_card, Nat.mul_comm] at hle
    exact hle
  by_cases hCl_H : ∃ U : Finset W,
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, H.Adj a b → H.Adj b c → a ≠ c → H.Adj a c) ∧
      IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ ∀ v ∈ U, ∃ u ∈ S, u = v ∨ H.Adj u v} h
  · rcases hCl_H with ⟨U, hnoP3, hminU⟩
    have hcl := Conjectures.Vizing.ClusterTargetAndSplitElimination W V H G h 4 (D.image Prod.swap)
    dsimp only at hcl
    have hle := (hcl hminG hDswap_cov).1 U hnoP3 hminU
    rw [hDswap_card, Nat.mul_comm] at hle
    exact hle
  exact hT2 V W G H h D hminG hminH hcovD hconnG hcritG hinter hcardV hdegG
    hout1 hout2 (by convert hdegsum) hFR_G hCl_G hquotG hconnH hcritH hh4 hpackH hFR_H hCl_H hcardW h1401
