import Mathlib
import Conjectures.Vizing.TwoCenterThreeHDensityUpgrade
import Conjectures.Vizing.FractionalReceptionElimination
import Conjectures.Vizing.ClusterTargetAndSplitElimination
import Conjectures.Vizing.NineVertexConnectedPackingThree
import Conjectures.Vizing.ExtendedRemainderObstructions

set_option maxHeartbeats 2500000 in
theorem Conjectures.Vizing.TwoCenterWave2VerticalAssembly : (by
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
  let petersen : {A : Type} → SimpleGraph A → Finset A → Prop := fun {A} G Wz =>
    ∃ f : A → Finset (Fin 5), (∀ w ∈ Wz, (f w).card = 2) ∧
      (∀ u ∈ Wz, ∀ w ∈ Wz, f u = f w → u = w) ∧
      (∀ s : Finset (Fin 5), s.card = 2 → ∃ w ∈ Wz, f w = s) ∧
      (∀ u ∈ Wz, ∀ w ∈ Wz, (G.Adj u w ↔ Disjoint (f u) (f w)))
  let badRem : {A : Type} → [Fintype A] → SimpleGraph A → A → Prop := fun {A} _ G z =>
    let Tz : Finset A := N G z
    let Uz : Finset A := Finset.univ \ Tz
    let Wz : Finset A := Finset.univ.filter (fun w => ¬ cov G Tz {w})
    let petals : (Fin 3 → A) → Fin 3 → Finset A := fun a i =>
      Wz.filter (fun w => (w = a i ∨ G.Adj w (a i)) ∧
        ∀ j, (w = a j ∨ G.Adj w (a j)) → j = i)
    let rooted : Prop :=
      ∃ a : Fin 3 → A, (∀ i, a i ∈ Wz) ∧
        (∀ i j, i ≠ j → a i ≠ a j ∧ ¬ G.Adj (a i) (a j)) ∧
        ∀ u ∈ Uz, ∀ i j, cov G {u} (petals a i) → cov G {u} (petals a j) → i = j
    (∀ S : Finset A, S ⊆ Uz → S.card ≤ 2 → ∃ w ∈ Wz, ¬ cov G S {w}) ∧
    (rooted ∨ petersen G Wz)
  let extBadRem : {A : Type} → [Fintype A] → SimpleGraph A → A → Prop := fun {A} _ G z =>
    let Tz : Finset A := N G z
    let Uz : Finset A := Finset.univ \ Tz
    let Wz : Finset A := Finset.univ.filter (fun w => ¬ cov G Tz {w})
    let hard : Prop := ∀ S : Finset A, S ⊆ Uz → S.card ≤ 2 → ∃ w ∈ Wz, ¬ cov G S {w}
    let block3 : Prop :=
      ∃ (C : Fin 3 → Finset A) (a : Fin 3 → A),
        let hit := fun (S : Finset A) (i : Fin 3) => ∃ w ∈ S, w ∈ C i
        let ask := fun S : Finset A =>
          Finset.univ.filter (fun i : Fin 3 => hit S i ∨ cov G S (C i))
        (∀ i, a i ∈ C i ∧ C i ⊆ Wz) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
        (∀ u ∈ Uz, (ask {u}).card ≤ 1) ∧
        (∀ S : Finset A, S ⊆ Uz → S.card = 2 → 2 < (ask S).card →
          (∀ i j, hit S i → hit S j → i = j) ∧ ∀ i, a i ∉ S)
    let rook : Prop :=
      ∃ e : Fin 4 × Fin 4 → A, Function.Injective e ∧ Finset.univ.image e = Wz ∧
        (∀ p q, ((e p = e q ∨ G.Adj (e p) (e q)) ↔ (p.1 = q.1 ∨ p.2 = q.2)))
    let cliqueTwins : Prop :=
      ∃ (A1 K1 : Finset A) (c d : A),
        A1.Nonempty ∧ K1.Nonempty ∧ Disjoint A1 K1 ∧ c ≠ d ∧
        c ∉ A1 ∪ K1 ∧ d ∉ A1 ∪ K1 ∧ A1 ∪ K1 ∪ {c, d} ⊆ Wz ∧
        (∀ u, (G.Adj c u ↔ u ∈ A1)) ∧ (∀ u, (G.Adj d u ↔ u ∈ A1)) ∧
        (∀ u ∈ K1, ∀ v ∈ K1, u ≠ v → G.Adj u v) ∧ minD G (A1 ∪ K1 ∪ {c, d}) 3
    (hard ∧ (block3 ∨ petersen G Wz ∨ rook)) ∨ cliqueTwins
  let Target2B2 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)) (x y : V),
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected → crit G 4 →
      (∀ P : Finset V, pack G P → P.card ≤ 2) →
      (∀ z : V, ¬ ((x = z ∨ G.Adj x z) ∧ (y = z ∨ G.Adj y z))) →
      let R : Finset V := Finset.univ \ (N G x ∪ N G y)
      minD G R 2 →
      (∀ r ∈ R, cov G (N G x) {r} ∨ cov G (N G y) {r}) →
      10 ≤ Fintype.card V → Fintype.card V ≠ 12 → Fintype.card V ≠ 13 →
      (∀ u : V, 4 ≤ (Finset.univ \ N G u).card) →
      ¬ hasFR G 4 → ¬ hasCluster G 4 → ¬ hasQuot G → (∀ z : V, ¬ extBadRem G z) →
      H.Connected → crit H h → 4 ≤ h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ hasFR H h → ¬ hasCluster H h → 2 * h + 1 ≤ Fintype.card W →
      3 * h ≤ D.card →
      4 * h ≤ D.card
  let Target1B2 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)) (x y : V),
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected → crit G 4 →
      (∀ P : Finset V, pack G P → P.card ≤ 2) →
      (∀ z : V, ¬ ((x = z ∨ G.Adj x z) ∧ (y = z ∨ G.Adj y z))) →
      let R : Finset V := Finset.univ \ (N G x ∪ N G y)
      minD G R 2 →
      (∀ r ∈ R, cov G (N G x) {r} ∨ cov G (N G y) {r}) →
      9 ≤ Fintype.card V → Fintype.card V ≠ 12 → Fintype.card V ≠ 13 →
      (∀ u : V, 4 ≤ (Finset.univ \ N G u).card) →
      ¬ fracLe G 4 → ¬ hasQuot G → (∀ z : V, ¬ badRem G z) →
      H.Connected → crit H h → 4 ≤ h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ fracLe H h → 2 * h + 1 ≤ Fintype.card W →
      26 * h ≤ 9 * D.card →
      4 * h ≤ D.card
  exact Target2B2 → Target1B2) := by
  classical
  intro cov minD N pack crit fracLe hasFR hasCluster hasQuot petersen badRem extBadRem
    Target2B2 Target1B2 core V W _ _ _ _ G H h D x y hG hH hD cg eg pg hxy R hR hsplit hsize n12 n13
    houter _ hquot _ ch eh hfour ph _ horder _
  have hten : 10 ≤ Fintype.card V := by
    by_contra hn
    obtain ⟨P, hp, hcard⟩ := (Conjectures.Vizing.NineVertexConnectedPackingThree V G (by omega) cg hG).1
    have := pg P hp
    omega
  have hthree := (Conjectures.Vizing.TwoCenterThreeHDensityUpgrade V W G H h D x y hG hH hD hxy hR).2
  by_contra insufficient
  have swapped : cov (H.boxProd G) (D.image Prod.swap) Finset.univ := by
    rintro ⟨w, v⟩ _
    obtain ⟨⟨u, t⟩, hut, hadj⟩ := hD (v, w) (Finset.mem_univ _)
    refine ⟨(t, u), Finset.mem_image.mpr ⟨(u, t), hut, rfl⟩, ?_⟩
    rcases hadj with he | hg | hh
    · exact Or.inl (congrArg Prod.swap he)
    · exact Or.inr (Or.inr hg)
    · exact Or.inr (Or.inl hh)
  have swappedSmall : ¬ h * 4 ≤ (D.image Prod.swap).card := by
    intro hle
    exact insufficient ((Nat.mul_comm 4 h).le.trans (hle.trans Finset.card_image_le))
  apply insufficient
  refine core V W G H h D x y hG hH hD cg eg pg hxy hR hsplit hten n12 n13
    houter ?_ ?_ hquot ?_ ch eh hfour ph ?_ ?_ horder hthree
  · rintro ⟨a, w, ha, he, hmass, hcap⟩
    exact insufficient (Conjectures.Vizing.FractionalReceptionElimination V W G H 4 h a w D ha he hmass hcap hH hD)
  · rintro ⟨U, hu, hmin⟩
    exact insufficient ((Conjectures.Vizing.ClusterTargetAndSplitElimination V W G H 4 h D hH hD).1 U hu hmin)
  · intro z hz
    have hn : N G z = Finset.univ.filter (fun u => u = z ∨ G.Adj z u) := by
      ext u
      simp only [N, Finset.mem_filter, SimpleGraph.adj_comm]
    unfold extBadRem at hz
    rw [hn] at hz
    exact insufficient ((Conjectures.Vizing.ExtendedRemainderObstructions V G z).2 hz W H h D hH hD)
  · rintro ⟨a, w, ha, he, hmass, hcap⟩
    exact swappedSmall (Conjectures.Vizing.FractionalReceptionElimination W V H G h 4 a w (D.image Prod.swap)
      ha he hmass hcap hG swapped)
  · rintro ⟨U, hu, hmin⟩
    exact swappedSmall ((Conjectures.Vizing.ClusterTargetAndSplitElimination W V H G h 4 (D.image Prod.swap) hG swapped).1 U hu hmin)
