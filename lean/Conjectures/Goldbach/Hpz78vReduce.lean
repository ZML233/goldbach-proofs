import Mathlib

private lemma hpz78_side_card (X : Finset (ℕ × Bool)) (b : Bool) :
    ((X.filter fun p => p.2 = b).image Prod.fst).card = (X.filter fun p => p.2 = b).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  rcases p with ⟨m, bp⟩
  rcases q with ⟨r, bq⟩
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  simp only at hpq
  have hb : bp = bq := by rw [hp.2, hq.2]
  rw [hpq, hb]

private lemma hpz78_card_eq_counts (X : Finset (ℕ × Bool)) :
    X.card = (X.filter fun p => p.2 = false).card + (X.filter fun p => p.2 = true).card := by
  let F := X.filter fun p => p.2 = false
  let G := X.filter fun p => p.2 = true
  have hpart : F ∪ G = X := by
    ext p
    rcases p with ⟨m, b⟩
    cases b <;> simp [F, G]
  have hdisj : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro p hp hq
    rw [Finset.mem_filter] at hp hq
    have hb : p.2 = false := hp.2
    rw [hb] at hq
    simp at hq
  calc
    X.card = (F ∪ G).card := by rw [hpart]
    _ = F.card + G.card := Finset.card_union_of_disjoint hdisj
    _ = (X.filter fun p => p.2 = false).card + (X.filter fun p => p.2 = true).card := rfl

private lemma hpz78_card_union_sides (X : Finset (ℕ × Bool)) :
    (X.filter fun p => p.2 = false).image Prod.fst ∪
      (X.filter fun p => p.2 = true).image Prod.fst = X.image Prod.fst := by
  ext n
  constructor
  · intro hn
    rcases Finset.mem_union.mp hn with h | h <;>
      rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
    · exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩
    · exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    rcases p with ⟨m, bp⟩
    cases bp
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_image.mpr ⟨(m, false), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)
    · apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨(m, true), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)

private lemma hpz78_pairs_eq_double_card (X : Finset (ℕ × Bool)) :
    X.card - (X.image Prod.fst).card =
      ((X.filter fun p => p.2 = false).image Prod.fst ∩
        (X.filter fun p => p.2 = true).image Prod.fst).card := by
  let A := (X.filter fun p => p.2 = false).image Prod.fst
  let B := (X.filter fun p => p.2 = true).image Prod.fst
  have hA : A.card = (X.filter fun p => p.2 = false).card := hpz78_side_card X false
  have hB : B.card = (X.filter fun p => p.2 = true).card := hpz78_side_card X true
  have hX : X.card = A.card + B.card := by
    have h := hpz78_card_eq_counts X
    omega
  have hU : A ∪ B = X.image Prod.fst := hpz78_card_union_sides X
  have hinter := Finset.card_inter_add_card_union A B
  have hUcard : (X.image Prod.fst).card = (A ∪ B).card := by rw [hU]
  change X.card - (X.image Prod.fst).card = (A ∩ B).card
  omega

private lemma hpz78_exists_rep (P : Finset (ℕ × Bool)) (L : Finset ℕ)
    (hL : L ⊆ P.image Prod.fst) :
    ∃ S : Finset (ℕ × Bool), S ⊆ P ∧ S.image Prod.fst = L ∧ S.card = L.card ∧
      Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) := by
  classical
  have hFor : ∀ n : ℕ, n ∈ L → ∃ p : ℕ × Bool, p ∈ P ∧ p.1 = n := by
    intro n hn
    exact Finset.mem_image.mp (hL hn)
  let f : {n // n ∈ L} → ℕ × Bool := fun n => Classical.choose (hFor n.1 n.2)
  have hf_mem : ∀ n : {n // n ∈ L}, f n ∈ P :=
    fun n => (Classical.choose_spec (hFor n.1 n.2)).1
  have hf_fst : ∀ n : {n // n ∈ L}, (f n).1 = n.1 :=
    fun n => (Classical.choose_spec (hFor n.1 n.2)).2
  let S : Finset (ℕ × Bool) := L.attach.image f
  have hSsub : S ⊆ P := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    exact hf_mem n
  have hinj : Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
    have hnm : n.1 = m.1 := by
      simpa only [hf_fst n, hf_fst m] using hpq
    have hsub : n = m := Subtype.ext hnm
    rw [hsub]
  have himg : S.image Prod.fst = L := by
    ext n
    constructor
    · intro hn
      rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
      simpa only [hf_fst m] using m.2
    · intro hn
      refine Finset.mem_image.mpr ⟨f ⟨n, hn⟩, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_attach L ⟨n, hn⟩, rfl⟩
      · exact hf_fst ⟨n, hn⟩
  have hScard : S.card = L.card := by
    rw [← himg]
    exact (Finset.card_image_of_injOn hinj).symm
  exact ⟨S, hSsub, himg, hScard, hinj⟩

private lemma hpz78_image_sdiff_eq (T D : Finset (ℕ × Bool))
    (_hDT : D ⊆ T)
    (hDinj : Set.InjOn Prod.fst (↑D : Set (ℕ × Bool)))
    (hDboth : ∀ p ∈ D, (p.1, !p.2) ∈ T) :
    (T \ D).image Prod.fst = T.image Prod.fst := by
  apply Finset.Subset.antisymm
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    exact Finset.mem_image.mpr ⟨p, (Finset.mem_sdiff.mp hp).1, rfl⟩
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hpT, rfl⟩
    by_cases hpD : p ∈ D
    · let q : ℕ × Bool := (p.1, !p.2)
      have hqT : q ∈ T := hDboth p hpD
      have hqD : q ∉ D := by
        intro hqD
        have hsubq : q ∈ (↑D : Set (ℕ × Bool)) := by simpa using hqD
        have hsubp : p ∈ (↑D : Set (ℕ × Bool)) := by simpa using hpD
        have hqeqp : q = p := hDinj hsubq hsubp (by simp [q])
        have hne : q.2 ≠ p.2 := by simp [q]
        exact hne (congrArg Prod.snd hqeqp)
      refine Finset.mem_image.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hqT, hqD⟩, ?_⟩
      rfl
    · refine Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpT, hpD⟩, rfl⟩

private lemma hpz78_count_sdiff_union (T S D : Finset (ℕ × Bool)) (b : Bool)
    (hTS : Disjoint T S) (hD : D ⊆ T ∪ S) :
    (((T ∪ S) \ D).filter fun p => p.2 = b).card =
      (T.filter fun p => p.2 = b).card + (S.filter fun p => p.2 = b).card -
        (D.filter fun p => p.2 = b).card := by
  have hfilt : (((T ∪ S) \ D).filter fun p => p.2 = b) =
      (((T.filter fun p => p.2 = b) ∪ (S.filter fun p => p.2 = b)) \
        (D.filter fun p => p.2 = b)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsub : (D.filter fun p => p.2 = b) ⊆ ((T.filter fun p => p.2 = b) ∪ (S.filter fun p => p.2 = b)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases Finset.mem_union.mp (hD hp.1) with hT | hS
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hT, hp.2⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hS, hp.2⟩))
  have hdisj : Disjoint (T.filter fun p => p.2 = b) (S.filter fun p => p.2 = b) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.disjoint_left.mp hTS) (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
  rw [hfilt, Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj]

theorem Conjectures.Goldbach.Hpz78vReduce : (by
  classical
  exact
    ∀ (T C : Finset (ℕ × Bool)), Disjoint T C →
      let pairs := fun X : Finset (ℕ × Bool) => X.card - (X.image Prod.fst).card
      let count := fun (X : Finset (ℕ × Bool)) (b : Bool) => (X.filter fun p => p.2 = b).card
      let E := C.filter fun p => p.1 ∉ T.image Prod.fst
      ∀ k : ℕ, k ≤ pairs T →
        let ok := fun X : Finset (ℕ × Bool) =>
          X ⊆ T ∪ C ∧ (∀ b, count X b = count T b) ∧ pairs X + k = pairs T
        (∀ X, ok X → ∃ S ⊆ X ∩ E, S.card = k ∧ Set.InjOn Prod.fst (↑S : Set (ℕ × Bool))) ∧
        (∀ S ⊆ E, S.card = k → Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) →
          ∃ X, ok X ∧ X ∩ C = S) ∧
        ((∃ X, ok X) ↔ k ≤ (E.image Prod.fst).card)) := by
  classical
  intro T C hTC
  dsimp only
  intro k hk
  let pairs : Finset (ℕ × Bool) → ℕ := fun X => X.card - (X.image Prod.fst).card
  let count : Finset (ℕ × Bool) → Bool → ℕ := fun X b => (X.filter fun p => p.2 = b).card
  let E : Finset (ℕ × Bool) := C.filter fun p => p.1 ∉ T.image Prod.fst
  let ok : Finset (ℕ × Bool) → Prop := fun X =>
    X ⊆ T ∪ C ∧ (∀ b, count X b = count T b) ∧ pairs X + k = pairs T
  change (∀ X, ok X → ∃ S ⊆ X ∩ E, S.card = k ∧ Set.InjOn Prod.fst (↑S : Set (ℕ × Bool))) ∧
    (∀ S ⊆ E, S.card = k → Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) →
      ∃ X, ok X ∧ X ∩ C = S) ∧
    ((∃ X, ok X) ↔ k ≤ (E.image Prod.fst).card)
  have h1 : ∀ X, ok X → ∃ S ⊆ X ∩ E, S.card = k ∧ Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) := by
    intro X hXok
    rcases hXok with ⟨hXsub, hXcount, hpairsX⟩
    have hXcount' : ∀ b : Bool, (X.filter fun p => p.2 = b).card = (T.filter fun p => p.2 = b).card := by
      intro b
      simpa [count] using hXcount b
    have hXcard : X.card = T.card := by
      have hXc := hpz78_card_eq_counts X
      have hTc := hpz78_card_eq_counts T
      have hc0 := hXcount' false
      have hc1 := hXcount' true
      omega
    have hXlbl : (X.image Prod.fst).card = (T.image Prod.fst).card + k := by
      dsimp [pairs] at hpairsX
      have hXle : (X.image Prod.fst).card ≤ X.card := Finset.card_image_le
      have hTle : (T.image Prod.fst).card ≤ T.card := Finset.card_image_le
      omega
    let New := (X.image Prod.fst) \ (T.image Prod.fst)
    have hNew : k ≤ New.card := by
      have hle := Finset.le_card_sdiff (T.image Prod.fst) (X.image Prod.fst)
      dsimp [New]
      omega
    obtain ⟨L, hLNew, hLcard⟩ := Finset.exists_subset_card_eq hNew
    have hLsub : L ⊆ X.image Prod.fst := hLNew.trans Finset.sdiff_subset
    obtain ⟨S, hSX, hSimg, hScard, hSinj⟩ := hpz78_exists_rep X L hLsub
    have hSsubXE : S ⊆ X ∩ E := by
      intro p hpS
      have hpX : p ∈ X := hSX hpS
      have hpL : p.1 ∈ L := by
        have hpI : p.1 ∈ S.image Prod.fst := Finset.mem_image.mpr ⟨p, hpS, rfl⟩
        rwa [hSimg] at hpI
      have hpNotT : p.1 ∉ T.image Prod.fst := (Finset.mem_sdiff.mp (hLNew hpL)).2
      have hpNotMemT : p ∉ T := by
        intro hpT
        exact hpNotT (Finset.mem_image.mpr ⟨p, hpT, rfl⟩)
      have hpC : p ∈ C := by
        rcases Finset.mem_union.mp (hXsub hpX) with h | h
        · exact False.elim (hpNotMemT h)
        · exact h
      have hpE : p ∈ E := Finset.mem_filter.mpr ⟨hpC, hpNotT⟩
      exact Finset.mem_inter.mpr ⟨hpX, hpE⟩
    have hSk : S.card = k := by rw [hScard, hLcard]
    exact ⟨S, hSsubXE, hSk, hSinj⟩
  have h2 : ∀ S ⊆ E, S.card = k → Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) →
      ∃ X, ok X ∧ X ∩ C = S := by
    intro S hSE hSk hSinj
    let Dbl : Finset ℕ := (T.filter fun p => p.2 = false).image Prod.fst ∩
        (T.filter fun p => p.2 = true).image Prod.fst
    have hDblcard : Dbl.card = pairs T := by
      dsimp [pairs, Dbl]
      exact (hpz78_pairs_eq_double_card T).symm
    have hkDbl : k ≤ Dbl.card := by rw [hDblcard]; exact hk
    obtain ⟨U, hUDbl, hUcard⟩ := Finset.exists_subset_card_eq hkDbl
    let a := (S.filter fun p => p.2 = false).card
    let b := (S.filter fun p => p.2 = true).card
    have hab : a + b = k := by
      have hS := hpz78_card_eq_counts S
      omega
    have haU : a ≤ U.card := by omega
    obtain ⟨L, hLU, hLcard⟩ := Finset.exists_subset_card_eq haU
    let R := U \ L
    have hRcard : R.card = b := by
      have h := Finset.card_sdiff_of_subset hLU
      dsimp [R]
      omega
    have hLRdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro n hnL hnR
      exact (Finset.mem_sdiff.mp hnR).2 hnL
    have hLDbl : L ⊆ Dbl := hLU.trans hUDbl
    have hRDbl : R ⊆ Dbl := by
      intro n hn
      exact hUDbl (Finset.mem_sdiff.mp hn).1
    let D : Finset (ℕ × Bool) := L.image (fun n => (n, false)) ∪ R.image (fun n => (n, true))
    have hDsubT : D ⊆ T := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpL | hpR
      · rcases Finset.mem_image.mp hpL with ⟨n, hnL, rfl⟩
        have hn : n ∈ (T.filter fun p => p.2 = false).image Prod.fst :=
          (Finset.mem_inter.mp (hLDbl hnL)).1
        rcases Finset.mem_image.mp hn with ⟨⟨m, bq⟩, hq, hqf⟩
        rw [Finset.mem_filter] at hq
        simp only at hqf
        have hpair : (n, false) = (m, bq) := by
          have hbq : bq = false := by simpa using hq.2
          rw [← hqf, hbq]
        rw [hpair]
        exact hq.1
      · rcases Finset.mem_image.mp hpR with ⟨n, hnR, rfl⟩
        have hn : n ∈ (T.filter fun p => p.2 = true).image Prod.fst :=
          (Finset.mem_inter.mp (hRDbl hnR)).2
        rcases Finset.mem_image.mp hn with ⟨⟨m, bq⟩, hq, hqf⟩
        rw [Finset.mem_filter] at hq
        simp only at hqf
        have hpair : (n, true) = (m, bq) := by
          have hbq : bq = true := by simpa using hq.2
          rw [← hqf, hbq]
        rw [hpair]
        exact hq.1
    have hDinj : Set.InjOn Prod.fst (↑D : Set (ℕ × Bool)) := by
      intro p hp q hq hpq
      rw [Finset.mem_coe] at hp hq
      rcases Finset.mem_union.mp hp with hpL | hpR <;>
      rcases Finset.mem_union.mp hq with hqL | hqR
      · rcases Finset.mem_image.mp hpL with ⟨n, hnL, rfl⟩
        rcases Finset.mem_image.mp hqL with ⟨m, hmL, rfl⟩
        simp only at hpq
        rw [hpq]
      · rcases Finset.mem_image.mp hpL with ⟨n, hnL, rfl⟩
        rcases Finset.mem_image.mp hqR with ⟨m, hmR, rfl⟩
        simp only at hpq
        exfalso
        have hnR : n ∈ R := hpq ▸ hmR
        exact (Finset.disjoint_left.mp hLRdisj hnL) hnR
      · rcases Finset.mem_image.mp hpR with ⟨n, hnR, rfl⟩
        rcases Finset.mem_image.mp hqL with ⟨m, hmL, rfl⟩
        simp only at hpq
        exfalso
        have hnL : n ∈ L := hpq ▸ hmL
        exact (Finset.disjoint_left.mp hLRdisj hnL) hnR
      · rcases Finset.mem_image.mp hpR with ⟨n, hnR, rfl⟩
        rcases Finset.mem_image.mp hqR with ⟨m, hmR, rfl⟩
        simp only at hpq
        rw [hpq]
    have hDboth : ∀ p ∈ D, (p.1, !p.2) ∈ T := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpL | hpR
      · rcases Finset.mem_image.mp hpL with ⟨n, hnL, rfl⟩
        change (n, true) ∈ T
        have hn : n ∈ (T.filter fun p => p.2 = true).image Prod.fst :=
          (Finset.mem_inter.mp (hLDbl hnL)).2
        rcases Finset.mem_image.mp hn with ⟨⟨m, bq⟩, hq, hqf⟩
        rw [Finset.mem_filter] at hq
        simp only at hqf
        have hpair : (n, true) = (m, bq) := by
          have hbq : bq = true := by simpa using hq.2
          rw [← hqf, hbq]
        rw [hpair]
        exact hq.1
      · rcases Finset.mem_image.mp hpR with ⟨n, hnR, rfl⟩
        change (n, false) ∈ T
        have hn : n ∈ (T.filter fun p => p.2 = false).image Prod.fst :=
          (Finset.mem_inter.mp (hRDbl hnR)).1
        rcases Finset.mem_image.mp hn with ⟨⟨m, bq⟩, hq, hqf⟩
        rw [Finset.mem_filter] at hq
        simp only at hqf
        have hpair : (n, false) = (m, bq) := by
          have hbq : bq = false := by simpa using hq.2
          rw [← hqf, hbq]
        rw [hpair]
        exact hq.1
    have hDcount_false : (D.filter fun p => p.2 = false).card =
        (S.filter fun p => p.2 = false).card := by
      have hfilterD0 : D.filter (fun p => p.2 = false) = L.image (fun n => (n, false)) := by
        ext p
        constructor
        · intro hp
          rw [Finset.mem_filter] at hp
          rcases hp with ⟨hpD, hp2⟩
          rcases Finset.mem_union.mp hpD with h | h
          · exact h
          · rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
            simp at hp2
        · intro hp
          rw [Finset.mem_filter]
          rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
          exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨n, hn, rfl⟩)), rfl⟩
      rw [hfilterD0]
      have hinj : Function.Injective (fun n : ℕ => (n, false)) := by
        intro n m h
        simpa using h
      rw [Finset.card_image_of_injective _ hinj]
      exact hLcard
    have hDcount_true : (D.filter fun p => p.2 = true).card =
        (S.filter fun p => p.2 = true).card := by
      have hfilterD1 : D.filter (fun p => p.2 = true) = R.image (fun n => (n, true)) := by
        ext p
        constructor
        · intro hp
          rw [Finset.mem_filter] at hp
          rcases hp with ⟨hpD, hp2⟩
          rcases Finset.mem_union.mp hpD with h | h
          · rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
            simp at hp2
          · exact h
        · intro hp
          rw [Finset.mem_filter]
          rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
          exact ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨n, hn, rfl⟩)), rfl⟩
      rw [hfilterD1]
      have hinj : Function.Injective (fun n : ℕ => (n, true)) := by
        intro n m h
        simpa using h
      rw [Finset.card_image_of_injective _ hinj]
      exact hRcard
    have hDcard : D.card = k := by
      have hD := hpz78_card_eq_counts D
      rw [hDcount_false, hDcount_true] at hD
      have hS := hpz78_card_eq_counts S
      omega
    have hDsubTS : D ⊆ T ∪ S := by
      intro p hp
      exact Finset.mem_union.mpr (Or.inl (hDsubT hp))
    have hTSdisj : Disjoint T S := by
      rw [Finset.disjoint_left]
      intro p hpT hpS
      have hpC : p ∈ C := (Finset.mem_filter.mp (hSE hpS)).1
      exact (Finset.disjoint_left.mp hTC) hpT hpC
    let X : Finset (ℕ × Bool) := (T ∪ S) \ D
    have hXeq : X = (T \ D) ∪ S := by
      ext p
      simp only [X, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hp
        rcases hp with ⟨hpU, hpD⟩
        rcases hpU with hpT | hpS
        · exact Or.inl ⟨hpT, hpD⟩
        · exact Or.inr hpS
      · intro hp
        rcases hp with ⟨hpT, hpD⟩ | hpS
        · exact ⟨Or.inl hpT, hpD⟩
        · refine ⟨Or.inr hpS, ?_⟩
          intro hpD
          have hpC : p ∈ C := (Finset.mem_filter.mp (hSE hpS)).1
          exact (Finset.disjoint_left.mp hTC) (hDsubT hpD) hpC
    have hXsub : X ⊆ T ∪ C := by
      intro p hp
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hp).1 with hpT | hpS
      · exact Finset.mem_union.mpr (Or.inl hpT)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mp (hSE hpS)).1)
    have hXcount : ∀ b : Bool, count X b = count T b := by
      intro b
      dsimp [count, X]
      rw [hpz78_count_sdiff_union T S D b hTSdisj hDsubTS]
      have hDb : (D.filter fun p => p.2 = b).card = (S.filter fun p => p.2 = b).card := by
        cases b
        · exact hDcount_false
        · exact hDcount_true
      have hle : (D.filter fun p => p.2 = b).card ≤ (T.filter fun p => p.2 = b).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_filter.mpr ⟨hDsubT (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
      omega
    have hXcard : X.card = T.card := by
      have hXc := hpz78_card_eq_counts X
      have hTc := hpz78_card_eq_counts T
      have hc0 : (X.filter fun p => p.2 = false).card = (T.filter fun p => p.2 = false).card :=
        hXcount false
      have hc1 : (X.filter fun p => p.2 = true).card = (T.filter fun p => p.2 = true).card :=
        hXcount true
      omega
    have hXimg : X.image Prod.fst = T.image Prod.fst ∪ S.image Prod.fst := by
      rw [hXeq, Finset.image_union, hpz78_image_sdiff_eq T D hDsubT hDinj hDboth]
    have hdisjImg : Disjoint (T.image Prod.fst) (S.image Prod.fst) := by
      rw [Finset.disjoint_left]
      intro n hnT hnS
      rcases Finset.mem_image.mp hnS with ⟨q, hqS, rfl⟩
      have hqE : q ∈ E := hSE hqS
      have hqnot : q.1 ∉ T.image Prod.fst := (Finset.mem_filter.mp hqE).2
      exact hqnot hnT
    have hSimgCard : (S.image Prod.fst).card = k := by
      have h := Finset.card_image_of_injOn hSinj
      rw [h, hSk]
    have hXlbl : (X.image Prod.fst).card = (T.image Prod.fst).card + k := by
      rw [hXimg, Finset.card_union_of_disjoint hdisjImg, hSimgCard]
    have hpairX : pairs X + k = pairs T := by
      dsimp [pairs]
      have hXle : (X.image Prod.fst).card ≤ X.card := Finset.card_image_le
      have hTle : (T.image Prod.fst).card ≤ T.card := Finset.card_image_le
      omega
    have hXcapC : X ∩ C = S := by
      apply Finset.Subset.antisymm
      · intro p hp
        rcases Finset.mem_inter.mp hp with ⟨hpX, hpC⟩
        have hpU : p ∈ T ∪ S := (Finset.mem_sdiff.mp hpX).1
        rcases Finset.mem_union.mp hpU with hpT | hpS
        · exfalso
          exact (Finset.disjoint_left.mp hTC) hpT hpC
        · exact hpS
      · intro p hpS
        have hpC : p ∈ C := (Finset.mem_filter.mp (hSE hpS)).1
        refine Finset.mem_inter.mpr ⟨?_, hpC⟩
        rw [hXeq]
        exact Finset.mem_union.mpr (Or.inr hpS)
    exact ⟨X, ⟨hXsub, hXcount, hpairX⟩, hXcapC⟩
  have h3 : (∃ X, ok X) ↔ k ≤ (E.image Prod.fst).card := by
    constructor
    · rintro ⟨X, hXok⟩
      rcases h1 X hXok with ⟨S, hSXE, hSk, hSinj⟩
      have hSimgLe : (S.image Prod.fst).card ≤ (E.image Prod.fst).card := by
        apply Finset.card_le_card
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨p, hpS, rfl⟩
        exact Finset.mem_image.mpr ⟨p, (Finset.mem_inter.mp (hSXE hpS)).2, rfl⟩
      have hScardImg : (S.image Prod.fst).card = k := by
        have h := Finset.card_image_of_injOn hSinj
        rw [h, hSk]
      omega
    · intro hkE
      obtain ⟨L, hLE, hLcard⟩ := Finset.exists_subset_card_eq hkE
      obtain ⟨S, hSE, hSimg, hScardL, hSinj⟩ := hpz78_exists_rep E L hLE
      have hSk : S.card = k := by rw [hScardL, hLcard]
      obtain ⟨X, hXok, hXcap⟩ := h2 S hSE hSk hSinj
      exact ⟨X, hXok⟩
  exact ⟨h1, h2, h3⟩