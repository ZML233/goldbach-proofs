import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.PartnerDegree : (by
    classical
    exact
      ∀ L : Finset (Finset (Fin 21)), (∀ Q ∈ L, Q.card = 4) →
      (∀ U : Finset (Fin 21), U.card = 3 → (L.filter (fun Q => U ⊆ Q)).card ≤ 2) →
      ∀ T W : Finset (Fin 21), T.card = 3 → W.card = 12 → Disjoint T W →
        (∀ x ∈ W, insert x T ∉ L) →
        ∀ G : SimpleGraph ↥W,
          (∀ x y : ↥W, (G.Adj x y ↔ x ≠ y ∧
            ∀ Q ∈ L, ¬ Q ⊆ T ∪ {x.val, y.val})) →
          ∀ x : ↥W, 5 ≤ Nat.card {y : ↥W // G.Adj x y}) := by
  classical
  intro L hL hU T W hT hW hTW hnoT G hG x
  have hxT : x.val ∉ T := Finset.disjoint_right.mp hTW x.property
  let A : Finset (Fin 21) := insert x.val T
  have hA_card : A.card = 4 := by
    dsimp [A]
    simp [hxT, hT]
  let B : Finset (Finset (Fin 21)) :=
    (T.powersetCard 2).biUnion (fun P => L.filter (fun Q => insert x.val P ⊆ Q))
  have hB_le : B.card ≤ 6 := by
    have hbi :
        B.card ≤ ∑ P ∈ T.powersetCard 2, (L.filter (fun Q => insert x.val P ⊆ Q)).card :=
      Finset.card_biUnion_le
    have hterm :
        ∀ P ∈ T.powersetCard 2, (L.filter (fun Q => insert x.val P ⊆ Q)).card ≤ 2 := by
      intro P hP
      rw [Finset.mem_powersetCard] at hP
      have hxP : x.val ∉ P := fun hmem => hxT (hP.1 hmem)
      have hcard3 : (insert x.val P).card = 3 := by
        simp [hxP, hP.2]
      exact hU (insert x.val P) hcard3
    have hsum_le :
        ∑ P ∈ T.powersetCard 2, (L.filter (fun Q => insert x.val P ⊆ Q)).card ≤
          ∑ _P ∈ T.powersetCard 2, 2 :=
      Finset.sum_le_sum hterm
    have hconst : ∑ _P ∈ T.powersetCard 2, 2 = 6 := by
      rw [Finset.sum_const, Finset.card_powersetCard, hT, smul_eq_mul]
      decide
    omega
  let W_good : Finset (Fin 21) :=
    (W.erase x.val).filter (fun y => ∀ Q ∈ L, ¬ Q ⊆ T ∪ {x.val, y})
  let W_bad : Finset (Fin 21) :=
    (W.erase x.val).filter (fun y => ¬ ∀ Q ∈ L, ¬ Q ⊆ T ∪ {x.val, y})
  have hpart : W_good.card + W_bad.card = (W.erase x.val).card := by
    have hdisj : Disjoint W_good W_bad :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : W_good ∪ W_bad = W.erase x.val := by
      ext y
      simp only [W_good, W_bad, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have herase : (W.erase x.val).card = 11 := by
    rw [Finset.card_erase_of_mem x.property, hW]
  have hsub_img :
      W_bad.image (fun y => ({y} : Finset (Fin 21))) ⊆ B.image (fun Q => Q \ A) := by
    intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨y, hy, rfl⟩ := hS
    rw [Finset.mem_filter, Finset.mem_erase] at hy
    obtain ⟨⟨hy_ne, hyW⟩, hy_ex⟩ := hy
    simp only [not_forall, Classical.not_not] at hy_ex
    obtain ⟨Q, hQL, hQsub⟩ := hy_ex
    have hyT : y ∉ T := Finset.disjoint_right.mp hTW hyW
    have hxQ : x.val ∈ Q := by
      by_contra hnx
      have hsub_yT : Q ⊆ insert y T := by
        intro z hz
        have hz' := hQsub hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
        rcases hz' with hzT | rfl | rfl
        · exact Or.inr hzT
        · exact False.elim (hnx hz)
        · exact Or.inl rfl
      have hyT_card : (insert y T).card = 4 := by
        simp [hyT, hT]
      have hQ_eq : Q = insert y T :=
        Finset.eq_of_subset_of_card_le hsub_yT (by rw [hyT_card, hL Q hQL])
      exact hnoT y hyW (hQ_eq ▸ hQL)
    have hyQ : y ∈ Q := by
      by_contra hny
      have hsub_xT : Q ⊆ insert x.val T := by
        intro z hz
        have hz' := hQsub hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
        rcases hz' with hzT | rfl | rfl
        · exact Or.inr hzT
        · exact Or.inl rfl
        · exact False.elim (hny hz)
      have hQ_eq : Q = insert x.val T :=
        Finset.eq_of_subset_of_card_le hsub_xT (by rw [hA_card, hL Q hQL])
      exact hnoT x.val x.property (hQ_eq ▸ hQL)
    have hQ_decomp : Q = insert y (insert x.val (Q ∩ T)) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · intro hz
        have hz' := hQsub hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with hzT | rfl | rfl
        · exact Or.inr (Or.inr ⟨hz, hzT⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | ⟨hzQ, _⟩)
        · exact hyQ
        · exact hxQ
        · exact hzQ
    have hxQT : x.val ∉ Q ∩ T := fun h => hxT (Finset.mem_inter.mp h).2
    have hyxQT : y ∉ insert x.val (Q ∩ T) := by
      simp [hy_ne, hyT]
    have hQT_card : (Q ∩ T).card = 2 := by
      have h4 := hL Q hQL
      rw [hQ_decomp] at h4
      simp [hyxQT, hxQT] at h4
      omega
    have hQB : Q ∈ B := by
      dsimp [B]
      rw [Finset.mem_biUnion]
      refine ⟨Q ∩ T, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.inter_subset_right, hQT_card⟩
      · rw [Finset.mem_filter]
        refine ⟨hQL, ?_⟩
        intro z hz
        rw [Finset.mem_insert, Finset.mem_inter] at hz
        rcases hz with rfl | ⟨hzQ, _⟩
        · exact hxQ
        · exact hzQ
    have hQ_sdiff : Q \ A = {y} := by
      ext z
      simp only [A, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzQ, hnot⟩
        have hz' := hQsub hzQ
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with hzT | rfl | rfl
        · exact False.elim (hnot (Or.inr hzT))
        · exact False.elim (hnot (Or.inl rfl))
        · rfl
      · rintro rfl
        exact ⟨hyQ, by simp [hy_ne, hyT]⟩
    rw [Finset.mem_image]
    exact ⟨Q, hQB, hQ_sdiff⟩
  have hbad_img_card : (W_bad.image (fun y => ({y} : Finset (Fin 21)))).card = W_bad.card :=
    Finset.card_image_of_injective W_bad (fun a b h => by simpa using h)
  have hbad_le : W_bad.card ≤ 6 := by
    have h1 : (W_bad.image (fun y => ({y} : Finset (Fin 21)))).card ≤ (B.image (fun Q => Q \ A)).card :=
      Finset.card_le_card hsub_img
    have h2 : (B.image (fun Q => Q \ A)).card ≤ B.card := Finset.card_image_le
    omega
  have hcard_eq :
      W_good.card = (Finset.univ.filter (fun y : ↥W => G.Adj x y)).card := by
    refine Finset.card_bij
      (fun y hy => (⟨y, (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2⟩ : ↥W))
      ?_ ?_ ?_
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      have her := Finset.mem_erase.mp hy'.1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hG]
      refine ⟨?_, hy'.2⟩
      intro hxy
      exact her.1 (congrArg Subtype.val hxy.symm)
    · intro y1 _ y2 _ h12
      exact congrArg Subtype.val h12
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hadj := (hG x y).mp hy.2
      refine ⟨y.val, ?_, Subtype.ext rfl⟩
      rw [Finset.mem_filter, Finset.mem_erase]
      refine ⟨⟨?_, y.property⟩, hadj.2⟩
      intro hval
      exact hadj.1 (Subtype.ext hval.symm)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hcard_eq]
  omega
