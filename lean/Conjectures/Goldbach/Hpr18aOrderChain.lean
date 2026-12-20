import Mathlib

theorem Conjectures.Goldbach.Hpr18aOrderChain : (by
  classical
  exact
    ∀ (I : Finset ℕ) (m : ℕ → ℕ) (g : ℕ → ℕ → ℚ),
      (∀ i ∈ I, ∀ j < m i, 0 ≤ g i j) →
      (∀ i ∈ I, ∀ j k : ℕ, j ≤ k → k < m i → g i k ≤ g i j) →
      let ok := fun u : ℕ → ℕ => ∀ i ∈ I, u i ≤ m i
      let V := fun u : ℕ → ℕ => ∑ i ∈ I, ∑ j ∈ Finset.range (u i), g i j

      let C := fun u : ℕ → ℕ => ∑ i ∈ I, u i
      let N := ∑ i ∈ I, m i
      ∃ f : ℕ → ℕ → ℕ,
        (∀ b ≤ N, ok (f b) ∧ C (f b) = b ∧ ∀ u, ok u → C u ≤ b → V u ≤ V (f b)) ∧
        (∀ b < N, ∀ i ∈ I, f b i ≤ f (b+1) i) ∧
        ∀ b : ℕ, b+2 ≤ N → V (f (b+2)) + V (f b) ≤ 2 * V (f (b+1))) := by
  intro I m g hnonneg hanti ok V C N
  classical
  have exists_sorted : ∀ {α : Type} (R : α → α → Prop),
      (∀ a b c, R a b → R b c → R a c) →
      (∀ a b, R a b ∨ R b a) →
      ∀ l : List α, ∃ L : List α, L.Perm l ∧ L.Pairwise R := by
    intro α R htrans htotal l
    induction l with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons a l ih =>
      rcases ih with ⟨L, hperm, hpw⟩
      have ins : ∀ (L : List α), L.Pairwise R → ∃ L' : List α, L'.Perm (a :: L) ∧ L'.Pairwise R := by
        intro L hL
        induction L with
        | nil => exact ⟨[a], .refl _, by simp⟩
        | cons b L' ihL =>
          rw [List.pairwise_cons] at hL
          rcases htotal a b with hab | hba
          · refine ⟨a :: b :: L', .refl _, ?_⟩
            rw [List.pairwise_cons, List.pairwise_cons]
            refine ⟨fun x hx => ?_, hL.1, hL.2⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hab
            · exact htrans a b x hab (hL.1 x hx')
          · rcases ihL hL.2 with ⟨M, hMperm, hMpw⟩
            refine ⟨b :: M, (hMperm.cons b).trans (List.Perm.swap a b L'), ?_⟩
            rw [List.pairwise_cons]
            refine ⟨fun x hx => ?_, hMpw⟩
            rcases List.mem_cons.mp (hMperm.subset hx) with rfl | hx'
            · exact hba
            · exact hL.1 x hx'
      rcases ins L hpw with ⟨L', hL'perm, hL'pw⟩
      exact ⟨L', hL'perm.trans (hperm.cons a), hL'pw⟩
  have take_succ : ∀ {α : Type} (l : List α) (b : ℕ) (hb : b < l.length),
      l.take (b + 1) = l.take b ++ [l[b]] := by
    intro α l
    induction l with
    | nil => intro b hb; simp at hb
    | cons x xs ih =>
      intro b hb
      cases b with
      | zero => simp
      | succ b =>
        simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
        exact congrArg (x :: ·) (ih b (Nat.lt_of_succ_lt_succ hb))
  let slotSet (u : ℕ → ℕ) : Finset (ℕ × ℕ) :=
    I.biUnion (fun i => (Finset.range (u i)).image (fun j => (i, j)))
  have mem_slotSet (u : ℕ → ℕ) (p : ℕ × ℕ) :
      p ∈ slotSet u ↔ p.1 ∈ I ∧ p.2 < u p.1 := by
    rcases p with ⟨i, j⟩
    simp only [slotSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i', hi', j', hj', h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨hi', hj'⟩
    · rintro ⟨hi, hj⟩
      exact ⟨i, hi, j, hj, rfl⟩
  have slotSet_disj (u : ℕ → ℕ) :
      (I : Set ℕ).PairwiseDisjoint (fun i => (Finset.range (u i)).image (fun j => (i, j))) := by
    intro i₁ _ i₂ _ hne
    change Disjoint ((Finset.range (u i₁)).image (fun j => (i₁, j)))
      ((Finset.range (u i₂)).image (fun j => (i₂, j)))
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm
  have card_slotSet (u : ℕ → ℕ) : (slotSet u).card = C u := by
    dsimp only [slotSet, C]
    rw [Finset.card_biUnion (slotSet_disj u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  have sum_slotSet (u : ℕ → ℕ) : ∑ p ∈ slotSet u, g p.1 p.2 = V u := by
    dsimp only [slotSet, V]
    rw [Finset.sum_biUnion (slotSet_disj u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  have slotSet_subset {u : ℕ → ℕ} (hu : ok u) : slotSet u ⊆ slotSet m := by
    intro p hp
    rw [mem_slotSet] at hp ⊢
    exact ⟨hp.1, lt_of_lt_of_le hp.2 (hu p.1 hp.1)⟩
  let Ω : Finset (ℕ × ℕ) := slotSet m
  let R : (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun p q =>
    g q.1 q.2 < g p.1 p.2 ∨
    (g q.1 q.2 = g p.1 p.2 ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)))
  have hR_trans : ∀ a b c, R a b → R b c → R a c := by
    intro a b c hab hbc
    rcases hab with hab | ⟨hab, h1⟩
    · rcases hbc with hbc | ⟨hbc, _⟩
      · exact Or.inl (lt_trans hbc hab)
      · exact Or.inl (by linarith)
    · rcases hbc with hbc | ⟨hbc, h2⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by omega⟩
  have hR_total : ∀ a b, R a b ∨ R b a := by
    intro a b
    rcases lt_trichotomy (g b.1 b.2) (g a.1 a.2) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h, Or.inl h1⟩)
      · rcases le_total a.2 b.2 with h2 | h2
        · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h1, h2⟩⟩)
        · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h1.symm, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inl h1⟩)
    · exact Or.inr (Or.inl h)
  have R_le : ∀ {p q : ℕ × ℕ}, R p q → g q.1 q.2 ≤ g p.1 p.2 := by
    intro p q h
    rcases h with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  have not_R_rev : ∀ {i j k : ℕ}, i ∈ I → j < k → k < m i → ¬ R (i, k) (i, j) := by
    intro i j k hi hjk hkm hR
    have hgkj : g i k ≤ g i j := hanti i hi j k (le_of_lt hjk) hkm
    rcases hR with h | ⟨_, h⟩
    · linarith
    · omega
  rcases exists_sorted R hR_trans hR_total Ω.toList with ⟨L, hL_perm, hL_pw⟩
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList Ω)
  have hL_len : L.length = N := by
    rw [hL_perm.length_eq, Finset.length_toList]
    exact card_slotSet m
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ Ω := fun p => by
    rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_ne : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i] ≠ L[j] :=
    List.pairwise_iff_getElem.mp hL_nodup
  have hL_R : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → R L[i] L[j] :=
    List.pairwise_iff_getElem.mp hL_pw
  let S : ℕ → Finset (ℕ × ℕ) := fun b => (L.take b).toFinset
  let f : ℕ → ℕ → ℕ := fun b i => ((S b).filter (fun p => p.1 = i)).card
  have S_subset : ∀ b, S b ⊆ Ω := by
    intro b p hp
    rw [← hL_mem]
    exact List.mem_of_mem_take (List.mem_toFinset.mp hp)
  have S_card : ∀ {b}, b ≤ N → (S b).card = b := by
    intro b hb
    have hnd : (L.take b).Nodup := hL_nodup.sublist (List.take_sublist b L)
    rw [List.toFinset_card_of_nodup hnd, List.length_take, hL_len, Nat.min_eq_left hb]
  have S_succ : ∀ {b} (hb : b < L.length), S (b + 1) = insert L[b] (S b) := by
    intro b hb
    ext p
    simp only [S, take_succ L b hb, List.mem_toFinset, List.mem_append, List.mem_singleton,
      Finset.mem_insert, or_comm]
  have getElem_not_mem_S : ∀ {b}, (hb : b < L.length) → L[b] ∉ S b := by
    intro b hb hmem
    have hmem' : L[b] ∈ L.take b := List.mem_toFinset.mp hmem
    rcases List.mem_iff_getElem.mp hmem' with ⟨k, hk, hkeq⟩
    rw [List.getElem_take] at hkeq
    have hk_len : k < min b L.length := by rwa [← List.length_take]
    have hkb : k < b := by omega
    have hkl : k < L.length := by omega
    exact hL_ne k b hkl hb hkb hkeq
  have S_down : ∀ {b i j k}, j < k → (i, k) ∈ S b → (i, j) ∈ S b := by
    intro b i j k hjk hkS
    have hkΩ : (i, k) ∈ Ω := S_subset b hkS
    rw [mem_slotSet] at hkΩ
    have hjΩ : (i, j) ∈ Ω := (mem_slotSet m (i, j)).mpr ⟨hkΩ.1, lt_trans hjk hkΩ.2⟩
    have hk_take : (i, k) ∈ L.take b := List.mem_toFinset.mp hkS
    rcases List.mem_iff_getElem.mp hk_take with ⟨ik, hik, hikeq⟩
    rw [List.getElem_take] at hikeq
    have hik_len : ik < min b L.length := by rwa [← List.length_take]
    have hik_b : ik < b := by omega
    have hik_L : ik < L.length := by omega
    rcases List.mem_iff_getElem.mp ((hL_mem (i, j)).mpr hjΩ) with ⟨ij, hij_L, hijeq⟩
    have hij_lt : ij < ik := by
      by_contra hge
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
      · have hR := hL_R ik ij hik_L hij_L hlt
        rw [hikeq, hijeq] at hR
        exact not_R_rev hkΩ.1 hjk hkΩ.2 hR
      · subst heq
        rw [hikeq] at hijeq
        exact (ne_of_lt hjk) (Prod.mk.inj hijeq).2.symm
    have hij_take : ij < (L.take b).length := by
      rw [List.length_take]; omega
    refine List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨ij, hij_take, ?_⟩)
    rw [List.getElem_take]
    exact hijeq
  have down_closed_eq_range : ∀ (A : Finset ℕ),
      (∀ j k, j < k → k ∈ A → j ∈ A) → A = Finset.range A.card := by
    intro A hdown
    have hsub : A ⊆ Finset.range A.card := by
      intro k hk
      rw [Finset.mem_range]
      have hlt : Finset.range (k + 1) ⊆ A := by
        intro j hj
        rw [Finset.mem_range] at hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
        · exact hdown j k hjk hk
        · exact hk
      have hle := Finset.card_le_card hlt
      rw [Finset.card_range] at hle
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])
  have S_eq_slotSet : ∀ b, S b = slotSet (f b) := by
    intro b
    ext ⟨i, j⟩
    rw [mem_slotSet]
    have hfiber : ∀ i : ℕ, ((S b).filter (fun p => p.1 = i)).image Prod.snd = Finset.range (f b i) := by
      intro i
      let A := ((S b).filter (fun p => p.1 = i)).image Prod.snd
      have hcard : A.card = f b i := by
        dsimp only [A, f]
        refine Finset.card_image_of_injOn ?_
        intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) hpq
      rw [← hcard]
      refine down_closed_eq_range A ?_
      intro j₁ j₂ hj₁₂ hj₂
      simp only [A, Finset.mem_image, Finset.mem_filter] at hj₂ ⊢
      rcases hj₂ with ⟨⟨i', j'⟩, ⟨hmem, rfl⟩, rfl⟩
      exact ⟨(i', j₁), ⟨S_down hj₁₂ hmem, rfl⟩, rfl⟩
    constructor
    · intro hmem
      have hiI : i ∈ I := ((mem_slotSet m (i, j)).mp (S_subset b hmem)).1
      have hj : j ∈ Finset.range (f b i) := by
        rw [← hfiber i]
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
      exact ⟨hiI, Finset.mem_range.mp hj⟩
    · rintro ⟨_, hj⟩
      have hj' : j ∈ ((S b).filter (fun p => p.1 = i)).image Prod.snd := by
        rw [hfiber i]
        exact Finset.mem_range.mpr hj
      rcases Finset.mem_image.mp hj' with ⟨⟨i', j'⟩, hmem, hjeq⟩
      rcases Finset.mem_filter.mp hmem with ⟨hS, hieq⟩
      dsimp only at hieq hjeq
      subst hieq; subst hjeq
      exact hS
  have f_ok : ∀ b, ok (f b) := by
    intro b i hi
    have hsub : slotSet (f b) ⊆ Ω := by
      rw [← S_eq_slotSet b]
      exact S_subset b
    by_contra hlt
    have hm : m i < f b i := by omega
    have hmem : (i, m i) ∈ slotSet (f b) := (mem_slotSet (f b) (i, m i)).mpr ⟨hi, hm⟩
    have hmemΩ : (i, m i) ∈ Ω := hsub hmem
    have := ((mem_slotSet m (i, m i)).mp hmemΩ).2
    dsimp only at this
    omega
  have f_C : ∀ {b}, b ≤ N → C (f b) = b := by
    intro b hb
    rw [← card_slotSet (f b), ← S_eq_slotSet b, S_card hb]
  have f_V : ∀ b, V (f b) = ∑ p ∈ S b, g p.1 p.2 := by
    intro b
    rw [← sum_slotSet (f b), ← S_eq_slotSet b]
  have f_opt : ∀ {b}, b ≤ N → ∀ u, ok u → C u ≤ b → V u ≤ V (f b) := by
    intro b hb u hu hCu
    rw [← sum_slotSet u, f_V b]
    let U := slotSet u
    have hUsub : U ⊆ Ω := slotSet_subset hu
    have hUcard : U.card ≤ (S b).card := by
      rw [S_card hb]
      dsimp only [U]
      rw [card_slotSet u]
      exact hCu
    cases b with
    | zero =>
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (by rw [S_card hb] at hUcard; omega)
      have hS0 : S 0 = ∅ := Finset.card_eq_zero.mp (S_card hb)
      change ∑ p ∈ U, g p.1 p.2 ≤ ∑ p ∈ S 0, g p.1 p.2
      rw [hU0, hS0]
    | succ b' =>
      have hb'L : b' < L.length := by rw [hL_len]; omega
      let t : ℚ := g (L[b']).1 (L[b']).2
      have ht_nonneg : 0 ≤ t := by
        have hmemΩ : L[b'] ∈ Ω := (hL_mem L[b']).mp (List.getElem_mem hb'L)
        have hmem := (mem_slotSet m L[b']).mp hmemΩ
        exact hnonneg _ hmem.1 _ hmem.2
      have hge_t : ∀ p ∈ S (b' + 1), t ≤ g p.1 p.2 := by
        intro p hp
        rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hp) with ⟨idx, hidx, hidxeq⟩
        rw [List.getElem_take] at hidxeq
        have hidx_len : idx < min (b' + 1) L.length := by rwa [← List.length_take]
        have hidx_L : idx < L.length := by omega
        rcases lt_or_eq_of_le (show idx ≤ b' by omega) with hlt | heq
        · have hR := hL_R idx b' hidx_L hb'L hlt
          rw [hidxeq] at hR
          exact R_le hR
        · subst heq
          rw [← hidxeq]
      have hle_t : ∀ q ∈ Ω \ S (b' + 1), g q.1 q.2 ≤ t := by
        intro q hq
        rcases Finset.mem_sdiff.mp hq with ⟨hqΩ, hqS⟩
        rcases List.mem_iff_getElem.mp ((hL_mem q).mpr hqΩ) with ⟨idx, hidx_L, hidxeq⟩
        have hlt : b' < idx := by
          by_contra hle
          have hidx_take : idx < (L.take (b' + 1)).length := by
            rw [List.length_take]; omega
          have : q ∈ S (b' + 1) := by
            refine List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨idx, hidx_take, ?_⟩)
            rw [List.getElem_take]
            exact hidxeq
          exact hqS this
        have hR := hL_R b' idx hb'L hidx_L hlt
        rw [hidxeq] at hR
        exact R_le hR
      have hU_union : (U \ S (b' + 1)) ∪ (U ∩ S (b' + 1)) = U := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hU_disj : Disjoint (U \ S (b' + 1)) (U ∩ S (b' + 1)) := by
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hx₁ hx₂
        exact hx₁.2 hx₂.2
      have hS_union : (S (b' + 1) \ U) ∪ (U ∩ S (b' + 1)) = S (b' + 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hS_disj : Disjoint (S (b' + 1) \ U) (U ∩ S (b' + 1)) := by
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hx₁ hx₂
        exact hx₁.2 hx₂.1
      have hcard_diff : (U \ S (b' + 1)).card ≤ (S (b' + 1) \ U).card := by
        have h1 : (U \ S (b' + 1)).card + (U ∩ S (b' + 1)).card = U.card := by
          rw [← Finset.card_union_of_disjoint hU_disj, hU_union]
        have h2 : (S (b' + 1) \ U).card + (U ∩ S (b' + 1)).card = (S (b' + 1)).card := by
          rw [← Finset.card_union_of_disjoint hS_disj, hS_union]
        omega
      have hsumU : ∑ p ∈ U, g p.1 p.2 =
          ∑ p ∈ U \ S (b' + 1), g p.1 p.2 + ∑ p ∈ U ∩ S (b' + 1), g p.1 p.2 := by
        rw [← Finset.sum_union hU_disj, hU_union]
      have hsumS : ∑ p ∈ S (b' + 1), g p.1 p.2 =
          ∑ p ∈ S (b' + 1) \ U, g p.1 p.2 + ∑ p ∈ U ∩ S (b' + 1), g p.1 p.2 := by
        rw [← Finset.sum_union hS_disj, hS_union]
      have hle1 : ∑ q ∈ U \ S (b' + 1), g q.1 q.2 ≤ ((U \ S (b' + 1)).card : ℚ) * t := by
        calc ∑ q ∈ U \ S (b' + 1), g q.1 q.2
            ≤ ∑ _q ∈ U \ S (b' + 1), t := by
              refine Finset.sum_le_sum fun q hq => hle_t q ?_
              rcases Finset.mem_sdiff.mp hq with ⟨hqU, hqS⟩
              exact Finset.mem_sdiff.mpr ⟨hUsub hqU, hqS⟩
          _ = ((U \ S (b' + 1)).card : ℚ) * t := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hle2 : ((U \ S (b' + 1)).card : ℚ) * t ≤ ((S (b' + 1) \ U).card : ℚ) * t :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) ht_nonneg
      have hle3 : ((S (b' + 1) \ U).card : ℚ) * t ≤ ∑ p ∈ S (b' + 1) \ U, g p.1 p.2 := by
        calc ((S (b' + 1) \ U).card : ℚ) * t
            = ∑ _p ∈ S (b' + 1) \ U, t := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ S (b' + 1) \ U, g p.1 p.2 :=
              Finset.sum_le_sum fun p hp => hge_t p (Finset.mem_sdiff.mp hp).1
      linarith
  refine ⟨f, ?_, ?_, ?_⟩
  · intro b hb
    exact ⟨f_ok b, f_C hb, f_opt hb⟩
  · intro b hb i _
    have hbL : b < L.length := by rw [hL_len]; exact hb
    dsimp only [f]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    rw [S_succ hbL]
    exact Finset.subset_insert _ _
  · intro b hb
    have hb0 : b < L.length := by rw [hL_len]; omega
    have hb1 : b + 1 < L.length := by rw [hL_len]; omega
    have hV1 : V (f (b + 1)) = g (L[b]).1 (L[b]).2 + V (f b) := by
      rw [f_V (b + 1), f_V b, S_succ hb0, Finset.sum_insert (getElem_not_mem_S hb0)]
    have hV2 : V (f (b + 2)) = g (L[b + 1]).1 (L[b + 1]).2 + V (f (b + 1)) := by
      rw [f_V (b + 2), f_V (b + 1), S_succ hb1, Finset.sum_insert (getElem_not_mem_S hb1)]
    have hdec : g (L[b + 1]).1 (L[b + 1]).2 ≤ g (L[b]).1 (L[b]).2 :=
      R_le (hL_R b (b + 1) hb0 hb1 (Nat.lt_succ_self b))
    linarith
