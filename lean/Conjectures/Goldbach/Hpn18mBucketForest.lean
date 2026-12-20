import Mathlib

namespace Hpn18mBucketForestAux

private lemma exists_grouping (f g : ℤ → ℕ) (S : Finset ℤ) :
    ∃ (k : ℕ) (a b : ℕ → ℕ),
      (S.image f).image a = Finset.range k ∧
      (S.image g).image b = Finset.range k ∧
      (S.image f).card + (S.image g).card ≤ S.card + k ∧
      (∀ x ∈ S, a (f x) = b (g x)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨k, a, b, ha_img, hb_img, hcard, hagree⟩ := ih
    set A := S.image f
    set B := S.image g
    have hA' : (insert x S).image f = insert (f x) A := by simp [A]
    have hB' : (insert x S).image g = insert (g x) B := by simp [B]
    have hS' : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hx
    by_cases hfx : f x ∈ A
    · have hA_eq : insert (f x) A = A := Finset.insert_eq_of_mem hfx
      by_cases hgx : g x ∈ B
      · have hB_eq : insert (g x) B = B := Finset.insert_eq_of_mem hgx
        set p := a (f x)
        set q := b (g x)
        have hp_lt : p < k := Finset.mem_range.mp (ha_img ▸ Finset.mem_image_of_mem a hfx)
        have hq_lt : q < k := Finset.mem_range.mp (hb_img ▸ Finset.mem_image_of_mem b hgx)
        by_cases hpq : p = q
        · refine ⟨k, a, b, ?_, ?_, ?_, ?_⟩
          · rw [hA', hA_eq, ha_img]
          · rw [hB', hB_eq, hb_img]
          · rw [hA', hB', hA_eq, hB_eq, hS']
            omega
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact hpq
            · exact hagree y hyS
        · set m := min p q
          set M := max p q
          have hmM : m < M := lt_of_le_of_ne (min_le_max) (by
            intro h
            have : p = q := by omega
            exact hpq this)
          have hMk : M < k := max_lt hp_lt hq_lt
          let σ : ℕ → ℕ := fun r => if r = M then m else if r = k - 1 then M else r
          have hσ_img : (Finset.range k).image σ = Finset.range (k - 1) := by
            ext j
            simp only [Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨r, hr, rfl⟩
              dsimp [σ]
              split_ifs <;> omega
            · intro hj
              by_cases hjM : j = M
              · refine ⟨k - 1, by omega, ?_⟩
                dsimp [σ]
                have hne : k - 1 ≠ M := by omega
                simp [hne, hjM]
              · refine ⟨j, by omega, ?_⟩
                dsimp [σ]
                have hne : j ≠ k - 1 := by omega
                simp [hjM, hne]
          have hσ_p : σ p = m := by
            dsimp [σ]
            by_cases hpM : p = M
            · rw [if_pos hpM]
            · have hp_eq : p = m := by omega
              have hp_ne : p ≠ k - 1 := by omega
              rw [if_neg hpM, if_neg hp_ne]
              exact hp_eq
          have hσ_q : σ q = m := by
            dsimp [σ]
            by_cases hqM : q = M
            · rw [if_pos hqM]
            · have hq_eq : q = m := by omega
              have hq_ne : q ≠ k - 1 := by omega
              rw [if_neg hqM, if_neg hq_ne]
              exact hq_eq
          refine ⟨k - 1, σ ∘ a, σ ∘ b, ?_, ?_, ?_, ?_⟩
          · rw [hA', hA_eq, ← Finset.image_image, ha_img, hσ_img]
          · rw [hB', hB_eq, ← Finset.image_image, hb_img, hσ_img]
          · rw [hA', hB', hA_eq, hB_eq, hS']
            omega
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact hσ_p.trans hσ_q.symm
            · exact congrArg σ (hagree y hyS)
      · let b' : ℕ → ℕ := fun i => if i = g x then a (f x) else b i
        have hb'_eq : B.image b' = B.image b := by
          refine Finset.image_congr fun i hi => ?_
          have hne : i ≠ g x := fun h => hgx (h ▸ hi)
          simp [b', hne]
        have hafx : a (f x) ∈ Finset.range k := ha_img ▸ Finset.mem_image_of_mem a hfx
        refine ⟨k, a, b', ?_, ?_, ?_, ?_⟩
        · rw [hA', hA_eq, ha_img]
        · rw [hB', Finset.image_insert, hb'_eq, hb_img]
          have hbx : b' (g x) = a (f x) := by simp [b']
          rw [hbx, Finset.insert_eq_of_mem hafx]
        · rw [hA', hB', hA_eq, Finset.card_insert_of_notMem hgx, hS']
          omega
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · simp [b']
          · have hgy : g y ∈ B := Finset.mem_image_of_mem g hyS
            have hne : g y ≠ g x := fun h => hgx (h ▸ hgy)
            simp [b', hne, hagree y hyS]
    · by_cases hgx : g x ∈ B
      · have hB_eq : insert (g x) B = B := Finset.insert_eq_of_mem hgx
        let a' : ℕ → ℕ := fun i => if i = f x then b (g x) else a i
        have ha'_eq : A.image a' = A.image a := by
          refine Finset.image_congr fun i hi => ?_
          have hne : i ≠ f x := fun h => hfx (h ▸ hi)
          simp [a', hne]
        have hbgx : b (g x) ∈ Finset.range k := hb_img ▸ Finset.mem_image_of_mem b hgx
        refine ⟨k, a', b, ?_, ?_, ?_, ?_⟩
        · rw [hA', Finset.image_insert, ha'_eq, ha_img]
          have hax : a' (f x) = b (g x) := by simp [a']
          rw [hax, Finset.insert_eq_of_mem hbgx]
        · rw [hB', hB_eq, hb_img]
        · rw [hA', hB', Finset.card_insert_of_notMem hfx, hB_eq, hS']
          omega
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · simp [a']
          · have hfy : f y ∈ A := Finset.mem_image_of_mem f hyS
            have hne : f y ≠ f x := fun h => hfx (h ▸ hfy)
            simp [a', hne, hagree y hyS]
      · let a' : ℕ → ℕ := fun i => if i = f x then k else a i
        let b' : ℕ → ℕ := fun i => if i = g x then k else b i
        have ha'_eq : A.image a' = A.image a := by
          refine Finset.image_congr fun i hi => ?_
          have hne : i ≠ f x := fun h => hfx (h ▸ hi)
          simp [a', hne]
        have hb'_eq : B.image b' = B.image b := by
          refine Finset.image_congr fun i hi => ?_
          have hne : i ≠ g x := fun h => hgx (h ▸ hi)
          simp [b', hne]
        refine ⟨k + 1, a', b', ?_, ?_, ?_, ?_⟩
        · rw [hA', Finset.image_insert, ha'_eq, ha_img]
          have hax : a' (f x) = k := by simp [a']
          rw [hax, Finset.range_add_one]
        · rw [hB', Finset.image_insert, hb'_eq, hb_img]
          have hbx : b' (g x) = k := by simp [b']
          rw [hbx, Finset.range_add_one]
        · rw [hA', hB', Finset.card_insert_of_notMem hfx, Finset.card_insert_of_notMem hgx, hS']
          omega
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · simp [a', b']
          · have hfy : f y ∈ A := Finset.mem_image_of_mem f hyS
            have hgy : g y ∈ B := Finset.mem_image_of_mem g hyS
            have hnef : f y ≠ f x := fun h => hfx (h ▸ hfy)
            have hneg : g y ≠ g x := fun h => hgx (h ▸ hgy)
            simp [a', b', hnef, hneg, hagree y hyS]

end Hpn18mBucketForestAux

theorem Conjectures.Goldbach.Hpn18mBucketForest : (by
  classical
  exact
    ∀ (S : Finset ℤ) (f g : ℤ → ℕ),
    let A := S.image f
    let B := S.image g
    let mass := fun (w : ℤ → ℤ) (h : ℤ → ℕ) (i : ℕ) => ∑ x ∈ S.filter (fun x => h x = i), w x
    ∃ (k : ℕ) (a b : ℕ → ℕ), A.image a = Finset.range k ∧ B.image b = Finset.range k ∧
      A.card + B.card ≤ S.card + k ∧ (∀ x ∈ S, a (f x) = b (g x)) ∧
      ∀ (w : ℤ → ℤ) (j : ℕ),
        (∑ i ∈ A.filter (fun i => a i = j), mass w f i) =
        ∑ i ∈ B.filter (fun i => b i = j), mass w g i) := by
  classical
  intro S f g
  dsimp only
  let A := S.image f
  let B := S.image g
  let mass := fun (w : ℤ → ℤ) (h : ℤ → ℕ) (i : ℕ) => ∑ x ∈ S.filter (fun x => h x = i), w x
  change ∃ (k : ℕ) (a b : ℕ → ℕ), A.image a = Finset.range k ∧ B.image b = Finset.range k ∧
    A.card + B.card ≤ S.card + k ∧ (∀ x ∈ S, a (f x) = b (g x)) ∧
    ∀ (w : ℤ → ℤ) (j : ℕ),
      (∑ i ∈ A.filter (fun i => a i = j), mass w f i) =
      ∑ i ∈ B.filter (fun i => b i = j), mass w g i
  obtain ⟨k, a, b, ha_img, hb_img, hcard, hagree⟩ := Hpn18mBucketForestAux.exists_grouping f g S
  refine ⟨k, a, b, ha_img, hb_img, hcard, hagree, ?_⟩
  intro w j
  have hsum_side : ∀ (h : ℤ → ℕ) (c : ℕ → ℕ),
      (∑ i ∈ (S.image h).filter (fun i => c i = j), mass w h i) =
        ∑ x ∈ S, if c (h x) = j then w x else 0 := by
    intro h c
    dsimp [mass]
    simp_rw [Finset.sum_filter]
    have hpush :
        (∑ i ∈ S.image h, if c i = j then ∑ x ∈ S, if h x = i then w x else 0 else 0) =
          ∑ i ∈ S.image h, ∑ x ∈ S, if c i = j then if h x = i then w x else 0 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hpush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmem : h x ∈ S.image h := Finset.mem_image_of_mem h hx
    have hinner :
        (∑ i ∈ S.image h, if c i = j then if h x = i then w x else 0 else 0) =
          ∑ i ∈ S.image h, if h x = i then (if c i = j then w x else 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    rw [hinner]
    simp [hmem]
  change (∑ i ∈ (S.image f).filter (fun i => a i = j), mass w f i) =
    ∑ i ∈ (S.image g).filter (fun i => b i = j), mass w g i
  rw [hsum_side f a, hsum_side g b]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hagree x hx]
