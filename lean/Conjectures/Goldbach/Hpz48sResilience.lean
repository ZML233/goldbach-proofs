import Mathlib

open Finset

private theorem runningTracks : (by
  classical
  exact
    ∀ (r : ℕ) (p : ℕ → Fin r → ℕ),
      (∀ i, StrictMono (p i)) →
      ∃ q : ℕ → Fin r → ℕ, (∀ i, StrictMono (q i)) ∧
        (∀ j, Monotone (fun i => q i j)) ∧
        ∀ i j, (∀ h ≤ i, p h j ≤ q i j) ∧
          ∃ h ≤ i, p h j = q i j ∧
            (q i j ∉ Set.range (p i) →
              (Finset.univ.filter (fun k => p h k < q i j)).card <
              (Finset.univ.filter (fun k => p i k < q i j)).card)) := by
  classical
  intro r p hp
  have mx (i : ℕ) (j : Fin r) : ∃ h, h ≤ i ∧ ∀ k ≤ i, p k j ≤ p h j := by
    obtain ⟨h,hm,hh⟩ := exists_max_image (range (i+1)) (fun k => p k j)
      ⟨i,mem_range.mpr (by omega)⟩
    exact ⟨h,Nat.le_of_lt_succ (mem_range.mp hm),fun k hk => hh k (mem_range.mpr (by omega))⟩
  choose a ha hm using mx
  let q := fun i j => p (a i j) j
  refine ⟨q,?_,?_,?_⟩
  · intro i j k hjk
    exact ((hp (a i j)) hjk).trans_le (hm i k (a i j) (ha i j))
  · intro j i k hik
    exact hm k j (a i j) ((ha i j).trans hik)
  · intro i j
    refine ⟨hm i j,a i j,ha i j,rfl,?_⟩
    intro hn
    have hj : p i j < q i j := lt_of_le_of_ne (hm i j i le_rfl)
      (fun he => hn ⟨j,he⟩)
    apply card_lt_card
    constructor
    · intro k hk
      have hkj : k < j := (hp (a i j)).lt_iff_lt.mp (mem_filter.mp hk).2
      exact mem_filter.mpr ⟨mem_univ _,((hp i) hkj).trans hj⟩
    · intro h
      have he := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,hj⟩))).2
      exact (lt_irrefl (q i j)) he

theorem Conjectures.Goldbach.Hpz48sResilience : (by
  classical
  exact
    ∀ (S : Finset ℕ) (r e : ℕ) (f : ℕ → ℕ → ℤ) (b : ℕ → ℤ),
      (∀ i, r ≤ (S.filter (fun x => f i x ≤ b i)).card) →
      (∀ h i, h ≤ i → ∀ x ∈ S, ∀ y ∈ S, x < y →
        f h x - f h y ≤ f i x - f i y + e) →
      ∃ q : ℕ → Fin r → ℕ, (∀ i, StrictMono (q i)) ∧
        (∀ j, Monotone (fun i => q i j)) ∧
        ∀ i j, q i j ∈ S ∧ f i (q i j) ≤ b i + e) := by
  classical
  intro S r e f b hcnt hdiff
  have hr := (hcnt 0).trans (card_le_card (filter_subset _ _))
  have best (i : ℕ) : ∃ A : Finset ℕ, A ⊆ S ∧ A.card = r ∧
      ∀ x ∈ A, ∀ y ∈ S, y ∉ A → f i x ≤ f i y := by
    obtain ⟨A,hA,hm⟩ := exists_min_image (S.powersetCard r) (fun A => ∑ x ∈ A, f i x)
      (powersetCard_nonempty.mpr hr)
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hA
    refine ⟨A,hs,he,?_⟩
    intro x hx y hy hn
    have hne : y ∉ A.erase x := fun h => hn (mem_erase.mp h).2
    have hpos := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
    have hi : insert y (A.erase x) ∈ S.powersetCard r := by
      refine mem_powersetCard.mpr ⟨insert_subset hy ((erase_subset _ _).trans hs),?_⟩
      rw [card_insert_of_notMem hne,card_erase_of_mem hx]
      omega
    have h := hm _ hi
    rw [sum_insert hne] at h
    have heq := add_sum_erase A (f i) hx
    omega
  choose A hs hc hm using best
  have good (i) (x) (hx : x ∈ A i) : f i x ≤ b i := by
    by_contra! hn
    have hsub : S.filter (fun z => f i z ≤ b i) ⊆ (A i).erase x := by
      intro y hy
      obtain ⟨hy,hv⟩ := mem_filter.mp hy
      refine mem_erase.mpr ⟨?_,?_⟩
      · intro he
        subst y
        omega
      · by_contra hh
        have := hm i x hx y hy hh
        omega
    have h := (hcnt i).trans (card_le_card hsub)
    have he := card_erase_lt_of_mem hx
    rw [hc i] at he
    omega
  let p := fun i => ((A i).orderEmbOfFin (hc i) : Fin r → ℕ)
  have hp (i) : StrictMono (p i) := ((A i).orderEmbOfFin (hc i)).strictMono
  have mem (i) (x) : x ∈ Set.range (p i) ↔ x ∈ A i := by
    unfold p
    rw [range_orderEmbOfFin]
    rfl
  have hpa (i) (j) : p i j ∈ A i := (mem i _).mp ⟨j,rfl⟩
  obtain ⟨q,hq,hmono,hw⟩ := runningTracks r p hp
  refine ⟨q,hq,hmono,?_⟩
  intro i j
  obtain ⟨_,h,hhi,heq,hh⟩ := hw i j
  have hx : q i j ∈ A h := heq ▸ hpa h j
  refine ⟨hs h hx,?_⟩
  by_cases hcur : q i j ∈ A i
  · have := good i _ hcur
    omega
  have hlt := hh (fun he => hcur ((mem i _).mp he))
  have ex : ∃ y ∈ A i, y < q i j ∧ y ∉ A h := by
    by_contra! hn
    let U := univ.filter (fun k => p i k < q i j)
    let V := univ.filter (fun k => p h k < q i j)
    have sub : U.image (p i) ⊆ V.image (p h) := by
      intro y hy
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
      have lt := (mem_filter.mp hk).2
      obtain ⟨l,hl⟩ := (mem h _).mpr (hn _ (hpa i k) lt)
      exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,by rwa [hl]⟩,hl⟩
    have hle := card_le_card sub
    rw [card_image_of_injective _ (hp i).injective,
      card_image_of_injective _ (hp h).injective] at hle
    exact not_lt_of_ge hle hlt
  obtain ⟨y,hy,hlt,hn⟩ := ex
  have h1 := hm h _ hx y (hs i hy) hn
  have h2 := hdiff h i hhi y (hs i hy) _ (hs h hx) hlt
  have h3 := good i y hy
  omega
