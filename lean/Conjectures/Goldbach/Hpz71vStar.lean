import Mathlib

open Finset

private lemma star_or_triangle (F : Finset (Finset ℕ))
    (h2 : ∀ T ∈ F, T.card = 2)
    (hinter : ∀ T1 ∈ F, ∀ T2 ∈ F, ¬ Disjoint T1 T2) :
    (∃ x : ℕ, ∀ T ∈ F, x ∈ T) ∨
      (∃ U : Finset ℕ, U.card = 3 ∧ F = U.powersetCard 2) := by
  classical
  by_cases hF : F = ∅
  · exact Or.inl ⟨0, by simp [hF]⟩
  · obtain ⟨T0, hT0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    obtain ⟨x0, y0, hxy0, hT0e⟩ := Finset.card_eq_two.mp (h2 T0 hT0)
    by_cases hx : ∀ T ∈ F, x0 ∈ T
    · exact Or.inl ⟨x0, hx⟩
    · push_neg at hx
      obtain ⟨T1, hT1, hx1⟩ := hx
      have hy1 : y0 ∈ T1 := by
        obtain ⟨w, hw0, hw1⟩ := Finset.not_disjoint_iff.mp (hinter T0 hT0 T1 hT1)
        rw [hT0e, Finset.mem_insert, Finset.mem_singleton] at hw0
        rcases hw0 with h | h
        · exact absurd (h ▸ hw1) hx1
        · exact h ▸ hw1
      have hT1card : T1.card = 2 := h2 T1 hT1
      have hT1er : (T1.erase y0).card = 1 := by
        rw [Finset.card_erase_of_mem hy1, hT1card]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hT1er
      have hzmem : z ∈ T1.erase y0 := by rw [hz]; exact Finset.mem_singleton_self z
      have hzT1 : z ∈ T1 := (Finset.mem_erase.mp hzmem).2
      have hzy : z ≠ y0 := (Finset.mem_erase.mp hzmem).1
      have hT1e : T1 = {y0, z} := by
        have h := Finset.insert_erase hy1
        rw [hz] at h
        exact h.symm
      have hzx : z ≠ x0 := fun h => hx1 (h ▸ hzT1)
      by_cases hy : ∀ T ∈ F, y0 ∈ T
      · exact Or.inl ⟨y0, hy⟩
      · push_neg at hy
        obtain ⟨T2, hT2, hy2⟩ := hy
        have hx2 : x0 ∈ T2 := by
          obtain ⟨w, hw0, hw2⟩ := Finset.not_disjoint_iff.mp (hinter T0 hT0 T2 hT2)
          rw [hT0e, Finset.mem_insert, Finset.mem_singleton] at hw0
          rcases hw0 with h | h
          · exact h ▸ hw2
          · exact absurd (h ▸ hw2) hy2
        have hz2 : z ∈ T2 := by
          obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (hinter T1 hT1 T2 hT2)
          rw [hT1e, Finset.mem_insert, Finset.mem_singleton] at hw1
          rcases hw1 with h | h
          · exact absurd (h ▸ hw2) hy2
          · exact h ▸ hw2
        have hxz : x0 ≠ z := fun h => hzx h.symm
        have hyz : y0 ≠ z := fun h => hzy h.symm
        have hT2e : T2 = {x0, z} := by
          have hsub : ({x0, z} : Finset ℕ) ⊆ T2 := by
            intro w hw
            rw [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact hx2
            · exact hz2
          have hle : T2.card ≤ ({x0, z} : Finset ℕ).card := by
            rw [h2 T2 hT2, Finset.card_pair hxz]
          exact (Finset.eq_of_subset_of_card_le hsub hle).symm
        have hUc : ({x0, y0, z} : Finset ℕ).card = 3 := by
          rw [Finset.card_eq_three]
          exact ⟨x0, y0, z, hxy0, hxz, hyz, rfl⟩
        refine Or.inr ⟨({x0, y0, z} : Finset ℕ), hUc, ?_⟩
        ext T
        constructor
        · intro hT
          rw [Finset.mem_powersetCard]
          refine ⟨?_, h2 T hT⟩
          by_contra hnot
          obtain ⟨w, hwT, hwU⟩ := Finset.not_subset.mp hnot
          have hwc : (T.erase w).card = 1 := by
            rw [Finset.card_erase_of_mem hwT, h2 T hT]
          obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp hwc
          have hw'mem : w' ∈ T.erase w := by
            rw [hw']
            exact Finset.mem_singleton_self w'
          have hw'ne : w' ≠ w := (Finset.mem_erase.mp hw'mem).1
          have hw'T : w' ∈ T := (Finset.mem_erase.mp hw'mem).2
          have hTpair : T = {w, w'} := by
            have h := Finset.insert_erase hwT
            rw [hw'] at h
            exact h.symm
          have hkey : ∀ Ti : Finset ℕ, Ti ⊆ ({x0, y0, z} : Finset ℕ) → Ti ∈ F → w' ∈ Ti := by
            intro Ti hTiU hTiF
            obtain ⟨u, huT, hui⟩ := Finset.not_disjoint_iff.mp (hinter T hT Ti hTiF)
            have hune : u ≠ w := fun h => hwU (h ▸ hTiU hui)
            have huw' : u = w' := by
              have hu2 : u ∈ ({w, w'} : Finset ℕ) := hTpair ▸ huT
              rw [Finset.mem_insert, Finset.mem_singleton] at hu2
              rcases hu2 with h | h
              · exact absurd h hune
              · exact h
            exact huw' ▸ hui
          have hsub0 : T0 ⊆ ({x0, y0, z} : Finset ℕ) := by
            rw [hT0e]
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
            tauto
          have hsub1 : T1 ⊆ ({x0, y0, z} : Finset ℕ) := by
            rw [hT1e]
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
            tauto
          have hsub2 : T2 ⊆ ({x0, y0, z} : Finset ℕ) := by
            rw [hT2e]
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
            tauto
          have hm0 : w' ∈ T0 := hkey T0 hsub0 hT0
          have hm1 : w' ∈ T1 := hkey T1 hsub1 hT1
          have hm2 : w' ∈ T2 := hkey T2 hsub2 hT2
          rw [hT0e] at hm0
          rw [hT1e] at hm1
          rw [hT2e] at hm2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
          rcases hm0 with h | h
          · rw [h] at hm1 hm2
            rcases hm1 with h1 | h1
            · exact hxy0 h1
            · exact hxz h1
          · rw [h] at hm1 hm2
            rcases hm2 with h2' | h2'
            · exact hxy0 h2'.symm
            · exact hyz h2'
        · intro hT
          rw [Finset.mem_powersetCard] at hT
          obtain ⟨hTU, hTc⟩ := hT
          have hdiff : (({x0, y0, z} : Finset ℕ) \ T).card = 1 := by
            rw [Finset.card_sdiff_of_subset hTU, hUc, hTc]
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff
          have hcmem : c ∈ ({x0, y0, z} : Finset ℕ) \ T := by
            rw [hc]
            exact Finset.mem_singleton_self c
          have hcU : c ∈ ({x0, y0, z} : Finset ℕ) := (Finset.mem_sdiff.mp hcmem).1
          have hcT : c ∉ T := (Finset.mem_sdiff.mp hcmem).2
          have hTeq : T = ({x0, y0, z} : Finset ℕ).erase c := by
            ext a
            constructor
            · intro haT
              rw [Finset.mem_erase]
              exact ⟨fun h => hcT (h ▸ haT), hTU haT⟩
            · intro ha
              rw [Finset.mem_erase] at ha
              obtain ⟨hac, haU⟩ := ha
              by_contra haT
              have hmem : a ∈ ({x0, y0, z} : Finset ℕ) \ T := Finset.mem_sdiff.mpr ⟨haU, haT⟩
              rw [hc] at hmem
              exact hac (Finset.mem_singleton.mp hmem)
          rw [hTeq]
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hcU
          rcases hcU with h | h | h
          · rw [h, Finset.erase_insert (by simp [hxy0, hxz])]
            rw [← hT1e]
            exact hT1
          · rw [h]
            have herase : ({x0, y0, z} : Finset ℕ).erase y0 = {x0, z} := by
              rw [Finset.erase_insert_of_ne hxy0, Finset.erase_insert (by simp [hyz])]
            rw [herase, ← hT2e]
            exact hT2
          · rw [h]
            have herase : ({x0, y0, z} : Finset ℕ).erase z = {x0, y0} := by
              rw [Finset.erase_insert_of_ne hxz, Finset.erase_insert_of_ne hyz]
              simp
            rw [herase, ← hT0e]
            exact hT0

theorem Conjectures.Goldbach.Hpz71vStar : ((by
  classical
  exact
    ∀ (n : ℕ) (f : Fin n → ℕ) (a : ℕ),
      (∀ i, Nat.Prime (f i) ∧ a ≤ f i) → (∃ i, f i = a) →
      let q := ∏ i, f i
      let S := Finset.univ.image f
      let C := fun k : ℕ => ((S.erase a).powersetCard k).filter (fun T =>
        (∏ x ∈ T, x)^2 ≤ q ∧ q < (a * ∏ x ∈ T, x)^2)
      6 ≤ n →
      (∃ x : ℕ, ∀ T ∈ C 2, x ∈ T) ∨
        (∃ U ⊆ S.erase a, U.card = 3 ∧ C 2 = U.powersetCard 2))) := by
  intro n f a hf hex hq0
  dsimp only
  intro hn
  set q : ℕ := ∏ i, f i with hq
  set S : Finset ℕ := Finset.univ.image f with hS
  set F : Finset (Finset ℕ) :=
    ((S.erase a).powersetCard 2).filter (fun T =>
      (∏ x ∈ T, x)^2 ≤ q ∧ q < (a * ∏ x ∈ T, x)^2) with hF
  have hF2 : ∀ T ∈ F, T ⊆ S.erase a ∧ T.card = 2 := by
    intro T hT
    rw [hF] at hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    exact hT.1
  have hFp : ∀ T ∈ F, (∏ x ∈ T, x)^2 ≤ q ∧ q < (a * ∏ x ∈ T, x)^2 := by
    intro T hT
    rw [hF] at hT
    rw [Finset.mem_filter] at hT
    exact hT.2
  have hnoDisj : ∀ T1 ∈ F, ∀ T2 ∈ F, ¬ Disjoint T1 T2 := by
    intro T1 hT1 T2 hT2 hdisj
    obtain ⟨hT1sub, hT1card⟩ := hF2 T1 hT1
    obtain ⟨hT2sub, hT2card⟩ := hF2 T2 hT2
    obtain ⟨hT1le, hT1lt⟩ := hFp T1 hT1
    obtain ⟨hT2le, hT2lt⟩ := hFp T2 hT2
    obtain ⟨u1, u2, hu12, hT1e⟩ := Finset.card_eq_two.mp hT1card
    obtain ⟨v1, v2, hv12, hT2e⟩ := Finset.card_eq_two.mp hT2card
    have hu1T1 : u1 ∈ T1 := by rw [hT1e]; simp
    have hu2T1 : u2 ∈ T1 := by rw [hT1e]; simp
    have hv1T2 : v1 ∈ T2 := by rw [hT2e]; simp
    have hv2T2 : v2 ∈ T2 := by rw [hT2e]; simp
    obtain ⟨hu1a, hu1S⟩ := Finset.mem_erase.mp (hT1sub hu1T1)
    obtain ⟨hu2a, hu2S⟩ := Finset.mem_erase.mp (hT1sub hu2T1)
    obtain ⟨hv1a, hv1S⟩ := Finset.mem_erase.mp (hT2sub hv1T2)
    obtain ⟨hv2a, hv2S⟩ := Finset.mem_erase.mp (hT2sub hv2T2)
    obtain ⟨i1, -, hi1⟩ := Finset.mem_image.mp hu1S
    obtain ⟨i2, -, hi2⟩ := Finset.mem_image.mp hu2S
    obtain ⟨j1, -, hj1⟩ := Finset.mem_image.mp hv1S
    obtain ⟨j2, -, hj2⟩ := Finset.mem_image.mp hv2S
    obtain ⟨i0, hi0⟩ := hex
    have hdisjL := Finset.disjoint_left.mp hdisj
    have d_u1v1 : u1 ≠ v1 := by
      intro h
      exact hdisjL hu1T1 (h ▸ hv1T2)
    have d_u1v2 : u1 ≠ v2 := by
      intro h
      exact hdisjL hu1T1 (h ▸ hv2T2)
    have d_u2v1 : u2 ≠ v1 := by
      intro h
      exact hdisjL hu2T1 (h ▸ hv1T2)
    have d_u2v2 : u2 ≠ v2 := by
      intro h
      exact hdisjL hu2T1 (h ▸ hv2T2)
    have i0i1 : i0 ≠ i1 := by
      intro h
      exact hu1a (by rw [← hi1, ← hi0, h])
    have i0i2 : i0 ≠ i2 := by
      intro h
      exact hu2a (by rw [← hi2, ← hi0, h])
    have i0j1 : i0 ≠ j1 := by
      intro h
      exact hv1a (by rw [← hj1, ← hi0, h])
    have i0j2 : i0 ≠ j2 := by
      intro h
      exact hv2a (by rw [← hj2, ← hi0, h])
    have i1i2 : i1 ≠ i2 := by
      intro h
      exact hu12 (by rw [← hi1, ← hi2, h])
    have i1j1 : i1 ≠ j1 := by
      intro h
      exact d_u1v1 (by rw [← hi1, ← hj1, h])
    have i1j2 : i1 ≠ j2 := by
      intro h
      exact d_u1v2 (by rw [← hi1, ← hj2, h])
    have i2j1 : i2 ≠ j1 := by
      intro h
      exact d_u2v1 (by rw [← hi2, ← hj1, h])
    have i2j2 : i2 ≠ j2 := by
      intro h
      exact d_u2v2 (by rw [← hi2, ← hj2, h])
    have j1j2 : j1 ≠ j2 := by
      intro h
      exact hv12 (by rw [← hj1, ← hj2, h])
    have hNotMem0 : i0 ∉ ({i1, i2, j1, j2} : Finset (Fin n)) := by
      simp [i0i1, i0i2, i0j1, i0j2]
    have hNotMem1 : i1 ∉ ({i2, j1, j2} : Finset (Fin n)) := by
      simp [i1i2, i1j1, i1j2]
    have hNotMem2 : i2 ∉ ({j1, j2} : Finset (Fin n)) := by
      simp [i2j1, i2j2]
    have hNotMem3 : j1 ∉ ({j2} : Finset (Fin n)) := by
      simp [j1j2]
    have hprod5 : ∏ i ∈ ({i0, i1, i2, j1, j2} : Finset (Fin n)), f i
        = a * u1 * u2 * v1 * v2 := by
      rw [Finset.prod_insert hNotMem0, Finset.prod_insert hNotMem1,
          Finset.prod_insert hNotMem2, Finset.prod_insert hNotMem3,
          Finset.prod_singleton]
      rw [hi0, hi1, hi2, hj1, hj2]
      ring
    have hA5card : ({i0, i1, i2, j1, j2} : Finset (Fin n)).card = 5 := by
      rw [Finset.card_insert_of_notMem hNotMem0, Finset.card_insert_of_notMem hNotMem1,
          Finset.card_insert_of_notMem hNotMem2, Finset.card_insert_of_notMem hNotMem3,
          Finset.card_singleton]
    have hcomplCard : ({i0, i1, i2, j1, j2} : Finset (Fin n))ᶜ.card = n - 5 := by
      rw [Finset.card_compl, Fintype.card_fin, hA5card]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by omega : 0 < ({i0, i1, i2, j1, j2} : Finset (Fin n))ᶜ.card)
    have hfj : a ≤ f j := (hf j).2
    have hprodcompl : a ≤ ∏ i ∈ ({i0, i1, i2, j1, j2} : Finset (Fin n))ᶜ, f i := by
      have hsubj : ({j} : Finset (Fin n)) ⊆ ({i0, i1, i2, j1, j2} : Finset (Fin n))ᶜ := by
        intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact hj
      have hle : ∏ i ∈ ({j} : Finset (Fin n)), f i
          ≤ ∏ i ∈ ({i0, i1, i2, j1, j2} : Finset (Fin n))ᶜ, f i :=
        Finset.prod_le_prod_of_subset_of_one_le hsubj (fun i _ _ => (hf i).1.one_le)
      rw [Finset.prod_singleton] at hle
      exact le_trans hfj hle
    have hcount : a ^ 2 * ((∏ x ∈ T1, x) * (∏ x ∈ T2, x)) ≤ q := by
      have hx : (∏ x ∈ T1, x) = u1 * u2 := by rw [hT1e, Finset.prod_pair hu12]
      have hy : (∏ x ∈ T2, x) = v1 * v2 := by rw [hT2e, Finset.prod_pair hv12]
      rw [hx, hy]
      calc a ^ 2 * ((u1 * u2) * (v1 * v2))
          = (a * u1 * u2 * v1 * v2) * a := by ring
        _ ≤ (a * u1 * u2 * v1 * v2) *
              (∏ i ∈ ({i0, i1, i2, j1, j2} : Finset (Fin n))ᶜ, f i) :=
            Nat.mul_le_mul_left _ hprodcompl
        _ = (∏ i ∈ ({i0, i1, i2, j1, j2} : Finset (Fin n)), f i) *
              (∏ i ∈ ({i0, i1, i2, j1, j2} : Finset (Fin n))ᶜ, f i) := by
            rw [hprod5]
        _ = q := by rw [Finset.prod_mul_prod_compl, ← hq]
    have hllt : q < a ^ 2 * ((∏ x ∈ T1, x) * (∏ x ∈ T2, x)) := by
      by_contra hcon
      push_neg at hcon
      have hle2 : (a ^ 2 * ((∏ x ∈ T1, x) * (∏ x ∈ T2, x))) ^ 2 ≤ q ^ 2 :=
        pow_le_pow_left₀ (Nat.zero_le _) hcon 2
      have hlt2 : q ^ 2 < (a ^ 2 * ((∏ x ∈ T1, x) * (∏ x ∈ T2, x))) ^ 2 := by
        have h3 : q * q < (a * ∏ x ∈ T1, x) ^ 2 * (a * ∏ x ∈ T2, x) ^ 2 :=
          Nat.mul_lt_mul_of_lt_of_lt hT1lt hT2lt
        have heq : (a * ∏ x ∈ T1, x) ^ 2 * (a * ∏ x ∈ T2, x) ^ 2
            = (a ^ 2 * ((∏ x ∈ T1, x) * (∏ x ∈ T2, x))) ^ 2 := by ring
        rw [heq] at h3
        simpa [pow_two] using h3
      omega
    omega
  have hclass := star_or_triangle F (fun T hT => (hF2 T hT).2) hnoDisj
  rcases hclass with ⟨x, hx⟩ | ⟨U, hUcard, hFeq⟩
  · exact Or.inl ⟨x, hx⟩
  · refine Or.inr ⟨U, ?_, hUcard, hFeq⟩
    intro u hu
    have hc : (U.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem hu, hUcard]
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase u).card)
    obtain ⟨hvu, hvU⟩ := Finset.mem_erase.mp hv
    have hsubUV : ({u, v} : Finset ℕ) ⊆ U := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hu
      · exact hvU
    have hmemF : ({u, v} : Finset ℕ) ∈ F := by
      rw [hFeq]
      exact Finset.mem_powersetCard.mpr ⟨hsubUV, Finset.card_pair (Ne.symm hvu)⟩
    exact (hF2 _ hmemF).1 (by simp)
