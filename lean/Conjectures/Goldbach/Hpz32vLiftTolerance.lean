import Mathlib


theorem Conjectures.Goldbach.Hpz32vLiftTolerance : (by
  classical
  exact
    ∀ (Q Z M : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℕ) (k b : ℕ),
      let P := (Q.powersetCard k).filter (fun Y => Y.image f = Z)
      P.Nonempty →
      ((∀ Y ∈ P, ∀ D ⊆ Y, D.card ≤ b → ∀ t ∈ M, ((Y \ D) ∩ A t).Nonempty) ↔
        ∀ t ∈ M, b < (Z.filter (fun r => (Q.filter (fun q => f q = r)) ⊆ A t)).card ∨
          (Q.filter (fun q => f q ∈ Z ∧ q ∉ A t)).card + b < k)) := by
  classical
  intro Q Z M A f k b P hP
  let forced (t : ℕ) := Z.filter (fun r => (Q.filter (fun q => f q = r)) ⊆ A t)
  let out (t : ℕ) := Q.filter (fun q => f q ∈ Z ∧ q ∉ A t)
  have hrob :
      (∀ Y ∈ P, ∀ D ⊆ Y, D.card ≤ b → ∀ t ∈ M, ((Y \ D) ∩ A t).Nonempty) ↔
      (∀ Y ∈ P, ∀ t ∈ M, b < (Y ∩ A t).card) := by
    constructor
    · intro h Y hY t ht
      by_contra! hn
      obtain ⟨p, hp⟩ := h Y hY (Y ∩ A t) Finset.inter_subset_left hn t ht
      obtain ⟨hpY, hpA⟩ := Finset.mem_inter.mp hp
      exact (Finset.mem_sdiff.mp hpY).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hpY).1, hpA⟩)
    · intro h Y hY D hD hDb t ht
      by_contra hn
      have hsub : Y ∩ A t ⊆ D := by
        intro p hp
        by_contra hpD
        obtain ⟨hpY, hpA⟩ := Finset.mem_inter.mp hp
        exact hn ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpY, hpD⟩, hpA⟩⟩
      exact (Nat.not_le_of_lt (h Y hY t ht)) ((Finset.card_le_card hsub).trans hDb)
  rw [hrob]
  change (∀ Y ∈ P, ∀ t ∈ M, b < (Y ∩ A t).card) ↔
    ∀ t ∈ M, b < (forced t).card ∨ (out t).card + b < k
  have props (Y : Finset ℕ) (hY : Y ∈ P) : Y ⊆ Q ∧ Y.card = k ∧ Y.image f = Z := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hY
    exact ⟨(Finset.mem_powersetCard.mp h₁).1, (Finset.mem_powersetCard.mp h₁).2, h₂⟩
  have hOut (t : ℕ) (Y : Finset ℕ) (hY : Y ∈ P) : Y \ A t ⊆ out t := by
    intro q hq
    obtain ⟨hYQ, _, hYZ⟩ := props Y hY
    obtain ⟨hqY, hqA⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_filter.mpr ⟨hYQ hqY, hYZ ▸ Finset.mem_image_of_mem f hqY, hqA⟩
  have hFor (t : ℕ) (Y : Finset ℕ) (hY : Y ∈ P) : forced t ⊆ (Y ∩ A t).image f := by
    intro z hz
    obtain ⟨hYQ, _, hYZ⟩ := props Y hY
    obtain ⟨hzZ, hzA⟩ := Finset.mem_filter.mp hz
    obtain ⟨q,hqY,hqz⟩ := Finset.mem_image.mp (show z ∈ Y.image f from hYZ.symm ▸ hzZ)
    exact Finset.mem_image.mpr ⟨q, Finset.mem_inter.mpr
      ⟨hqY, hzA (Finset.mem_filter.mpr ⟨hYQ hqY,hqz⟩)⟩, hqz⟩
  constructor
  · intro h t ht
    by_contra! hn
    obtain ⟨Y,hY,hmin⟩ := P.exists_min_image (fun Y => (Y ∩ A t).card) hP
    obtain ⟨hYQ, hYc, hYZ⟩ := props Y hY
    let J := Y ∩ A t
    have hjbig : b < J.card := h Y hY t ht
    have hnew : ∃ q ∈ out t, q ∉ Y := by
      by_contra! h
      have hsub : out t ⊆ Y \ A t := fun q hq =>
        Finset.mem_sdiff.mpr ⟨h q hq, (Finset.mem_filter.mp hq).2.2⟩
      have hcc := Finset.card_le_card hsub
      have hs : (Y \ A t).card + J.card = Y.card := Finset.card_sdiff_add_card_inter Y (A t)
      omega
    obtain ⟨q₀,hq₀,hq₀Y⟩ := hnew
    have hreplace (p : ℕ) (hp : p ∈ J) (q : ℕ) (hq : q ∈ out t) (hqY : q ∉ Y)
        (hw : f p = f q ∨ ∃ a ∈ Y, a ≠ p ∧ f a = f p) : False := by
      obtain ⟨hpY,hpA⟩ := Finset.mem_inter.mp hp
      obtain ⟨hqQ,hqZ,hqA⟩ := Finset.mem_filter.mp hq
      let W := insert q (Y.erase p)
      have hWQ : W ⊆ Q := Finset.insert_subset hqQ ((Finset.erase_subset _ _).trans hYQ)
      have hWc : W.card = k := by
        have hqn : q ∉ Y.erase p := fun h => hqY (Finset.mem_erase.mp h).2
        rw [show W.card = (Y.erase p).card + 1 from Finset.card_insert_of_notMem hqn,
          Finset.card_erase_add_one hpY, hYc]
      have hWZ : W.image f = Z := by
        ext s
        constructor
        · intro hs
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hqZ
          · exact hYZ ▸ Finset.mem_image_of_mem f (Finset.mem_erase.mp ha).2
        · intro hs
          obtain ⟨a, ha, has⟩ := Finset.mem_image.mp (show s ∈ Y.image f from hYZ.symm ▸ hs)
          by_cases he : a = p
          · subst a
            rcases hw with heq | ⟨a, ha, hne, heq⟩
            · exact Finset.mem_image.mpr ⟨q, Finset.mem_insert_self _ _, heq.symm.trans has⟩
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hne, ha⟩), heq.trans has⟩
          · exact Finset.mem_image.mpr ⟨a, Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨he, ha⟩), has⟩
      have hWP : W ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hWQ,hWc⟩,hWZ⟩
      have hinter : W ∩ A t = J.erase p := by
        ext a
        simp only [W, J, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨he | ⟨hn, haY⟩, haA⟩
          · exact (hqA (he ▸ haA)).elim
          · exact ⟨hn,haY,haA⟩
        · rintro ⟨hn,haY,haA⟩
          exact ⟨Or.inr ⟨hn,haY⟩,haA⟩
      have hbad := hmin W hWP
      change J.card ≤ (W ∩ A t).card at hbad
      rw [hinter] at hbad
      exact (Finset.card_erase_lt_of_mem hp).not_ge hbad
    have hJFor : J.image f ⊆ forced t := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      by_contra hnot
      have hpY := (Finset.mem_inter.mp hp).1
      have hpZ : f p ∈ Z := hYZ ▸ Finset.mem_image_of_mem f hpY
      have hnsub : ¬ (Q.filter (fun q => f q = f p)) ⊆ A t :=
        fun h => hnot (Finset.mem_filter.mpr ⟨hpZ,h⟩)
      obtain ⟨q,hq,hqA⟩ := Finset.not_subset.mp hnsub
      obtain ⟨hqQ,hqf⟩ := Finset.mem_filter.mp hq
      have hqOut : q ∈ out t := Finset.mem_filter.mpr ⟨hqQ, hqf.symm ▸ hpZ,hqA⟩
      by_cases hqY : q ∈ Y
      · have hqp : q ≠ p := fun he => hqA (he.symm ▸ (Finset.mem_inter.mp hp).2)
        exact hreplace p hp q₀ hq₀ hq₀Y (Or.inr ⟨q,hqY,hqp,hqf⟩)
      · exact hreplace p hp q hqOut hqY (Or.inl hqf.symm)
    have hInj : Set.InjOn f (J : Set ℕ) := by
      intro p hp q hq he
      by_contra hne
      exact hreplace p hp q₀ hq₀ hq₀Y
        (Or.inr ⟨q,(Finset.mem_inter.mp hq).1,(fun h => hne h.symm),he.symm⟩)
    have hle := Finset.card_le_card hJFor
    rw [Finset.card_image_of_injOn hInj] at hle
    omega
  · intro h Y hY t ht
    rcases h t ht with hl | hr
    · exact hl.trans_le ((Finset.card_le_card (hFor t Y hY)).trans Finset.card_image_le)
    · have hle := Finset.card_le_card (hOut t Y hY)
      have hs := Finset.card_sdiff_add_card_inter Y (A t)
      have hYc := (props Y hY).2.1
      omega

