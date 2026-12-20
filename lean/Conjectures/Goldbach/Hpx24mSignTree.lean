import Mathlib

theorem Conjectures.Goldbach.Hpx24mSignTree : (by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      let q := fun (x : Fin n → ℚ) => ∑ i, ∑ j, x i * H i j * x j
      let h := fun (s : Fin n → Bool) (i j : Fin n) => if s i = s j then H i j else -H i j
      let conn := fun (s : Fin n → Bool) =>
        ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
        ∃ i ∈ U, ∃ j ∉ U, h s i j < 0
      ∀ r : Fin n,
      let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ H e.1 e.2 ≠ 0)
      let spans := fun F : Finset (Fin n × Fin n) =>
        ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
        ∃ e ∈ F, ¬ (e.1 ∈ U ↔ e.2 ∈ U)
      ((Finset.univ : Finset (Fin n → Bool)).filter (fun s => s r = false ∧ conn s)).card ≤
        (E.powerset.filter (fun F => spans F ∧ ∀ e ∈ F, ¬ spans (F.erase e))).card) := by
  classical
  intro n H hHsym _q h conn r E spans
  have hsym : ∀ (s : Fin n → Bool) (i j : Fin n), h s i j = h s j i := by
    intro s i j
    dsimp only [h]
    rw [hHsym i j]
    cases s i <;> cases s j <;> simp
  have hne0 : ∀ (s : Fin n → Bool) (i j : Fin n), h s i j < 0 → H i j ≠ 0 := by
    intro s i j hlt h0
    dsimp only [h] at hlt
    rw [h0] at hlt
    split_ifs at hlt <;> linarith
  have hex : ∀ s : Fin n → Bool, conn s →
      ∃ F : Finset (Fin n × Fin n),
        F ⊆ E ∧ (∀ e ∈ F, h s e.1 e.2 < 0) ∧ spans F ∧ ∀ e ∈ F, ¬ spans (F.erase e) := by
    intro s hs
    let N : Finset (Fin n × Fin n) := E.filter (fun e => h s e.1 e.2 < 0)
    have hNspans : spans N := by
      intro U hUne hUnuniv
      rcases hs U hUne hUnuniv with ⟨i, hiU, j, hjU, hlt⟩
      have hij : i ≠ j := fun hc => hjU (hc ▸ hiU)
      rcases lt_or_gt_of_ne hij with hltij | hltji
      · refine ⟨(i, j), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨?_, hlt⟩
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hltij, hne0 s i j hlt⟩
        · intro heq
          exact hjU (heq.mp hiU)
      · have hlt' : h s j i < 0 := by rw [hsym s j i]; exact hlt
        refine ⟨(j, i), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨?_, hlt'⟩
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hltji, hne0 s j i hlt'⟩
        · intro heq
          exact hjU (heq.mpr hiU)
    let C : Finset (Finset (Fin n × Fin n)) := N.powerset.filter (fun F => spans F)
    have hCne : C.Nonempty := ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl N), hNspans⟩⟩
    rcases Finset.exists_min_image C Finset.card hCne with ⟨F, hFC, hFmin⟩
    have hFN : F ⊆ N := Finset.mem_powerset.mp (Finset.mem_filter.mp hFC).1
    have hFspans : spans F := (Finset.mem_filter.mp hFC).2
    refine ⟨F, fun e he => (Finset.mem_filter.mp (hFN he)).1,
      fun e he => (Finset.mem_filter.mp (hFN he)).2, hFspans, ?_⟩
    intro e heF hsp
    have hFeC : F.erase e ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset e F) hFN), hsp⟩
    have hle : F.card ≤ (F.erase e).card := hFmin (F.erase e) hFeC
    have hlt : (F.erase e).card < F.card := Finset.card_erase_lt_of_mem heF
    omega
  let Φ : (Fin n → Bool) → Finset (Fin n × Fin n) :=
    fun s => if hs : conn s then Classical.choose (hex s hs) else ∅
  apply Finset.card_le_card_of_injOn Φ
  · intro s hs
    have hs' := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
    have hcs : conn s := hs'.2.2
    have hspec := Classical.choose_spec (hex s hcs)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    dsimp only [Φ]
    rw [dif_pos hcs]
    exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hs₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)
    have hs₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)
    have hr₁ : s₁ r = false := hs₁'.2.1
    have hr₂ : s₂ r = false := hs₂'.2.1
    have hc₁ : conn s₁ := hs₁'.2.2
    have hc₂ : conn s₂ := hs₂'.2.2
    have hspec₁ := Classical.choose_spec (hex s₁ hc₁)
    have hspec₂ := Classical.choose_spec (hex s₂ hc₂)
    dsimp only [Φ] at heq
    rw [dif_pos hc₁, dif_pos hc₂] at heq
    by_contra hne
    let U : Finset (Fin n) := Finset.univ.filter (fun i => s₁ i = s₂ i)
    have hUne : U.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr₁.trans hr₂.symm⟩⟩
    have hUnuniv : U ≠ Finset.univ := by
      intro huniv
      apply hne
      funext i
      have hiU : i ∈ U := by rw [huniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hiU).2
    rcases hspec₁.2.2.1 U hUne hUnuniv with ⟨e, heF, hcross⟩
    have hcross' : ¬ (s₁ e.1 = s₂ e.1 ↔ s₁ e.2 = s₂ e.2) := by
      simpa only [U, Finset.mem_filter, Finset.mem_univ, true_and] using hcross
    have hlt₁ : h s₁ e.1 e.2 < 0 := hspec₁.2.1 e heF
    have hlt₂ : h s₂ e.1 e.2 < 0 := hspec₂.2.1 e (heq ▸ heF)
    have hbool : ∀ a b c d : Bool, ¬ (a = c ↔ b = d) → ((a = b) ↔ ¬ (c = d)) := by decide
    have hne_eq : (s₁ e.1 = s₁ e.2) ↔ ¬ (s₂ e.1 = s₂ e.2) :=
      hbool (s₁ e.1) (s₁ e.2) (s₂ e.1) (s₂ e.2) hcross'
    have hsum0 : h s₁ e.1 e.2 + h s₂ e.1 e.2 = 0 := by
      dsimp only [h]
      by_cases h12 : s₁ e.1 = s₁ e.2
      · have h22 : s₂ e.1 ≠ s₂ e.2 := hne_eq.mp h12
        simp only [h12, h22, ↓reduceIte]
        ring
      · have h22 : s₂ e.1 = s₂ e.2 := by
          by_contra hc
          exact h12 (hne_eq.mpr hc)
        simp only [h12, h22, ↓reduceIte]
        ring
    linarith
