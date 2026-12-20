import Mathlib

theorem Conjectures.Goldbach.Hpz31vSwapCore : (by
  classical
  exact
    ∀ (A B P : Finset ℕ),
      let sums := fun U V : Finset ℕ => (U ×ˢ V).image (fun z => z.1 + z.2)
      ∀ (M Q : Finset ℕ) (k : ℕ),
      let H := fun q : ℕ => ((P.powersetCard k) ×ˢ M).filter
        (fun z => z.2 ∈ sums (A ∪ z.1) (insert q B))
      ∃ (R : Finset ℕ) (f : ℕ → ℕ), R ⊆ Q ∧ Q.image f ⊆ R ∧
        (∀ q ∈ Q, H q ⊆ H (f q)) ∧ (∀ r ∈ R, f r = r) ∧
        ∀ r ∈ R, ∀ s ∈ R, H r ⊆ H s → r = s) := by
  classical
  intro A B P sums M Q k H
  let R : Finset ℕ := Q.filter (fun r =>
    (∀ s ∈ Q, H r ⊆ H s → H s = H r) ∧ (∀ s ∈ Q, H s = H r → r ≤ s))
  have hex_dom : ∀ q ∈ Q, ∃ r ∈ R, H q ⊆ H r := by
    intro q hqQ
    let U : Finset ℕ := Q.filter (fun s => H q ⊆ H s)
    have hqU : q ∈ U := Finset.mem_filter.mpr ⟨hqQ, Finset.Subset.rfl⟩
    obtain ⟨m, hmU, hmMax⟩ := Finset.exists_max_image U (fun s => (H s).card) ⟨q, hqU⟩
    have hmQ : m ∈ Q := (Finset.mem_filter.mp hmU).1
    have hqm : H q ⊆ H m := (Finset.mem_filter.mp hmU).2
    have hmTop : ∀ s ∈ Q, H m ⊆ H s → H s = H m := by
      intro s hsQ hms
      have hsU : s ∈ U := Finset.mem_filter.mpr ⟨hsQ, Finset.Subset.trans hqm hms⟩
      exact (Finset.eq_of_subset_of_card_le hms (hmMax s hsU)).symm
    let C : Finset ℕ := Q.filter (fun s => H s = H m)
    have hmC : m ∈ C := Finset.mem_filter.mpr ⟨hmQ, rfl⟩
    obtain ⟨r, hrC, hrMin⟩ := Finset.exists_min_image C id ⟨m, hmC⟩
    have hrQ : r ∈ Q := (Finset.mem_filter.mp hrC).1
    have hrm : H r = H m := (Finset.mem_filter.mp hrC).2
    have hrR : r ∈ R := by
      refine Finset.mem_filter.mpr ⟨hrQ, ?_, ?_⟩
      · intro s hsQ hrs
        rw [hrm] at hrs ⊢
        exact hmTop s hsQ hrs
      · intro s hsQ hsr
        have hsC : s ∈ C := Finset.mem_filter.mpr ⟨hsQ, hsr.trans hrm⟩
        exact hrMin s hsC
    refine ⟨r, hrR, ?_⟩
    rw [hrm]
    exact hqm
  let f : ℕ → ℕ := fun q =>
    if h1 : q ∈ R then q
    else if h2 : ∃ r ∈ R, H q ⊆ H r then Classical.choose h2
    else q
  have hf_prop : ∀ q ∈ Q, f q ∈ R ∧ H q ⊆ H (f q) := by
    intro q hqQ
    by_cases h1 : q ∈ R
    · simp only [f, dif_pos h1]
      exact ⟨h1, Finset.Subset.rfl⟩
    · have h2 : ∃ r ∈ R, H q ⊆ H r := hex_dom q hqQ
      simp only [f, dif_neg h1, dif_pos h2]
      exact Classical.choose_spec h2
  refine ⟨R, f, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hr
    exact (hf_prop q hqQ).1
  · intro q hqQ
    exact (hf_prop q hqQ).2
  · intro r hrR
    simp only [f, dif_pos hrR]
  · intro r hrR s hsR hrs
    have hr := Finset.mem_filter.mp hrR
    have hs := Finset.mem_filter.mp hsR
    have hsr : H s = H r := hr.2.1 s hs.1 hrs
    have hle1 : r ≤ s := hr.2.2 s hs.1 hsr
    have hle2 : s ≤ r := hs.2.2 r hr.1 hsr.symm
    omega
