import Mathlib

theorem Conjectures.Goldbach.Hps18vMaskWitness : (by
  classical
  exact
    ∀ (I : Finset ℕ) (B : ℕ → Finset ℕ) (c : ℕ → ℕ) (q : ℕ),
      let ok := fun P : Finset ℕ => P ⊆ I ∧
        ∀ i ∈ I, ∀ U : Finset ℕ, U.card ≤ q → Disjoint (B i) U →
          ∃ j ∈ P, c j ≤ c i ∧ Disjoint (B j) U
      ∃ P : Finset ℕ, ok P ∧ (∀ T, ok T → P.card ≤ T.card) ∧
        ∃ (f : Fin P.card → ℕ) (U : Fin P.card → Finset ℕ),
          Function.Injective f ∧ Finset.univ.image f = P ∧ Monotone (fun i => c (f i)) ∧
          ∀ i, (U i).card ≤ q ∧ Disjoint (B (f i)) (U i) ∧
            ∀ j, j ≠ i → c (f j) ≤ c (f i) → ¬ Disjoint (B (f j)) (U i)) := by
  classical
  intro I B c q ok
  let valid : Finset (Finset ℕ) := I.powerset.filter ok
  have hI_ok : ok I := ⟨Finset.Subset.refl I, fun i hi U _ hdisj => ⟨i, hi, le_rfl, hdisj⟩⟩
  have hI_valid : I ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl I), hI_ok⟩
  obtain ⟨P, hP_mem, hP_min⟩ := Finset.exists_min_image valid Finset.card ⟨I, hI_valid⟩
  have hP_ok : ok P := (Finset.mem_filter.mp hP_mem).2
  have hP_card_min : ∀ T, ok T → P.card ≤ T.card := by
    intro T hT
    exact hP_min T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT.1, hT⟩)
  let L : List ℕ := P.toList.mergeSort (fun x y => decide (c x ≤ c y))
  have hL_perm : L.Perm P.toList := List.mergeSort_perm P.toList _
  have hL_len : L.length = P.card := hL_perm.length_eq.trans P.length_toList
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr P.nodup_toList
  have hL_sorted : L.Pairwise (fun x y => c x ≤ c y) := by
    have hpw := List.pairwise_mergeSort (le := fun x y => decide (c x ≤ c y))
      (fun a b d hab hbd => by
        simp only [decide_eq_true_eq] at hab hbd ⊢
        exact le_trans hab hbd)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (c a) (c b))
      P.toList
    exact hpw.imp (fun {a b} h => of_decide_eq_true h)
  let f : Fin P.card → ℕ := fun i => L[i.1]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hidx : i.1 = j.1 := (List.Nodup.getElem_inj_iff hL_nodup).mp hij
    exact Fin.ext hidx
  have hf_mem : ∀ i : Fin P.card, f i ∈ P := by
    intro i
    have hmemL : f i ∈ L := List.getElem_mem _
    exact Finset.mem_toList.mp (hL_perm.subset hmemL)
  have hf_img : Finset.univ.image f = P := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact hf_mem i
    · intro hx
      have hxL : x ∈ L := hL_perm.symm.subset (Finset.mem_toList.mpr hx)
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxL
      refine ⟨⟨k, by omega⟩, hkx⟩
  have hf_mono : Monotone (fun i => c (f i)) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hL_sorted i.1 j.1 (by omega) (by omega) hlt
  have hwitness : ∀ i : Fin P.card, ∃ U : Finset ℕ,
      U.card ≤ q ∧ Disjoint (B (f i)) U ∧
      ∀ j : Fin P.card, j ≠ i → c (f j) ≤ c (f i) → ¬ Disjoint (B (f j)) U := by
    intro i
    have hnot_ok : ¬ ok (P.erase (f i)) := by
      intro hok
      have hle := hP_card_min (P.erase (f i)) hok
      have hlt := Finset.card_erase_lt_of_mem (hf_mem i)
      omega
    have hsub : P.erase (f i) ⊆ I := (Finset.erase_subset (f i) P).trans hP_ok.1
    have hnot_all : ¬ ∀ x ∈ I, ∀ U : Finset ℕ, U.card ≤ q → Disjoint (B x) U →
        ∃ j ∈ P.erase (f i), c j ≤ c x ∧ Disjoint (B j) U := by
      intro hall
      exact hnot_ok ⟨hsub, hall⟩
    push Not at hnot_all
    obtain ⟨x, hxI, U, hUq, hBxU, hno⟩ := hnot_all
    obtain ⟨w, hwP, hcw, hBwU⟩ := hP_ok.2 x hxI U hUq hBxU
    have hw_eq : w = f i := by
      by_contra hne
      exact hno w (Finset.mem_erase.mpr ⟨hne, hwP⟩) hcw hBwU
    subst hw_eq
    refine ⟨U, hUq, hBwU, ?_⟩
    intro j hji hcj
    have hfj_ne : f j ≠ f i := fun h => hji (hf_inj h)
    exact hno (f j) (Finset.mem_erase.mpr ⟨hfj_ne, hf_mem j⟩) (le_trans hcj hcw)
  let U : Fin P.card → Finset ℕ := fun i => Classical.choose (hwitness i)
  refine ⟨P, hP_ok, hP_card_min, f, U, hf_inj, hf_img, hf_mono, ?_⟩
  intro i
  exact Classical.choose_spec (hwitness i)
