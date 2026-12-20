import Mathlib

open Finset


/-- The layer of all m-element subsets of U, as a type. -/
abbrev Layer (U : Finset ℕ) (m : ℕ) : Type := ↥(U.powersetCard m)

/-- Containment indicator of a set `J` on the layer. -/
noncomputable def chi (U : Finset ℕ) (m : ℕ) (J : Finset ℕ) : Layer U m → ℚ :=
  fun T => if J ⊆ T.1 then 1 else 0

private lemma chi_mem_span (U : Finset ℕ) (m s : ℕ) (hs : s ≤ m)
    (I : Finset ℕ) (hI : I ⊆ U) (hcard : I.card ≤ s) :
    chi U m I ∈ Submodule.span ℚ (Set.range (fun J : ↥(U.powersetCard s) => chi U m J.1)) := by
  classical
  set t := I.card with ht
  set c : ℚ := (Nat.choose (m - t) (s - t) : ℚ) with hc
  have hpos : 0 < c := by
    rw [hc]
    exact_mod_cast Nat.choose_pos (by omega : s - t ≤ m - t)
  have hcne : c ≠ 0 := ne_of_gt hpos
  have key : chi U m I
      = c⁻¹ • (∑ J ∈ (U.powersetCard s).filter (fun J => I ⊆ J), chi U m J) := by
    funext T
    have hT : T.1 ⊆ U ∧ T.1.card = m := Finset.mem_powersetCard.mp T.2
    have hGcard : (((U.powersetCard s).filter (fun J => I ⊆ J)).filter
          (fun J => J ⊆ T.1)).card
        = if I ⊆ T.1 then Nat.choose (m - t) (s - t) else 0 := by
      by_cases h : I ⊆ T.1
      · rw [if_pos h]
        have hG : ((U.powersetCard s).filter (fun J => I ⊆ J)).filter (fun J => J ⊆ T.1)
            = (T.1.powersetCard s).filter (fun J => I ⊆ J) := by
          ext J
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨⟨hJU, hJs⟩, hIJ⟩, hJT⟩
            exact ⟨⟨hJT, hJs⟩, hIJ⟩
          · rintro ⟨⟨hJT, hJs⟩, hIJ⟩
            exact ⟨⟨⟨hJT.trans hT.1, hJs⟩, hIJ⟩, hJT⟩
        rw [hG]
        rw [Finset.card_filter_powersetCard_subset (s := I) (t := T.1) (n := s) h hcard]
        rw [hT.2, ← ht]
      · rw [if_neg h]
        have hG : ((U.powersetCard s).filter (fun J => I ⊆ J)).filter (fun J => J ⊆ T.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro J hJ hJT
          exact h ((Finset.mem_filter.mp hJ).2.trans hJT)
        rw [hG, Finset.card_empty]
    rw [Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ J ∈ (U.powersetCard s).filter (fun J => I ⊆ J), chi U m J) T
        = ∑ J ∈ (U.powersetCard s).filter (fun J => I ⊆ J), (if J ⊆ T.1 then (1:ℚ) else 0) := by
      rw [Finset.sum_apply]
      rfl
    rw [hsum, Finset.sum_boole, hGcard]
    have hchi : chi U m I T = (if I ⊆ T.1 then (1:ℚ) else 0) := rfl
    rw [hchi]
    by_cases h : I ⊆ T.1
    · rw [if_pos h, if_pos h, ← hc, inv_mul_cancel₀ hcne]
    · rw [if_neg h, if_neg h]
      simp
  rw [key]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro J hJ
  exact Submodule.subset_span ⟨⟨J, (Finset.mem_filter.mp hJ).1⟩, rfl⟩


/-- The span of containment indicators of (at most k)-subsets of U. -/
noncomputable def Wk (U : Finset ℕ) (m k : ℕ) : Submodule ℚ (Layer U m → ℚ) :=
  Submodule.span ℚ (Set.range (fun I : {I : Finset ℕ // I ⊆ U ∧ I.card ≤ k} => chi U m I.1))

private lemma Wk_mono (U : Finset ℕ) (m : ℕ) {k k' : ℕ} (h : k ≤ k') :
    Wk U m k ≤ Wk U m k' := by
  apply Submodule.span_le.mpr
  rintro x ⟨I, rfl⟩
  exact Submodule.subset_span ⟨⟨I.1, I.2.1, le_trans I.2.2 h⟩, rfl⟩

/-- Multiplication by the function `T ↦ |A ∩ T|`. -/
noncomputable def mulA (U : Finset ℕ) (m : ℕ) (A : Finset ℕ) :
    (Layer U m → ℚ) →ₗ[ℚ] (Layer U m → ℚ) where
  toFun g T := ((A ∩ T.1).card : ℚ) * g T
  map_add' g h := by funext T; simp [mul_add]
  map_smul' c g := by funext T; simp; ring

private lemma mulA_chi (U : Finset ℕ) (m : ℕ) (A : Finset ℕ) (I : Finset ℕ) :
    mulA U m A (chi U m I) = ∑ i ∈ A, chi U m (I ∪ {i}) := by
  funext T
  rw [Finset.sum_apply]
  simp only [mulA, LinearMap.coe_mk, AddHom.coe_mk, chi]
  have hcard : ((A ∩ T.1).card : ℚ) = ∑ i ∈ A, (if i ∈ T.1 then (1:ℚ) else 0) := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    push_cast
    rfl
  rw [hcard]
  by_cases h : I ⊆ T.1
  · have hRHS : ∀ i ∈ A, (if I ∪ {i} ⊆ T.1 then (1:ℚ) else 0)
        = (if i ∈ T.1 then (1:ℚ) else 0) := by
      intro i hi
      by_cases hiT : i ∈ T.1
      · have : I ∪ {i} ⊆ T.1 := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx' | hx'
          · exact h hx'
          · rw [Finset.mem_singleton] at hx'; subst hx'; exact hiT
        rw [if_pos this, if_pos hiT]
      · have : ¬ (I ∪ {i} ⊆ T.1) := fun hsub => hiT ((Finset.union_subset_iff.mp hsub).2 (Finset.mem_singleton_self i))
        rw [if_neg this, if_neg hiT]
    rw [Finset.sum_congr rfl hRHS, if_pos h, mul_one]
  · have hRHS : ∀ i ∈ A, (if I ∪ {i} ⊆ T.1 then (1:ℚ) else 0) = 0 := by
      intro i hi
      rw [if_neg]
      intro hsub
      exact h (Finset.union_subset_iff.mp hsub).1
    rw [Finset.sum_eq_zero hRHS, if_neg h, mul_zero]

private lemma mulA_mem_Wk (U : Finset ℕ) (m : ℕ) (A : Finset ℕ) (hA : A ⊆ U) (k : ℕ) :
    ∀ g ∈ Wk U m k, mulA U m A g ∈ Wk U m (k + 1) := by
  intro g hg
  have hle : Wk U m k ≤ (Wk U m (k + 1)).comap (mulA U m A) := by
    apply Submodule.span_le.mpr
    rintro x ⟨I, rfl⟩
    show mulA U m A (chi U m I.1) ∈ Wk U m (k + 1)
    rw [mulA_chi]
    apply Submodule.sum_mem
    intro i hi
    have hIU : I.1 ∪ {i} ⊆ U := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx' | hx'
      · exact I.2.1 hx'
      · rw [Finset.mem_singleton] at hx'; subst hx'; exact hA hi
    have hcard : (I.1 ∪ {i}).card ≤ k + 1 := by
      calc (I.1 ∪ {i}).card ≤ I.1.card + ({i} : Finset ℕ).card := Finset.card_union_le _ _
        _ = I.1.card + 1 := by simp
        _ ≤ k + 1 := by omega
    exact Submodule.subset_span ⟨⟨I.1 ∪ {i}, hIU, hcard⟩, rfl⟩
  exact (Submodule.mem_comap.mp (hle hg))

/-- Product expansion function: `T ↦ ∏_{d ∈ D} (d - m + |A ∩ T|)`. -/
noncomputable def gD (U : Finset ℕ) (m : ℕ) (A : Finset ℕ) (D : Finset ℕ) : Layer U m → ℚ :=
  fun T => ∏ d ∈ D, (((d:ℚ) - (m:ℚ)) + ((A ∩ T.1).card : ℚ))

private lemma gD_mem_Wk (U : Finset ℕ) (m : ℕ) (A : Finset ℕ) (hA : A ⊆ U) :
    ∀ D : Finset ℕ, gD U m A D ∈ Wk U m D.card := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
      have h1 : gD U m A ∅ = chi U m ∅ := by
        funext T; simp [gD, chi]
      rw [h1, Finset.card_empty]
      exact Submodule.subset_span ⟨⟨∅, by simp, by simp⟩, rfl⟩
  | insert d D hd ih =>
      have hstep : gD U m A (insert d D)
          = ((d:ℚ) - (m:ℚ)) • gD U m A D + mulA U m A (gD U m A D) := by
        funext T
        simp only [gD, mulA, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Finset.prod_insert hd]
        ring
      rw [hstep, Finset.card_insert_of_notMem hd]
      apply Submodule.add_mem
      · exact Wk_mono U m (by omega) (Submodule.smul_mem _ ((d:ℚ) - (m:ℚ)) ih)
      · exact mulA_mem_Wk U m A hA D.card _ ih






theorem Conjectures.Goldbach.Hpz79sOccupancy : ((by
  classical
  exact
    ∀ (U : Finset ℕ) (m : ℕ) (F : Finset (Finset ℕ)), F ⊆ U.powersetCard m →
      let S := ((F ×ˢ F).image fun p => (p.1 \ p.2).card).erase 0
      F.card ≤ Nat.choose U.card S.card) ) := by
  intro U m F hF
  dsimp only
  set S : Finset ℕ := ((F ×ˢ F).image fun p => (p.1 \ p.2).card).erase 0 with hSdef
  have hFprop : ∀ A ∈ F, A ⊆ U ∧ A.card = m := fun A hA => Finset.mem_powersetCard.mp (hF hA)
  have hSval : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A \ B).card ∈ S := by
    intro A hA B hB hAB
    have himg : (A \ B).card ∈ (F ×ˢ F).image (fun p : Finset ℕ × Finset ℕ => (p.1 \ p.2).card) := by
      apply Finset.mem_image.mpr
      exact ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩
    have hne : (A \ B).card ≠ 0 := by
      intro h0
      have hempty : A \ B = ∅ := Finset.card_eq_zero.mp h0
      have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hcA : A.card = m := (hFprop A hA).2
      have hcB : B.card = m := (hFprop B hB).2
      have hle : B.card ≤ A.card := by omega
      exact hAB (Finset.eq_of_subset_of_card_le hsub hle)
    rw [hSdef]
    exact Finset.mem_erase.mpr ⟨hne, himg⟩
  have hSpos : ∀ d ∈ S, 0 < d := by
    intro d hd
    rw [hSdef] at hd
    exact Nat.pos_of_ne_zero (Finset.mem_erase.mp hd).1
  have hSle_m : ∀ d ∈ S, d ≤ m := by
    intro d hd
    rw [hSdef] at hd
    have hmem : d ∈ (F ×ˢ F).image (fun p : Finset ℕ × Finset ℕ => (p.1 \ p.2).card) :=
      (Finset.mem_erase.mp hd).2
    rcases Finset.mem_image.mp hmem with ⟨⟨A, B⟩, hAB, rfl⟩
    have hA : A ⊆ U ∧ A.card = m := hFprop A (Finset.mem_product.mp hAB).1
    calc (A \ B).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
      _ = m := hA.2
  have hsle : S.card ≤ m := by
    have hsub : S ⊆ Finset.Icc 1 m := by
      intro d hd
      rw [Finset.mem_Icc]
      exact ⟨hSpos d hd, hSle_m d hd⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  let W : Submodule ℚ (Layer U m → ℚ) :=
    Submodule.span ℚ (Set.range (fun J : ↥(U.powersetCard S.card) => chi U m J.1))
  have hWkW : Wk U m S.card ≤ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨I, rfl⟩
    exact chi_mem_span U m S.card hsle I I.2.1 I.2.2
  have hmemF : ∀ A ∈ F, gD U m A S ∈ W := by
    intro A hA
    exact hWkW (gD_mem_Wk U m A (hFprop A hA).1 S)
  have hzero : ∀ (A : Finset ℕ) (hA : A ∈ F) (B : Finset ℕ) (hB : B ∈ F), A ≠ B → gD U m A S ⟨B, hF hB⟩ = 0 := by
    intro A hA B hB hAB
    have hd : (A \ B).card ∈ S := hSval A hA B hB hAB
    have hc : (A ∩ B).card + (A \ B).card = m := by
      have h1 := Finset.card_sdiff_add_card_inter A B
      have h2 : A.card = m := (hFprop A hA).2
      omega
    have hcast : ((A ∩ B).card : ℚ) = (m : ℚ) - ((A \ B).card : ℚ) := by
      have h3 : ((A ∩ B).card : ℚ) + ((A \ B).card : ℚ) = (m : ℚ) := by
        exact_mod_cast hc
      linarith
    unfold gD
    apply Finset.prod_eq_zero hd
    rw [hcast]
    ring
  have hnz : ∀ (A : Finset ℕ) (hA : A ∈ F), gD U m A S ⟨A, hF hA⟩ ≠ 0 := by
    intro A hA
    have hAA : (A ∩ A).card = m := by
      rw [Finset.inter_self]
      exact (hFprop A hA).2
    have hform : gD U m A S ⟨A, hF hA⟩ = ∏ d ∈ S, (d:ℚ) := by
      unfold gD
      apply Finset.prod_congr rfl
      intro d hd
      rw [hAA]
      ring
    rw [hform]
    rw [Finset.prod_ne_zero_iff]
    intro d hd
    exact_mod_cast (ne_of_gt (hSpos d hd))
  let v : ↥F → (Layer U m → ℚ) := fun A => gD U m A.1 S
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg B
    have h1 : (∑ i : ↥F, g i • v i) ⟨B.1, hF B.2⟩ = 0 := by
      rw [hg]
      rfl
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (∑ i : ↥F, g i * v i ⟨B.1, hF B.2⟩) = g B * v B ⟨B.1, hF B.2⟩ := by
      apply Finset.sum_eq_single B
      · intro b hb hbB
        have hb' : b.1 ≠ B.1 := fun h => hbB (Subtype.ext h)
        have hz : v b ⟨B.1, hF B.2⟩ = 0 := hzero b.1 b.2 B.1 B.2 hb'
        rw [hz, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ B) h
    rw [h2] at h1
    rcases mul_eq_zero.mp h1 with h0 | h0
    · exact h0
    · exfalso
      exact hnz B.1 B.2 h0
  have hliW : LinearIndependent ℚ (fun A : ↥F => (⟨v A, hmemF A.1 A.2⟩ : W)) := by
    exact LinearIndependent.of_comp (Submodule.subtype W) hli
  have hfinite : Module.Finite ℚ W := inferInstance
  have h1 : Fintype.card ↥F ≤ Module.finrank ℚ W := hliW.fintype_card_le_finrank
  have h2 : Module.finrank ℚ W ≤ Fintype.card ↥(U.powersetCard S.card) :=
    finrank_range_le_card (fun J : ↥(U.powersetCard S.card) => chi U m J.1)
  calc F.card = Fintype.card ↥F := (Fintype.card_coe F).symm
    _ ≤ Module.finrank ℚ W := h1
    _ ≤ Fintype.card ↥(U.powersetCard S.card) := h2
    _ = Nat.choose U.card S.card := by
        rw [Fintype.card_coe, Finset.card_powersetCard]


