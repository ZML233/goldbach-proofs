import Mathlib

theorem Conjectures.Bsd.ClosureMarkColumnProjector : (by classical exact ∀ {F : Type*} [Field F] {I : Type*} {E : Type*} [Fintype I] [AddCommGroup E] [Module F E] (v : AbsoluteValue F ℝ), IsNonarchimedean ⇑v → ∀ (L : (I → F) →ₗ[F] E), ∃ P : (I → F) →ₗ[F] (I → F), (∀ x : I → F, L (P x) = L x) ∧ (∀ x : I → F, (∀ i : I, v (x i) ≤ 1) → ∀ i : I, v (P x i) ≤ 1) ∧ ∀ x y : I → F, L y = L x → (∀ i : I, P x i = 0 → y i = 0) → y = P x) := by
  classical
  intro F _ I E _ _ _ v hv L
  let Good : ℕ → Prop := fun n =>
    ∃ (s : Finset I) (P : (I → F) →ₗ[F] (I → F)),
      s.card = n ∧
      (∀ x : I → F, L (P x) = L x) ∧
      (∀ x : I → F, (∀ i : I, v (x i) ≤ 1) → ∀ i : I, v (P x i) ≤ 1) ∧
      (∀ x : I → F, ∀ i : I, i ∉ s → P x i = 0)
  have hex : ∃ n : ℕ, Good n := by
    refine ⟨Fintype.card I, Finset.univ, LinearMap.id, Finset.card_univ, ?_, ?_, ?_⟩
    · intro x; rfl
    · intro x hx i; exact hx i
    · intro x i hi; exact absurd (Finset.mem_univ i) hi
  let m : ℕ := Nat.find hex
  obtain ⟨s, P, hcard, hLP, hunit, hsupp⟩ := Nat.find_spec hex
  have hmin : ∀ k < m, ¬ Good k := fun k hk => Nat.find_min hex hk
  refine ⟨P, hLP, hunit, ?_⟩
  intro x y hLy hy0
  by_contra hne
  let d : I → F := y - P x
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hLd : L d = 0 := by
    dsimp [d]
    rw [map_sub, hLy, hLP, sub_self]
  have hd_supp : ∀ i : I, i ∉ s → d i = 0 := by
    intro i hi
    have hP0 : P x i = 0 := hsupp x i hi
    have hyi0 : y i = 0 := hy0 i hP0
    simp [d, hyi0, hP0]
  have hex_i0 : ∃ i0 : I, d i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd_ne (funext hall)
  obtain ⟨i0, hi0_ne⟩ := hex_i0
  have hi0_mem : i0 ∈ s := by
    by_contra hi0_not
    exact hi0_ne (hd_supp i0 hi0_not)
  have hs_ne : s.Nonempty := ⟨i0, hi0_mem⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image s (fun i => v (d i)) hs_ne
  have hvdk_pos : 0 < v (d k) := lt_of_lt_of_le (v.pos hi0_ne) (hk_max i0 hi0_mem)
  have hdk_ne : d k ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvdk_pos
    exact lt_irrefl 0 hvdk_pos
  have hv_le_all : ∀ i : I, v (d i) ≤ v (d k) := by
    intro i
    by_cases hi : i ∈ s
    · exact hk_max i hi
    · rw [hd_supp i hi, map_zero]
      exact le_of_lt hvdk_pos
  let Q : (I → F) →ₗ[F] (I → F) :=
    { toFun := fun z => P z - ((d k)⁻¹ * P z k) • d
      map_add' := fun z1 z2 => by
        ext i
        simp only [map_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun c z => by
        ext i
        simp only [map_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hQ_card : (s.erase k).card < m := by
    dsimp [m]
    rw [← hcard]
    exact Finset.card_erase_lt_of_mem hk_mem
  have hQ_good : Good (s.erase k).card := by
    refine ⟨s.erase k, Q, rfl, ?_, ?_, ?_⟩
    · intro z
      change L (P z - ((d k)⁻¹ * P z k) • d) = L z
      rw [map_sub, map_smul, hLd, smul_zero, sub_zero, hLP]
    · intro z hz i
      have hPz_le : ∀ j : I, v (P z j) ≤ 1 := hunit z hz
      change v (P z i - ((d k)⁻¹ * P z k) * d i) ≤ 1
      have hsub : P z i - ((d k)⁻¹ * P z k) * d i = P z i + -(((d k)⁻¹ * P z k) * d i) := by ring
      rw [hsub]
      refine le_trans (hv _ _) (max_le (hPz_le i) ?_)
      rw [v.map_neg]
      have hmul : v (((d k)⁻¹ * P z k) * d i) * v (d k) = v (P z k) * v (d i) := by
        rw [← v.map_mul, ← v.map_mul]
        congr 1
        calc
          ((d k)⁻¹ * P z k) * d i * d k = P z k * d i * ((d k)⁻¹ * d k) := by ring
          _ = P z k * d i * 1 := by rw [inv_mul_cancel₀ hdk_ne]
          _ = P z k * d i := mul_one _
      have h1 : 0 ≤ v (P z k) := v.nonneg _
      have h2 : v (P z k) ≤ 1 := hPz_le k
      have h3 : 0 ≤ v (d i) := v.nonneg _
      have h4 : v (d i) ≤ v (d k) := hv_le_all i
      nlinarith
    · intro z i hi
      change P z i - ((d k)⁻¹ * P z k) * d i = 0
      by_cases hik : i = k
      · subst hik
        calc
          P z i - ((d i)⁻¹ * P z i) * d i = P z i - P z i * ((d i)⁻¹ * d i) := by ring
          _ = P z i - P z i * 1 := by rw [inv_mul_cancel₀ hdk_ne]
          _ = 0 := by ring
      · have hi_not : i ∉ s := fun his => hi (Finset.mem_erase.mpr ⟨hik, his⟩)
        rw [hsupp z i hi_not, hd_supp i hi_not]
        ring
  exact hmin _ hQ_card hQ_good
