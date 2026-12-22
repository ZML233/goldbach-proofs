import Mathlib
set_option maxHeartbeats 1600000 in

theorem Conjectures.Bsd.ClosureAvoidValuation : (by classical exact ∀ {K : Type*} {ι : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Finite ι] (v : Valuation K Γ) (s : Finset K), (∀ a ∈ s, v a ≤ 1) → (∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ v (a - b)) → ∀ (P : MvPolynomial ι K), P ≠ 0 → P.totalDegree < s.card → ∃ x : ι → K, (∀ (i : ι), x i ∈ s) ∧ ∀ (y : ι → K), (∀ (i : ι), v (y i - x i) < 1) → (MvPolynomial.eval y) P ≠ 0) := by
  classical
  intro K ι _ Γ _ _ v s hv hs P hp hd
  let A := v.valuationSubring
  let ρ := IsLocalRing.residue A
  let j := A.subtype
  have hj : Function.Injective j := fun _ _ h => Subtype.ext h
  have hr (a : A) : ρ a = 0 ↔ v (j a) < 1 :=
    (IsLocalRing.residue_eq_zero_iff a).trans (v.mem_maximalIdeal_iff (a:=a))
  obtain ⟨d,hd',hmax⟩ := Finset.exists_max_image P.support (fun d => v (P.coeff d))
    (MvPolynomial.support_nonempty.mpr hp)
  have hn := MvPolynomial.mem_support_iff.mp hd'
  let a := P.coeff d
  have ha : a ≠ 0 := hn
  let P' := MvPolynomial.C a⁻¹ * P
  have hq : P' ∈ Set.range (MvPolynomial.map j) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨b, hb, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hz
    have he : P'.coeff b = P.coeff b / a := by
      unfold P';rw [MvPolynomial.coeff_C_mul,div_eq_inv_mul]
    have hpb : b ∈ P.support := by
      apply MvPolynomial.mem_support_iff.mpr
      have hh := MvPolynomial.mem_support_iff.mp hb
      exact fun h => hh (by rw [he,h,zero_div])
    have hle : v (P'.coeff b) ≤ 1 := by
      rw [he,v.map_div]
      exact div_le_one₀ (pos_of_ne_zero (v.ne_zero_iff.mpr ha)) |>.mpr (hmax b hpb)
    exact ⟨⟨_,hle⟩,rfl⟩
  obtain ⟨Q,hQ⟩ := hq
  have hc (b : ι →₀ ℕ) : j (Q.coeff b) = a⁻¹ * P.coeff b := by
    rw [← MvPolynomial.coeff_map,hQ]
    exact MvPolynomial.coeff_C_mul _ _ _
  let R := MvPolynomial.map ρ Q
  have hR : R ≠ 0 := by
    intro h
    have he : ρ (Q.coeff d) = 0 := by
      rw [← MvPolynomial.coeff_map,show MvPolynomial.map ρ Q = 0 from h,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    have hl := (hr _).mp he
    rw [hc,show P.coeff d = a by rfl,inv_mul_cancel₀ ha,map_one] at hl
    exact (lt_irrefl _) hl
  have hsub : R.support ⊆ P.support := by
    intro b hb
    apply MvPolynomial.mem_support_iff.mpr
    intro h
    have hq0 : Q.coeff b = 0 := hj (by rw [hc,h,mul_zero,map_zero])
    exact (MvPolynomial.mem_support_iff.mp hb) (by
      unfold R
      rw [MvPolynomial.coeff_map,hq0,map_zero])
  have hdeg : R.totalDegree ≤ P.totalDegree := Finset.sup_mono hsub
  let u : ↥s → A := fun z => ⟨z.1,hv _ z.2⟩
  have hu : Function.Injective (ρ ∘ u) := by
    intro b c he
    by_contra hbc
    have hne : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
    have hl := (hr (u b - u c)).mp (by rw [map_sub];exact sub_eq_zero.mpr he)
    exact (hs _ b.2 _ c.2 hne).not_gt hl
  let S := s.attach.image (ρ ∘ u)
  have hS : S.card = s.card := by
    unfold S;rw [Finset.card_image_of_injective _ hu,Finset.card_attach]
  have hex : ∃ z : ι → IsLocalRing.ResidueField A, (∀ i, z i ∈ S) ∧ MvPolynomial.eval z R ≠ 0 := by
    by_contra! h
    exact hR (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset R (fun _ => S)
      (fun i => ((R.degreeOf_le_totalDegree i).trans hdeg).trans_lt (hd.trans_eq hS.symm)) h)
  obtain ⟨z,hz,hnz⟩ := hex
  choose x hx using (fun i => (Finset.mem_image.mp (hz i)).imp
    (fun _ h => h.2))
  refine ⟨fun i => (x i).1,fun i => (x i).2,?_⟩
  intro y hy he
  have hy' (i : ι) : v (y i) ≤ 1 := by
    have h := (map_add_le_max v (y i - (x i).1) (x i).1).trans
      (max_le (hy i).le (hv _ (x i).2))
    rwa [sub_add_cancel] at h
  let Y : ι → A := fun i => ⟨y i,hy' i⟩
  have hz' : ρ ∘ Y = z := by
    funext i
    have hz0 := (hr (Y i - u (x i))).mpr (hy i)
    rw [map_sub] at hz0
    exact (sub_eq_zero.mp hz0).trans (hx i)
  have h0 : MvPolynomial.eval Y Q = 0 := by
    apply hj
    rw [MvPolynomial.map_eval,hQ,map_zero]
    change MvPolynomial.eval y (MvPolynomial.C a⁻¹ * P) = 0
    rw [map_mul,he,mul_zero]
  apply hnz
  unfold R
  rw [← hz', ← MvPolynomial.map_eval,h0,map_zero]
