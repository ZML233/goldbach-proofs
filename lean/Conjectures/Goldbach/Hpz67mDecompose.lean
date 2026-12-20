import Mathlib

private lemma exists_null_on_finset {m : ℕ} (U : Finset ℚ) (F : Fin m → ℚ → ℚ)
    (hcard : m < U.card) :
    ∃ d : ℚ → ℚ, (∀ x, x ∉ U → d x = 0) ∧ (∃ x ∈ U, d x ≠ 0) ∧
      (∀ i : Fin m, (∑ x ∈ U, d x * F i x) = 0) := by
  classical
  let L : (U → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun f i => ∑ x : U, f x * F i x.1
      map_add' := fun f g => by
        ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext i; simp [mul_assoc, Finset.mul_sum] }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank ℚ (U → ℚ) ≤ Module.finrank ℚ (Fin m → ℚ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    simp [Fintype.card_coe] at hle
    omega
  obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨fun x => if h : x ∈ U then f ⟨x, h⟩ else 0, ?_, ?_, ?_⟩
  · intro x hx; simp [hx]
  · have : ∃ x : U, f x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf_ne (funext hall)
    obtain ⟨⟨x, hx⟩, hfx⟩ := this
    exact ⟨x, hx, by simp [hx, hfx]⟩
  · intro i
    have hLi : L f i = 0 := congr_fun (LinearMap.mem_ker.mp hf_mem) i
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hLi
    rw [← hLi]
    rw [← Finset.sum_attach U]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [x.2]

private lemma exists_sparse_same_sign {m : ℕ} (S : Finset ℚ) (F : Fin m → ℚ → ℚ) :
    ∀ n : ℕ, ∀ w : ℚ → ℚ,
      (S.filter (fun x => w x ≠ 0)).card = n →
      0 < n →
      (∀ i : Fin m, (∑ x ∈ S, w x * F i x) = 0) →
      ∃ u : ℚ → ℚ,
        (∀ i : Fin m, (∑ x ∈ S, u x * F i x) = 0) ∧
        (∀ x ∈ S, u x ≠ 0 → 0 < u x * w x) ∧
        0 < (S.filter (fun x => u x ≠ 0)).card ∧
        (S.filter (fun x => u x ≠ 0)).card ≤ m + 1 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hnpos hnull
    let T := S.filter (fun x => w x ≠ 0)
    by_cases hle : T.card ≤ m + 1
    · refine ⟨w, hnull, ?_, ?_, ?_⟩
      · intro x _ hx; exact mul_self_pos.mpr hx
      · simpa [T, hn] using hnpos
      · simpa [T] using hle
    · have hgt : m + 1 < T.card := lt_of_not_ge hle
      obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hgt)
      have hUS : U ⊆ S := hUT.trans (Finset.filter_subset _ _)
      obtain ⟨d₀, hd₀_supp, ⟨x₀, hx₀U, hx₀ne⟩, hd₀_null⟩ :=
        exists_null_on_finset U F (by omega)
      have hx₀w : w x₀ ≠ 0 := (Finset.mem_filter.mp (hUT hx₀U)).2
      have hprod_ne : d₀ x₀ * w x₀ ≠ 0 := mul_ne_zero hx₀ne hx₀w
      obtain ⟨d, hd_supp, hd_null, hd_pos⟩ :
          ∃ d : ℚ → ℚ, (∀ x, x ∉ U → d x = 0) ∧
            (∀ i : Fin m, (∑ x ∈ U, d x * F i x) = 0) ∧
            ∃ x ∈ U, 0 < d x * w x := by
        rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
        · refine ⟨fun x => -d₀ x, fun x hx => by simp [hd₀_supp x hx], ?_, ⟨x₀, hx₀U, by linarith⟩⟩
          intro i
          simp only [neg_mul, Finset.sum_neg_distrib, hd₀_null i, neg_zero]
        · exact ⟨d₀, hd₀_supp, hd₀_null, ⟨x₀, hx₀U, hpos⟩⟩
      let P := U.filter (fun x => 0 < d x * w x)
      have hPne : P.Nonempty := by
        obtain ⟨x, hxU, hxp⟩ := hd_pos
        exact ⟨x, Finset.mem_filter.mpr ⟨hxU, hxp⟩⟩
      obtain ⟨xmin, hxminP, hxmin_le⟩ := Finset.exists_min_image P (fun x => w x / d x) hPne
      let t : ℚ := w xmin / d xmin
      have hxmin_pos : 0 < d xmin * w xmin := (Finset.mem_filter.mp hxminP).2
      have ht_pos : 0 < t := by
        dsimp only [t]
        have hd_ne : d xmin ≠ 0 := left_ne_zero_of_mul (ne_of_gt hxmin_pos)
        rw [div_pos_iff]
        have := mul_pos_iff.mp hxmin_pos
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h2, h1⟩
        · right; exact ⟨h2, h1⟩
      let w' : ℚ → ℚ := fun x => w x - t * d x
      have hw'_null : ∀ i : Fin m, (∑ x ∈ S, w' x * F i x) = 0 := by
        intro i
        have hsum_d : ∑ x ∈ S, d x * F i x = ∑ x ∈ U, d x * F i x := by
          symm
          refine Finset.sum_subset hUS fun x _ hxU => ?_
          simp [hd_supp x hxU]
        simp_rw [w', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
          hnull i, hsum_d, hd_null i, mul_zero, sub_zero]
      have hw'_sign : ∀ x ∈ S, w' x ≠ 0 → 0 < w' x * w x := by
        intro x hxS hw'ne
        by_cases hxU : x ∈ U
        · by_cases hxp : 0 < d x * w x
          · have hxP : x ∈ P := Finset.mem_filter.mpr ⟨hxU, hxp⟩
            have htle : t ≤ w x / d x := hxmin_le x hxP
            have hwx_ne : w x ≠ 0 := right_ne_zero_of_mul (ne_of_gt hxp)
            have hdx_ne : d x ≠ 0 := left_ne_zero_of_mul (ne_of_gt hxp)
            have hnonneg : 0 ≤ w' x * w x := by
              have h3 : w' x * w x = (d x * w x) * (w x / d x - t) := by
                dsimp only [w']; field_simp
              rw [h3]
              exact mul_nonneg (le_of_lt hxp) (sub_nonneg.mpr htle)
            have hne : w' x * w x ≠ 0 := mul_ne_zero hw'ne hwx_ne
            exact lt_of_le_of_ne hnonneg (Ne.symm hne)
          · have hle0 : d x * w x ≤ 0 := le_of_not_gt hxp
            have hwx_ne : w x ≠ 0 := (Finset.mem_filter.mp (hUT hxU)).2
            have hsq : 0 < w x * w x := mul_self_pos.mpr hwx_ne
            have hmul : t * (d x * w x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hle0
            dsimp only [w']; linarith
        · have hw'eq : w' x = w x := by simp [w', hd_supp x hxU]
          rw [hw'eq] at hw'ne ⊢
          exact mul_self_pos.mpr hw'ne
      have hxmin_zero : w' xmin = 0 := by
        dsimp only [w', t]
        have hd_ne : d xmin ≠ 0 := left_ne_zero_of_mul (ne_of_gt hxmin_pos)
        field_simp
        ring
      have hT'_ssub : S.filter (fun x => w' x ≠ 0) ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_filter] at hx
          have hpos := hw'_sign x hx.1 hx.2
          exact Finset.mem_filter.mpr ⟨hx.1, right_ne_zero_of_mul (ne_of_gt hpos)⟩
        · intro heq
          have hmem : xmin ∈ T := hUT (Finset.mem_filter.mp hxminP).1
          rw [← heq, Finset.mem_filter] at hmem
          exact hmem.2 hxmin_zero
      have hn'_lt : (S.filter (fun x => w' x ≠ 0)).card < n := by
        rw [← hn]; exact Finset.card_lt_card hT'_ssub
      have hn'_pos : 0 < (S.filter (fun x => w' x ≠ 0)).card := by
        by_contra h0
        push Not at h0
        have hempty : S.filter (fun x => w' x ≠ 0) = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
        have hsub : T ⊆ U := by
          intro x hxT
          by_contra hxU
          have hxS : x ∈ S := (Finset.mem_filter.mp hxT).1
          have hwx : w x ≠ 0 := (Finset.mem_filter.mp hxT).2
          have hw'x : w' x ≠ 0 := by simpa [w', hd_supp x hxU] using hwx
          have hmem : x ∈ S.filter (fun x => w' x ≠ 0) := Finset.mem_filter.mpr ⟨hxS, hw'x⟩
          simp [hempty] at hmem
        have := Finset.card_le_card hsub
        omega
      obtain ⟨u, hu_null, hu_sign, hu_pos, hu_le⟩ :=
        ih _ hn'_lt w' rfl hn'_pos hw'_null
      refine ⟨u, hu_null, ?_, hu_pos, hu_le⟩
      intro x hxS hux
      have h1 : 0 < u x * w' x := hu_sign x hxS hux
      have hw'x : w' x ≠ 0 := right_ne_zero_of_mul (ne_of_gt h1)
      have h2 : 0 < w' x * w x := hw'_sign x hxS hw'x
      have h3 : 0 < (u x * w' x) * (w' x * w x) := mul_pos h1 h2
      have hsq : 0 < (w' x)^2 := sq_pos_of_ne_zero hw'x
      have heq : (u x * w' x) * (w' x * w x) = (w' x)^2 * (u x * w x) := by ring
      rw [heq] at h3
      exact pos_of_mul_pos_right h3 (le_of_lt hsq)

private lemma decompose_aux {m : ℕ} (S : Finset ℚ) (F : Fin m → ℚ → ℚ) :
    ∀ n : ℕ, ∀ w : ℚ → ℚ,
      (S.filter (fun x => w x ≠ 0)).card = n →
      (∀ i : Fin m, (∑ x ∈ S, w x * F i x) = 0) →
      ∃ (k : ℕ) (v : Fin k → ℚ → ℚ), k ≤ n ∧
        (∀ x ∈ S, (∑ j, v j x) = w x) ∧
        ∀ j, (∀ i, (∑ x ∈ S, v j x * F i x) = 0) ∧
          (∀ x ∈ S, v j x ≠ 0 → 0 < v j x * w x) ∧
          0 < (S.filter (fun x => v j x ≠ 0)).card ∧
          (S.filter (fun x => v j x ≠ 0)).card ≤ m + 1 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hnull
    by_cases h0 : n = 0
    · subst h0
      have hw0 : ∀ x ∈ S, w x = 0 := by
        intro x hxS
        by_contra hne
        have : x ∈ S.filter (fun x => w x ≠ 0) := Finset.mem_filter.mpr ⟨hxS, hne⟩
        have hempty : S.filter (fun x => w x ≠ 0) = ∅ := Finset.card_eq_zero.mp hn
        simp [hempty] at this
      exact ⟨0, Fin.elim0, le_rfl, fun x hxS => by simp [hw0 x hxS], fun j => Fin.elim0 j⟩
    · have hnpos : 0 < n := Nat.pos_of_ne_zero h0
      obtain ⟨u, hu_null, hu_sign, hu_pos, hu_le⟩ :=
        exists_sparse_same_sign S F n w hn hnpos hnull
      let Q := S.filter (fun x => u x ≠ 0)
      have hQne : Q.Nonempty := Finset.card_pos.mp hu_pos
      obtain ⟨xmin, hxminQ, hxmin_le⟩ := Finset.exists_min_image Q (fun x => w x / u x) hQne
      let t : ℚ := w xmin / u xmin
      have hxmin_mem := Finset.mem_filter.mp hxminQ
      have hxmin_pos : 0 < u xmin * w xmin := hu_sign xmin hxmin_mem.1 hxmin_mem.2
      have ht_pos : 0 < t := by
        dsimp only [t]
        rw [div_pos_iff]
        have := mul_pos_iff.mp hxmin_pos
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h2, h1⟩
        · right; exact ⟨h2, h1⟩
      let v0 : ℚ → ℚ := fun x => t * u x
      let w' : ℚ → ℚ := fun x => w x - v0 x
      have hw'_null : ∀ i : Fin m, (∑ x ∈ S, w' x * F i x) = 0 := by
        intro i
        simp_rw [w', v0, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
          hnull i, hu_null i, mul_zero, sub_zero]
      have hw'_sign : ∀ x ∈ S, w' x ≠ 0 → 0 < w' x * w x := by
        intro x hxS hw'ne
        by_cases hux : u x = 0
        · have : w' x = w x := by simp [w', v0, hux]
          rw [this] at hw'ne ⊢
          exact mul_self_pos.mpr hw'ne
        · have hxQ : x ∈ Q := Finset.mem_filter.mpr ⟨hxS, hux⟩
          have hpos := hu_sign x hxS hux
          have hwx_ne : w x ≠ 0 := right_ne_zero_of_mul (ne_of_gt hpos)
          have htle : t ≤ w x / u x := hxmin_le x hxQ
          have hnonneg : 0 ≤ w' x * w x := by
            have heq : w' x * w x = (u x * w x) * (w x / u x - t) := by
              dsimp only [w', v0]; field_simp
            rw [heq]
            exact mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr htle)
          exact lt_of_le_of_ne hnonneg (Ne.symm (mul_ne_zero hw'ne hwx_ne))
      have hxmin_zero : w' xmin = 0 := by
        dsimp only [w', v0, t]
        have hu_ne : u xmin ≠ 0 := hxmin_mem.2
        field_simp; ring
      have hssub : S.filter (fun x => w' x ≠ 0) ⊂ S.filter (fun x => w x ≠ 0) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_filter.mpr ⟨hx.1, right_ne_zero_of_mul (ne_of_gt (hw'_sign x hx.1 hx.2))⟩
        · intro heq
          have hmem : xmin ∈ S.filter (fun x => w x ≠ 0) :=
            Finset.mem_filter.mpr ⟨hxmin_mem.1, right_ne_zero_of_mul (ne_of_gt hxmin_pos)⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact hmem.2 hxmin_zero
      have hn'_lt : (S.filter (fun x => w' x ≠ 0)).card < n := by
        rw [← hn]; exact Finset.card_lt_card hssub
      obtain ⟨k', v', hk'le, hsum', hprop'⟩ := ih _ hn'_lt w' rfl hw'_null
      refine ⟨k' + 1, Fin.cons v0 v', by omega, ?_, ?_⟩
      · intro x hxS
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hsum' x hxS]
        dsimp only [w']; ring
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero]
          have hsupp : S.filter (fun x => v0 x ≠ 0) = Q := by
            ext x
            simp [v0, Q, ne_of_gt ht_pos]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i
            simp_rw [v0, mul_assoc, ← Finset.mul_sum, hu_null i, mul_zero]
          · intro x hxS hv0x
            have hux : u x ≠ 0 := by intro h; apply hv0x; simp [v0, h]
            dsimp only [v0]; rw [mul_assoc]
            exact mul_pos ht_pos (hu_sign x hxS hux)
          · rw [hsupp]; exact hu_pos
          · rw [hsupp]; exact hu_le
        · intro j'
          simp only [Fin.cons_succ]
          obtain ⟨h1, h2, h3, h4⟩ := hprop' j'
          refine ⟨h1, ?_, h3, h4⟩
          intro x hxS hvx
          have ha : 0 < v' j' x * w' x := h2 x hxS hvx
          have hw'x : w' x ≠ 0 := right_ne_zero_of_mul (ne_of_gt ha)
          have hb : 0 < w' x * w x := hw'_sign x hxS hw'x
          have hprod : 0 < (v' j' x * w' x) * (w' x * w x) := mul_pos ha hb
          have heq : (v' j' x * w' x) * (w' x * w x) = (w' x)^2 * (v' j' x * w x) := by ring
          rw [heq] at hprod
          exact pos_of_mul_pos_right hprod (sq_nonneg _)

theorem Conjectures.Goldbach.Hpz67mDecompose : (by
  classical
  exact
    ∀ (m : ℕ) (S : Finset ℚ) (F : Fin m → ℚ → ℚ) (w : ℚ → ℚ),
      (∀ i, (∑ x ∈ S, w x * F i x) = 0) →
      ∃ (k : ℕ) (v : Fin k → ℚ → ℚ), k ≤ S.card ∧
        (∀ x ∈ S, (∑ j, v j x) = w x) ∧
        ∀ j, (∀ i, (∑ x ∈ S, v j x * F i x) = 0) ∧
          (∀ x ∈ S, v j x ≠ 0 → 0 < v j x * w x) ∧
          0 < (S.filter (fun x => v j x ≠ 0)).card ∧
          (S.filter (fun x => v j x ≠ 0)).card ≤ m+1) := by
  classical
  intro m S F w hnull
  obtain ⟨k, v, hkle, hsum, hprop⟩ := decompose_aux S F _ w rfl hnull
  exact ⟨k, v, hkle.trans (Finset.card_filter_le S _), hsum, hprop⟩
