import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpo18vRowPricingAux

private lemma harmonic_bound_aux :
    ∀ (k : ℕ) (K : Finset ℕ) (idx h : ℕ → ℕ),
      K.card = k →
      (∀ u ∈ K, (K.filter (fun v => idx u ≤ idx v)).card ≤ h u) →
      (∑ u ∈ K, (1 : ℚ) / (h u : ℚ)) ≤ ∑ r ∈ Finset.range k, (1 : ℚ) / ((r : ℚ) + 1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro K _ _ hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro K idx h hcard hle
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_min_image K idx hKne with ⟨u₀, hu₀K, hu₀min⟩
    have hfilt_eq : K.filter (fun v => idx u₀ ≤ idx v) = K := by
      rw [Finset.filter_eq_self]
      intro v hv
      exact hu₀min v hv
    have hu₀_le : k + 1 ≤ h u₀ := by
      have := hle u₀ hu₀K
      rwa [hfilt_eq, hcard] at this
    have hu₀_inv : (1 : ℚ) / (h u₀ : ℚ) ≤ (1 : ℚ) / ((k : ℚ) + 1) := by
      have hpos1 : (0 : ℚ) < (k : ℚ) + 1 := by
        have : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k; linarith
      have hleQ : (k : ℚ) + 1 ≤ (h u₀ : ℚ) := by exact_mod_cast hu₀_le
      have hpos2 : (0 : ℚ) < (h u₀ : ℚ) := lt_of_lt_of_le hpos1 hleQ
      rw [div_le_div_iff₀ hpos2 hpos1]
      linarith
    let K' := K.erase u₀
    have hK'_card : K'.card = k := by
      rw [Finset.card_erase_of_mem hu₀K, hcard]
      omega
    have hK'_le : ∀ u ∈ K', (K'.filter (fun v => idx u ≤ idx v)).card ≤ h u := by
      intro u hu
      have hsub : K'.filter (fun v => idx u ≤ idx v) ⊆ K.filter (fun v => idx u ≤ idx v) :=
        Finset.filter_subset_filter _ (Finset.erase_subset u₀ K)
      exact le_trans (Finset.card_le_card hsub) (hle u (Finset.mem_of_mem_erase hu))
    have ihK' := ih K' idx h hK'_card hK'_le
    rw [← Finset.add_sum_erase K (fun u => (1 : ℚ) / (h u : ℚ)) hu₀K, Finset.sum_range_succ]
    linarith

private lemma exists_inj_on_of_card_le {A B : Finset ℕ} (hcard : A.card ≤ B.card) :
    ∃ ψ : ℕ → ℕ, (∀ a ∈ A, ψ a ∈ B) ∧ Set.InjOn ψ (A : Set ℕ) := by
  classical
  rcases Finset.exists_subset_card_eq hcard with ⟨W, hWB, hWcard⟩
  let e : {a // a ∈ A} ≃ {w // w ∈ W} :=
    Fintype.equivOfCardEq (by simp [hWcard])
  let ψ : ℕ → ℕ := fun a => if ha : a ∈ A then (e ⟨a, ha⟩).val else 0
  refine ⟨ψ, ?_, ?_⟩
  · intro a ha
    simp only [ψ, ha, ↓reduceDIte]
    exact hWB (e ⟨a, ha⟩).2
  · intro a₁ ha₁ a₂ ha₂ heq
    have ha₁' : a₁ ∈ A := ha₁
    have ha₂' : a₂ ∈ A := ha₂
    simp only [ψ, ha₁', ha₂', ↓reduceDIte] at heq
    have he := e.injective (Subtype.ext heq)
    exact congrArg Subtype.val he

private lemma row_pricing_proof (M U : Finset ℕ) (c : ℕ → ℚ) (B : ℕ → Finset ℕ) (q n : ℕ)
    (P : ℕ → Finset ℕ) (hcpos : ∀ m ∈ M, 0 < c m)
    (hP0 : P 0 = ∅)
    (hPn : (∑ u ∈ U, min q ((P n).filter (fun m => u ∈ B m)).card) = U.card * q)
    (hgreedy : ∀ i < n, ∃ m ∈ M, m ∉ P i ∧ P (i + 1) = insert m (P i) ∧
      0 < (∑ u ∈ U, min q ((insert m (P i)).filter (fun j => u ∈ B j)).card) -
          (∑ u ∈ U, min q ((P i).filter (fun j => u ∈ B j)).card) ∧
      ∀ j ∈ M, j ∉ P i →
        (((∑ u ∈ U, min q ((insert j (P i)).filter (fun k => u ∈ B k)).card) -
          (∑ u ∈ U, min q ((P i).filter (fun k => u ∈ B k)).card) : ℕ) : ℚ) * c m ≤
        (((∑ u ∈ U, min q ((insert m (P i)).filter (fun k => u ∈ B k)).card) -
          (∑ u ∈ U, min q ((P i).filter (fun k => u ∈ B k)).card) : ℕ) : ℚ) * c j)
    (T : Finset ℕ) (hTM : T ⊆ M)
    (hTf : (∑ u ∈ U, min q (T.filter (fun m => u ∈ B m)).card) = U.card * q) :
    (∑ m ∈ P n, c m) ≤
      (∑ m ∈ T, c m) * ∑ i ∈ Finset.range (M.sup (fun m => (U ∩ B m).card)), (1 : ℚ) / (i + 1 : ℚ) := by
  classical
  let cov : Finset ℕ → ℕ → ℕ := fun S u => (S.filter (fun j => u ∈ B j)).card
  let f : Finset ℕ → ℕ := fun S => ∑ u ∈ U, min q (cov S u)
  let g : Finset ℕ → ℕ → ℕ := fun S m => f (insert m S) - f S
  let d : ℕ := M.sup (fun m => (U ∩ B m).card)
  -- Formula for g S x when x ∉ S
  have hcov_insert : ∀ (S : Finset ℕ) (x u : ℕ), x ∉ S →
      min q (cov (insert x S) u) = min q (cov S u) + if u ∈ B x ∧ cov S u < q then 1 else 0 := by
    intro S x u hxS
    by_cases huB : u ∈ B x
    · have hfilt : (insert x S).filter (fun j => u ∈ B j) = insert x (S.filter (fun j => u ∈ B j)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hjS, hjB⟩
          · left; rfl
          · right; exact ⟨hjS, hjB⟩
        · rintro (rfl | ⟨hjS, hjB⟩)
          · exact ⟨Or.inl rfl, huB⟩
          · exact ⟨Or.inr hjS, hjB⟩
      have hxnot : x ∉ S.filter (fun j => u ∈ B j) := fun h => hxS (Finset.mem_filter.mp h).1
      have hcard : cov (insert x S) u = cov S u + 1 := by
        dsimp only [cov]
        rw [hfilt, Finset.card_insert_of_notMem hxnot]
      rw [hcard]
      by_cases hlt : cov S u < q <;> simp only [huB, hlt, and_self, and_false, ↓reduceIte] <;> omega
    · have hfilt : (insert x S).filter (fun j => u ∈ B j) = S.filter (fun j => u ∈ B j) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hjS, hjB⟩
          · exact False.elim (huB hjB)
          · exact ⟨hjS, hjB⟩
        · rintro ⟨hjS, hjB⟩
          exact ⟨Or.inr hjS, hjB⟩
      have hcard : cov (insert x S) u = cov S u := by
        dsimp only [cov]; rw [hfilt]
      rw [hcard]
      simp [huB]
  have hg_eq : ∀ (S : Finset ℕ) (x : ℕ), x ∉ S →
      g S x = (U.filter (fun u => u ∈ B x ∧ cov S u < q)).card := by
    intro S x hxS
    have hsum : f (insert x S) = f S + (U.filter (fun u => u ∈ B x ∧ cov S u < q)).card := by
      dsimp only [f]
      have hstep : (∑ u ∈ U, min q (cov (insert x S) u)) =
          ∑ u ∈ U, (min q (cov S u) + if u ∈ B x ∧ cov S u < q then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => hcov_insert S x u hxS
      rw [hstep, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const]
      simp
    dsimp only [g]
    omega
  -- Choose sequence m : ℕ → ℕ for i < n
  let m : ℕ → ℕ := fun i => if hi : i < n then Classical.choose (hgreedy i hi) else 0
  have hm_spec : ∀ i < n,
      m i ∈ M ∧ m i ∉ P i ∧ P (i + 1) = insert (m i) (P i) ∧ 0 < g (P i) (m i) ∧
      ∀ j ∈ M, j ∉ P i → (g (P i) j : ℚ) * c (m i) ≤ (g (P i) (m i) : ℚ) * c j := by
    intro i hi
    simpa only [m, hi, ↓reduceDIte] using Classical.choose_spec (hgreedy i hi)
  have hP_eq_image : ∀ k ≤ n, P k = (Finset.range k).image m := by
    intro k
    induction k with
    | zero => intro _; simp [hP0]
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      rw [(hm_spec k (by omega)).2.2.1, ihk, Finset.range_add_one, Finset.image_insert]
  have hP_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ n → P i ⊆ P j := by
    intro i j hij hjn
    rw [hP_eq_image i (le_trans hij hjn), hP_eq_image j hjn]
    exact Finset.image_subset_image (Finset.range_mono hij)
  have hm_inj : Set.InjOn m (Finset.range n : Set ℕ) := by
    intro i hi j hj heq
    have hilt : i < n := Finset.mem_range.mp hi
    have hjlt : j < n := Finset.mem_range.mp hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : m i ∈ P j := by
        have h1 : m i ∈ P (i + 1) := by
          rw [(hm_spec i hilt).2.2.1]; exact Finset.mem_insert_self _ _
        exact hP_mono (Nat.succ_le_of_lt hlt) (le_of_lt hjlt) h1
      rw [heq] at hmem
      exact (hm_spec j hjlt).2.1 hmem
    · have hmem : m j ∈ P i := by
        have h1 : m j ∈ P (j + 1) := by
          rw [(hm_spec j hjlt).2.2.1]; exact Finset.mem_insert_self _ _
        exact hP_mono (Nat.succ_le_of_lt hgt) (le_of_lt hilt) h1
      rw [← heq] at hmem
      exact (hm_spec i hilt).2.1 hmem
  -- Exact saturation at P n and T
  have hsat_of_eq : ∀ S : Finset ℕ, f S = U.card * q → ∀ u ∈ U, q ≤ cov S u := by
    intro S hSf u hu
    by_contra hlt
    push Not at hlt
    have hle : ∀ v ∈ U, min q (cov S v) ≤ q := fun _ _ => min_le_left _ _
    have hstrict : min q (cov S u) < q := by omega
    have hsum_lt : (∑ v ∈ U, min q (cov S v)) < ∑ _v ∈ U, q :=
      Finset.sum_lt_sum hle ⟨u, hu, hstrict⟩
    simp at hsum_lt
    dsimp only [f] at hSf
    omega
  have hPn_sat : ∀ u ∈ U, q ≤ cov (P n) u := hsat_of_eq (P n) hPn
  have hT_sat : ∀ u ∈ U, q ≤ cov T u := hsat_of_eq T hTf
  -- For each u ∈ U, S_u has cardinality q
  let Su : ℕ → Finset ℕ := fun u => (Finset.range n).filter (fun i => u ∈ B (m i) ∧ cov (P i) u < q)
  have hSu_card_k : ∀ (u : ℕ) (k : ℕ), k ≤ n →
      min q (cov (P k) u) = ((Finset.range k).filter (fun i => u ∈ B (m i) ∧ cov (P i) u < q)).card := by
    intro u k
    induction k with
    | zero => intro _; simp [cov, hP0]
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      have hklt : k < n := by omega
      rw [(hm_spec k hklt).2.2.1, hcov_insert (P k) (m k) u (hm_spec k hklt).2.1, ihk]
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hcond : u ∈ B (m k) ∧ cov (P k) u < q
      · simp only [hcond, and_self, ↓reduceIte]
        have hnot : k ∉ (Finset.range k).filter (fun i => u ∈ B (m i) ∧ cov (P i) u < q) := by simp
        rw [Finset.card_insert_of_notMem hnot]
      · simp only [hcond, ↓reduceIte, add_zero]
  have hSu_card : ∀ u ∈ U, (Su u).card = q := by
    intro u hu
    have h := hSu_card_k u n le_rfl
    have hsat := hPn_sat u hu
    have hmin : min q (cov (P n) u) = q := min_eq_left hsat
    rw [hmin] at h
    exact h.symm
  -- Double counting: ∑ x ∈ P n, c x = ∑ u ∈ U, ∑ i ∈ Su u, price i
  let price : ℕ → ℚ := fun i => c (m i) / (g (P i) (m i) : ℚ)
  have hdouble : (∑ x ∈ P n, c x) = ∑ u ∈ U, ∑ i ∈ Su u, price i := by
    rw [hP_eq_image n le_rfl, Finset.sum_image hm_inj]
    have hterm : ∀ i ∈ Finset.range n,
        c (m i) = ∑ u ∈ U, if u ∈ B (m i) ∧ cov (P i) u < q then price i else 0 := by
      intro i hi
      have hilt : i < n := Finset.mem_range.mp hi
      have hpos : 0 < g (P i) (m i) := (hm_spec i hilt).2.2.2.1
      have hne : (g (P i) (m i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          ← hg_eq (P i) (m i) (hm_spec i hilt).2.1]
      dsimp only [price]
      field_simp [hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_filter]
  -- Construct injection φ u : Su u → T.filter (u ∈ B ·) with φ u i ∉ P i
  have hexists_phi : ∀ u ∈ U,
      ∃ φ : ℕ → ℕ,
        (∀ i ∈ Su u, φ i ∈ T ∧ u ∈ B (φ i) ∧ φ i ∉ P i) ∧
        Set.InjOn φ (Su u : Set ℕ) := by
    intro u hu
    let Tu := T.filter (fun j => u ∈ B j)
    let Su_in := (Su u).filter (fun i => m i ∈ Tu)
    let Su_out := (Su u).filter (fun i => m i ∉ Tu)
    let Tu_rem := Tu \ (Su u).image m
    have hcard_split : Su_in.card + Su_out.card = (Su u).card := by
      have hunion : Su_in ∪ Su_out = Su u := by
        ext i; simp only [Su_in, Su_out, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint Su_in Su_out := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have himg_eq : Su_in.image m = Tu ∩ (Su u).image m := by
      ext j
      simp only [Su_in, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨i, ⟨hiSu, hiTu⟩, rfl⟩
        exact ⟨hiTu, i, hiSu, rfl⟩
      · rintro ⟨hjTu, i, hiSu, rfl⟩
        exact ⟨i, ⟨hiSu, hjTu⟩, rfl⟩
    have hcard_in : (Tu ∩ (Su u).image m).card = Su_in.card := by
      rw [← himg_eq]
      refine Finset.card_image_of_injOn ?_
      exact hm_inj.mono (by
        intro i hi
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
    have hcard_rem : Su_out.card ≤ Tu_rem.card := by
      have h1 : Tu_rem.card + (Tu ∩ (Su u).image m).card = Tu.card :=
        Finset.card_sdiff_add_card_inter Tu ((Su u).image m)
      have hTu_ge : (Su u).card ≤ Tu.card := by
        rw [hSu_card u hu]
        exact hT_sat u hu
      omega
    rcases exists_inj_on_of_card_le hcard_rem with ⟨ψ, hψ_mem, hψ_inj⟩
    let φ : ℕ → ℕ := fun i => if i ∈ Su_in then m i else ψ i
    refine ⟨φ, ?_, ?_⟩
    · intro i hiSu
      have hilt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hiSu).1
      by_cases hiin : i ∈ Su_in
      · simp only [φ, hiin, ↓reduceIte]
        have hmTu : m i ∈ Tu := (Finset.mem_filter.mp hiin).2
        rcases Finset.mem_filter.mp hmTu with ⟨hmT, hmB⟩
        exact ⟨hmT, hmB, (hm_spec i hilt).2.1⟩
      · simp only [φ, hiin, ↓reduceIte]
        have hiout : i ∈ Su_out := Finset.mem_filter.mpr ⟨hiSu, fun h => hiin (Finset.mem_filter.mpr ⟨hiSu, h⟩)⟩
        have hψrem : ψ i ∈ Tu_rem := hψ_mem i hiout
        rcases Finset.mem_sdiff.mp hψrem with ⟨hψTu, hψnotimg⟩
        rcases Finset.mem_filter.mp hψTu with ⟨hψT, hψB⟩
        refine ⟨hψT, hψB, ?_⟩
        intro hmemPi
        rw [hP_eq_image i (le_of_lt hilt)] at hmemPi
        rcases Finset.mem_image.mp hmemPi with ⟨j, hjlt, hj_eq⟩
        have hjlt' : j < i := Finset.mem_range.mp hjlt
        have hjSu : j ∈ Su u := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
          · rwa [hj_eq]
          · have hsub : (P j).filter (fun x => u ∈ B x) ⊆ (P i).filter (fun x => u ∈ B x) :=
              Finset.filter_subset_filter _ (hP_mono (le_of_lt hjlt') (le_of_lt hilt))
            have hle_cov : cov (P j) u ≤ cov (P i) u := Finset.card_le_card hsub
            have hlt_i : cov (P i) u < q := (Finset.mem_filter.mp hiSu).2.2
            omega
        exact hψnotimg (Finset.mem_image.mpr ⟨j, hjSu, hj_eq⟩)
    · intro i₁ hi₁ i₂ hi₂ heq
      have hi₁' : i₁ ∈ Su u := hi₁
      have hi₂' : i₂ ∈ Su u := hi₂
      by_cases h1 : i₁ ∈ Su_in <;> by_cases h2 : i₂ ∈ Su_in
      · simp only [φ, h1, h2, ↓reduceIte] at heq
        exact hm_inj (Finset.mem_filter.mp hi₁').1 (Finset.mem_filter.mp hi₂').1 heq
      · simp only [φ, h1, h2, ↓reduceIte] at heq
        have h2out : i₂ ∈ Su_out := Finset.mem_filter.mpr ⟨hi₂', fun h => h2 (Finset.mem_filter.mpr ⟨hi₂', h⟩)⟩
        have hnot := (Finset.mem_sdiff.mp (hψ_mem i₂ h2out)).2
        exact False.elim (hnot (Finset.mem_image.mpr ⟨i₁, hi₁', heq⟩))
      · simp only [φ, h1, h2, ↓reduceIte] at heq
        have h1out : i₁ ∈ Su_out := Finset.mem_filter.mpr ⟨hi₁', fun h => h1 (Finset.mem_filter.mpr ⟨hi₁', h⟩)⟩
        have hnot := (Finset.mem_sdiff.mp (hψ_mem i₁ h1out)).2
        exact False.elim (hnot (Finset.mem_image.mpr ⟨i₂, hi₂', heq.symm⟩))
      · simp only [φ, h1, h2, ↓reduceIte] at heq
        have h1out : i₁ ∈ Su_out := Finset.mem_filter.mpr ⟨hi₁', fun h => h1 (Finset.mem_filter.mpr ⟨hi₁', h⟩)⟩
        have h2out : i₂ ∈ Su_out := Finset.mem_filter.mpr ⟨hi₂', fun h => h2 (Finset.mem_filter.mpr ⟨hi₂', h⟩)⟩
        exact hψ_inj h1out h2out heq
  let φ : ℕ → ℕ → ℕ := fun u => if hu : u ∈ U then Classical.choose (hexists_phi u hu) else fun _ => 0
  have hφ_prop : ∀ u ∈ U, ∀ i ∈ Su u, φ u i ∈ T ∧ u ∈ B (φ u i) ∧ φ u i ∉ P i := by
    intro u hu
    simpa only [φ, hu, ↓reduceDIte] using (Classical.choose_spec (hexists_phi u hu)).1
  have hφ_inj : ∀ u ∈ U, Set.InjOn (φ u) (Su u : Set ℕ) := by
    intro u hu
    simpa only [φ, hu, ↓reduceDIte] using (Classical.choose_spec (hexists_phi u hu)).2
  -- Greedy bound on each price i
  have hprice_le : ∀ u ∈ U, ∀ i ∈ Su u,
      price i ≤ c (φ u i) / (g (P i) (φ u i) : ℚ) := by
    intro u hu i hiSu
    have hilt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hiSu).1
    rcases hφ_prop u hu i hiSu with ⟨hφT, hφB, hφnotP⟩
    have hgm_pos : 0 < g (P i) (m i) := (hm_spec i hilt).2.2.2.1
    have hgφ_pos : 0 < g (P i) (φ u i) := by
      rw [hg_eq (P i) (φ u i) hφnotP]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hφB, (Finset.mem_filter.mp hiSu).2.2⟩⟩
    have hgreed := (hm_spec i hilt).2.2.2.2 (φ u i) (hTM hφT) hφnotP
    have hgm_posQ : (0 : ℚ) < (g (P i) (m i) : ℚ) := Nat.cast_pos.mpr hgm_pos
    have hgφ_posQ : (0 : ℚ) < (g (P i) (φ u i) : ℚ) := Nat.cast_pos.mpr hgφ_pos
    dsimp only [price]
    rw [div_le_div_iff₀ hgm_posQ hgφ_posQ]
    linarith
  -- Regroup over x ∈ T and apply harmonic bound for each x ∈ T
  have hregroup :
      (∑ u ∈ U, ∑ i ∈ Su u, c (φ u i) / (g (P i) (φ u i) : ℚ)) =
        ∑ x ∈ T, c x * (∑ u ∈ U, ∑ i ∈ Su u, if φ u i = x then (1 : ℚ) / (g (P i) x : ℚ) else 0) := by
    have h1 : ∀ u ∈ U, ∀ i ∈ Su u,
        c (φ u i) / (g (P i) (φ u i) : ℚ) =
          ∑ x ∈ T, if φ u i = x then c x * ((1 : ℚ) / (g (P i) x : ℚ)) else 0 := by
      intro u hu i hiSu
      have hφT : φ u i ∈ T := (hφ_prop u hu i hiSu).1
      rw [Finset.sum_ite_eq]
      simp only [hφT, ↓reduceIte]
      ring
    have hstep1 :
        (∑ u ∈ U, ∑ i ∈ Su u, c (φ u i) / (g (P i) (φ u i) : ℚ)) =
          ∑ u ∈ U, ∑ i ∈ Su u, ∑ x ∈ T, if φ u i = x then c x * ((1 : ℚ) / (g (P i) x : ℚ)) else 0 :=
      Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun i hi => h1 u hu i hi
    rw [hstep1]
    have hstep2 :
        (∑ u ∈ U, ∑ i ∈ Su u, ∑ x ∈ T, if φ u i = x then c x * ((1 : ℚ) / (g (P i) x : ℚ)) else 0) =
          ∑ u ∈ U, ∑ x ∈ T, ∑ i ∈ Su u, if φ u i = x then c x * ((1 : ℚ) / (g (P i) x : ℚ)) else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hstep2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hper_x : ∀ x ∈ T,
      (∑ u ∈ U, ∑ i ∈ Su u, if φ u i = x then (1 : ℚ) / (g (P i) x : ℚ) else 0) ≤
        ∑ r ∈ Finset.range d, (1 : ℚ) / ((r : ℚ) + 1) := by
    intro x hxT
    let Kx := U.filter (fun u => ∃ i ∈ Su u, φ u i = x)
    let idx : ℕ → ℕ := fun u =>
      if h : ∃ i ∈ Su u, φ u i = x then Classical.choose h else 0
    have hidx_spec : ∀ u ∈ Kx, idx u ∈ Su u ∧ φ u (idx u) = x := by
      intro u hu
      have hex : ∃ i ∈ Su u, φ u i = x := (Finset.mem_filter.mp hu).2
      simpa only [idx, hex, ↓reduceDIte] using Classical.choose_spec hex
    have hinner_eq :
        (∑ u ∈ U, ∑ i ∈ Su u, if φ u i = x then (1 : ℚ) / (g (P i) x : ℚ) else 0) =
          ∑ u ∈ Kx, (1 : ℚ) / (g (P (idx u)) x : ℚ) := by
      rw [show Kx = U.filter (fun u => ∃ i ∈ Su u, φ u i = x) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u hu => ?_
      by_cases hex : ∃ i ∈ Su u, φ u i = x
      · have huKx : u ∈ Kx := Finset.mem_filter.mpr ⟨hu, hex⟩
        rcases hidx_spec u huKx with ⟨hidx_mem, hidx_eq⟩
        simp only [hex, ↓reduceIte]
        have huniq : ∀ i ∈ Su u, (if φ u i = x then (1 : ℚ) / (g (P i) x : ℚ) else 0) =
            if i = idx u then (1 : ℚ) / (g (P i) x : ℚ) else 0 := by
          intro i hiSu
          by_cases hix : φ u i = x
          · have heq : i = idx u := hφ_inj u hu hiSu hidx_mem (hix.trans hidx_eq.symm)
            simp only [heq, hidx_eq, ↓reduceIte]
          · have hne : i ≠ idx u := fun h => hix (h ▸ hidx_eq)
            simp only [hix, hne, ↓reduceIte]
        rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
        simp [hidx_mem]
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun i hiSu => ?_
        have hne : φ u i ≠ x := fun h => hex ⟨i, hiSu, h⟩
        simp [hne]
    rw [hinner_eq]
    have hKx_le_d : Kx.card ≤ d := by
      have hsub : Kx ⊆ U ∩ B x := by
        intro u hu
        have huU : u ∈ U := (Finset.mem_filter.mp hu).1
        rcases hidx_spec u hu with ⟨hidx_mem, hidx_eq⟩
        have huB : u ∈ B (φ u (idx u)) := (hφ_prop u huU (idx u) hidx_mem).2.1
        rw [hidx_eq] at huB
        exact Finset.mem_inter.mpr ⟨huU, huB⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.le_sup (f := fun m => (U ∩ B m).card) (hTM hxT))
    have hKx_g : ∀ u ∈ Kx, (Kx.filter (fun v => idx u ≤ idx v)).card ≤ g (P (idx u)) x := by
      intro u hu
      have huU : u ∈ U := (Finset.mem_filter.mp hu).1
      rcases hidx_spec u hu with ⟨hidx_u, hφ_u⟩
      have hxnotP : x ∉ P (idx u) := by
        have := (hφ_prop u huU (idx u) hidx_u).2.2
        rwa [hφ_u] at this
      rw [hg_eq (P (idx u)) x hxnotP]
      refine Finset.card_le_card fun v hv => ?_
      rcases Finset.mem_filter.mp hv with ⟨hvKx, hle_idx⟩
      have hvU : v ∈ U := (Finset.mem_filter.mp hvKx).1
      rcases hidx_spec v hvKx with ⟨hidx_v, hφ_v⟩
      have hvB : v ∈ B x := by
        have := (hφ_prop v hvU (idx v) hidx_v).2.1
        rwa [hφ_v] at this
      have hidx_v_lt : idx v < n := Finset.mem_range.mp (Finset.mem_filter.mp hidx_v).1
      have hcov_le : cov (P (idx u)) v ≤ cov (P (idx v)) v :=
        Finset.card_le_card (Finset.filter_subset_filter _ (hP_mono hle_idx (le_of_lt hidx_v_lt)))
      have hcov_lt : cov (P (idx v)) v < q := (Finset.mem_filter.mp hidx_v).2.2
      exact Finset.mem_filter.mpr ⟨hvU, hvB, lt_of_le_of_lt hcov_le hcov_lt⟩
    calc
      (∑ u ∈ Kx, (1 : ℚ) / (g (P (idx u)) x : ℚ))
        ≤ ∑ r ∈ Finset.range Kx.card, (1 : ℚ) / ((r : ℚ) + 1) :=
          harmonic_bound_aux Kx.card Kx idx (fun u => g (P (idx u)) x) rfl hKx_g
      _ ≤ ∑ r ∈ Finset.range d, (1 : ℚ) / ((r : ℚ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKx_le_d)
            fun r _ _ => div_nonneg (by norm_num) (by have : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r; linarith)
  calc
    ∑ m ∈ P n, c m
      = ∑ u ∈ U, ∑ i ∈ Su u, price i := hdouble
    _ ≤ ∑ u ∈ U, ∑ i ∈ Su u, c (φ u i) / (g (P i) (φ u i) : ℚ) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun i hi => hprice_le u hu i hi
    _ = ∑ x ∈ T, c x * (∑ u ∈ U, ∑ i ∈ Su u, if φ u i = x then (1 : ℚ) / (g (P i) x : ℚ) else 0) :=
        hregroup
    _ ≤ ∑ x ∈ T, c x * (∑ r ∈ Finset.range d, (1 : ℚ) / ((r : ℚ) + 1)) :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hper_x x hx) (le_of_lt (hcpos x (hTM hx)))
    _ = (∑ x ∈ T, c x) * ∑ r ∈ Finset.range d, (1 : ℚ) / ((r : ℚ) + 1) :=
        (Finset.sum_mul T c _).symm

end Hpo18vRowPricingAux

theorem Conjectures.Goldbach.Hpo18vRowPricing : (by
  classical
  exact
    ∀ (M U : Finset ℕ) (c : ℕ → ℚ) (B : ℕ → Finset ℕ) (q n : ℕ)
      (P : ℕ → Finset ℕ), (∀ m ∈ M, 0 < c m) →
    let f := fun S : Finset ℕ => ∑ u ∈ U, min q (S.filter (fun m => u ∈ B m)).card
    let g := fun (S : Finset ℕ) (m : ℕ) => f (insert m S) - f S
    let d := M.sup (fun m => (U ∩ B m).card)
    P 0 = ∅ → f (P n) = U.card*q →
    (∀ i < n, ∃ m ∈ M, m ∉ P i ∧ P (i+1) = insert m (P i) ∧ 0 < g (P i) m ∧
      ∀ j ∈ M, j ∉ P i → (g (P i) j : ℚ)*c m ≤ (g (P i) m : ℚ)*c j) →
    ∀ T ⊆ M, f T = U.card*q →
      (∑ m ∈ P n, c m) ≤ (∑ m ∈ T, c m) * ∑ i ∈ Finset.range d, (1 : ℚ)/(i+1 : ℚ)) := by
  classical
  intro M U c B q n P hcpos f g d hP0 hPn hgreedy T hTM hTf
  exact Hpo18vRowPricingAux.row_pricing_proof M U c B q n P hcpos hP0 hPn hgreedy T hTM hTf
