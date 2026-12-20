import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz68aFit : (by
  classical
  exact
    ∀ (n : ℕ) (E : Fin n → Finset ℕ),
      let C := fun i j => ((E i ∩ E j).card : ℚ)
      let d := fun i => ((E i).card : ℚ)
      let F := fun (a : Fin n → ℚ) => ∑ i, a i * (2*d i - ∑ j, C i j * a j)
      ∃ b : Fin n → ℚ, (∀ i, 0 ≤ b i) ∧
        (∀ i, d i ≤ (∑ j, C i j * b j) ∧
          (0 < b i → d i = ∑ j, C i j * b j)) ∧
        ∀ a : Fin n → ℚ, (∀ i, 0 ≤ a i) → F a ≤ F b) := by
  classical
  intro n E C d F
  set U : Finset ℕ := (Finset.univ : Finset (Fin n)).biUnion E
  have hEsubU : ∀ i : Fin n, E i ⊆ U := fun i =>
    Finset.subset_biUnion_of_mem E (Finset.mem_univ i)
  let e : Fin n → ℕ → ℚ := fun i u => if u ∈ E i then 1 else 0
  let L : (Fin n → ℚ) → ℕ → ℚ := fun a u => ∑ i : Fin n, a i * e i u
  have hsum_e : ∀ i : Fin n, (∑ u ∈ U, e i u) = d i := by
    intro i
    dsimp only [e, d]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : U.filter (fun u => u ∈ E i) = E i := by
      ext u
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hu => hEsubU i hu
    rw [hfilt]
  have hsum_ee : ∀ i j : Fin n, (∑ u ∈ U, e i u * e j u) = C i j := by
    intro i j
    have hterm : ∀ u ∈ U, e i u * e j u = if u ∈ E i ∩ E j then (1 : ℚ) else 0 := by
      intro u _
      dsimp only [e]
      by_cases hi : u ∈ E i <;> by_cases hj : u ∈ E j <;> simp [hi, hj]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : U.filter (fun u => u ∈ E i ∩ E j) = E i ∩ E j := by
      ext u
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hu => hEsubU i (Finset.mem_inter.mp hu).1
    rw [hfilt]
  have hdot_Le : ∀ (a : Fin n → ℚ) (i : Fin n),
      (∑ u ∈ U, L a u * e i u) = ∑ j : Fin n, C i j * a j := by
    intro a i
    have h1 : (∑ u ∈ U, L a u * e i u) = ∑ u ∈ U, ∑ j : Fin n, a j * (e j u * e i u) := by
      apply Finset.sum_congr rfl
      intro u _
      dsimp only [L]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, hsum_ee j i]
    have hsym : C j i = C i j := by dsimp only [C]; rw [Finset.inter_comm]
    rw [hsym, mul_comm]
  have hsum_L : ∀ a : Fin n → ℚ, (∑ u ∈ U, L a u) = ∑ i : Fin n, a i * d i := by
    intro a
    dsimp only [L]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hsum_e i]
  have hsum_Lsq : ∀ a : Fin n → ℚ,
      (∑ u ∈ U, (L a u) ^ 2) = ∑ i : Fin n, a i * (∑ j : Fin n, C i j * a j) := by
    intro a
    have h1 : (∑ u ∈ U, (L a u) ^ 2) = ∑ u ∈ U, ∑ i : Fin n, a i * (L a u * e i u) := by
      apply Finset.sum_congr rfl
      intro u _
      have hsq : (L a u) ^ 2 = L a u * L a u := sq (L a u)
      rw [hsq]
      conv_lhs => rw [show L a u = ∑ i : Fin n, a i * e i u from rfl]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hdot_Le a i]
  have hF_eq : ∀ a : Fin n → ℚ, F a = (U.card : ℚ) - ∑ u ∈ U, (1 - L a u) ^ 2 := by
    intro a
    have hexp : (∑ u ∈ U, (1 - L a u) ^ 2) =
        (U.card : ℚ) - 2 * (∑ u ∈ U, L a u) + ∑ u ∈ U, (L a u) ^ 2 := by
      have ht : ∀ u ∈ U, (1 - L a u) ^ 2 = (1 : ℚ) - 2 * L a u + (L a u) ^ 2 := by
        intro u _; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hFexp : F a = 2 * (∑ i : Fin n, a i * d i) - ∑ i : Fin n, a i * (∑ j : Fin n, C i j * a j) := by
      dsimp only [F]
      have ht : ∀ i : Fin n, a i * (2 * d i - ∑ j : Fin n, C i j * a j) =
          2 * (a i * d i) - a i * (∑ j : Fin n, C i j * a j) := by
        intro i; ring
      simp_rw [ht]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hsum_L a, hsum_Lsq a, hFexp]
    ring
  have hdot_vL : ∀ (v : ℕ → ℚ) (S : Finset (Fin n)) (a : Fin n → ℚ),
      (∀ i, i ∉ S → a i = 0) → (∀ i ∈ S, (∑ u ∈ U, v u * e i u) = 0) →
      (∑ u ∈ U, v u * L a u) = 0 := by
    intro v S a hsupp horth
    have h1 : (∑ u ∈ U, v u * L a u) = ∑ u ∈ U, ∑ i : Fin n, a i * (v u * e i u) := by
      apply Finset.sum_congr rfl
      intro u _
      dsimp only [L]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum]
    by_cases hiS : i ∈ S
    · rw [horth i hiS, mul_zero]
    · rw [hsupp i hiS, zero_mul]
  have hproj_exists : ∀ (S : Finset (Fin n)) (v : ℕ → ℚ),
      ∃ y : Fin n → ℚ, (∀ i, i ∉ S → y i = 0) ∧
        ∀ i ∈ S, (∑ u ∈ U, (v u - L y u) * e i u) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro v
      exact ⟨fun _ => 0, fun _ _ => rfl, fun i hi => False.elim (Finset.notMem_empty i hi)⟩
    | insert i₀ S' hi₀ ih =>
      intro v
      obtain ⟨z, hz_supp, hz_orth⟩ := ih (e i₀)
      obtain ⟨y₀, hy₀_supp, hy₀_orth⟩ := ih v
      let r : ℕ → ℚ := fun u => e i₀ u - L z u
      set nr : ℚ := ∑ u ∈ U, (r u) ^ 2
      by_cases hnr : nr = 0
      · have hr0 : ∀ u ∈ U, r u = 0 := by
          intro u hu
          have hsq0 : (r u) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => sq_nonneg (r u'))).mp hnr u hu
          exact sq_eq_zero_iff.mp hsq0
        refine ⟨y₀, fun i hi => hy₀_supp i (fun h => hi (Finset.mem_insert_of_mem h)), ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS'
        · have heq : (∑ u ∈ U, (v u - L y₀ u) * e i u) = ∑ u ∈ U, (v u - L y₀ u) * L z u := by
            apply Finset.sum_congr rfl
            intro u hu
            have hru : e i u - L z u = 0 := hr0 u hu
            have : e i u = L z u := by linarith
            rw [this]
          rw [heq]
          exact hdot_vL (fun u => v u - L y₀ u) S' z hz_supp hy₀_orth
        · exact hy₀_orth i hiS'
      · set alpha : ℚ := (∑ u ∈ U, (v u - L y₀ u) * r u) / nr
        let y : Fin n → ℚ := fun i => y₀ i + alpha * ((if i = i₀ then 1 else 0) - z i)
        have hLy : ∀ u : ℕ, L y u = L y₀ u + alpha * r u := by
          intro u
          dsimp only [L, y, r]
          have hterm : ∀ i : Fin n,
              (y₀ i + alpha * ((if i = i₀ then 1 else 0) - z i)) * e i u =
                y₀ i * e i u + alpha * ((if i = i₀ then e i u else 0) - z i * e i u) := by
            intro i
            split_ifs <;> ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        have hy_supp : ∀ i, i ∉ insert i₀ S' → y i = 0 := by
          intro i hi
          have hne : i ≠ i₀ := fun h => hi (h ▸ Finset.mem_insert_self i₀ S')
          have hnotS' : i ∉ S' := fun h => hi (Finset.mem_insert_of_mem h)
          dsimp only [y]
          rw [hy₀_supp i hnotS', hz_supp i hnotS']
          simp [hne]
        have hy_orth_S' : ∀ i ∈ S', (∑ u ∈ U, (v u - L y u) * e i u) = 0 := by
          intro i hiS'
          have hsplit : (∑ u ∈ U, (v u - L y u) * e i u) =
              (∑ u ∈ U, (v u - L y₀ u) * e i u) - alpha * (∑ u ∈ U, r u * e i u) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro u _
            rw [hLy u]
            ring
          rw [hsplit, hy₀_orth i hiS', hz_orth i hiS']
          ring
        refine ⟨y, hy_supp, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS'
        · have hsplit : (∑ u ∈ U, (v u - L y u) * e i u) =
              (∑ u ∈ U, (v u - L y u) * r u) + ∑ u ∈ U, (v u - L y u) * L z u := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro u _
            dsimp only [r]
            ring
          have h1 : (∑ u ∈ U, (v u - L y u) * r u) = 0 := by
            have heq : (∑ u ∈ U, (v u - L y u) * r u) =
                (∑ u ∈ U, (v u - L y₀ u) * r u) - alpha * nr := by
              dsimp only [nr]
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro u _
              rw [hLy u]
              ring
            rw [heq]
            dsimp only [alpha]
            rw [div_mul_cancel₀ _ hnr, sub_self]
          have h2 : (∑ u ∈ U, (v u - L y u) * L z u) = 0 :=
            hdot_vL (fun u => v u - L y u) S' z hz_supp hy_orth_S'
          rw [hsplit, h1, h2, add_zero]
        · exact hy_orth_S' i hiS'
  let faceOpt : Finset (Fin n) → (Fin n → ℚ) → Prop := fun S b =>
    (∀ i, 0 ≤ b i) ∧ (∀ i, i ∉ S → b i = 0) ∧ (∀ i ∈ S, (∑ j : Fin n, C i j * b j) = d i)
  have horth_pyth : ∀ (S : Finset (Fin n)) (y a : Fin n → ℚ),
      (∀ i, i ∉ S → y i = 0) → (∀ i, i ∉ S → a i = 0) →
      (∀ i ∈ S, (∑ u ∈ U, (1 - L y u) * e i u) = 0) →
      (∑ u ∈ U, (1 - L a u) ^ 2) =
        (∑ u ∈ U, (1 - L y u) ^ 2) + ∑ u ∈ U, (L y u - L a u) ^ 2 := by
    intro S y a hy_supp ha_supp hy_orth
    have hdiff_supp : ∀ i, i ∉ S → y i - a i = 0 := by
      intro i hi; rw [hy_supp i hi, ha_supp i hi, sub_self]
    have hLdiff : ∀ u, L (fun i => y i - a i) u = L y u - L a u := by
      intro u
      dsimp only [L]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hcross : (∑ u ∈ U, (1 - L y u) * (L y u - L a u)) = 0 := by
      simp_rw [← hLdiff]
      exact hdot_vL (fun u => 1 - L y u) S (fun i => y i - a i) hdiff_supp hy_orth
    have hexp : (∑ u ∈ U, (1 - L a u) ^ 2) =
        (∑ u ∈ U, (1 - L y u) ^ 2) + 2 * (∑ u ∈ U, (1 - L y u) * (L y u - L a u)) +
        ∑ u ∈ U, (L y u - L a u) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [hexp, hcross]
    ring
  have hface_F_eq : ∀ (S : Finset (Fin n)) (b₁ b₂ : Fin n → ℚ),
      faceOpt S b₁ → faceOpt S b₂ → F b₁ = F b₂ := by
    intro S b₁ b₂ h1 h2
    have horth1 : ∀ i ∈ S, (∑ u ∈ U, (1 - L b₁ u) * e i u) = 0 := by
      intro i hi
      have hsplit : (∑ u ∈ U, (1 - L b₁ u) * e i u) = (∑ u ∈ U, e i u) - ∑ u ∈ U, L b₁ u * e i u := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _; ring
      rw [hsplit, hsum_e i, hdot_Le b₁ i, h1.2.2 i hi, sub_self]
    have horth2 : ∀ i ∈ S, (∑ u ∈ U, (1 - L b₂ u) * e i u) = 0 := by
      intro i hi
      have hsplit : (∑ u ∈ U, (1 - L b₂ u) * e i u) = (∑ u ∈ U, e i u) - ∑ u ∈ U, L b₂ u * e i u := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _; ring
      rw [hsplit, hsum_e i, hdot_Le b₂ i, h2.2.2 i hi, sub_self]
    have hp1 := horth_pyth S b₁ b₂ h1.2.1 h2.2.1 horth1
    have hp2 := horth_pyth S b₂ b₁ h2.2.1 h1.2.1 horth2
    have hnn1 : 0 ≤ ∑ u ∈ U, (L b₁ u - L b₂ u) ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
    have hnn2 : 0 ≤ ∑ u ∈ U, (L b₂ u - L b₁ u) ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
    rw [hF_eq b₁, hF_eq b₂]
    linarith
  have hface_improve : ∀ k : ℕ, ∀ b : Fin n → ℚ,
      (Finset.univ.filter (fun i => b i ≠ 0)).card = k → (∀ i, 0 ≤ b i) →
      ∃ S b', faceOpt S b' ∧ F b ≤ F b' := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hk hb_nn
      set S₁ : Finset (Fin n) := Finset.univ.filter (fun i => b i ≠ 0)
      have hb_supp : ∀ i, i ∉ S₁ → b i = 0 := by
        intro i hi
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      obtain ⟨y, hy_supp, hy_orth⟩ := hproj_exists S₁ (fun _ => 1)
      have hy_eq : ∀ i ∈ S₁, (∑ j : Fin n, C i j * y j) = d i := by
        intro i hi
        have h0 := hy_orth i hi
        have hsplit : (∑ u ∈ U, (1 - L y u) * e i u) = (∑ u ∈ U, e i u) - ∑ u ∈ U, L y u * e i u := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro u _; ring
        rw [hsplit, hsum_e i, hdot_Le y i] at h0
        linarith
      by_cases hy_nn : ∀ i, 0 ≤ y i
      · refine ⟨S₁, y, ⟨hy_nn, hy_supp, hy_eq⟩, ?_⟩
        have hp := horth_pyth S₁ y b hy_supp hb_supp hy_orth
        have hnn : 0 ≤ ∑ u ∈ U, (L y u - L b u) ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
        rw [hF_eq b, hF_eq y]
        linarith
      · have hex_neg : ∃ j : Fin n, y j < 0 := by
          by_contra hno
          apply hy_nn
          intro i
          by_contra hlt
          exact hno ⟨i, lt_of_not_ge hlt⟩
        obtain ⟨j₀, hj₀_neg⟩ := hex_neg
        set Neg : Finset (Fin n) := S₁.filter (fun j => y j < 0)
        have hj₀S₁ : j₀ ∈ S₁ := by
          by_contra hnot
          have h0 := hy_supp j₀ hnot
          linarith
        have hNeg_ne : Neg.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀S₁, hj₀_neg⟩⟩
        obtain ⟨jstar, hjstar_mem, hjstar_min⟩ :=
          Finset.exists_min_image Neg (fun j => b j / (b j - y j)) hNeg_ne
        have hjstarS₁ : jstar ∈ S₁ := (Finset.mem_filter.mp hjstar_mem).1
        have hy_star_neg : y jstar < 0 := (Finset.mem_filter.mp hjstar_mem).2
        have hb_star_pos : 0 < b jstar :=
          lt_of_le_of_ne (hb_nn jstar) (Ne.symm (Finset.mem_filter.mp hjstarS₁).2)
        have hden_star : 0 < b jstar - y jstar := by linarith
        set t : ℚ := b jstar / (b jstar - y jstar)
        have ht0 : 0 < t := div_pos hb_star_pos hden_star
        have ht1 : t < 1 := by
          dsimp only [t]
          rw [div_lt_iff₀ hden_star]
          linarith
        let b1 : Fin n → ℚ := fun i => (1 - t) * b i + t * y i
        have hb1_nn : ∀ i, 0 ≤ b1 i := by
          intro i
          by_cases hyi : 0 ≤ y i
          · dsimp only [b1]
            have h1 : 0 ≤ (1 - t) * b i := mul_nonneg (by linarith) (hb_nn i)
            have h2 : 0 ≤ t * y i := mul_nonneg ht0.le hyi
            linarith
          · have hyi_lt : y i < 0 := lt_of_not_ge hyi
            have hiS₁ : i ∈ S₁ := by
              by_contra hnot
              have h0 := hy_supp i hnot
              linarith
            have hiNeg : i ∈ Neg := Finset.mem_filter.mpr ⟨hiS₁, hyi_lt⟩
            have htle : t ≤ b i / (b i - y i) := hjstar_min i hiNeg
            have hbi_pos : 0 < b i :=
              lt_of_le_of_ne (hb_nn i) (Ne.symm (Finset.mem_filter.mp hiS₁).2)
            have hdeni : 0 < b i - y i := by linarith
            have hmul : t * (b i - y i) ≤ b i := (le_div_iff₀ hdeni).mp htle
            dsimp only [b1]
            linarith
        have hb1_star : b1 jstar = 0 := by
          dsimp only [b1, t]
          field_simp [hden_star.ne']
          ring
        have hb1_supp : ∀ i, i ∉ S₁ → b1 i = 0 := by
          intro i hi
          dsimp only [b1]
          rw [hb_supp i hi, hy_supp i hi]
          ring
        have hsub_erase : Finset.univ.filter (fun i => b1 i ≠ 0) ⊆ S₁.erase jstar := by
          intro i hi
          have hne : b1 i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hiS₁ : i ∈ S₁ := by
            by_contra hnot
            exact hne (hb1_supp i hnot)
          have hne_star : i ≠ jstar := by
            intro heq
            rw [heq] at hne
            exact hne hb1_star
          exact Finset.mem_erase.mpr ⟨hne_star, hiS₁⟩
        have hcard_lt : (Finset.univ.filter (fun i => b1 i ≠ 0)).card < k := by
          have h1 := Finset.card_le_card hsub_erase
          have h2 : (S₁.erase jstar).card = S₁.card - 1 := Finset.card_erase_of_mem hjstarS₁
          have hS₁card : S₁.card = k := hk
          have hS₁pos : 0 < S₁.card := Finset.card_pos.mpr ⟨jstar, hjstarS₁⟩
          omega
        have hFb_le_Fb1 : F b ≤ F b1 := by
          have hLb1 : ∀ u, L b1 u = (1 - t) * L b u + t * L y u := by
            intro u
            dsimp only [L, b1]
            have ht' : ∀ i : Fin n, ((1 - t) * b i + t * y i) * e i u =
                (1 - t) * (b i * e i u) + t * (y i * e i u) := by intro i; ring
            simp_rw [ht']
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hp_b := horth_pyth S₁ y b hy_supp hb_supp hy_orth
          have hp_b1 := horth_pyth S₁ y b1 hy_supp hb1_supp hy_orth
          have hdiff_b1 : (∑ u ∈ U, (L y u - L b1 u) ^ 2) =
              (1 - t) ^ 2 * ∑ u ∈ U, (L y u - L b u) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u _
            rw [hLb1 u]
            ring
          have hsq_le : (1 - t) ^ 2 ≤ 1 := by
            have h1 : 0 ≤ 1 - t := by linarith
            have h2 : 1 - t ≤ 1 := by linarith
            have h3 : (1 - t) * (1 - t) ≤ 1 * 1 := mul_le_mul h2 h2 h1 (by norm_num)
            linarith
          have hsum_nn : 0 ≤ ∑ u ∈ U, (L y u - L b u) ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
          have hmul_le : (1 - t) ^ 2 * (∑ u ∈ U, (L y u - L b u) ^ 2) ≤
              1 * ∑ u ∈ U, (L y u - L b u) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_le hsum_nn
          rw [hF_eq b, hF_eq b1]
          linarith
        obtain ⟨S', b', hface', hFb1_le⟩ :=
          ih (Finset.univ.filter (fun i => b1 i ≠ 0)).card hcard_lt b1 rfl hb1_nn
        exact ⟨S', b', hface', le_trans hFb_le_Fb1 hFb1_le⟩
  set Good : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => ∃ b, faceOpt S b)
  have hGood_ne : Good.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => 0, ?_, ?_, ?_⟩⟩
    · intro _; exact le_rfl
    · intro _ _; rfl
    · intro i hi; exact False.elim (Finset.notMem_empty i hi)
  let valOf : Finset (Fin n) → ℚ := fun S =>
    if h : ∃ b, faceOpt S b then F (Classical.choose h) else 0
  have hval_eq : ∀ (S : Finset (Fin n)) (b : Fin n → ℚ), faceOpt S b → valOf S = F b := by
    intro S b hfb
    have hex : ∃ b', faceOpt S b' := ⟨b, hfb⟩
    dsimp only [valOf]
    simp only [hex, ↓reduceDIte]
    exact hface_F_eq S (Classical.choose hex) b (Classical.choose_spec hex) hfb
  obtain ⟨Sstar, hSstar_mem, hSstar_max⟩ := Finset.exists_max_image Good valOf hGood_ne
  obtain ⟨bstar, hbstar_face⟩ := (Finset.mem_filter.mp hSstar_mem).2
  have hbstar_max : ∀ (S : Finset (Fin n)) (b : Fin n → ℚ), faceOpt S b → F b ≤ F bstar := by
    intro S b hfb
    have hSmem : S ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hfb⟩
    have hle := hSstar_max S hSmem
    rw [hval_eq S b hfb, hval_eq Sstar bstar hbstar_face] at hle
    exact hle
  have hkkt : ∀ i : Fin n, d i ≤ (∑ j, C i j * bstar j) ∧
      (0 < bstar i → d i = ∑ j, C i j * bstar j) := by
    intro i
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hstrict : (∑ j, C i j * bstar j) < d i := lt_of_not_ge hlt
      have hCb_nn : 0 ≤ ∑ j, C i j * bstar j := by
        apply Finset.sum_nonneg
        intro j _
        exact mul_nonneg (Nat.cast_nonneg _) (hbstar_face.1 j)
      have hdi_pos : 0 < d i := by linarith
      have hCii : C i i = d i := by dsimp only [C, d]; rw [Finset.inter_self]
      set delta : ℚ := d i - ∑ j, C i j * bstar j
      have hdelta_pos : 0 < delta := by dsimp only [delta]; linarith
      set eps : ℚ := delta / d i
      have heps_pos : 0 < eps := div_pos hdelta_pos hdi_pos
      let b1 : Fin n → ℚ := fun k => bstar k + if k = i then eps else 0
      have hb1_nn : ∀ k, 0 ≤ b1 k := by
        intro k
        dsimp only [b1]
        split_ifs
        · linarith [hbstar_face.1 k]
        · linarith [hbstar_face.1 k]
      have hLb1 : ∀ u, L b1 u = L bstar u + eps * e i u := by
        intro u
        dsimp only [L, b1]
        have ht : ∀ k : Fin n, (bstar k + if k = i then eps else 0) * e k u =
            bstar k * e k u + if k = i then eps * e k u else 0 := by
          intro k; split_ifs <;> ring
        simp_rw [ht]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hFb1_gt : F bstar < F b1 := by
        have h1 : (∑ u ∈ U, (1 - L b1 u) ^ 2) =
            (∑ u ∈ U, (1 - L bstar u) ^ 2) - 2 * eps * (∑ u ∈ U, (1 - L bstar u) * e i u) +
            eps ^ 2 * (∑ u ∈ U, e i u * e i u) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro u _
          rw [hLb1 u]
          ring
        have h2 : (∑ u ∈ U, (1 - L bstar u) * e i u) = delta := by
          have hsp : (∑ u ∈ U, (1 - L bstar u) * e i u) = (∑ u ∈ U, e i u) - ∑ u ∈ U, L bstar u * e i u := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro u _; ring
          rw [hsp, hsum_e i, hdot_Le bstar i]
        have h3 : (∑ u ∈ U, e i u * e i u) = d i := by rw [hsum_ee i i, hCii]
        have hdiff : F b1 - F bstar = delta ^ 2 / d i := by
          rw [hF_eq b1, hF_eq bstar, h1, h2, h3]
          dsimp only [eps]
          field_simp [hdi_pos.ne']
          ring
        have hpos : 0 < delta ^ 2 / d i := div_pos (sq_pos_of_pos hdelta_pos) hdi_pos
        linarith
      obtain ⟨S2, b2, hface2, hle2⟩ :=
        hface_improve (Finset.univ.filter (fun k => b1 k ≠ 0)).card b1 rfl hb1_nn
      have hmax2 := hbstar_max S2 b2 hface2
      linarith
    · intro hpos
      have hiS : i ∈ Sstar := by
        by_contra hnot
        have h0 := hbstar_face.2.1 i hnot
        linarith
      exact (hbstar_face.2.2 i hiS).symm
  refine ⟨bstar, hbstar_face.1, hkkt, ?_⟩
  intro a ha_nn
  have hdiff_id :
      F bstar - F a =
        (∑ u ∈ U, (L bstar u - L a u) ^ 2) +
        2 * (∑ i : Fin n, a i * ((∑ j, C i j * bstar j) - d i)) +
        2 * (∑ i : Fin n, bstar i * (d i - ∑ j, C i j * bstar j)) := by
    have hdot_ab : (∑ u ∈ U, L a u * L bstar u) = ∑ i : Fin n, a i * (∑ j, C i j * bstar j) := by
      have h1 : (∑ u ∈ U, L a u * L bstar u) = ∑ u ∈ U, ∑ i : Fin n, a i * (L bstar u * e i u) := by
        apply Finset.sum_congr rfl
        intro u _
        conv_lhs => rw [show L a u = ∑ i : Fin n, a i * e i u from rfl]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, hdot_Le bstar i]
    have hsq_exp : (∑ u ∈ U, (L bstar u - L a u) ^ 2) =
        (∑ u ∈ U, (L bstar u) ^ 2) - 2 * (∑ u ∈ U, L a u * L bstar u) + ∑ u ∈ U, (L a u) ^ 2 := by
      have ht : ∀ u ∈ U, (L bstar u - L a u) ^ 2 =
          (L bstar u) ^ 2 - 2 * (L a u * L bstar u) + (L a u) ^ 2 := by intro u _; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hF_exp : ∀ x : Fin n → ℚ,
        F x = 2 * (∑ i : Fin n, x i * d i) - ∑ i : Fin n, x i * (∑ j, C i j * x j) := by
      intro x
      dsimp only [F]
      have ht : ∀ i : Fin n, x i * (2 * d i - ∑ j, C i j * x j) =
          2 * (x i * d i) - x i * (∑ j, C i j * x j) := by intro i; ring
      simp_rw [ht]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : (∑ i : Fin n, a i * ((∑ j, C i j * bstar j) - d i)) =
        (∑ i : Fin n, a i * (∑ j, C i j * bstar j)) - ∑ i : Fin n, a i * d i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hs2 : (∑ i : Fin n, bstar i * (d i - ∑ j, C i j * bstar j)) =
        (∑ i : Fin n, bstar i * d i) - ∑ i : Fin n, bstar i * (∑ j, C i j * bstar j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsq_exp, hsum_Lsq bstar, hsum_Lsq a, hdot_ab, hF_exp bstar, hF_exp a, hs1, hs2]
    ring
  have h1 : 0 ≤ ∑ u ∈ U, (L bstar u - L a u) ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin n, a i * ((∑ j, C i j * bstar j) - d i) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (ha_nn i) (by linarith [(hkkt i).1])
  have h3 : (∑ i : Fin n, bstar i * (d i - ∑ j, C i j * bstar j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h0 : bstar i = 0
    · rw [h0, zero_mul]
    · have hpos : 0 < bstar i := lt_of_le_of_ne (hbstar_face.1 i) (Ne.symm h0)
      rw [← (hkkt i).2 hpos, sub_self, mul_zero]
  linarith
