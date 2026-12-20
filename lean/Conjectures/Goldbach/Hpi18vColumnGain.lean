import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma finset_cauchy_schwarz {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
      2 * ((∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    have h1 : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
        (∑ i ∈ s, ∑ j ∈ s, (f i) ^ 2 * (g j) ^ 2)
        - 2 * (∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j))
        + (∑ i ∈ s, ∑ j ∈ s, (f j) ^ 2 * (g i) ^ 2) := by
      have ha : ∀ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
          (∑ j ∈ s, (f i) ^ 2 * (g j) ^ 2)
          - 2 * (∑ j ∈ s, (f i * g i) * (f j * g j))
          + (∑ j ∈ s, (f j) ^ 2 * (g i) ^ 2) := by
        intro i _
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hp1 : ∑ i ∈ s, ∑ j ∈ s, (f i) ^ 2 * (g j) ^ 2 =
        (∑ i ∈ s, (f i) ^ 2) * (∑ j ∈ s, (g j) ^ 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    have hp2 : ∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j) =
        (∑ i ∈ s, f i * g i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    have hp3 : ∑ i ∈ s, ∑ j ∈ s, (f j) ^ 2 * (g i) ^ 2 =
        (∑ i ∈ s, (f i) ^ 2) * (∑ j ∈ s, (g j) ^ 2) := by
      rw [Finset.sum_comm]
      exact hp1
    rw [h1, hp1, hp2, hp3]
    ring
  linarith

private lemma mul_abs_bound {a b g ρ : ℝ} (hg : |g| ≤ ρ) :
    -(ρ * ((a ^ 2 + b ^ 2) / 2)) ≤ a * b * g := by
  have hab : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    rw [abs_mul]
    have hsq : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  have h1 : |a * b * g| ≤ ρ * ((a ^ 2 + b ^ 2) / 2) := by
    rw [abs_mul]
    calc |a * b| * |g| ≤ ((a ^ 2 + b ^ 2) / 2) * ρ :=
          mul_le_mul hab hg (abs_nonneg g) (by nlinarith)
      _ = ρ * ((a ^ 2 + b ^ 2) / 2) := mul_comm _ _
  have h2 := neg_abs_le (a * b * g)
  linarith

theorem Conjectures.Goldbach.Hpi18vColumnGain : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (v : ℕ → ℕ → ℝ),
    let R := fun (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) => 1 - ∑ i ∈ S, a i * v i x
    let E := fun (S : Finset ℕ) (a : ℕ → ℝ) => ∑ x ∈ X, (R S a x)^2

    ∀ (k : ℕ) (ρ : ℝ), 0 < k → 0 ≤ ρ →
    let δ : ℝ := 1 - (2*(k : ℝ)-1)*ρ
    0 < δ → (∀ i ∈ I, (∑ x ∈ X, (v i x)^2) = 1) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → |∑ x ∈ X, v i x * v j x| ≤ ρ) →
    ∀ F : Finset ℕ → ℝ,
    (∀ U : Finset ℕ, U ⊆ I → (∃ a : ℕ → ℝ, E U a = F U) ∧
      (∀ b : ℕ → ℝ, F U ≤ E U b)) →
    ∀ S T : Finset ℕ, S ⊆ I → T ⊆ I → S.card ≤ k → T.card ≤ k →
    F T < F S → ∃ i ∈ T \ S, δ * (F S - F T) ≤ (k : ℝ) * (F S - F (insert i S))) := by
  classical
  dsimp only
  intro X I v k ρ hk hρ hδ hnorm hgram F hF S T hSI hTI hScard hTcard hFTlt
  let R := fun (U : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) => 1 - ∑ i ∈ U, a i * v i x
  let E := fun (U : Finset ℕ) (a : ℕ → ℝ) => ∑ x ∈ X, (R U a x) ^ 2
  let δ : ℝ := 1 - (2 * (k : ℝ) - 1) * ρ
  obtain ⟨⟨aS, haS⟩, hSmin⟩ := hF S hSI
  obtain ⟨⟨aT, haT⟩, hTmin⟩ := hF T hTI
  -- 1. First-order optimality of aS on S: ⟨rS, v_i⟩ = 0 for all i ∈ S
  have horthS : ∀ i ∈ S, (∑ x ∈ X, R S aS x * v i x) = 0 := by
    intro i hi
    let g : ℝ := ∑ x ∈ X, R S aS x * v i x
    let b : ℕ → ℝ := fun j => if j = i then aS i + g else aS j
    have hRb : ∀ x : ℕ, R S b x = R S aS x - g * v i x := by
      intro x
      simp only [R]
      have hdiff : ∑ j ∈ S, b j * v j x = (∑ j ∈ S, aS j * v j x) + g * v i x := by
        rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase S _ hi]
        have heq : ∑ j ∈ S.erase i, b j * v j x = ∑ j ∈ S.erase i, aS j * v j x := by
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [b, hji]
        rw [heq]
        simp only [b, ↓reduceIte]
        ring
      rw [hdiff]
      ring
    have hEb : E S b = E S aS - g ^ 2 := by
      simp only [E]
      calc ∑ x ∈ X, (R S b x) ^ 2
          = ∑ x ∈ X, ((R S aS x) ^ 2 - 2 * g * (R S aS x * v i x) + g ^ 2 * (v i x) ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hRb x]
            ring
        _ = (∑ x ∈ X, (R S aS x) ^ 2) - 2 * g * (∑ x ∈ X, R S aS x * v i x) +
              g ^ 2 * (∑ x ∈ X, (v i x) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (∑ x ∈ X, (R S aS x) ^ 2) - 2 * g * g + g ^ 2 * 1 := by
            rw [hnorm i (hSI hi)]
        _ = (∑ x ∈ X, (R S aS x) ^ 2) - g ^ 2 := by ring
    have hle : E S aS ≤ E S b := by
      have haS' : E S aS = F S := haS
      rw [haS']
      exact hSmin b
    have hg2 : g ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm hg2 (sq_nonneg g))
  -- 2. Single-column gain: for i ∈ T \ S, ⟨rS, v_i⟩^2 ≤ F S - F (insert i S)
  have hstep : ∀ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2 ≤ F S - F (insert i S) := by
    intro i hi
    have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    let g : ℝ := ∑ x ∈ X, R S aS x * v i x
    let b : ℕ → ℝ := fun j => if j = i then g else aS j
    have hRb : ∀ x : ℕ, R (insert i S) b x = R S aS x - g * v i x := by
      intro x
      simp only [R]
      rw [Finset.sum_insert hiS]
      have heq : ∑ j ∈ S, b j * v j x = ∑ j ∈ S, aS j * v j x := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := fun h => hiS (h ▸ hj)
        simp [b, hji]
      rw [heq]
      simp only [b, ↓reduceIte]
      ring
    have hEb : E (insert i S) b = F S - g ^ 2 := by
      simp only [E]
      calc ∑ x ∈ X, (R (insert i S) b x) ^ 2
          = ∑ x ∈ X, ((R S aS x) ^ 2 - 2 * g * (R S aS x * v i x) + g ^ 2 * (v i x) ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hRb x]
            ring
        _ = (∑ x ∈ X, (R S aS x) ^ 2) - 2 * g * (∑ x ∈ X, R S aS x * v i x) +
              g ^ 2 * (∑ x ∈ X, (v i x) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = F S - 2 * g * g + g ^ 2 * 1 := by
            rw [show (∑ x ∈ X, (R S aS x) ^ 2) = F S from haS, hnorm i (hTI hiT)]
        _ = F S - g ^ 2 := by ring
    have hsub : insert i S ⊆ I := Finset.insert_subset_iff.mpr ⟨hTI hiT, hSI⟩
    have hmin_ins : F (insert i S) ≤ E (insert i S) b := (hF (insert i S) hsub).2 b
    linarith
  -- 3. T \ S is nonempty
  have hTSne : (T \ S).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    let b : ℕ → ℝ := fun j => if j ∈ T then aT j else 0
    have hRb : ∀ x : ℕ, R S b x = R T aT x := by
      intro x
      simp only [R]
      congr 1
      calc ∑ j ∈ S, b j * v j x
          = ∑ j ∈ S, if j ∈ T then aT j * v j x else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j ∈ T <;> simp [b, hj]
        _ = ∑ j ∈ S.filter (fun j => j ∈ T), aT j * v j x := by
            rw [Finset.sum_filter]
        _ = ∑ j ∈ T, aT j * v j x := by
            congr 1
            ext j
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hemp h, h⟩⟩
    have hEb : E S b = F T := by
      rw [← haT]
      exact Finset.sum_congr rfl (fun x _ => by rw [hRb x])
    have hle : F S ≤ F T := by rw [← hEb]; exact hSmin b
    linarith
  -- 4. Difference vector u = rS - rT = ∑_{i ∈ U} c_i v_i where U = S ∪ T
  let U : Finset ℕ := S ∪ T
  have hUI : U ⊆ I := Finset.union_subset hSI hTI
  have hUcard : U.card ≤ 2 * k := by
    have h1 := Finset.card_union_le S T
    dsimp only [U]
    omega
  have hUne : U.Nonempty := by
    obtain ⟨i0, hi0⟩ := hTSne
    exact ⟨i0, Finset.mem_union_right S (Finset.mem_sdiff.mp hi0).1⟩
  let c : ℕ → ℝ := fun i => (if i ∈ T then aT i else 0) - (if i ∈ S then aS i else 0)
  let u : ℕ → ℝ := fun x => R S aS x - R T aT x
  have hu_eq : ∀ x : ℕ, u x = ∑ i ∈ U, c i * v i x := by
    intro x
    have hS_ext : ∑ i ∈ S, aS i * v i x = ∑ i ∈ U, (if i ∈ S then aS i else 0) * v i x := by
      rw [show (∑ i ∈ U, (if i ∈ S then aS i else 0) * v i x) =
          ∑ i ∈ U, if i ∈ S then aS i * v i x else 0 from
        Finset.sum_congr rfl (fun i _ => by by_cases h : i ∈ S <;> simp [h])]
      rw [← Finset.sum_filter]
      symm
      congr 1
      ext i
      simp only [Finset.mem_filter, U, Finset.mem_union]
      exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
    have hT_ext : ∑ i ∈ T, aT i * v i x = ∑ i ∈ U, (if i ∈ T then aT i else 0) * v i x := by
      rw [show (∑ i ∈ U, (if i ∈ T then aT i else 0) * v i x) =
          ∑ i ∈ U, if i ∈ T then aT i * v i x else 0 from
        Finset.sum_congr rfl (fun i _ => by by_cases h : i ∈ T <;> simp [h])]
      rw [← Finset.sum_filter]
      symm
      congr 1
      ext i
      simp only [Finset.mem_filter, U, Finset.mem_union]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
    simp only [u, R]
    rw [hS_ext, hT_ext]
    have hsub : (∑ i ∈ U, (if i ∈ T then aT i else 0) * v i x) -
        (∑ i ∈ U, (if i ∈ S then aS i else 0) * v i x) = ∑ i ∈ U, c i * v i x := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [c]
      ring
    linarith
  -- 5. Gershgorin lower bound: δ * ∑_{i ∈ T \ S} c_i^2 ≤ ∑_{x ∈ X} (u x)^2
  let unorm2 : ℝ := ∑ x ∈ X, (u x) ^ 2
  have hunorm_ge : δ * (∑ i ∈ T \ S, (c i) ^ 2) ≤ unorm2 := by
    have hexp : unorm2 = (∑ i ∈ U, (c i) ^ 2) +
        ∑ i ∈ U, ∑ j ∈ U.erase i, c i * c j * (∑ x ∈ X, v i x * v j x) := by
      have hsq : unorm2 = ∑ i ∈ U, ∑ j ∈ U, c i * c j * (∑ x ∈ X, v i x * v j x) := by
        calc unorm2 = ∑ x ∈ X, (∑ i ∈ U, c i * v i x) * (∑ j ∈ U, c j * v j x) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [hu_eq x, sq]
          _ = ∑ x ∈ X, ∑ i ∈ U, ∑ j ∈ U, c i * c j * (v i x * v j x) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
          _ = ∑ i ∈ U, ∑ x ∈ X, ∑ j ∈ U, c i * c j * (v i x * v j x) := Finset.sum_comm
          _ = ∑ i ∈ U, ∑ j ∈ U, ∑ x ∈ X, c i * c j * (v i x * v j x) := by
              apply Finset.sum_congr rfl
              intro i _
              exact Finset.sum_comm
          _ = ∑ i ∈ U, ∑ j ∈ U, c i * c j * (∑ x ∈ X, v i x * v j x) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              rw [← Finset.mul_sum]
      rw [hsq]
      have hsplit : ∀ i ∈ U, ∑ j ∈ U, c i * c j * (∑ x ∈ X, v i x * v j x) =
          (c i) ^ 2 + ∑ j ∈ U.erase i, c i * c j * (∑ x ∈ X, v i x * v j x) := by
        intro i hi
        rw [← Finset.add_sum_erase U _ hi]
        congr 1
        have hv2 : ∑ x ∈ X, v i x * v i x = 1 := by
          simpa [sq] using hnorm i (hUI hi)
        rw [hv2]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hoff : -(ρ * ((U.card : ℝ) - 1) * (∑ i ∈ U, (c i) ^ 2)) ≤
        ∑ i ∈ U, ∑ j ∈ U.erase i, c i * c j * (∑ x ∈ X, v i x * v j x) := by
      have hpt : ∀ i ∈ U,
          ∑ j ∈ U.erase i, -(ρ * (((c i) ^ 2 + (c j) ^ 2) / 2)) ≤
            ∑ j ∈ U.erase i, c i * c j * (∑ x ∈ X, v i x * v j x) := by
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hjU : j ∈ U := (Finset.mem_erase.mp hj).2
        exact mul_abs_bound (hgram i (hUI hi) j (hUI hjU) hji)
      have hsum_le := Finset.sum_le_sum hpt
      have hcalc : ∑ i ∈ U, ∑ j ∈ U.erase i, -(ρ * (((c i) ^ 2 + (c j) ^ 2) / 2)) =
          -(ρ * ((U.card : ℝ) - 1) * (∑ i ∈ U, (c i) ^ 2)) := by
        have hinner : ∀ i ∈ U,
            ∑ j ∈ U.erase i, -(ρ * (((c i) ^ 2 + (c j) ^ 2) / 2)) =
              -(ρ / 2) * (((U.card : ℝ) - 1) * (c i) ^ 2 + ((∑ j ∈ U, (c j) ^ 2) - (c i) ^ 2)) := by
          intro i hi
          have hcard_er : ((U.erase i).card : ℝ) = (U.card : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.one_le_card.mpr ⟨i, hi⟩), Nat.cast_one]
          have h1 : ∑ j ∈ U.erase i, -(ρ * (((c i) ^ 2 + (c j) ^ 2) / 2)) =
              -(ρ / 2) * ((∑ _j ∈ U.erase i, (c i) ^ 2) + ∑ j ∈ U.erase i, (c j) ^ 2) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          have h2 : ∑ _j ∈ U.erase i, (c i) ^ 2 = ((U.card : ℝ) - 1) * (c i) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_er]
          have h3 : ∑ j ∈ U.erase i, (c j) ^ 2 = (∑ j ∈ U, (c j) ^ 2) - (c i) ^ 2 := by
            have := Finset.add_sum_erase U (fun j => (c j) ^ 2) hi
            linarith
          rw [h1, h2, h3]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      linarith
    have hUreal : (U.card : ℝ) - 1 ≤ 2 * (k : ℝ) - 1 := by
      have : (U.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hUcard
      linarith
    have hc2_nonneg : 0 ≤ ∑ i ∈ U, (c i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hδ_le : δ * (∑ i ∈ U, (c i) ^ 2) ≤ unorm2 := by
      have h1 : ρ * ((U.card : ℝ) - 1) ≤ ρ * (2 * (k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hUreal hρ
      have h2 : ρ * ((U.card : ℝ) - 1) * (∑ i ∈ U, (c i) ^ 2) ≤
          ρ * (2 * (k : ℝ) - 1) * (∑ i ∈ U, (c i) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hc2_nonneg
      dsimp only [δ]
      linarith
    have hsub_c : ∑ i ∈ T \ S, (c i) ^ 2 ≤ ∑ i ∈ U, (c i) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_union_right S (Finset.mem_sdiff.mp hi).1
      · intro _ _ _
        exact sq_nonneg _
    exact (mul_le_mul_of_nonneg_left hsub_c hδ.le).trans hδ_le
  -- 6. Inner product ⟨rS, u⟩ = ∑_{i ∈ T \ S} c_i ⟨rS, v_i⟩
  let ip : ℝ := ∑ x ∈ X, R S aS x * u x
  have hip_alg : 2 * ip = (F S - F T) + unorm2 := by
    have h1 : 2 * ip = ∑ x ∈ X, ((R S aS x) ^ 2 - (R T aT x) ^ 2 + (u x) ^ 2) := by
      simp only [ip, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [u]
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [show (∑ x ∈ X, (R S aS x) ^ 2) = F S from haS,
        show (∑ x ∈ X, (R T aT x) ^ 2) = F T from haT]
  have hip_sq : (F S - F T) * unorm2 ≤ ip ^ 2 := by
    have hsq : 0 ≤ ((F S - F T) - unorm2) ^ 2 := sq_nonneg _
    have h4 : 4 * ip ^ 2 = ((F S - F T) + unorm2) ^ 2 := by rw [← hip_alg]; ring
    linarith [show ((F S - F T) + unorm2) ^ 2 - ((F S - F T) - unorm2) ^ 2 =
      4 * ((F S - F T) * unorm2) by ring]
  have hip_sum : ip = ∑ i ∈ T \ S, c i * (∑ x ∈ X, R S aS x * v i x) := by
    have hUpart : U = S ∪ (T \ S) := by
      ext i; simp only [U, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
    calc ip = ∑ x ∈ X, ∑ i ∈ U, c i * (R S aS x * v i x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hu_eq x, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ i ∈ U, c i * (∑ x ∈ X, R S aS x * v i x) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum]
      _ = (∑ i ∈ S, c i * (∑ x ∈ X, R S aS x * v i x)) +
            ∑ i ∈ T \ S, c i * (∑ x ∈ X, R S aS x * v i x) := by
          rw [hUpart, Finset.sum_union hdisj]
      _ = 0 + ∑ i ∈ T \ S, c i * (∑ x ∈ X, R S aS x * v i x) := by
          congr 1
          exact Finset.sum_eq_zero (fun i hi => by rw [horthS i hi, mul_zero])
      _ = ∑ i ∈ T \ S, c i * (∑ x ∈ X, R S aS x * v i x) := zero_add _
  have hcs : ip ^ 2 ≤ (∑ i ∈ T \ S, (c i) ^ 2) * (∑ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2) := by
    rw [hip_sum]
    exact finset_cauchy_schwarz (T \ S) c (fun i => ∑ x ∈ X, R S aS x * v i x)
  -- 7. unorm2 > 0
  have hunorm_pos : 0 < unorm2 := by
    have hge0 : 0 ≤ unorm2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rcases lt_or_eq_of_le hge0 with hpos | heq0
    · exact hpos
    · exfalso
      have hu0 : ∀ x ∈ X, u x = 0 := fun x hx =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (u z))).mp heq0.symm x hx)
      have hEQ : F S = F T := by
        rw [← haS, ← haT]
        apply Finset.sum_congr rfl
        intro x hx
        have := hu0 x hx
        simp only [u] at this
        have hrx : R S aS x = R T aT x := by linarith
        change (R S aS x) ^ 2 = (R T aT x) ^ 2
        rw [hrx]
      linarith
  -- 8. Cancel unorm2 > 0 and pick max i ∈ T \ S
  have hsum_gain : δ * (F S - F T) ≤ ∑ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2 := by
    have hmul : δ * (F S - F T) * unorm2 ≤
        unorm2 * (∑ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2) := by
      have hg0 : 0 ≤ ∑ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc δ * (F S - F T) * unorm2
          = δ * ((F S - F T) * unorm2) := by ring
        _ ≤ δ * ip ^ 2 := mul_le_mul_of_nonneg_left hip_sq hδ.le
        _ ≤ δ * ((∑ i ∈ T \ S, (c i) ^ 2) * (∑ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hδ.le
        _ = (δ * ∑ i ∈ T \ S, (c i) ^ 2) * (∑ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2) := by ring
        _ ≤ unorm2 * (∑ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2) :=
            mul_le_mul_of_nonneg_right hunorm_ge hg0
    nlinarith
  obtain ⟨i₀, hi₀, himax⟩ :=
    Finset.exists_max_image (T \ S) (fun i => (∑ x ∈ X, R S aS x * v i x) ^ 2) hTSne
  refine ⟨i₀, hi₀, ?_⟩
  have hsum_le_card : ∑ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2 ≤
      ((T \ S).card : ℝ) * (∑ x ∈ X, R S aS x * v i₀ x) ^ 2 := by
    calc ∑ i ∈ T \ S, (∑ x ∈ X, R S aS x * v i x) ^ 2
        ≤ ∑ _i ∈ T \ S, (∑ x ∈ X, R S aS x * v i₀ x) ^ 2 :=
          Finset.sum_le_sum (fun i hi => himax i hi)
      _ = ((T \ S).card : ℝ) * (∑ x ∈ X, R S aS x * v i₀ x) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le_k : ((T \ S).card : ℝ) ≤ (k : ℝ) := by
    have : (T \ S).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hTcard
    exact_mod_cast this
  have hstep0 := hstep i₀ hi₀
  have hsq0 : 0 ≤ (∑ x ∈ X, R S aS x * v i₀ x) ^ 2 := sq_nonneg _
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.zero_le k)
  calc δ * (F S - F T)
      ≤ ((T \ S).card : ℝ) * (∑ x ∈ X, R S aS x * v i₀ x) ^ 2 := hsum_gain.trans hsum_le_card
    _ ≤ (k : ℝ) * (∑ x ∈ X, R S aS x * v i₀ x) ^ 2 := mul_le_mul_of_nonneg_right hcard_le_k hsq0
    _ ≤ (k : ℝ) * (F S - F (insert i₀ S)) := mul_le_mul_of_nonneg_left hstep0 hk0
