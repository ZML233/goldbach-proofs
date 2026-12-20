import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

private lemma my_sum_comm {α β M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (f : α → β → M) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => (Finset.sum_insert (f := fun x => f x b) ha).symm

private lemma sum_mem_eq_univ_ite {n : ℕ} (S : Finset (Fin n)) (g : Fin n → ℚ) :
    (∑ i ∈ S, g i) = ∑ i : Fin n, if i ∈ S then g i else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

private lemma card_filter_subset_nat {n k : ℕ} (T : Finset (Fin n)) (hk : T.card ≤ k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)).card =
      (n - T.card).choose (k - T.card) := by
  classical
  set A := (Finset.univ : Finset (Fin n)).powersetCard k
  set C := (Finset.univ \ T).powersetCard (k - T.card)
  have hbij : (A.filter (fun S => T ⊆ S)).card = C.card := by
    apply Finset.card_bij (fun S _ => S \ T)
    · intro S hS
      have hS' := Finset.mem_filter.mp hS
      have hSk : S.card = k := (Finset.mem_powersetCard.mp hS'.1).2
      have hTS : T ⊆ S := hS'.2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, hSk]
    · intro S1 hS1 S2 hS2 heq
      have h1 : T ⊆ S1 := (Finset.mem_filter.mp hS1).2
      have h2 : T ⊆ S2 := (Finset.mem_filter.mp hS2).2
      calc
        S1 = (S1 \ T) ∪ T := (Finset.sdiff_union_of_subset h1).symm
        _ = (S2 \ T) ∪ T := by rw [heq]
        _ = S2 := Finset.sdiff_union_of_subset h2
    · intro U hU
      have hU' := Finset.mem_powersetCard.mp hU
      have hdisj : Disjoint U T := by
        rw [Finset.disjoint_left]
        intro x hxU hxT
        exact (Finset.mem_sdiff.mp (hU'.1 hxU)).2 hxT
      refine ⟨U ∪ T, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hU'.2]
        omega
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxU | hxT, hxnT⟩
          · exact hxU
          · exact (hxnT hxT).elim
        · intro hxU
          exact ⟨Or.inl hxU, fun hxT => Finset.disjoint_left.mp hdisj hxU hxT⟩
  rw [hbij]
  have hcardU : (Finset.univ \ T : Finset (Fin n)).card = n - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_powersetCard, hcardU]

private lemma choose_mul_choose_eq {n k m : ℕ} (hmk : m ≤ k) :
    n.choose m * (n - m).choose (k - m) = n.choose k * k.choose m := by
  classical
  set A := (Finset.univ : Finset (Fin n)).powersetCard k
  set B := (Finset.univ : Finset (Fin n)).powersetCard m
  have hA : A.card = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hB : B.card = n.choose m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hL : (∑ T ∈ B, ∑ S ∈ A, if T ⊆ S then 1 else 0) = n.choose m * (n - m).choose (k - m) := by
    have hterm : ∀ T ∈ B, (∑ S ∈ A, if T ⊆ S then 1 else 0) = (n - m).choose (k - m) := by
      intro T hT
      have hTm : T.card = m := (Finset.mem_powersetCard.mp hT).2
      rw [← Finset.card_filter, card_filter_subset_nat T (by omega), hTm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.nsmul_eq_mul, hB]
  have hR : (∑ S ∈ A, ∑ T ∈ B, if T ⊆ S then 1 else 0) = n.choose k * k.choose m := by
    have hterm : ∀ S ∈ A, (∑ T ∈ B, if T ⊆ S then 1 else 0) = k.choose m := by
      intro S hS
      have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [← Finset.card_filter]
      have hfilt : B.filter (fun T => T ⊆ S) = S.powersetCard m := by
        ext T
        simp only [B, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        tauto
      rw [hfilt, Finset.card_powersetCard, hSk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.nsmul_eq_mul, hA]
  rw [← hL, my_sum_comm, hR]

private lemma sum_subset_indicator {n k : ℕ} (T : Finset (Fin n)) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      if T ⊆ S then (1 : ℚ) else 0) =
      (((Finset.univ : Finset (Fin n)).powersetCard k).card : ℚ) *
        ((Nat.choose k T.card : ℚ) / Nat.choose n T.card) := by
  classical
  set A := (Finset.univ : Finset (Fin n)).powersetCard k
  have hA : A.card = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hTn : T.card ≤ n := by
    calc
      T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ T
      _ = n := Fintype.card_fin n
  have hsum : (∑ S ∈ A, if T ⊆ S then (1 : ℚ) else 0) = ((A.filter (fun S => T ⊆ S)).card : ℚ) := by
    rw [Finset.sum_boole]
  rw [hsum]
  by_cases hTk : T.card ≤ k
  · rw [card_filter_subset_nat T hTk, hA]
    have hpos : 0 < n.choose T.card := Nat.choose_pos hTn
    have hne : (n.choose T.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    have hnat : n.choose T.card * (n - T.card).choose (k - T.card) =
        n.choose k * k.choose T.card := choose_mul_choose_eq hTk
    have hq : (n.choose T.card : ℚ) * ((n - T.card).choose (k - T.card) : ℚ) =
        (n.choose k : ℚ) * (k.choose T.card : ℚ) := by
      exact_mod_cast hnat
    field_simp [hne]
    rw [mul_comm, hq]
  · have hlt : k < T.card := Nat.lt_of_not_ge hTk
    have hempty : A.filter (fun S => T ⊆ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hTS
      have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hle := Finset.card_le_card hTS
      omega
    rw [hempty, Finset.card_empty, Nat.choose_eq_zero_of_lt hlt]
    simp

private lemma sum_A_one {n k : ℕ} (f : Fin n → ℚ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ S, f i) =
      ∑ i : Fin n, f i *
        ((((Finset.univ : Finset (Fin n)).powersetCard k).card : ℚ) *
          ((Nat.choose k 1 : ℚ) / Nat.choose n 1)) := by
  classical
  set A := (Finset.univ : Finset (Fin n)).powersetCard k
  have h1 : (∑ S ∈ A, ∑ i ∈ S, f i) =
      ∑ S ∈ A, ∑ i : Fin n, f i * (if ({i} : Finset (Fin n)) ⊆ S then (1 : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [sum_mem_eq_univ_ite S]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.singleton_subset_iff]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [h1, my_sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, sum_subset_indicator {i}, Finset.card_singleton]

private lemma sum_A_two {n k : ℕ} (f : Fin n → Fin n → ℚ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ S, ∑ j ∈ S, f i j) =
      ∑ i : Fin n, ∑ j : Fin n, f i j *
        ((((Finset.univ : Finset (Fin n)).powersetCard k).card : ℚ) *
          ((Nat.choose k ({i, j} : Finset (Fin n)).card : ℚ) /
            Nat.choose n ({i, j} : Finset (Fin n)).card)) := by
  classical
  set A := (Finset.univ : Finset (Fin n)).powersetCard k
  have h1 : (∑ S ∈ A, ∑ i ∈ S, ∑ j ∈ S, f i j) =
      ∑ S ∈ A, ∑ i : Fin n, ∑ j : Fin n,
        f i j * (if ({i, j} : Finset (Fin n)) ⊆ S then (1 : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [sum_mem_eq_univ_ite S]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      rw [sum_mem_eq_univ_ite S]
      apply Finset.sum_congr rfl
      intro j _
      have hsub : ({i, j} : Finset (Fin n)) ⊆ S ↔ j ∈ S := by
        simp [Finset.insert_subset_iff, hi]
      by_cases hj : j ∈ S <;> simp [hsub, hj]
    · simp only [hi, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hns : ¬({i, j} : Finset (Fin n)) ⊆ S := by
        simp [Finset.insert_subset_iff, hi]
      simp [hns]
  rw [h1, my_sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [my_sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, sum_subset_indicator ({i, j} : Finset (Fin n))]

private lemma sum_A_three {n k : ℕ} (f : Fin n → Fin n → Fin n → ℚ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ r ∈ S, ∑ i ∈ S, ∑ j ∈ S, f r i j) =
      ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, f r i j *
        ((((Finset.univ : Finset (Fin n)).powersetCard k).card : ℚ) *
          ((Nat.choose k ({r, i, j} : Finset (Fin n)).card : ℚ) /
            Nat.choose n ({r, i, j} : Finset (Fin n)).card)) := by
  classical
  set A := (Finset.univ : Finset (Fin n)).powersetCard k
  have h1 : (∑ S ∈ A, ∑ r ∈ S, ∑ i ∈ S, ∑ j ∈ S, f r i j) =
      ∑ S ∈ A, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        f r i j * (if ({r, i, j} : Finset (Fin n)) ⊆ S then (1 : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [sum_mem_eq_univ_ite S]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte]
      rw [sum_mem_eq_univ_ite S]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        rw [sum_mem_eq_univ_ite S]
        apply Finset.sum_congr rfl
        intro j _
        have hsub : ({r, i, j} : Finset (Fin n)) ⊆ S ↔ j ∈ S := by
          simp [Finset.insert_subset_iff, hr, hi]
        by_cases hj : j ∈ S <;> simp [hsub, hj]
      · simp only [hi, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro j _
        have hns : ¬({r, i, j} : Finset (Fin n)) ⊆ S := by
          simp [Finset.insert_subset_iff, hi]
        simp [hns]
    · simp only [hr, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      have hns : ¬({r, i, j} : Finset (Fin n)) ⊆ S := by
        simp [Finset.insert_subset_iff, hr]
      simp [hns]
  rw [h1, my_sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [my_sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [my_sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, sum_subset_indicator ({r, i, j} : Finset (Fin n))]

private lemma sum_A_four {n k : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℚ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ S, ∑ s ∈ S, f i j r s) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, f i j r s *
        ((((Finset.univ : Finset (Fin n)).powersetCard k).card : ℚ) *
          ((Nat.choose k ({i, j, r, s} : Finset (Fin n)).card : ℚ) /
            Nat.choose n ({i, j, r, s} : Finset (Fin n)).card)) := by
  classical
  set A := (Finset.univ : Finset (Fin n)).powersetCard k
  have h1 : (∑ S ∈ A, ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ S, ∑ s ∈ S, f i j r s) =
      ∑ S ∈ A, ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        f i j r s * (if ({i, j, r, s} : Finset (Fin n)) ⊆ S then (1 : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [sum_mem_eq_univ_ite S]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      rw [sum_mem_eq_univ_ite S]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]
        rw [sum_mem_eq_univ_ite S]
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : r ∈ S
        · simp only [hr, ↓reduceIte]
          rw [sum_mem_eq_univ_ite S]
          apply Finset.sum_congr rfl
          intro s _
          have hsub : ({i, j, r, s} : Finset (Fin n)) ⊆ S ↔ s ∈ S := by
            simp [Finset.insert_subset_iff, hi, hj, hr]
          by_cases hs : s ∈ S <;> simp [hsub, hs]
        · simp only [hr, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro s _
          have hns : ¬({i, j, r, s} : Finset (Fin n)) ⊆ S := by
            simp [Finset.insert_subset_iff, hr]
          simp [hns]
      · simp only [hj, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro r _
        apply Finset.sum_eq_zero
        intro s _
        have hns : ¬({i, j, r, s} : Finset (Fin n)) ⊆ S := by
          simp [Finset.insert_subset_iff, hj]
        simp [hns]
    · simp only [hi, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro r _
      apply Finset.sum_eq_zero
      intro s _
      have hns : ¬({i, j, r, s} : Finset (Fin n)) ⊆ S := by
        simp [Finset.insert_subset_iff, hi]
      simp [hns]
  rw [h1, my_sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [my_sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [my_sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [my_sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, sum_subset_indicator ({i, j, r, s} : Finset (Fin n))]

private lemma p_pair_eq {n : ℕ} (p : ℕ → ℚ) (i j : Fin n) :
    p ({i, j} : Finset (Fin n)).card = p 2 + (if i = j then p 1 - p 2 else 0) := by
  classical
  by_cases hij : i = j
  · subst hij
    simp only [Finset.pair_eq_singleton, Finset.card_singleton, ↓reduceIte]
    ring
  · rw [Finset.card_pair hij]
    simp only [hij, ↓reduceIte, add_zero]

private lemma p_triple_eq {n : ℕ} (p : ℕ → ℚ) {r i j : Fin n} (hij : i ≠ j) :
    p ({r, i, j} : Finset (Fin n)).card =
      p 3 + (if r = i then p 2 - p 3 else 0) + (if r = j then p 2 - p 3 else 0) := by
  classical
  by_cases hri : r = i
  · have hmem : r ∈ ({i, j} : Finset (Fin n)) := by simp [hri]
    rw [Finset.insert_eq_of_mem hmem, Finset.card_pair hij]
    simp only [hri, hij, ↓reduceIte]
    ring
  · by_cases hrj : r = j
    · have hmem : r ∈ ({i, j} : Finset (Fin n)) := by simp [hrj]
      rw [Finset.insert_eq_of_mem hmem, Finset.card_pair hij]
      simp only [hrj, hij.symm, ↓reduceIte]
      ring
    · have hnm : r ∉ ({i, j} : Finset (Fin n)) := by simp [hri, hrj]
      rw [Finset.card_insert_of_notMem hnm, Finset.card_pair hij]
      simp only [hri, hrj, ↓reduceIte, add_zero]

private lemma p_quad_eq {n : ℕ} (p : ℕ → ℚ) {i j r s : Fin n} (hij : i ≠ j) (hrs : r ≠ s) :
    let d : Fin n → Fin n → ℚ := fun x y => if x = y then 1 else 0
    p ({i, j, r, s} : Finset (Fin n)).card =
      p 4 + (p 3 - p 4) * (d r i + d r j + d s i + d s j) +
        (p 2 - 2 * p 3 + p 4) * (d r i * d s j + d r j * d s i) := by
  classical
  dsimp only
  have hset : ({i, j, r, s} : Finset (Fin n)) = insert r (insert s ({i, j} : Finset (Fin n))) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset]
  by_cases hri : r = i
  · have hsi : s ≠ i := fun h => hrs (hri.trans h.symm)
    by_cases hsj : s = j
    · have hs_mem : s ∈ ({i, j} : Finset (Fin n)) := by simp [hsj]
      have hr_mem : r ∈ ({i, j} : Finset (Fin n)) := by simp [hri]
      rw [Finset.insert_eq_of_mem hs_mem, Finset.insert_eq_of_mem hr_mem, Finset.card_pair hij]
      simp only [hri, hsj, hij, hij.symm, ↓reduceIte]
      ring
    · have hs_nm : s ∉ ({i, j} : Finset (Fin n)) := by simp [hsi, hsj]
      have hr_mem : r ∈ insert s ({i, j} : Finset (Fin n)) := by simp [hri]
      rw [Finset.insert_eq_of_mem hr_mem, Finset.card_insert_of_notMem hs_nm, Finset.card_pair hij]
      simp only [hri, hsi, hsj, hij, ↓reduceIte]
      ring
  · by_cases hrj : r = j
    · have hsj : s ≠ j := fun h => hrs (hrj.trans h.symm)
      by_cases hsi : s = i
      · have hs_mem : s ∈ ({i, j} : Finset (Fin n)) := by simp [hsi]
        have hr_mem : r ∈ ({i, j} : Finset (Fin n)) := by simp [hrj]
        rw [Finset.insert_eq_of_mem hs_mem, Finset.insert_eq_of_mem hr_mem, Finset.card_pair hij]
        simp only [hrj, hsi, hij, hij.symm, ↓reduceIte]
        ring
      · have hs_nm : s ∉ ({i, j} : Finset (Fin n)) := by simp [hsi, hsj]
        have hr_mem : r ∈ insert s ({i, j} : Finset (Fin n)) := by simp [hrj]
        rw [Finset.insert_eq_of_mem hr_mem, Finset.card_insert_of_notMem hs_nm, Finset.card_pair hij]
        simp only [hrj, hsi, hsj, hij.symm, ↓reduceIte]
        ring
    · by_cases hsi : s = i
      · have hs_mem : s ∈ ({i, j} : Finset (Fin n)) := by simp [hsi]
        have hr_nm : r ∉ ({i, j} : Finset (Fin n)) := by simp [hri, hrj]
        rw [Finset.insert_eq_of_mem hs_mem, Finset.card_insert_of_notMem hr_nm, Finset.card_pair hij]
        simp only [hri, hrj, hsi, hij, ↓reduceIte]
        ring
      · by_cases hsj : s = j
        · have hs_mem : s ∈ ({i, j} : Finset (Fin n)) := by simp [hsj]
          have hr_nm : r ∉ ({i, j} : Finset (Fin n)) := by simp [hri, hrj]
          rw [Finset.insert_eq_of_mem hs_mem, Finset.card_insert_of_notMem hr_nm, Finset.card_pair hij]
          simp only [hri, hrj, hsj, hij.symm, ↓reduceIte]
          ring
        · have hs_nm : s ∉ ({i, j} : Finset (Fin n)) := by simp [hsi, hsj]
          have hr_nm : r ∉ insert s ({i, j} : Finset (Fin n)) := by simp [hrs, hri, hrj]
          rw [Finset.card_insert_of_notMem hr_nm, Finset.card_insert_of_notMem hs_nm,
            Finset.card_pair hij]
          simp only [hri, hrj, hsi, hsj, ↓reduceIte]
          ring

theorem Conjectures.Goldbach.Hpz64aSlice : (by
  classical
  exact
    ∀ (n k : ℕ) (u : Fin n → ℚ) (B : Fin n → Fin n → ℚ),
      4 ≤ n → 2 ≤ k → k ≤ n → (∑ i, u i) = 0 →
      (∀ i j, B i j = B j i) → (∀ i, B i i = 0) → (∀ i, (∑ j, B i j) = 0) →
      let A := (Finset.univ : Finset (Fin n)).powersetCard k
      let p := fun j : ℕ => (Nat.choose k j : ℚ) / Nat.choose n j
      let X := fun S : Finset (Fin n) =>
        2*((k : ℚ)-1)*(∑ i ∈ S, u i) + ∑ i ∈ S, ∑ j ∈ S, B i j
      (∑ S ∈ A, X S) = 0 ∧
        (∑ S ∈ A, (X S)^2) = (A.card : ℚ) *
          (4*((k : ℚ)-1)^2*(p 1-p 2)*(∑ i, (u i)^2) +
          2*(p 2-2*p 3+p 4)*(∑ i, ∑ j, (B i j)^2))) := by
  classical
  intro n k u B _ _ _ hu hBsym hBdiag hBrow
  set A := (Finset.univ : Finset (Fin n)).powersetCard k
  set p : ℕ → ℚ := fun j => (Nat.choose k j : ℚ) / Nat.choose n j
  set U : Finset (Fin n) → ℚ := fun S => ∑ i ∈ S, u i
  set Q : Finset (Fin n) → ℚ := fun S => ∑ i ∈ S, ∑ j ∈ S, B i j
  have hBcol : ∀ j : Fin n, (∑ i : Fin n, B i j) = 0 := by
    intro j
    have h : (∑ i : Fin n, B i j) = ∑ i : Fin n, B j i :=
      Finset.sum_congr rfl (fun i _ => hBsym i j)
    rw [h, hBrow j]
  have hBsum : (∑ i : Fin n, ∑ j : Fin n, B i j) = 0 := by
    simp [hBrow]
  have hsumU : (∑ S ∈ A, U S) = 0 := by
    change (∑ S ∈ A, ∑ i ∈ S, u i) = 0
    rw [sum_A_one]
    rw [← Finset.sum_mul, hu, zero_mul]
  have hsumQ : (∑ S ∈ A, Q S) = 0 := by
    change (∑ S ∈ A, ∑ i ∈ S, ∑ j ∈ S, B i j) = 0
    rw [sum_A_two]
    have hterm : ∀ i j : Fin n,
        B i j * ((A.card : ℚ) * p ({i, j} : Finset (Fin n)).card) =
          B i j * ((A.card : ℚ) * p 2) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hBdiag]
      · rw [Finset.card_pair hij]
    have hrewrite :
        (∑ i : Fin n, ∑ j : Fin n,
          B i j * ((A.card : ℚ) * p ({i, j} : Finset (Fin n)).card)) =
        ∑ i : Fin n, ∑ j : Fin n, B i j * ((A.card : ℚ) * p 2) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    rw [hrewrite]
    simp only [← Finset.sum_mul, hBsum, zero_mul]
  have hsumU2 : (∑ S ∈ A, (U S) ^ 2) = (A.card : ℚ) * (p 1 - p 2) * ∑ i : Fin n, (u i) ^ 2 := by
    have hsq : (∑ S ∈ A, (U S) ^ 2) = ∑ S ∈ A, ∑ i ∈ S, ∑ j ∈ S, u i * u j := by
      apply Finset.sum_congr rfl
      intro S _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [hsq, sum_A_two]
    have hrewrite :
        (∑ i : Fin n, ∑ j : Fin n,
          (u i * u j) * ((A.card : ℚ) * p ({i, j} : Finset (Fin n)).card)) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((u i * u j) * ((A.card : ℚ) * p 2) +
            (if i = j then (A.card : ℚ) * (p 1 - p 2) * (u i) ^ 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [p_pair_eq p i j]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, ↓reduceIte]; ring
    rw [hrewrite]
    simp only [Finset.sum_add_distrib]
    have hpart1 : (∑ i : Fin n, ∑ j : Fin n, (u i * u j) * ((A.card : ℚ) * p 2)) = 0 := by
      have : (∑ i : Fin n, ∑ j : Fin n, (u i * u j) * ((A.card : ℚ) * p 2)) =
          ((∑ i : Fin n, u i) * (∑ j : Fin n, u j)) * ((A.card : ℚ) * p 2) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [this, hu, zero_mul, zero_mul]
    have hpart2 :
        (∑ i : Fin n, ∑ j : Fin n, if i = j then (A.card : ℚ) * (p 1 - p 2) * (u i) ^ 2 else 0) =
        (A.card : ℚ) * (p 1 - p 2) * ∑ i : Fin n, (u i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hpart1, zero_add, hpart2]
  have hsumUQ : (∑ S ∈ A, U S * Q S) = 0 := by
    have hmul : (∑ S ∈ A, U S * Q S) = ∑ S ∈ A, ∑ r ∈ S, ∑ i ∈ S, ∑ j ∈ S, u r * B i j := by
      apply Finset.sum_congr rfl
      intro S _
      change (∑ r ∈ S, u r) * (∑ i ∈ S, ∑ j ∈ S, B i j) = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [hmul, sum_A_three]
    have hrewrite :
        (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (u r * B i j) * ((A.card : ℚ) * p ({r, i, j} : Finset (Fin n)).card)) =
        ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ((u r * B i j) * ((A.card : ℚ) * p 3) +
            (if r = i then (A.card : ℚ) * (p 2 - p 3) * (u i * B i j) else 0) +
            (if r = j then (A.card : ℚ) * (p 2 - p 3) * (u j * B i j) else 0)) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst hij
        simp only [hBdiag, mul_zero, zero_mul, ite_self, add_zero]
      · rw [p_triple_eq p hij]
        by_cases hri : r = i <;> by_cases hrj : r = j
        · exact (hij (hri.symm.trans hrj)).elim
        · subst hri; simp only [hrj, ↓reduceIte]; ring
        · subst hrj; simp only [hri, ↓reduceIte]; ring
        · simp only [hri, hrj, ↓reduceIte]; ring
    rw [hrewrite]
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, (u r * B i j) * ((A.card : ℚ) * p 3)) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      apply Finset.sum_eq_zero
      intro i _
      have : (∑ j : Fin n, (u r * B i j) * ((A.card : ℚ) * p 3)) =
          (u r * ((A.card : ℚ) * p 3)) * ∑ j : Fin n, B i j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [this, hBrow i, mul_zero]
    have h2 :
        (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          if r = i then (A.card : ℚ) * (p 2 - p 3) * (u i * B i j) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      apply Finset.sum_eq_zero
      intro i _
      by_cases hri : r = i
      · simp only [hri, ↓reduceIte]
        have : (∑ j : Fin n, (A.card : ℚ) * (p 2 - p 3) * (u i * B i j)) =
            ((A.card : ℚ) * (p 2 - p 3) * u i) * ∑ j : Fin n, B i j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _; ring
        rw [this, hBrow i, mul_zero]
      · simp [hri]
    have h3 :
        (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          if r = j then (A.card : ℚ) * (p 2 - p 3) * (u j * B i j) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      rw [my_sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hrj : r = j
      · simp only [hrj, ↓reduceIte]
        have : (∑ i : Fin n, (A.card : ℚ) * (p 2 - p 3) * (u j * B i j)) =
            ((A.card : ℚ) * (p 2 - p 3) * u j) * ∑ i : Fin n, B i j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _; ring
        rw [this, hBcol j, mul_zero]
      · simp [hrj]
    rw [h1, h2, h3, add_zero, add_zero]
  have hsumQ2 :
      (∑ S ∈ A, (Q S) ^ 2) =
        (A.card : ℚ) * (2 * (p 2 - 2 * p 3 + p 4) * ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2) := by
    have hsq :
        (∑ S ∈ A, (Q S) ^ 2) =
          ∑ S ∈ A, ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ S, ∑ s ∈ S, B i j * B r s := by
      apply Finset.sum_congr rfl
      intro S _
      change (∑ i ∈ S, ∑ j ∈ S, B i j) ^ 2 = _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
    rw [hsq, sum_A_four]
    let d : Fin n → Fin n → ℚ := fun x y => if x = y then 1 else 0
    have hrewrite :
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (B i j * B r s) * ((A.card : ℚ) * p ({i, j, r, s} : Finset (Fin n)).card)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          ((A.card : ℚ) * p 4 * (B i j * B r s) +
            (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d r i) +
            (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d r j) +
            (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d s i) +
            (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d s j) +
            (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * (B i j * B r s * (d r i * d s j)) +
            (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * (B i j * B r s * (d r j * d s i))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      by_cases hij : i = j
      · subst hij; simp [hBdiag]
      · by_cases hrs : r = s
        · subst hrs; simp [hBdiag]
        · rw [p_quad_eq p hij hrs]
          ring
    rw [hrewrite]
    simp only [Finset.sum_add_distrib]
    have ht0 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (A.card : ℚ) * p 4 * (B i j * B r s)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro r _
      have : (∑ s : Fin n, (A.card : ℚ) * p 4 * (B i j * B r s)) =
          ((A.card : ℚ) * p 4 * B i j) * ∑ s : Fin n, B r s := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
      rw [this, hBrow r, mul_zero]
    have ht1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d r i)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro r _
      have : (∑ s : Fin n, (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d r i)) =
          ((A.card : ℚ) * (p 3 - p 4) * B i j * d r i) * ∑ s : Fin n, B r s := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
      rw [this, hBrow r, mul_zero]
    have ht2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d r j)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro r _
      have : (∑ s : Fin n, (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d r j)) =
          ((A.card : ℚ) * (p 3 - p 4) * B i j * d r j) * ∑ s : Fin n, B r s := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
      rw [this, hBrow r, mul_zero]
    have ht3 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d s i)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      rw [my_sum_comm]
      apply Finset.sum_eq_zero; intro s _
      have : (∑ r : Fin n, (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d s i)) =
          ((A.card : ℚ) * (p 3 - p 4) * B i j * d s i) * ∑ r : Fin n, B r s := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      rw [this, hBcol s, mul_zero]
    have ht4 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d s j)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      rw [my_sum_comm]
      apply Finset.sum_eq_zero; intro s _
      have : (∑ r : Fin n, (A.card : ℚ) * (p 3 - p 4) * (B i j * B r s * d s j)) =
          ((A.card : ℚ) * (p 3 - p 4) * B i j * d s j) * ∑ r : Fin n, B r s := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      rw [this, hBcol s, mul_zero]
    have ht5 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * (B i j * B r s * (d r i * d s j))) =
        (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      have hinner :
          (∑ r : Fin n, ∑ s : Fin n,
            (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * (B i j * B r s * (d r i * d s j))) =
          ∑ r : Fin n, if r = i then
            (∑ s : Fin n, if s = j then
              (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * (B i j * B i j) else 0) else 0 := by
        apply Finset.sum_congr rfl; intro r _
        by_cases hri : r = i
        · subst hri
          simp only [d, ↓reduceIte, one_mul]
          apply Finset.sum_congr rfl; intro s _
          by_cases hsj : s = j
          · subst hsj; simp
          · simp [hsj]
        · simp only [d, hri, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
      rw [hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have ht6 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * (B i j * B r s * (d r j * d s i))) =
        (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      have hinner :
          (∑ r : Fin n, ∑ s : Fin n,
            (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * (B i j * B r s * (d r j * d s i))) =
          ∑ r : Fin n, if r = j then
            (∑ s : Fin n, if s = i then
              (A.card : ℚ) * (p 2 - 2 * p 3 + p 4) * (B i j * B j i) else 0) else 0 := by
        apply Finset.sum_congr rfl; intro r _
        by_cases hrj : r = j
        · subst hrj
          simp only [d, ↓reduceIte, one_mul]
          apply Finset.sum_congr rfl; intro s _
          by_cases hsi : s = i
          · subst hsi; simp
          · simp [hsi]
        · simp only [d, hrj, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
      rw [hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hBsym j i]
      ring
    rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6]
    ring
  constructor
  · change (∑ S ∈ A, (2 * ((k : ℚ) - 1) * U S + Q S)) = 0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumU, hsumQ]
    ring
  · change (∑ S ∈ A, (2 * ((k : ℚ) - 1) * U S + Q S) ^ 2) = _
    have hexp :
        (∑ S ∈ A, (2 * ((k : ℚ) - 1) * U S + Q S) ^ 2) =
          4 * ((k : ℚ) - 1) ^ 2 * (∑ S ∈ A, (U S) ^ 2) +
            4 * ((k : ℚ) - 1) * (∑ S ∈ A, U S * Q S) +
            (∑ S ∈ A, (Q S) ^ 2) := by
      have hstep :
          (∑ S ∈ A, (2 * ((k : ℚ) - 1) * U S + Q S) ^ 2) =
            ∑ S ∈ A,
              (4 * ((k : ℚ) - 1) ^ 2 * (U S) ^ 2 +
                4 * ((k : ℚ) - 1) * (U S * Q S) + (Q S) ^ 2) := by
        apply Finset.sum_congr rfl
        intro S _
        ring
      rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp, hsumU2, hsumUQ, hsumQ2]
    ring
