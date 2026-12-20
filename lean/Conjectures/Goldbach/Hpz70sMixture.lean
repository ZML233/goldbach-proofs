import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

private lemma exists_nonzero_ker_rat :
    ∀ (m : ℕ) (I : Finset ℕ) (M : Fin m → ℕ → ℚ), m < I.card →
      ∃ d : ℕ → ℚ, (∃ i ∈ I, d i ≠ 0) ∧ ∀ r : Fin m, (∑ i ∈ I, M r i * d i) = 0 := by
  intro m
  induction m with
  | zero =>
    intro I M hcard
    rcases Finset.card_pos.mp hcard with ⟨i0, hi0⟩
    refine ⟨fun i => if i = i0 then 1 else 0, ⟨i0, hi0, by simp⟩, fun r => Fin.elim0 r⟩
  | succ m ih =>
    intro I M hcard
    by_cases hall0 : ∀ i ∈ I, M 0 i = 0
    · obtain ⟨d, hd_nz, hd_ker⟩ := ih I (fun r => M r.succ) (by omega)
      refine ⟨d, hd_nz, ?_⟩
      intro r
      refine Fin.cases ?_ (fun r' => hd_ker r') r
      apply Finset.sum_eq_zero
      intro i hi
      rw [hall0 i hi, zero_mul]
    · push Not at hall0
      rcases hall0 with ⟨i0, hi0, hM0⟩
      set I' := I.erase i0
      have hI'_card : I'.card = I.card - 1 := Finset.card_erase_of_mem hi0
      let M' : Fin m → ℕ → ℚ := fun r i => M r.succ i - (M r.succ i0 / M 0 i0) * M 0 i
      obtain ⟨d', ⟨i1, hi1, hd'1⟩, hd'_ker⟩ := ih I' M' (by omega)
      let d : ℕ → ℚ := fun i =>
        if i = i0 then -(∑ j ∈ I', M 0 j * d' j) / M 0 i0 else d' i
      have hi1I : i1 ∈ I := (Finset.mem_erase.mp hi1).2
      have hi1ne : i1 ≠ i0 := (Finset.mem_erase.mp hi1).1
      refine ⟨d, ⟨i1, hi1I, by simp [d, hi1ne, hd'1]⟩, ?_⟩
      have hd_eq : ∀ j ∈ I', d j = d' j := by
        intro j hj
        have hjne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        simp [d, hjne]
      intro r
      refine Fin.cases ?_ ?_ r
      · rw [← Finset.add_sum_erase I (fun i => M 0 i * d i) hi0]
        have hsum' : ∑ j ∈ I', M 0 j * d j = ∑ j ∈ I', M 0 j * d' j :=
          Finset.sum_congr rfl (fun j hj => by rw [hd_eq j hj])
        change M 0 i0 * d i0 + ∑ j ∈ I', M 0 j * d j = 0
        rw [hsum']
        dsimp only [d]
        simp only [↓reduceIte]
        field_simp [hM0]
        ring
      · intro r'
        rw [← Finset.add_sum_erase I (fun i => M r'.succ i * d i) hi0]
        have hsum' : ∑ j ∈ I', M r'.succ j * d j = ∑ j ∈ I', M r'.succ j * d' j :=
          Finset.sum_congr rfl (fun j hj => by rw [hd_eq j hj])
        change M r'.succ i0 * d i0 + ∑ j ∈ I', M r'.succ j * d j = 0
        rw [hsum']
        have hker := hd'_ker r'
        have hexp : ∑ j ∈ I', M' r' j * d' j =
            (∑ j ∈ I', M r'.succ j * d' j) -
            (M r'.succ i0 / M 0 i0) * ∑ j ∈ I', M 0 j * d' j := by
          dsimp only [M']
          have hsub : ∀ j ∈ I',
              (M r'.succ j - M r'.succ i0 / M 0 i0 * M 0 j) * d' j =
              M r'.succ j * d' j - M r'.succ i0 / M 0 i0 * (M 0 j * d' j) := by
            intro j _; ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hexp] at hker
        dsimp only [d]
        simp only [↓reduceIte]
        have heq : M r'.succ i0 * (-(∑ j ∈ I', M 0 j * d' j) / M 0 i0) +
            ∑ j ∈ I', M r'.succ j * d' j =
            (∑ j ∈ I', M r'.succ j * d' j) -
            (M r'.succ i0 / M 0 i0) * ∑ j ∈ I', M 0 j * d' j := by ring
        rw [heq, hker]

private lemma pressure_dir (I J : Finset ℕ) (g k : ℕ → ℕ) (x : ℕ → ℚ) (a : ℕ → ℕ → ℚ)
    (hIne : I.Nonempty)
    (hI : ∀ i ∈ I, 0 < x i ∧ x i < 1 ∧ (∀ j ∈ J, 0 ≤ a i j) ∧ (∑ j ∈ J, a i j) ≤ 2)
    (hg : ∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), x i) = (k h : ℚ)) :
    ∃ d : ℕ → ℚ, (∃ i ∈ I, d i ≠ 0) ∧
      (∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), d i) = 0) ∧
      ∀ j ∈ J, 2 ≤ (∑ i ∈ I, a i j * (1 - x i)) → (∑ i ∈ I, a i j * d i) = 0 := by
  set H : Finset ℕ := I.image g
  set Jbig : Finset ℕ := J.filter (fun j => 2 ≤ ∑ i ∈ I, a i j * (1 - x i))
  have hkh_ge1 : ∀ h ∈ H, 1 ≤ k h := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨i0, hi0, rfl⟩
    have hpos : 0 < ∑ i ∈ I.filter (fun i => g i = g i0), x i := by
      have hmem : i0 ∈ I.filter (fun i => g i = g i0) := Finset.mem_filter.mpr ⟨hi0, rfl⟩
      have h1 : x i0 ≤ ∑ i ∈ I.filter (fun i => g i = g i0), x i :=
        Finset.single_le_sum (fun i hi => le_of_lt (hI i (Finset.mem_filter.mp hi).1).1) hmem
      linarith [(hI i0 hi0).1]
    rw [hg (g i0) hh] at hpos
    have hkpos : 0 < k (g i0) := by exact_mod_cast hpos
    omega
  have hsum_x : ∑ i ∈ I, x i = ∑ h ∈ H, (k h : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := H)
      (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)]
    exact Finset.sum_congr rfl hg
  have hsum_x_ge : (H.card : ℚ) ≤ ∑ i ∈ I, x i := by
    rw [hsum_x]
    calc (H.card : ℚ) = ∑ _h ∈ H, (1 : ℚ) := by simp
      _ ≤ ∑ h ∈ H, (k h : ℚ) := Finset.sum_le_sum (fun h hh => by exact_mod_cast hkh_ge1 h hh)
  have hsum_1mx : ∑ i ∈ I, (1 - x i) = (I.card : ℚ) - ∑ i ∈ I, x i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hJbig_bound : 2 * (Jbig.card : ℚ) ≤ 2 * ∑ i ∈ I, (1 - x i) := by
    calc 2 * (Jbig.card : ℚ) = ∑ _j ∈ Jbig, (2 : ℚ) := by simp [mul_comm]
      _ ≤ ∑ j ∈ Jbig, ∑ i ∈ I, a i j * (1 - x i) :=
          Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ = ∑ i ∈ I, (1 - x i) * ∑ j ∈ Jbig, a i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ ∑ i ∈ I, (1 - x i) * 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have h1mx : 0 ≤ 1 - x i := by linarith [(hI i hi).2.1]
          have hsub : ∑ j ∈ Jbig, a i j ≤ ∑ j ∈ J, a i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j hj _ => (hI i hi).2.2.1 j hj)
          exact mul_le_mul_of_nonneg_left (le_trans hsub (hI i hi).2.2.2) h1mx
      _ = 2 * ∑ i ∈ I, (1 - x i) := by rw [← Finset.sum_mul, mul_comm]
  have hcard_le : Jbig.card + H.card ≤ I.card := by
    have hQ : (Jbig.card : ℚ) + (H.card : ℚ) ≤ (I.card : ℚ) := by linarith
    exact_mod_cast hQ
  have hH_lt_I : H.card < I.card := by
    have hsum_lt : ∑ i ∈ I, x i < (I.card : ℚ) := by
      calc ∑ i ∈ I, x i < ∑ _i ∈ I, (1 : ℚ) := Finset.sum_lt_sum_of_nonempty hIne (fun i hi => (hI i hi).2.1)
        _ = (I.card : ℚ) := by simp
    have hQ : (H.card : ℚ) < (I.card : ℚ) := by linarith
    exact_mod_cast hQ
  by_cases hlt : Jbig.card + H.card < I.card
  · let eH : Fin H.card ≃ {h // h ∈ H} := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
    let eJ : Fin Jbig.card ≃ {j // j ∈ Jbig} := (Fintype.equivFinOfCardEq (Fintype.card_coe Jbig)).symm
    let M : Fin (Jbig.card + H.card) → ℕ → ℚ := fun r i =>
      if hr : r.val < Jbig.card then a i (eJ ⟨r.val, hr⟩).1
      else if g i = (eH ⟨r.val - Jbig.card, by omega⟩).1 then 1 else 0
    obtain ⟨d, hd_nz, hd_ker⟩ := exists_nonzero_ker_rat (Jbig.card + H.card) I M hlt
    refine ⟨d, hd_nz, ?_, ?_⟩
    · intro h hh
      let idx := eH.symm ⟨h, hh⟩
      have hker := hd_ker ⟨Jbig.card + idx.val, by omega⟩
      have hnotlt : ¬ (Jbig.card + idx.val < Jbig.card) := by omega
      dsimp only [M] at hker
      simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hker
      have heH_eq : (eH idx).1 = h := congrArg Subtype.val (eH.apply_symm_apply ⟨h, hh⟩)
      have hidx_eq : (⟨idx.val, by omega⟩ : Fin H.card) = idx := Fin.ext rfl
      rw [hidx_eq, heH_eq] at hker
      rw [Finset.sum_filter]
      convert hker using 2 with i
      split_ifs <;> ring
    · intro j hj hbig
      have hjJ : j ∈ Jbig := Finset.mem_filter.mpr ⟨hj, hbig⟩
      let idx := eJ.symm ⟨j, hjJ⟩
      have hker := hd_ker ⟨idx.val, by omega⟩
      have hlt' : idx.val < Jbig.card := idx.isLt
      dsimp only [M] at hker
      simp only [hlt', ↓reduceDIte] at hker
      have heJ_eq : (eJ idx).1 = j := congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hjJ⟩)
      have hidx_eq : (⟨idx.val, hlt'⟩ : Fin Jbig.card) = idx := Fin.ext rfl
      rwa [hidx_eq, heJ_eq] at hker
  · have heq_card : Jbig.card + H.card = I.card := by omega
    have hJne : Jbig.Nonempty := Finset.card_pos.mp (by omega)
    rcases hJne with ⟨j0, hj0⟩
    set J1 : Finset ℕ := Jbig.erase j0
    have hJ1_card : J1.card = Jbig.card - 1 := Finset.card_erase_of_mem hj0
    have hlt1 : J1.card + H.card < I.card := by omega
    have ha_sum2 : ∀ i ∈ I, (∑ j ∈ Jbig, a i j) = 2 := by
      have heq_sum : ∑ i ∈ I, (1 - x i) * (2 - ∑ j ∈ Jbig, a i j) = 0 := by
        have h1 : (Jbig.card : ℚ) = ∑ i ∈ I, (1 - x i) := by
          have : (Jbig.card : ℚ) + (H.card : ℚ) = (I.card : ℚ) := by exact_mod_cast heq_card
          linarith
        have h2 : ∑ i ∈ I, (1 - x i) * ∑ j ∈ Jbig, a i j = 2 * ∑ i ∈ I, (1 - x i) := by
          have hle1 : 2 * (Jbig.card : ℚ) ≤ ∑ i ∈ I, (1 - x i) * ∑ j ∈ Jbig, a i j := by
            calc 2 * (Jbig.card : ℚ) = ∑ _j ∈ Jbig, (2 : ℚ) := by simp [mul_comm]
              _ ≤ ∑ j ∈ Jbig, ∑ i ∈ I, a i j * (1 - x i) :=
                  Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
              _ = ∑ i ∈ I, (1 - x i) * ∑ j ∈ Jbig, a i j := by
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro i _
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
          have hle2 : ∑ i ∈ I, (1 - x i) * ∑ j ∈ Jbig, a i j ≤ 2 * ∑ i ∈ I, (1 - x i) := by
            calc ∑ i ∈ I, (1 - x i) * ∑ j ∈ Jbig, a i j
                ≤ ∑ i ∈ I, (1 - x i) * 2 := by
                  apply Finset.sum_le_sum
                  intro i hi
                  have h1mx : 0 ≤ 1 - x i := by linarith [(hI i hi).2.1]
                  have hsub : ∑ j ∈ Jbig, a i j ≤ ∑ j ∈ J, a i j :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun j hj _ => (hI i hi).2.2.1 j hj)
                  exact mul_le_mul_of_nonneg_left (le_trans hsub (hI i hi).2.2.2) h1mx
              _ = 2 * ∑ i ∈ I, (1 - x i) := by rw [← Finset.sum_mul, mul_comm]
          linarith
        have h3 : ∑ i ∈ I, (1 - x i) * (2 - ∑ j ∈ Jbig, a i j) =
            2 * ∑ i ∈ I, (1 - x i) - ∑ i ∈ I, (1 - x i) * ∑ j ∈ Jbig, a i j := by
          have hpt : ∀ i ∈ I, (1 - x i) * (2 - ∑ j ∈ Jbig, a i j) =
              2 * (1 - x i) - (1 - x i) * ∑ j ∈ Jbig, a i j := fun i _ => by ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        linarith
      intro i hi
      have hnn : ∀ i' ∈ I, 0 ≤ (1 - x i') * (2 - ∑ j ∈ Jbig, a i' j) := by
        intro i' hi'
        have h1 : 0 ≤ 1 - x i' := by linarith [(hI i' hi').2.1]
        have hsub : ∑ j ∈ Jbig, a i' j ≤ ∑ j ∈ J, a i' j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j hj _ => (hI i' hi').2.2.1 j hj)
        have h2 : 0 ≤ 2 - ∑ j ∈ Jbig, a i' j := by linarith [(hI i' hi').2.2.2]
        exact mul_nonneg h1 h2
      have hterm0 : (1 - x i) * (2 - ∑ j ∈ Jbig, a i j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp heq_sum i hi
      have h1pos : 1 - x i ≠ 0 := by linarith [(hI i hi).2.1]
      rcases mul_eq_zero.mp hterm0 with h | h
      · exact absurd h h1pos
      · linarith
    let eH : Fin H.card ≃ {h // h ∈ H} := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
    let eJ : Fin J1.card ≃ {j // j ∈ J1} := (Fintype.equivFinOfCardEq (Fintype.card_coe J1)).symm
    let M : Fin (J1.card + H.card) → ℕ → ℚ := fun r i =>
      if hr : r.val < J1.card then a i (eJ ⟨r.val, hr⟩).1
      else if g i = (eH ⟨r.val - J1.card, by omega⟩).1 then 1 else 0
    obtain ⟨d, hd_nz, hd_ker⟩ := exists_nonzero_ker_rat (J1.card + H.card) I M hlt1
    have hH_zero : ∀ h ∈ H, (∑ i ∈ I.filter (fun i => g i = h), d i) = 0 := by
      intro h hh
      let idx := eH.symm ⟨h, hh⟩
      have hker := hd_ker ⟨J1.card + idx.val, by omega⟩
      have hnotlt : ¬ (J1.card + idx.val < J1.card) := by omega
      dsimp only [M] at hker
      simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hker
      have heH_eq : (eH idx).1 = h := congrArg Subtype.val (eH.apply_symm_apply ⟨h, hh⟩)
      have hidx_eq : (⟨idx.val, by omega⟩ : Fin H.card) = idx := Fin.ext rfl
      rw [hidx_eq, heH_eq] at hker
      rw [Finset.sum_filter]
      convert hker using 2 with i
      split_ifs <;> ring
    have hJ1_zero : ∀ j ∈ J1, (∑ i ∈ I, a i j * d i) = 0 := by
      intro j hj1
      let idx := eJ.symm ⟨j, hj1⟩
      have hker := hd_ker ⟨idx.val, by omega⟩
      have hlt' : idx.val < J1.card := idx.isLt
      dsimp only [M] at hker
      simp only [hlt', ↓reduceDIte] at hker
      have heJ_eq : (eJ idx).1 = j := congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj1⟩)
      have hidx_eq : (⟨idx.val, hlt'⟩ : Fin J1.card) = idx := Fin.ext rfl
      rwa [hidx_eq, heJ_eq] at hker
    have hsum_d : ∑ i ∈ I, d i = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := H)
        (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)]
      exact Finset.sum_eq_zero hH_zero
    have hj0_zero : ∑ i ∈ I, a i j0 * d i = 0 := by
      have htot : ∑ j ∈ Jbig, ∑ i ∈ I, a i j * d i = 0 := by
        rw [Finset.sum_comm]
        have h1 : ∀ i ∈ I, ∑ j ∈ Jbig, a i j * d i = 2 * d i := by
          intro i hi
          rw [← Finset.sum_mul, ha_sum2 i hi]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum_d, mul_zero]
      rw [← Finset.add_sum_erase Jbig (fun j => ∑ i ∈ I, a i j * d i) hj0] at htot
      have hrest : ∑ j ∈ J1, ∑ i ∈ I, a i j * d i = 0 := Finset.sum_eq_zero hJ1_zero
      change (∑ i ∈ I, a i j0 * d i) + (∑ j ∈ J1, ∑ i ∈ I, a i j * d i) = 0 at htot
      linarith
    refine ⟨d, hd_nz, hH_zero, ?_⟩
    intro j hj hbig
    have hjJ : j ∈ Jbig := Finset.mem_filter.mpr ⟨hj, hbig⟩
    by_cases heq : j = j0
    · rw [heq]; exact hj0_zero
    · exact hJ1_zero j (Finset.mem_erase.mpr ⟨heq, hjJ⟩)

theorem Conjectures.Goldbach.Hpz70sMixture : (by
  classical
  exact
    ∀ (I J : Finset ℕ) (g k : ℕ → ℕ) (x : ℕ → ℚ) (a : ℕ → ℕ → ℚ),
      (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1 ∧ (∀ j ∈ J, 0 ≤ a i j) ∧ (∑ j ∈ J, a i j) ≤ 2) →
      (∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), x i) = (k h : ℚ)) →
      ∃ μ : Finset ℕ → ℚ, (∀ S ∈ I.powerset, 0 ≤ μ S) ∧
        (∑ S ∈ I.powerset, μ S) = 1 ∧
        (∀ i ∈ I, (∑ S ∈ I.powerset, if i ∈ S then μ S else 0) = x i) ∧
        ∀ S ∈ I.powerset, 0 < μ S →
          (∀ h ∈ I.image g, (S.filter (fun i => g i = h)).card = k h) ∧
          ∀ j ∈ J, (∑ i ∈ S, a i j) < (∑ i ∈ I, a i j * x i) + 2) := by
  intro I J g k x a hIa hgx
  have ha_only : ∀ i ∈ I, (∀ j ∈ J, 0 ≤ a i j) ∧ (∑ j ∈ J, a i j) ≤ 2 :=
    fun i hi => ⟨(hIa i hi).2.2.1, (hIa i hi).2.2.2⟩
  have hmain : ∀ n : ℕ, ∀ y : ℕ → ℚ,
      (I.filter (fun i => 0 < y i ∧ y i < 1)).card ≤ n →
      (∀ i ∈ I, 0 ≤ y i ∧ y i ≤ 1) →
      (∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), y i) = (k h : ℚ)) →
      ∃ μ : Finset ℕ → ℚ, (∀ S ∈ I.powerset, 0 ≤ μ S) ∧
        (∑ S ∈ I.powerset, μ S) = 1 ∧
        (∀ i ∈ I, (∑ S ∈ I.powerset, if i ∈ S then μ S else 0) = y i) ∧
        ∀ S ∈ I.powerset, 0 < μ S →
          (∀ h ∈ I.image g, (S.filter (fun i => g i = h)).card = k h) ∧
          ∀ j ∈ J, (∑ i ∈ S, a i j) < (∑ i ∈ I, a i j * y i) + 2 := by
    intro n
    induction n with
    | zero =>
      intro y hcard hy hgy
      have hF0 : I.filter (fun i => 0 < y i ∧ y i < 1) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hy01 : ∀ i ∈ I, y i = 0 ∨ y i = 1 := by
        intro i hi
        have hnot : ¬ (0 < y i ∧ y i < 1) := by
          intro h
          have hm : i ∈ I.filter (fun i => 0 < y i ∧ y i < 1) := Finset.mem_filter.mpr ⟨hi, h⟩
          rw [hF0] at hm
          exact Finset.notMem_empty i hm
        have h0 := (hy i hi).1
        have h1 := (hy i hi).2
        by_cases h0' : y i = 0
        · exact Or.inl h0'
        · by_cases h1' : y i = 1
          · exact Or.inr h1'
          · exfalso; apply hnot; exact ⟨lt_of_le_of_ne h0 (Ne.symm h0'), lt_of_le_of_ne h1 h1'⟩
      set S0 : Finset ℕ := I.filter (fun i => y i = 1)
      have hS0_mem : S0 ∈ I.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      refine ⟨fun S => if S = S0 then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro S _; dsimp only; split_ifs <;> linarith
      · rw [Finset.sum_ite_eq' I.powerset S0 (fun _ => (1 : ℚ))]
        simp [hS0_mem]
      · intro i hi
        have h1 : ∀ S ∈ I.powerset, (if i ∈ S then (if S = S0 then (1 : ℚ) else 0) else 0) =
            if S = S0 then (if i ∈ S0 then (1 : ℚ) else 0) else 0 := by
          intro S _
          by_cases hS : S = S0
          · subst hS; simp
          · simp [hS]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' I.powerset S0]
        simp only [hS0_mem, ↓reduceIte]
        rcases hy01 i hi with h0 | h1'
        · have hnot : i ∉ S0 := by simp [S0, h0]
          simp [hnot, h0]
        · have hmem : i ∈ S0 := Finset.mem_filter.mpr ⟨hi, h1'⟩
          simp [hmem, h1']
      · intro S hS hpos
        have hSS0 : S = S0 := by
          by_contra hne
          simp [hne] at hpos
        subst hSS0
        constructor
        · intro h hh
          have hsum_eq : ∑ i ∈ I.filter (fun i => g i = h), y i =
              ((S0.filter (fun i => g i = h)).card : ℚ) := by
            have hfilt : S0.filter (fun i => g i = h) =
                (I.filter (fun i => g i = h)).filter (fun i => y i = 1) := by
              ext i; simp only [S0, Finset.mem_filter]; tauto
            rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
            conv_rhs => rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i hi
            rcases hy01 i (Finset.mem_filter.mp hi).1 with h0 | h1'
            · simp [h0]
            · simp [h1']
          rw [hgy h hh] at hsum_eq
          exact_mod_cast hsum_eq.symm
        · intro j _
          have heq : ∑ i ∈ S0, a i j = ∑ i ∈ I, a i j * y i := by
            dsimp only [S0]
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i hi
            rcases hy01 i hi with h0 | h1'
            · simp [h0]
            · simp [h1']
          linarith
    | succ n ih =>
      intro y hcard hy hgy
      set F : Finset ℕ := I.filter (fun i => 0 < y i ∧ y i < 1)
      by_cases hFne : F.Nonempty
      · have hFsub : F ⊆ I := Finset.filter_subset _ _
        have hIF01 : ∀ i ∈ I \ F, y i = 0 ∨ y i = 1 := by
          intro i hi
          rcases Finset.mem_sdiff.mp hi with ⟨hiI, hiF⟩
          have hnot : ¬ (0 < y i ∧ y i < 1) := fun h => hiF (Finset.mem_filter.mpr ⟨hiI, h⟩)
          have h0 := (hy i hiI).1
          have h1 := (hy i hiI).2
          by_cases h0' : y i = 0
          · exact Or.inl h0'
          · by_cases h1' : y i = 1
            · exact Or.inr h1'
            · exfalso; apply hnot; exact ⟨lt_of_le_of_ne h0 (Ne.symm h0'), lt_of_le_of_ne h1 h1'⟩
        let k' : ℕ → ℕ := fun h => k h - ((I \ F).filter (fun i => g i = h ∧ y i = 1)).card
        have hFk' : ∀ h ∈ F.image g, (∑ i ∈ F.filter (fun i => g i = h), y i) = (k' h : ℚ) := by
          intro h hh
          have hhI : h ∈ I.image g := Finset.image_subset_image hFsub hh
          have hsplit : I.filter (fun i => g i = h) =
              F.filter (fun i => g i = h) ∪ (I \ F).filter (fun i => g i = h) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hiI, hgi⟩; by_cases hiF : i ∈ F; exact Or.inl ⟨hiF, hgi⟩; exact Or.inr ⟨⟨hiI, hiF⟩, hgi⟩
            · rintro (⟨hiF, hgi⟩ | ⟨⟨hiI, _⟩, hgi⟩); exact ⟨hFsub hiF, hgi⟩; exact ⟨hiI, hgi⟩
          have hdisj : Disjoint (F.filter (fun i => g i = h)) ((I \ F).filter (fun i => g i = h)) := by
            rw [Finset.disjoint_left]
            intro i h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
          have hsum_split : (k h : ℚ) = (∑ i ∈ F.filter (fun i => g i = h), y i) +
              ∑ i ∈ (I \ F).filter (fun i => g i = h), y i := by
            rw [← hgy h hhI, hsplit, Finset.sum_union hdisj]
          have hIF_sum : ∑ i ∈ (I \ F).filter (fun i => g i = h), y i =
              (((I \ F).filter (fun i => g i = h ∧ y i = 1)).card : ℚ) := by
            have hfilt : (I \ F).filter (fun i => g i = h ∧ y i = 1) =
                ((I \ F).filter (fun i => g i = h)).filter (fun i => y i = 1) := by
              ext i; simp only [Finset.mem_filter]; tauto
            rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
            conv_rhs => rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i hi
            rcases hIF01 i (Finset.mem_filter.mp hi).1 with h0 | h1'
            · simp [h0]
            · simp [h1']
          have hF_nn : 0 ≤ ∑ i ∈ F.filter (fun i => g i = h), y i :=
            Finset.sum_nonneg (fun i hi => le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1)
          have hle_k : ((I \ F).filter (fun i => g i = h ∧ y i = 1)).card ≤ k h := by
            have hQ : (((I \ F).filter (fun i => g i = h ∧ y i = 1)).card : ℚ) ≤ (k h : ℚ) := by
              linarith
            exact_mod_cast hQ
          dsimp only [k']
          rw [Nat.cast_sub hle_k]
          linarith
        have hF_cond : ∀ i ∈ F, 0 < y i ∧ y i < 1 ∧ (∀ j ∈ J, 0 ≤ a i j) ∧ (∑ j ∈ J, a i j) ≤ 2 := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiI, h0, h1⟩
          exact ⟨h0, h1, (ha_only i hiI).1, (ha_only i hiI).2⟩
        obtain ⟨d, ⟨i0, hi0F, hd0⟩, hdg, hda⟩ := pressure_dir F J g k' y a hFne hF_cond hFk'
        let d' : ℕ → ℚ := fun i => if i ∈ F then d i else 0
        set P : Finset ℕ := F.filter (fun i => d i ≠ 0)
        have hPne : P.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨hi0F, hd0⟩⟩
        let stepPos : ℕ → ℚ := fun i => if 0 < d i then (1 - y i) / d i else y i / (-d i)
        let stepNeg : ℕ → ℚ := fun i => if 0 < d i then y i / d i else (1 - y i) / (-d i)
        have hsp_pos : ∀ i ∈ P, 0 < stepPos i := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiF, hdi⟩
          rcases (Finset.mem_filter.mp hiF).2 with ⟨h0, h1⟩
          dsimp only [stepPos]
          by_cases hdpos : 0 < d i
          · simp only [hdpos, ↓reduceIte]; exact div_pos (by linarith) hdpos
          · simp only [hdpos, ↓reduceIte]
            have hdneg : 0 < -d i := by
              have : d i < 0 := lt_of_le_of_ne (le_of_not_gt hdpos) hdi
              linarith
            exact div_pos h0 hdneg
        have hsn_pos : ∀ i ∈ P, 0 < stepNeg i := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiF, hdi⟩
          rcases (Finset.mem_filter.mp hiF).2 with ⟨h0, h1⟩
          dsimp only [stepNeg]
          by_cases hdpos : 0 < d i
          · simp only [hdpos, ↓reduceIte]; exact div_pos h0 hdpos
          · simp only [hdpos, ↓reduceIte]
            have hdneg : 0 < -d i := by
              have : d i < 0 := lt_of_le_of_ne (le_of_not_gt hdpos) hdi
              linarith
            exact div_pos (by linarith) hdneg
        set tP : ℚ := (P.image stepPos).min' (hPne.image stepPos)
        set tN : ℚ := (P.image stepNeg).min' (hPne.image stepNeg)
        have htP_mem : tP ∈ P.image stepPos := Finset.min'_mem _ _
        have htN_mem : tN ∈ P.image stepNeg := Finset.min'_mem _ _
        rcases Finset.mem_image.mp htP_mem with ⟨iP, hiP, hstP⟩
        rcases Finset.mem_image.mp htN_mem with ⟨iN, hiN, hstN⟩
        have htP_pos : 0 < tP := by rw [← hstP]; exact hsp_pos iP hiP
        have htN_pos : 0 < tN := by rw [← hstN]; exact hsn_pos iN hiN
        have htP_le : ∀ i ∈ P, tP ≤ stepPos i := fun i hi =>
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
        have htN_le : ∀ i ∈ P, tN ≤ stepNeg i := fun i hi =>
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
        let yP : ℕ → ℚ := fun i => y i + tP * d' i
        let yN : ℕ → ℚ := fun i => y i - tN * d' i
        have hyP_bounds : ∀ i ∈ I, 0 ≤ yP i ∧ yP i ≤ 1 := by
          intro i hi
          dsimp only [yP, d']
          by_cases hiF : i ∈ F
          · simp only [hiF, ↓reduceIte]
            rcases (Finset.mem_filter.mp hiF).2 with ⟨h0, h1⟩
            by_cases hdi : d i = 0
            · rw [hdi, mul_zero, add_zero]; exact ⟨le_of_lt h0, le_of_lt h1⟩
            · have hiP' : i ∈ P := Finset.mem_filter.mpr ⟨hiF, hdi⟩
              have hle := htP_le i hiP'
              dsimp only [stepPos] at hle
              by_cases hdpos : 0 < d i
              · simp only [hdpos, ↓reduceIte] at hle
                have hmul : tP * d i ≤ 1 - y i := (le_div_iff₀ hdpos).mp hle
                constructor <;> nlinarith
              · simp only [hdpos, ↓reduceIte] at hle
                have hdneg : 0 < -d i := by
                  have : d i < 0 := lt_of_le_of_ne (le_of_not_gt hdpos) hdi
                  linarith
                have hmul : tP * (-d i) ≤ y i := (le_div_iff₀ hdneg).mp hle
                constructor <;> nlinarith
          · simp only [hiF, ↓reduceIte, mul_zero, add_zero]; exact hy i hi
        have hyN_bounds : ∀ i ∈ I, 0 ≤ yN i ∧ yN i ≤ 1 := by
          intro i hi
          dsimp only [yN, d']
          by_cases hiF : i ∈ F
          · simp only [hiF, ↓reduceIte]
            rcases (Finset.mem_filter.mp hiF).2 with ⟨h0, h1⟩
            by_cases hdi : d i = 0
            · rw [hdi, mul_zero, sub_zero]; exact ⟨le_of_lt h0, le_of_lt h1⟩
            · have hiP' : i ∈ P := Finset.mem_filter.mpr ⟨hiF, hdi⟩
              have hle := htN_le i hiP'
              dsimp only [stepNeg] at hle
              by_cases hdpos : 0 < d i
              · simp only [hdpos, ↓reduceIte] at hle
                have hmul : tN * d i ≤ y i := (le_div_iff₀ hdpos).mp hle
                constructor <;> nlinarith
              · simp only [hdpos, ↓reduceIte] at hle
                have hdneg : 0 < -d i := by
                  have : d i < 0 := lt_of_le_of_ne (le_of_not_gt hdpos) hdi
                  linarith
                have hmul : tN * (-d i) ≤ 1 - y i := (le_div_iff₀ hdneg).mp hle
                constructor <;> nlinarith
          · simp only [hiF, ↓reduceIte, mul_zero, sub_zero]; exact hy i hi
        have hFP_sub : I.filter (fun i => 0 < yP i ∧ yP i < 1) ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hiI, h0, h1⟩
            by_contra hiF
            have heq : yP i = y i := by simp [yP, d', hiF]
            rw [heq] at h0 h1
            exact hiF (Finset.mem_filter.mpr ⟨hiI, h0, h1⟩)
          · intro heq
            have hiPF : iP ∈ F := (Finset.mem_filter.mp hiP).1
            have hdiP : d iP ≠ 0 := (Finset.mem_filter.mp hiP).2
            rw [← heq] at hiPF
            rcases (Finset.mem_filter.mp hiPF).2 with ⟨h0, h1⟩
            dsimp only [yP, d'] at h0 h1
            have hiPF' : iP ∈ F := (Finset.mem_filter.mp hiP).1
            simp only [hiPF', ↓reduceIte] at h0 h1
            dsimp only [stepPos] at hstP
            by_cases hdpos : 0 < d iP
            · simp only [hdpos, ↓reduceIte] at hstP
              have hmul : tP * d iP = 1 - y iP := by
                rw [← hstP, div_mul_cancel₀ _ (ne_of_gt hdpos)]
              linarith
            · simp only [hdpos, ↓reduceIte] at hstP
              have hdneg : -d iP ≠ 0 := by intro h; exact hdiP (by linarith)
              have hmul : tP * (-d iP) = y iP := by
                rw [← hstP, div_mul_cancel₀ _ hdneg]
              linarith
        have hFN_sub : I.filter (fun i => 0 < yN i ∧ yN i < 1) ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hiI, h0, h1⟩
            by_contra hiF
            have heq : yN i = y i := by simp [yN, d', hiF]
            rw [heq] at h0 h1
            exact hiF (Finset.mem_filter.mpr ⟨hiI, h0, h1⟩)
          · intro heq
            have hiNF : iN ∈ F := (Finset.mem_filter.mp hiN).1
            have hdiN : d iN ≠ 0 := (Finset.mem_filter.mp hiN).2
            rw [← heq] at hiNF
            rcases (Finset.mem_filter.mp hiNF).2 with ⟨h0, h1⟩
            dsimp only [yN, d'] at h0 h1
            have hiNF' : iN ∈ F := (Finset.mem_filter.mp hiN).1
            simp only [hiNF', ↓reduceIte] at h0 h1
            dsimp only [stepNeg] at hstN
            by_cases hdpos : 0 < d iN
            · simp only [hdpos, ↓reduceIte] at hstN
              have hmul : tN * d iN = y iN := by
                rw [← hstN, div_mul_cancel₀ _ (ne_of_gt hdpos)]
              linarith
            · simp only [hdpos, ↓reduceIte] at hstN
              have hdneg : -d iN ≠ 0 := by intro h; exact hdiN (by linarith)
              have hmul : tN * (-d iN) = 1 - y iN := by
                rw [← hstN, div_mul_cancel₀ _ hdneg]
              linarith
        have hdg_all : ∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), d' i) = 0 := by
          intro h _
          have hsum_F : ∑ i ∈ I.filter (fun i => g i = h), d' i =
              ∑ i ∈ F.filter (fun i => g i = h), d i := by
            dsimp only [d']
            rw [← Finset.sum_filter]
            have hfeq : (I.filter (fun i => g i = h)).filter (fun i => i ∈ F) =
                F.filter (fun i => g i = h) := by
              ext i; simp only [Finset.mem_filter]; constructor
              · rintro ⟨⟨_, hgi⟩, hiF⟩; exact ⟨hiF, hgi⟩
              · rintro ⟨hiF, hgi⟩; exact ⟨⟨hFsub hiF, hgi⟩, hiF⟩
            rw [hfeq]
          rw [hsum_F]
          by_cases hhF : h ∈ F.image g
          · exact hdg h hhF
          · have hemp : F.filter (fun i => g i = h) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨hiF, hgi⟩
              exact hhF (Finset.mem_image.mpr ⟨i, hiF, hgi⟩)
            rw [hemp, Finset.sum_empty]
        have hgyP : ∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), yP i) = (k h : ℚ) := by
          intro h hh
          dsimp only [yP]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdg_all h hh, mul_zero, add_zero]
          exact hgy h hh
        have hgyN : ∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), yN i) = (k h : ℚ) := by
          intro h hh
          dsimp only [yN]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdg_all h hh, mul_zero, sub_zero]
          exact hgy h hh
        have hcardP : (I.filter (fun i => 0 < yP i ∧ yP i < 1)).card ≤ n := by
          have := Finset.card_lt_card hFP_sub; omega
        have hcardN : (I.filter (fun i => 0 < yN i ∧ yN i < 1)).card ≤ n := by
          have := Finset.card_lt_card hFN_sub; omega
        obtain ⟨μP, hμP_nn, hμP_1, hμP_m, hμP_supp⟩ := ih yP hcardP hyP_bounds hgyP
        obtain ⟨μN, hμN_nn, hμN_1, hμN_m, hμN_supp⟩ := ih yN hcardN hyN_bounds hgyN
        set α : ℚ := tN / (tP + tN)
        set β : ℚ := tP / (tP + tN)
        have hden : 0 < tP + tN := by linarith
        have hα_pos : 0 < α := div_pos htN_pos hden
        have hβ_pos : 0 < β := div_pos htP_pos hden
        have hαβ : α + β = 1 := by
          dsimp only [α, β]; field_simp [ne_of_gt hden]; ring
        have hcomb_y : ∀ i, α * yP i + β * yN i = y i := by
          intro i
          dsimp only [α, β, yP, yN]
          field_simp [ne_of_gt hden]
          ring
        refine ⟨fun S => α * μP S + β * μN S, ?_, ?_, ?_, ?_⟩
        · intro S hS
          exact add_nonneg (mul_nonneg (le_of_lt hα_pos) (hμP_nn S hS))
            (mul_nonneg (le_of_lt hβ_pos) (hμN_nn S hS))
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμP_1, hμN_1]
          linarith
        · intro i hi
          have hsplit : ∀ S ∈ I.powerset,
              (if i ∈ S then α * μP S + β * μN S else 0) =
              α * (if i ∈ S then μP S else 0) + β * (if i ∈ S then μN S else 0) := by
            intro S _; split_ifs <;> ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hμP_m i hi, hμN_m i hi, hcomb_y i]
        · intro S hS hpos
          have hmem_zero_one : ∀ (μ' : Finset ℕ → ℚ) (y' : ℕ → ℚ),
              (∀ T ∈ I.powerset, 0 ≤ μ' T) → (∑ T ∈ I.powerset, μ' T) = 1 →
              (∀ i ∈ I, (∑ T ∈ I.powerset, if i ∈ T then μ' T else 0) = y' i) →
              0 < μ' S →
              ∀ i ∈ I, (y' i = 0 → i ∉ S) ∧ (y' i = 1 → i ∈ S) := by
            intro μ' y' hnn' h1' hm' hpos' i hi
            constructor
            · intro hy0 hiS
              have hle : μ' S ≤ ∑ T ∈ I.powerset, if i ∈ T then μ' T else 0 := by
                have hpt := Finset.single_le_sum (s := I.powerset)
                  (f := fun T => if i ∈ T then μ' T else 0)
                  (fun T hT => by by_cases h : i ∈ T <;> simp [h, hnn' T hT]) hS
                simpa [hiS] using hpt
              rw [hm' i hi, hy0] at hle
              linarith
            · intro hy1
              by_contra hiS
              have hcomp : ∑ T ∈ I.powerset, (if i ∉ T then μ' T else 0) = 0 := by
                have hadd : (∑ T ∈ I.powerset, if i ∈ T then μ' T else 0) +
                    (∑ T ∈ I.powerset, if i ∉ T then μ' T else 0) = ∑ T ∈ I.powerset, μ' T := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro T _; by_cases h : i ∈ T <;> simp [h]
                rw [hm' i hi, hy1, h1'] at hadd
                linarith
              have hle : μ' S ≤ ∑ T ∈ I.powerset, if i ∉ T then μ' T else 0 := by
                have hpt := Finset.single_le_sum (s := I.powerset)
                  (f := fun T => if i ∉ T then μ' T else 0)
                  (fun T hT => by by_cases h : i ∉ T <;> simp [h, hnn' T hT]) hS
                simpa [hiS] using hpt
              linarith
          have hsmall_j : ∀ j ∈ J, (∑ i ∈ F, a i j * (1 - y i)) < 2 →
              (∀ i ∈ I \ F, (y i = 0 → i ∉ S) ∧ (y i = 1 → i ∈ S)) →
              (∑ i ∈ S, a i j) < (∑ i ∈ I, a i j * y i) + 2 := by
            intro j hj hlt2 hagree
            have hSsub : S ⊆ I := Finset.mem_powerset.mp hS
            have hSsum : ∑ i ∈ S, a i j = ∑ i ∈ I, if i ∈ S then a i j else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub]
            rw [hSsum]
            have hdiff : (∑ i ∈ I, if i ∈ S then a i j else 0) - (∑ i ∈ I, a i j * y i) ≤
                ∑ i ∈ F, a i j * (1 - y i) := by
              rw [← Finset.sum_sub_distrib]
              have hsplitI : I = F ∪ (I \ F) := (Finset.union_sdiff_of_subset hFsub).symm
              rw [hsplitI, Finset.sum_union Finset.disjoint_sdiff]
              have hIF_zero : ∑ i ∈ I \ F, ((if i ∈ S then a i j else 0) - a i j * y i) = 0 := by
                apply Finset.sum_eq_zero
                intro i hi
                rcases hIF01 i hi with h0 | h1'
                · have hnot : i ∉ S := (hagree i hi).1 h0
                  simp [hnot, h0]
                · have hmem : i ∈ S := (hagree i hi).2 h1'
                  simp [hmem, h1']
              rw [hIF_zero, add_zero]
              apply Finset.sum_le_sum
              intro i hiF
              have ha0 : 0 ≤ a i j := (ha_only i (hFsub hiF)).1 j hj
              by_cases hiS : i ∈ S
              · simp only [hiS, ↓reduceIte]; linarith
              · simp only [hiS, ↓reduceIte]
                have hy0 := (hy i (hFsub hiF)).1
                have hy1 := (hy i (hFsub hiF)).2
                nlinarith
            linarith
          have hbranch : 0 < μP S ∨ 0 < μN S := by
            by_contra hboth
            push Not at hboth
            nlinarith
          rcases hbranch with hPpos | hNpos
          · rcases hμP_supp S hS hPpos with ⟨hcard_h, hbound_j⟩
            refine ⟨hcard_h, ?_⟩
            intro j hj
            by_cases hbig : 2 ≤ ∑ i ∈ F, a i j * (1 - y i)
            · have hdot0 : ∑ i ∈ I, a i j * d' i = 0 := by
                dsimp only [d']
                have h1 : ∀ i ∈ I, a i j * (if i ∈ F then d i else 0) =
                    if i ∈ F then a i j * d i else 0 := by
                  intro i _; split_ifs <;> ring
                rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr hFsub]
                exact hda j hj hbig
              have hsame : ∑ i ∈ I, a i j * yP i = ∑ i ∈ I, a i j * y i := by
                dsimp only [yP]
                have h1 : ∀ i ∈ I, a i j * (y i + tP * d' i) =
                    a i j * y i + tP * (a i j * d' i) := fun i _ => by ring
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
                  hdot0, mul_zero, add_zero]
              rw [← hsame]
              exact hbound_j j hj
            · apply hsmall_j j hj (lt_of_not_ge hbig)
              intro i hi
              have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
              have hiF : i ∉ F := (Finset.mem_sdiff.mp hi).2
              have heq : yP i = y i := by simp [yP, d', hiF]
              have hzo := hmem_zero_one μP yP hμP_nn hμP_1 hμP_m hPpos i hiI
              rwa [heq] at hzo
          · rcases hμN_supp S hS hNpos with ⟨hcard_h, hbound_j⟩
            refine ⟨hcard_h, ?_⟩
            intro j hj
            by_cases hbig : 2 ≤ ∑ i ∈ F, a i j * (1 - y i)
            · have hdot0 : ∑ i ∈ I, a i j * d' i = 0 := by
                dsimp only [d']
                have h1 : ∀ i ∈ I, a i j * (if i ∈ F then d i else 0) =
                    if i ∈ F then a i j * d i else 0 := by
                  intro i _; split_ifs <;> ring
                rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr hFsub]
                exact hda j hj hbig
              have hsame : ∑ i ∈ I, a i j * yN i = ∑ i ∈ I, a i j * y i := by
                dsimp only [yN]
                have h1 : ∀ i ∈ I, a i j * (y i - tN * d' i) =
                    a i j * y i - tN * (a i j * d' i) := fun i _ => by ring
                rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  hdot0, mul_zero, sub_zero]
              rw [← hsame]
              exact hbound_j j hj
            · apply hsmall_j j hj (lt_of_not_ge hbig)
              intro i hi
              have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
              have hiF : i ∉ F := (Finset.mem_sdiff.mp hi).2
              have heq : yN i = y i := by simp [yN, d', hiF]
              have hzo := hmem_zero_one μN yN hμN_nn hμN_1 hμN_m hNpos i hiI
              rwa [heq] at hzo
      · have hF0 : F.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hFne)
        exact ih y (by change F.card ≤ n; omega) hy hgy
  exact hmain (I.filter (fun i => 0 < x i ∧ x i < 1)).card x le_rfl
    (fun i hi => ⟨(hIa i hi).1, (hIa i hi).2.1⟩) hgx
