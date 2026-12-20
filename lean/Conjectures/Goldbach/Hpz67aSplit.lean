import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma exists_nonzero_kernel :
    ∀ (m k : ℕ), m < k → ∀ (M : Fin m → Fin k → ℚ),
      ∃ v : Fin k → ℚ, (∃ j : Fin k, v j ≠ 0) ∧ ∀ i : Fin m, (∑ j : Fin k, M i j * v j) = 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hk _
    refine ⟨fun j => if j.val = 0 then 1 else 0, ?_, fun i => Fin.elim0 i⟩
    refine ⟨⟨0, hk⟩, ?_⟩
    simp
  | succ m ih =>
    intro k hk M
    by_cases hrow0 : ∀ j : Fin k, M 0 j = 0
    · obtain ⟨v, hv_ne, hv_eq⟩ := ih k (by omega) (fun i j => M i.succ j)
      refine ⟨v, hv_ne, fun i => ?_⟩
      refine Fin.cases ?_ (fun i' => hv_eq i') i
      exact Finset.sum_eq_zero fun j _ => by rw [hrow0 j, zero_mul]
    · push Not at hrow0
      obtain ⟨j0, hj0⟩ := hrow0
      cases k with
      | zero => omega
      | succ k' =>
        let M' : Fin m → Fin k' → ℚ := fun i j =>
          M i.succ (j0.succAbove j) - (M i.succ j0 / M 0 j0) * M 0 (j0.succAbove j)
        obtain ⟨v', hv'_ne, hv'_eq⟩ := ih k' (by omega) M'
        let v0 : ℚ := -(∑ j : Fin k', M 0 (j0.succAbove j) * v' j) / M 0 j0
        let v : Fin (k' + 1) → ℚ := j0.insertNth v0 v'
        have hv_j0 : v j0 = v0 := by simp [v]
        have hv_succ : ∀ j : Fin k', v (j0.succAbove j) = v' j := fun j => by simp [v]
        refine ⟨v, ?_, ?_⟩
        · obtain ⟨j1, hj1⟩ := hv'_ne
          exact ⟨j0.succAbove j1, by rw [hv_succ j1]; exact hj1⟩
        · intro i
          have hsplit : (∑ j : Fin (k' + 1), M i j * v j) =
              M i j0 * v0 + ∑ j : Fin k', M i (j0.succAbove j) * v' j := by
            rw [Fin.sum_univ_succAbove _ j0, hv_j0]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [hv_succ j]
          rw [hsplit]
          refine Fin.cases ?_ (fun i' => ?_) i
          · dsimp only [v0]
            field_simp [hj0]
            ring
          · have hrow := hv'_eq i'
            have hexp :
                (∑ j : Fin k', M' i' j * v' j) =
                  (∑ j : Fin k', M i'.succ (j0.succAbove j) * v' j) -
                    (M i'.succ j0 / M 0 j0) * (∑ j : Fin k', M 0 (j0.succAbove j) * v' j) := by
              have hterm :
                  (∑ j : Fin k', M' i' j * v' j) =
                    ∑ j : Fin k',
                      (M i'.succ (j0.succAbove j) * v' j -
                        (M i'.succ j0 / M 0 j0) * (M 0 (j0.succAbove j) * v' j)) :=
                Finset.sum_congr rfl fun j _ => by dsimp only [M']; ring
              rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [hexp] at hrow
            dsimp only [v0]
            have hmul : M i'.succ j0 * (-(∑ j : Fin k', M 0 (j0.succAbove j) * v' j) / M 0 j0) =
                -((M i'.succ j0 / M 0 j0) * ∑ j : Fin k', M 0 (j0.succAbove j) * v' j) := by ring
            rw [hmul]
            linarith

private lemma exists_nonzero_kernel_finset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (C : Finset β) (hlt : R.card < C.card) (M : α → β → ℚ) :
    ∃ d : β → ℚ, (∀ j, j ∉ C → d j = 0) ∧ (∃ j ∈ C, d j ≠ 0) ∧
      ∀ r ∈ R, (∑ j ∈ C, M r j * d j) = 0 := by
  classical
  let eR : Fin R.card ≃ {a // a ∈ R} := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let eC : Fin C.card ≃ {b // b ∈ C} := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  obtain ⟨v, ⟨j1, hj1⟩, hv⟩ :=
    exists_nonzero_kernel R.card C.card hlt (fun i j => M (eR i).1 (eC j).1)
  let d : β → ℚ := fun b => if hb : b ∈ C then v (eC.symm ⟨b, hb⟩) else 0
  have hd_mem : ∀ j : Fin C.card, d (eC j).1 = v j := by
    intro j
    simp only [d, (eC j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  refine ⟨d, fun b hb => by simp only [d, hb, ↓reduceDIte], ⟨(eC j1).1, (eC j1).2, ?_⟩, ?_⟩
  · rw [hd_mem j1]; exact hj1
  · intro r hr
    let i0 : Fin R.card := eR.symm ⟨r, hr⟩
    have hi0 : (eR i0).1 = r := by simp [i0]
    have hsum_eq : (∑ j ∈ C, M r j * d j) = ∑ j : Fin C.card, M (eR i0).1 (eC j).1 * v j := by
      symm
      refine Finset.sum_bij (fun (j : Fin C.card) _ => (eC j).1) (fun j _ => (eC j).2) ?_ ?_ ?_
      · intro j1 _ j2 _ heq
        exact eC.injective (Subtype.ext heq)
      · intro b hb
        exact ⟨eC.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩
      · intro j _
        rw [hi0, hd_mem j]
    rw [hsum_eq]
    exact hv i0

private lemma is_int_sum_finset {α : Type*} (S : Finset α) (g : α → ℚ)
    (hg : ∀ a ∈ S, ∃ z : ℤ, g a = z) :
    ∃ z : ℤ, (∑ a ∈ S, g a) = z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S' ha ih =>
    obtain ⟨z1, hz1⟩ := hg a (Finset.mem_insert_self a S')
    obtain ⟨z2, hz2⟩ := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    refine ⟨z1 + z2, ?_⟩
    rw [Finset.sum_insert ha, hz1, hz2, Int.cast_add]

private lemma exists_good_direction {n : ℕ} (p : Fin 2 → Equiv.Perm (Fin n))
    (x : Fin n → ℚ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hFne : ((Finset.univ : Finset (Fin n)).filter (fun i => 0 < x i ∧ x i < 1)).Nonempty) :
    let P := fun (y : Fin n → ℚ) (s : Fin 2) (t : Fin (n + 1)) =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), y (p s i)
    ∃ d : Fin n → ℚ,
      (∀ i, ¬(0 < x i ∧ x i < 1) → d i = 0) ∧
      (∃ i, d i ≠ 0) ∧
      ∀ s t, (∃ z : ℤ, P x s t = z) → P d s t = 0 := by
  classical
  set P : (Fin n → ℚ) → Fin 2 → Fin (n + 1) → ℚ := fun y s t =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), y (p s i)
  set F := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < x i ∧ x i < 1)
  set B : Fin 2 → Finset (Fin (n + 1)) := fun s =>
    Finset.univ.filter (fun t : Fin (n + 1) => ∃ z : ℤ, P x s t = z)
  have hB0 : ∀ s : Fin 2, (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∈ B s := by
    intro s
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, ?_⟩
    simp [P]
  let hasNext : Fin 2 → Fin (n + 1) → Prop := fun s t =>
    ((B s).filter (fun u => t < u)).Nonempty
  let nextB : Fin 2 → Fin (n + 1) → Fin (n + 1) := fun s t =>
    if h : hasNext s t then ((B s).filter (fun u => t < u)).min' h else t
  let blk : Fin 2 → Fin (n + 1) → Finset (Fin n) := fun s t =>
    F.filter (fun i => t.val ≤ ((p s).symm i).val ∧ ((p s).symm i).val < (nextB s t).val)
  let C : Fin 2 → Finset (Fin (n + 1)) := fun s =>
    (B s).filter (fun t => hasNext s t ∧ (blk s t).Nonempty)
  have hnext_mem : ∀ s t, hasNext s t → nextB s t ∈ B s ∧ t < nextB s t := by
    intro s t h
    have hm := Finset.min'_mem ((B s).filter (fun u => t < u)) h
    have hm' := Finset.mem_filter.mp hm
    simp only [nextB, h, ↓reduceDIte]
    exact hm'
  have hnext_le : ∀ s t u, hasNext s t → u ∈ B s → t < u → nextB s t ≤ u := by
    intro s t u h hu htu
    simp only [nextB, h, ↓reduceDIte]
    exact Finset.min'_le _ u (Finset.mem_filter.mpr ⟨hu, htu⟩)
  have hblk_card_ge2 : ∀ s, ∀ t ∈ C s, 2 ≤ (blk s t).card := by
    intro s t ht
    have ht' := Finset.mem_filter.mp ht
    have htB : t ∈ B s := ht'.1
    have hhn : hasNext s t := ht'.2.1
    have hne : (blk s t).Nonempty := ht'.2.2
    have hpos : 1 ≤ (blk s t).card := Finset.card_pos.mpr hne
    by_contra hlt2
    have hc1 : (blk s t).card = 1 := by omega
    obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hc1
    have hi0_mem : i0 ∈ blk s t := by rw [hi0_eq]; exact Finset.mem_singleton_self i0
    have hi0F : i0 ∈ F := (Finset.mem_filter.mp hi0_mem).1
    have hi0_frac : 0 < x i0 ∧ x i0 < 1 := (Finset.mem_filter.mp hi0F).2
    have htn := hnext_mem s t hhn
    obtain ⟨z1, hz1⟩ := (Finset.mem_filter.mp htB).2
    obtain ⟨z2, hz2⟩ := (Finset.mem_filter.mp htn.1).2
    set I := Finset.univ.filter (fun j : Fin n => t.val ≤ j.val ∧ j.val < (nextB s t).val)
    have hdiff_sum : (∑ j ∈ I, x (p s j)) = P x s (nextB s t) - P x s t := by
      have hunion : Finset.univ.filter (fun j : Fin n => j.val < (nextB s t).val) =
          Finset.univ.filter (fun j : Fin n => j.val < t.val) ∪ I := by
        ext j
        simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : t.val < (nextB s t).val := htn.2
        omega
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => j.val < t.val)) I := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      have hadd : P x s (nextB s t) = P x s t + ∑ j ∈ I, x (p s j) := by
        simp only [P]
        rw [hunion, Finset.sum_union hdisj]
      linarith
    have hdiff_int : (∑ j ∈ I, x (p s j)) = ((z2 - z1 : ℤ) : ℚ) := by
      rw [hdiff_sum, hz2, hz1, Int.cast_sub]
    set j0 := (p s).symm i0
    have hj0I : j0 ∈ I := by
      have hbounds := (Finset.mem_filter.mp hi0_mem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbounds⟩
    have hrest_int : ∀ j ∈ I.erase j0, ∃ z : ℤ, x (p s j) = z := by
      intro j hj
      have hj_ne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hjI : j ∈ I := (Finset.mem_erase.mp hj).2
      have hnotF : p s j ∉ F := by
        intro hFmem
        have hmem_blk : p s j ∈ blk s t := by
          refine Finset.mem_filter.mpr ⟨hFmem, ?_⟩
          rw [Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp hjI).2
        rw [hi0_eq] at hmem_blk
        have heq : p s j = i0 := Finset.mem_singleton.mp hmem_blk
        have hjeq : j = j0 := by simp [j0, ← heq]
        exact hj_ne hjeq
      have hbounds := hx (p s j)
      have h01 : x (p s j) = 0 ∨ x (p s j) = 1 := by
        by_contra h
        push Not at h
        have hpos' : 0 < x (p s j) := lt_of_le_of_ne hbounds.1 (Ne.symm h.1)
        have hlt' : x (p s j) < 1 := lt_of_le_of_ne hbounds.2 h.2
        exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos', hlt'⟩)
      rcases h01 with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
    obtain ⟨zr, hzr⟩ := is_int_sum_finset (I.erase j0) (fun j => x (p s j)) hrest_int
    have hxi0_int : x i0 = ((z2 - z1 - zr : ℤ) : ℚ) := by
      have hsplit := Finset.add_sum_erase I (fun j => x (p s j)) hj0I
      rw [hdiff_int, hzr] at hsplit
      have hpj0 : p s j0 = i0 := Equiv.apply_symm_apply (p s) i0
      rw [hpj0] at hsplit
      push_cast
      linarith
    have hgt0 : (0 : ℤ) < z2 - z1 - zr := by
      have : (0 : ℚ) < ((z2 - z1 - zr : ℤ) : ℚ) := by linarith [hi0_frac.1, hxi0_int]
      exact_mod_cast this
    have hlt1 : z2 - z1 - zr < (1 : ℤ) := by
      have : ((z2 - z1 - zr : ℤ) : ℚ) < (1 : ℚ) := by linarith [hi0_frac.2, hxi0_int]
      exact_mod_cast this
    omega
  have hblk_disj : ∀ s, Set.PairwiseDisjoint (C s : Set (Fin (n + 1))) (blk s) := by
    intro s t1 ht1 t2 ht2 hne
    change Disjoint (blk s t1) (blk s t2)
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    have ht1' := Finset.mem_filter.mp ht1
    have ht2' := Finset.mem_filter.mp ht2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : nextB s t1 ≤ t2 := hnext_le s t1 t2 ht1'.2.1 ht2'.1 hlt
      have : (nextB s t1).val ≤ t2.val := hle
      omega
    · have hle : nextB s t2 ≤ t1 := hnext_le s t2 t1 ht2'.2.1 ht1'.1 hgt
      have : (nextB s t2).val ≤ t1.val := hle
      omega
  have hblk_union_sub : ∀ s, (C s).biUnion (blk s) ⊆ F := by
    intro s i hi
    rcases Finset.mem_biUnion.mp hi with ⟨t, _, hit⟩
    exact (Finset.mem_filter.mp hit).1
  have h2C_le : ∀ s, 2 * (C s).card ≤ ((C s).biUnion (blk s)).card := by
    intro s
    rw [Finset.card_biUnion (hblk_disj s)]
    calc
      2 * (C s).card = (C s).card * 2 := Nat.mul_comm 2 _
      _ = ∑ _t ∈ C s, 2 := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ t ∈ C s, (blk s t).card := Finset.sum_le_sum fun t ht => hblk_card_ge2 s t ht
  have h2C_le_F : ∀ s, 2 * (C s).card ≤ F.card :=
    fun s => le_trans (h2C_le s) (Finset.card_le_card (hblk_union_sub s))
  have hP_zero_of_C : ∀ d : Fin n → ℚ, (∀ i, i ∉ F → d i = 0) →
      ∀ s, (∀ t ∈ C s, (∑ i ∈ blk s t, d i) = 0) →
      ∀ t ∈ B s, P d s t = 0 := by
    intro d hd0 s hCs
    suffices haux : ∀ k : ℕ, ∀ t : Fin (n + 1), t.val = k → t ∈ B s → P d s t = 0 from
      fun t ht => haux t.val t rfl ht
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t htk htB
      by_cases ht0 : t.val = 0
      · have hem : Finset.univ.filter (fun i : Fin n => i.val < t.val) = ∅ := by
          ext i; simp [ht0]
        simp [P, hem]
      · set prevSet := (B s).filter (fun u => u < t)
        have hprev_ne : prevSet.Nonempty := ⟨⟨0, Nat.zero_lt_succ n⟩,
          Finset.mem_filter.mpr ⟨hB0 s, by change 0 < t.val; omega⟩⟩
        set t0 := prevSet.max' hprev_ne
        have ht0_mem : t0 ∈ prevSet := Finset.max'_mem prevSet hprev_ne
        have ht0B : t0 ∈ B s := (Finset.mem_filter.mp ht0_mem).1
        have ht0_lt : t0 < t := (Finset.mem_filter.mp ht0_mem).2
        have hhn0 : hasNext s t0 := ⟨t, Finset.mem_filter.mpr ⟨htB, ht0_lt⟩⟩
        have hnext0_eq : nextB s t0 = t := by
          have h1 : nextB s t0 ≤ t := hnext_le s t0 t hhn0 htB ht0_lt
          have h2 := hnext_mem s t0 hhn0
          by_contra hne
          have hlt : nextB s t0 < t := lt_of_le_of_ne h1 hne
          have hmem : nextB s t0 ∈ prevSet := Finset.mem_filter.mpr ⟨h2.1, hlt⟩
          have hle : nextB s t0 ≤ t0 := Finset.le_max' prevSet (nextB s t0) hmem
          exact not_lt_of_ge hle h2.2
        have hprev_zero : P d s t0 = 0 := ih t0.val (by rw [← htk]; exact ht0_lt) t0 rfl ht0B
        set I := Finset.univ.filter (fun j : Fin n => t0.val ≤ j.val ∧ j.val < t.val)
        have hsplit : P d s t = P d s t0 + ∑ j ∈ I, d (p s j) := by
          have hunion : Finset.univ.filter (fun j : Fin n => j.val < t.val) =
              Finset.univ.filter (fun j : Fin n => j.val < t0.val) ∪ I := by
            ext j
            simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            have : t0.val < t.val := ht0_lt
            omega
          have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => j.val < t0.val)) I := by
            rw [Finset.disjoint_left]
            intro j h1 h2
            have a1 := (Finset.mem_filter.mp h1).2
            have a2 := (Finset.mem_filter.mp h2).2
            omega
          simp only [P]
          rw [hunion, Finset.sum_union hdisj]
        have hI_eq_blk : (∑ j ∈ I, d (p s j)) = ∑ i ∈ blk s t0, d i := by
          have h1 : (∑ j ∈ I, d (p s j)) = ∑ i ∈ I.image (p s), d i := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact (p s).injective hab
          rw [h1]
          have hsub_blk : blk s t0 ⊆ I.image (p s) := by
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            rw [hnext0_eq] at hi'
            exact Finset.mem_image.mpr ⟨(p s).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩,
              Equiv.apply_symm_apply (p s) i⟩
          rw [← Finset.sum_sdiff hsub_blk]
          have hzero_rest : (∑ i ∈ (I.image (p s)) \ blk s t0, d i) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hi1 := (Finset.mem_sdiff.mp hi).1
            have hi2 := (Finset.mem_sdiff.mp hi).2
            rcases Finset.mem_image.mp hi1 with ⟨j, hjI, rfl⟩
            have hj_b := (Finset.mem_filter.mp hjI).2
            have hnotF : p s j ∉ F := by
              intro hFmem
              apply hi2
              refine Finset.mem_filter.mpr ⟨hFmem, ?_⟩
              rw [Equiv.symm_apply_apply, hnext0_eq]
              exact hj_b
            exact hd0 (p s j) hnotF
          rw [hzero_rest, zero_add]
        have hblk_zero : (∑ i ∈ blk s t0, d i) = 0 := by
          by_cases hne : (blk s t0).Nonempty
          · exact hCs t0 (Finset.mem_filter.mpr ⟨ht0B, hhn0, hne⟩)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        rw [hsplit, hprev_zero, hI_eq_blk, hblk_zero, add_zero]
  by_cases hstrict : (C 0).card + (C 1).card < F.card
  · set R : Finset (Fin 2 × Fin (n + 1)) :=
      ((C 0).image (fun t => ((0 : Fin 2), t))) ∪ ((C 1).image (fun t => ((1 : Fin 2), t)))
    have hRcard : R.card = (C 0).card + (C 1).card := by
      have hdisj : Disjoint ((C 0).image (fun t => ((0 : Fin 2), t)))
          ((C 1).image (fun t => ((1 : Fin 2), t))) := by
        rw [Finset.disjoint_left]
        intro a h0 h1
        rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
        have : (1 : Fin 2) = 0 := congrArg Prod.fst heq
        exact absurd this (by decide)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    let M : (Fin 2 × Fin (n + 1)) → Fin n → ℚ := fun st i =>
      if i ∈ blk st.1 st.2 then 1 else 0
    obtain ⟨d, hd0, ⟨i0, _, hi0⟩, hd_eq⟩ :=
      exists_nonzero_kernel_finset R F (by rw [hRcard]; exact hstrict) M
    refine ⟨d, fun i hi => hd0 i (by simp [F, hi]), ⟨i0, hi0⟩, fun s t ht => ?_⟩
    apply hP_zero_of_C d hd0 s _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    intro t1 ht1
    have hmemR : (s, t1) ∈ R := by
      fin_cases s
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t1, ht1, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t1, ht1, rfl⟩)
    have hrow := hd_eq (s, t1) hmemR
    have hsum_blk : (∑ i ∈ F, M (s, t1) i * d i) = ∑ i ∈ blk s t1, d i := by
      have hsub : blk s t1 ⊆ F := Finset.filter_subset _ _
      have h1 : (∑ i ∈ F, M (s, t1) i * d i) = ∑ i ∈ F, if i ∈ blk s t1 then d i else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases h : i ∈ blk s t1 <;> simp [M, h]
      rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rw [← hsum_blk]
    exact hrow
  · have hC0_2 : 2 * (C 0).card = F.card := by
      have := h2C_le_F 0; have := h2C_le_F 1; omega
    have hC1_2 : 2 * (C 1).card = F.card := by
      have := h2C_le_F 0; have := h2C_le_F 1; omega
    have hFpos : 0 < F.card := Finset.card_pos.mpr hFne
    have hC1_ne : (C 1).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t_drop, ht_drop⟩ := hC1_ne
    have hunion0 : (C 0).biUnion (blk 0) = F :=
      Finset.eq_of_subset_of_card_le (hblk_union_sub 0) (by have := h2C_le 0; omega)
    have hunion1 : (C 1).biUnion (blk 1) = F :=
      Finset.eq_of_subset_of_card_le (hblk_union_sub 1) (by have := h2C_le 1; omega)
    set C1' := (C 1).erase t_drop
    set R : Finset (Fin 2 × Fin (n + 1)) :=
      ((C 0).image (fun t => ((0 : Fin 2), t))) ∪ (C1'.image (fun t => ((1 : Fin 2), t)))
    have hRcard : R.card = (C 0).card + C1'.card := by
      have hdisj : Disjoint ((C 0).image (fun t => ((0 : Fin 2), t)))
          (C1'.image (fun t => ((1 : Fin 2), t))) := by
        rw [Finset.disjoint_left]
        intro a h0 h1
        rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
        have : (1 : Fin 2) = 0 := congrArg Prod.fst heq
        exact absurd this (by decide)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    have hRlt : R.card < F.card := by
      have hcer : C1'.card = (C 1).card - 1 := Finset.card_erase_of_mem ht_drop
      omega
    let M : (Fin 2 × Fin (n + 1)) → Fin n → ℚ := fun st i =>
      if i ∈ blk st.1 st.2 then 1 else 0
    obtain ⟨d, hd0, ⟨i0, _, hi0⟩, hd_eq⟩ := exists_nonzero_kernel_finset R F hRlt M
    have hC0_zero : ∀ t1 ∈ C 0, (∑ i ∈ blk 0 t1, d i) = 0 := by
      intro t1 ht1
      have hrow := hd_eq (0, t1) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t1, ht1, rfl⟩))
      have hsum_blk : (∑ i ∈ F, M (0, t1) i * d i) = ∑ i ∈ blk 0 t1, d i := by
        have hsub : blk 0 t1 ⊆ F := Finset.filter_subset _ _
        have h1 : (∑ i ∈ F, M (0, t1) i * d i) = ∑ i ∈ F, if i ∈ blk 0 t1 then d i else 0 := by
          apply Finset.sum_congr rfl; intro i _
          by_cases h : i ∈ blk 0 t1 <;> simp [M, h]
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      rw [← hsum_blk]; exact hrow
    have hC1'_zero : ∀ t1 ∈ C1', (∑ i ∈ blk 1 t1, d i) = 0 := by
      intro t1 ht1
      have hrow := hd_eq (1, t1) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t1, ht1, rfl⟩))
      have hsum_blk : (∑ i ∈ F, M (1, t1) i * d i) = ∑ i ∈ blk 1 t1, d i := by
        have hsub : blk 1 t1 ⊆ F := Finset.filter_subset _ _
        have h1 : (∑ i ∈ F, M (1, t1) i * d i) = ∑ i ∈ F, if i ∈ blk 1 t1 then d i else 0 := by
          apply Finset.sum_congr rfl; intro i _
          by_cases h : i ∈ blk 1 t1 <;> simp [M, h]
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      rw [← hsum_blk]; exact hrow
    have hsumF0 : (∑ i ∈ F, d i) = 0 := by
      rw [← hunion0, Finset.sum_biUnion (hblk_disj 0)]
      exact Finset.sum_eq_zero hC0_zero
    have hC1_zero : ∀ t1 ∈ C 1, (∑ i ∈ blk 1 t1, d i) = 0 := by
      intro t1 ht1
      by_cases heq : t1 = t_drop
      · subst heq
        have htot : (∑ t ∈ C 1, ∑ i ∈ blk 1 t, d i) = 0 := by
          rw [← Finset.sum_biUnion (hblk_disj 1), hunion1]
          exact hsumF0
        rw [← Finset.add_sum_erase _ _ ht_drop] at htot
        have hrest0 : (∑ t ∈ C1', ∑ i ∈ blk 1 t, d i) = 0 := Finset.sum_eq_zero hC1'_zero
        change (∑ i ∈ blk 1 t1, d i) + (∑ t ∈ C1', ∑ i ∈ blk 1 t, d i) = 0 at htot
        linarith
      · exact hC1'_zero t1 (Finset.mem_erase.mpr ⟨heq, ht1⟩)
    refine ⟨d, fun i hi => hd0 i (by simp [F, hi]), ⟨i0, hi0⟩, fun s t ht => ?_⟩
    apply hP_zero_of_C d hd0 s _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    fin_cases s
    · exact hC0_zero
    · exact hC1_zero

private lemma round_budget_ind {n : ℕ} (p : Fin 2 → Equiv.Perm (Fin n))
    (c : Fin n → ℚ) (w b : Fin 2 → Fin (n + 1) → ℚ) (hw : ∀ s t, 0 ≤ w s t) :
    let P := fun (y : Fin n → ℚ) (s : Fin 2) (t : Fin (n + 1)) =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), y (p s i)
    let L := fun y : Fin n → ℚ =>
      (∑ i, c i * y i) + ∑ s, ∑ t, w s t * (P y s t - b s t) ^ 2
    let f := fun (y : Fin n → ℚ) s t => P y s t - ((⌊P y s t⌋ : ℤ) : ℚ)
    let Phi := fun y : Fin n → ℚ => L y + ∑ s, ∑ t, w s t * f y s t * (1 - f y s t)
    ∀ m : ℕ, ∀ x : Fin n → ℚ,
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      ((Finset.univ : Finset (Fin n)).filter (fun i => 0 < x i ∧ x i < 1)).card +
        ((Finset.univ : Finset (Fin 2 × Fin (n + 1))).filter
          (fun st => P x st.1 st.2 ≠ ((⌊P x st.1 st.2⌋ : ℤ) : ℚ))).card = m →
      ∃ y : Fin n → ℚ,
        (∀ i, y i = 0 ∨ y i = 1) ∧
        (∀ i, (x i = 0 ∨ x i = 1) → y i = x i) ∧
        (∀ s t, ((⌊P x s t⌋ : ℤ) : ℚ) ≤ P y s t ∧ P y s t ≤ ((⌊P x s t⌋ : ℤ) : ℚ) + 1 ∧
          (P x s t = ((⌊P x s t⌋ : ℤ) : ℚ) → P y s t = P x s t)) ∧
        L y ≤ Phi x := by
  classical
  dsimp only
  set P : (Fin n → ℚ) → Fin 2 → Fin (n + 1) → ℚ := fun y s t =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), y (p s i)
  set L : (Fin n → ℚ) → ℚ := fun y =>
    (∑ i, c i * y i) + ∑ s, ∑ t, w s t * (P y s t - b s t) ^ 2
  set f : (Fin n → ℚ) → Fin 2 → Fin (n + 1) → ℚ := fun y s t =>
    P y s t - ((⌊P y s t⌋ : ℤ) : ℚ)
  set Phi : (Fin n → ℚ) → ℚ := fun y =>
    L y + ∑ s, ∑ t, w s t * f y s t * (1 - f y s t)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hx hm
    set F := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < x i ∧ x i < 1)
    set N := (Finset.univ : Finset (Fin 2 × Fin (n + 1))).filter
      (fun st => P x st.1 st.2 ≠ ((⌊P x st.1 st.2⌋ : ℤ) : ℚ))
    by_cases hFne : F.Nonempty
    · obtain ⟨d0, hd0_supp, ⟨i_nz, hi_nz⟩, hd0_P⟩ := exists_good_direction p x hx hFne
      let k : Fin 2 → Fin (n + 1) → ℤ := fun s t => ⌊P x s t⌋
      let slope : (Fin n → ℚ) → ℚ := fun d =>
        (∑ i, c i * d i) +
          ∑ s, ∑ t, w s t * P d s t * (2 * ((k s t : ℤ) : ℚ) + 1 - 2 * b s t)
      let d : Fin n → ℚ := if slope d0 ≤ 0 then d0 else fun i => -d0 i
      have hd_supp : ∀ i, ¬(0 < x i ∧ x i < 1) → d i = 0 := by
        intro i hi
        by_cases hs : slope d0 ≤ 0
        · simp only [d, hs, ↓reduceIte]; exact hd0_supp i hi
        · simp only [d, hs, ↓reduceIte, hd0_supp i hi, neg_zero]
      have hd_nz : ∃ i, d i ≠ 0 := by
        refine ⟨i_nz, ?_⟩
        by_cases hs : slope d0 ≤ 0
        · simp only [d, hs, ↓reduceIte]; exact hi_nz
        · simp only [d, hs, ↓reduceIte, neg_ne_zero]; exact hi_nz
      have hP_neg : ∀ s t, P (fun i => -d0 i) s t = -P d0 s t := fun s t => by
        simp only [P, Finset.sum_neg_distrib]
      have hd_P : ∀ s t, P x s t = ((k s t : ℤ) : ℚ) → P d s t = 0 := by
        intro s t hkeq
        have h0 : P d0 s t = 0 := hd0_P s t ⟨k s t, hkeq⟩
        by_cases hs : slope d0 ≤ 0
        · simp only [d, hs, ↓reduceIte]; exact h0
        · simp only [d, hs, ↓reduceIte, hP_neg, h0, neg_zero]
      have hslope_le : slope d ≤ 0 := by
        by_cases hs : slope d0 ≤ 0
        · simp only [d, hs, ↓reduceIte]
        · simp only [d, hs, ↓reduceIte]
          have hneg : slope (fun i => -d0 i) = -slope d0 := by
            simp only [slope, hP_neg]
            have h1 : (∑ i : Fin n, c i * -d0 i) = -(∑ i : Fin n, c i * d0 i) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            have h2 :
                (∑ s : Fin 2, ∑ t : Fin (n + 1),
                  w s t * -P d0 s t * (2 * ((k s t : ℤ) : ℚ) + 1 - 2 * b s t)) =
                -(∑ s : Fin 2, ∑ t : Fin (n + 1),
                  w s t * P d0 s t * (2 * ((k s t : ℤ) : ℚ) + 1 - 2 * b s t)) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl; intro s _
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun t _ => by ring
            rw [h1, h2]; ring
          rw [hneg]; linarith
      set Fnz := F.filter (fun i => d i ≠ 0)
      set Nnz := N.filter (fun st => P d st.1 st.2 ≠ 0)
      have hFnz_ne : Fnz.Nonempty := by
        obtain ⟨i1, hi1⟩ := hd_nz
        have hi1F : i1 ∈ F := by
          by_contra hnot
          have hnot' : ¬(0 < x i1 ∧ x i1 < 1) := by simpa [F] using hnot
          exact hi1 (hd_supp i1 hnot')
        exact ⟨i1, Finset.mem_filter.mpr ⟨hi1F, hi1⟩⟩
      let stepV : Fin n → ℚ := fun i => if 0 < d i then (1 - x i) / d i else x i / (-d i)
      let stepP : Fin 2 × Fin (n + 1) → ℚ := fun st =>
        if 0 < P d st.1 st.2 then (((k st.1 st.2 : ℤ) : ℚ) + 1 - P x st.1 st.2) / P d st.1 st.2
        else (P x st.1 st.2 - ((k st.1 st.2 : ℤ) : ℚ)) / (-P d st.1 st.2)
      set cand := Fnz.image stepV ∪ Nnz.image stepP
      have hcand_ne : cand.Nonempty := by
        obtain ⟨i1, hi1⟩ := hFnz_ne
        exact ⟨stepV i1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i1, hi1, rfl⟩)⟩
      set lam := cand.min' hcand_ne
      have hlam_mem : lam ∈ cand := Finset.min'_mem cand hcand_ne
      have hstepV_pos : ∀ i ∈ Fnz, 0 < stepV i := by
        intro i hi
        have hiF := (Finset.mem_filter.mp hi).1
        have hne := (Finset.mem_filter.mp hi).2
        have hf := (Finset.mem_filter.mp hiF).2
        by_cases hp : 0 < d i
        · simp only [stepV, hp, ↓reduceIte]; exact div_pos (by linarith) hp
        · have hn : 0 < -d i := by
            have : d i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
            linarith
          simp only [stepV, hp, ↓reduceIte]; exact div_pos hf.1 hn
      have hstepP_pos : ∀ st ∈ Nnz, 0 < stepP st := by
        intro st hst
        have hstN := (Finset.mem_filter.mp hst).1
        have hne := (Finset.mem_filter.mp hst).2
        have hneq := (Finset.mem_filter.mp hstN).2
        have hfl : ((k st.1 st.2 : ℤ) : ℚ) ≤ P x st.1 st.2 := Int.floor_le (P x st.1 st.2)
        have hfl_lt : ((k st.1 st.2 : ℤ) : ℚ) < P x st.1 st.2 := lt_of_le_of_ne hfl (Ne.symm hneq)
        have hlt1 : P x st.1 st.2 < ((k st.1 st.2 : ℤ) : ℚ) + 1 := Int.lt_floor_add_one (P x st.1 st.2)
        by_cases hp : 0 < P d st.1 st.2
        · simp only [stepP, hp, ↓reduceIte]; exact div_pos (by linarith) hp
        · have hn : 0 < -P d st.1 st.2 := by
            have : P d st.1 st.2 < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
            linarith
          simp only [stepP, hp, ↓reduceIte]; exact div_pos (by linarith) hn
      have hlam_pos : 0 < lam := by
        rcases Finset.mem_union.mp hlam_mem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, hi, heq⟩; rw [← heq]; exact hstepV_pos i hi
        · rcases Finset.mem_image.mp h2 with ⟨st, hst, heq⟩; rw [← heq]; exact hstepP_pos st hst
      let x' : Fin n → ℚ := fun i => x i + lam * d i
      have hP_lin : ∀ s t, P x' s t = P x s t + lam * P d s t := by
        intro s t
        simp only [P, x', Finset.sum_add_distrib, Finset.mul_sum]
      have hx'_bounds : ∀ i, 0 ≤ x' i ∧ x' i ≤ 1 := by
        intro i
        by_cases hiF : i ∈ F
        · by_cases hdi : d i = 0
          · simp only [x', hdi, mul_zero, add_zero]; exact hx i
          · have hiFnz : i ∈ Fnz := Finset.mem_filter.mpr ⟨hiF, hdi⟩
            have hle : lam ≤ stepV i :=
              Finset.min'_le cand _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hiFnz, rfl⟩))
            have hf := (Finset.mem_filter.mp hiF).2
            by_cases hp : 0 < d i
            · simp only [stepV, hp, ↓reduceIte] at hle
              have hmul : lam * d i ≤ 1 - x i := (le_div_iff₀ hp).mp hle
              exact ⟨by nlinarith, by linarith⟩
            · have hn : 0 < -d i := by
                have : d i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hdi
                linarith
              simp only [stepV, hp, ↓reduceIte] at hle
              have hmul : lam * (-d i) ≤ x i := (le_div_iff₀ hn).mp hle
              exact ⟨by linarith, by nlinarith⟩
        · have hdi : d i = 0 := hd_supp i (by simpa [F] using hiF)
          simp only [x', hdi, mul_zero, add_zero]; exact hx i
      have hx'_fix01 : ∀ i, (x i = 0 ∨ x i = 1) → x' i = x i := by
        intro i h01
        have hnot : ¬(0 < x i ∧ x i < 1) := by rintro ⟨h1, h2⟩; rcases h01 with h | h <;> linarith
        simp only [x', hd_supp i hnot, mul_zero, add_zero]
      have hPx'_bounds : ∀ s t,
          ((k s t : ℤ) : ℚ) ≤ P x' s t ∧ P x' s t ≤ ((k s t : ℤ) : ℚ) + 1 ∧
          (P x s t = ((k s t : ℤ) : ℚ) → P x' s t = P x s t) := by
        intro s t
        by_cases hkeq : P x s t = ((k s t : ℤ) : ℚ)
        · have hPd0 : P d s t = 0 := hd_P s t hkeq
          have hPx' : P x' s t = P x s t := by rw [hP_lin, hPd0, mul_zero, add_zero]
          exact ⟨by linarith, by linarith, fun _ => hPx'⟩
        · have hstN : (s, t) ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeq⟩
          have hfl : ((k s t : ℤ) : ℚ) ≤ P x s t := Int.floor_le (P x s t)
          have hlt1 : P x s t < ((k s t : ℤ) : ℚ) + 1 := Int.lt_floor_add_one (P x s t)
          by_cases hPd0 : P d s t = 0
          · have hPx' : P x' s t = P x s t := by rw [hP_lin, hPd0, mul_zero, add_zero]
            exact ⟨by linarith, by linarith, fun h => (hkeq h).elim⟩
          · have hstNnz : (s, t) ∈ Nnz := Finset.mem_filter.mpr ⟨hstN, hPd0⟩
            have hle : lam ≤ stepP (s, t) :=
              Finset.min'_le cand _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s, t), hstNnz, rfl⟩))
            rw [hP_lin]
            by_cases hp : 0 < P d s t
            · simp only [stepP, hp, ↓reduceIte] at hle
              have hmul : lam * P d s t ≤ ((k s t : ℤ) : ℚ) + 1 - P x s t := (le_div_iff₀ hp).mp hle
              exact ⟨by nlinarith, by linarith, fun h => (hkeq h).elim⟩
            · have hn : 0 < -P d s t := by
                have : P d s t < 0 := lt_of_le_of_ne (le_of_not_gt hp) hPd0
                linarith
              simp only [stepP, hp, ↓reduceIte] at hle
              have hmul : lam * (-P d s t) ≤ P x s t - ((k s t : ℤ) : ℚ) := (le_div_iff₀ hn).mp hle
              exact ⟨by linarith, by nlinarith, fun h => (hkeq h).elim⟩
      set F' := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < x' i ∧ x' i < 1)
      set N' := (Finset.univ : Finset (Fin 2 × Fin (n + 1))).filter
        (fun st => P x' st.1 st.2 ≠ ((⌊P x' st.1 st.2⌋ : ℤ) : ℚ))
      have hF'_sub : F' ⊆ F := by
        intro i hi
        have hf' := (Finset.mem_filter.mp hi).2
        by_contra hnot
        have hdi : d i = 0 := hd_supp i (by simpa [F] using hnot)
        have hx'eq : x' i = x i := by simp [x', hdi]
        rw [hx'eq] at hf'
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf'⟩)
      have hN'_sub : N' ⊆ N := by
        intro st hst
        have hneq' := (Finset.mem_filter.mp hst).2
        by_contra hnot
        have hkeq : P x st.1 st.2 = ((k st.1 st.2 : ℤ) : ℚ) := by
          have : ¬(P x st.1 st.2 ≠ ((⌊P x st.1 st.2⌋ : ℤ) : ℚ)) := by simpa [N] using hnot
          exact not_not.mp this
        have hPx' := (hPx'_bounds st.1 st.2).2.2 hkeq
        rw [hPx'] at hneq'
        exact hneq' hkeq
      have hm'_lt : F'.card + N'.card < m := by
        have hF_le : F'.card ≤ F.card := Finset.card_le_card hF'_sub
        have hN_le : N'.card ≤ N.card := Finset.card_le_card hN'_sub
        rcases Finset.mem_union.mp hlam_mem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, hi, heq⟩
          have hiF := (Finset.mem_filter.mp hi).1
          have hdi := (Finset.mem_filter.mp hi).2
          have hi_nF' : i ∉ F' := by
            intro hiF'
            have hf' := (Finset.mem_filter.mp hiF').2
            by_cases hp : 0 < d i
            · simp only [stepV, hp, ↓reduceIte] at heq
              have hx'1 : x' i = 1 := by
                simp only [x', ← heq]
                have hne : d i ≠ 0 := ne_of_gt hp
                field_simp [hne]; ring
              linarith
            · have hn : 0 < -d i := by
                have : d i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hdi
                linarith
              simp only [stepV, hp, ↓reduceIte] at heq
              have hx'0 : x' i = 0 := by
                simp only [x', ← heq]
                have hne : d i ≠ 0 := hdi
                field_simp [hne]; ring
              linarith
          have hss : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF'_sub, fun h => hi_nF' (h ▸ hiF)⟩
          have hlt := Finset.card_lt_card hss
          omega
        · rcases Finset.mem_image.mp h2 with ⟨st, hst, heq⟩
          have hstN := (Finset.mem_filter.mp hst).1
          have hPd := (Finset.mem_filter.mp hst).2
          have hst_nN' : st ∉ N' := by
            intro hstN'
            have hneq' := (Finset.mem_filter.mp hstN').2
            by_cases hp : 0 < P d st.1 st.2
            · simp only [stepP, hp, ↓reduceIte] at heq
              have hval : P x' st.1 st.2 = (((k st.1 st.2 + 1 : ℤ)) : ℚ) := by
                rw [hP_lin, ← heq]
                have hne : P d st.1 st.2 ≠ 0 := ne_of_gt hp
                push_cast
                field_simp [hne]; ring
              rw [hval, Int.floor_intCast] at hneq'
              exact hneq' rfl
            · have hn : 0 < -P d st.1 st.2 := by
                have : P d st.1 st.2 < 0 := lt_of_le_of_ne (le_of_not_gt hp) hPd
                linarith
              simp only [stepP, hp, ↓reduceIte] at heq
              have hval : P x' st.1 st.2 = ((k st.1 st.2 : ℤ) : ℚ) := by
                rw [hP_lin, ← heq]
                field_simp [hPd]; ring
              rw [hval, Int.floor_intCast] at hneq'
              exact hneq' rfl
          have hss : N' ⊂ N := Finset.ssubset_iff_subset_ne.mpr ⟨hN'_sub, fun h => hst_nN' (h ▸ hstN)⟩
          have hlt := Finset.card_lt_card hss
          omega
      have hPhi_le : Phi x' ≤ Phi x := by
        have hf_match : ∀ s t, f x' s t * (1 - f x' s t) =
            (P x' s t - ((k s t : ℤ) : ℚ)) * (((k s t : ℤ) : ℚ) + 1 - P x' s t) := by
          intro s t
          have hb := hPx'_bounds s t
          by_cases htop : P x' s t = ((k s t : ℤ) : ℚ) + 1
          · have htop' : P x' s t = (((k s t + 1 : ℤ)) : ℚ) := by push_cast; exact htop
            have hf0 : f x' s t = 0 := by simp [f, htop']
            rw [hf0, htop]; ring
          · have hlt : P x' s t < ((k s t : ℤ) : ℚ) + 1 := lt_of_le_of_ne hb.2.1 htop
            have hfl_eq : ⌊P x' s t⌋ = k s t := Int.floor_eq_iff.mpr ⟨hb.1, hlt⟩
            simp only [f, hfl_eq]
            ring
        have hdiff : Phi x' - Phi x = lam * slope d := by
          have hterm : ∀ s t,
              (w s t * (P x' s t - b s t) ^ 2 + w s t * f x' s t * (1 - f x' s t)) -
              (w s t * (P x s t - b s t) ^ 2 + w s t * f x s t * (1 - f x s t)) =
              lam * (w s t * P d s t * (2 * ((k s t : ℤ) : ℚ) + 1 - 2 * b s t)) := by
            intro s t
            have h1 := hf_match s t
            have h2 : f x s t * (1 - f x s t) =
                (P x s t - ((k s t : ℤ) : ℚ)) * (((k s t : ℤ) : ℚ) + 1 - P x s t) := by
              simp only [f, k]; ring
            have hmul1 : w s t * f x' s t * (1 - f x' s t) = w s t * (f x' s t * (1 - f x' s t)) := by ring
            have hmul2 : w s t * f x s t * (1 - f x s t) = w s t * (f x s t * (1 - f x s t)) := by ring
            rw [hmul1, hmul2, h1, h2, hP_lin s t]
            ring
          have hlin_c : (∑ i : Fin n, c i * x' i) - (∑ i : Fin n, c i * x i) =
              lam * ∑ i : Fin n, c i * d i := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [x']; ring
          have hquad_w :
              ((∑ s : Fin 2, ∑ t : Fin (n + 1), w s t * (P x' s t - b s t) ^ 2) +
                (∑ s : Fin 2, ∑ t : Fin (n + 1), w s t * f x' s t * (1 - f x' s t))) -
              ((∑ s : Fin 2, ∑ t : Fin (n + 1), w s t * (P x s t - b s t) ^ 2) +
                (∑ s : Fin 2, ∑ t : Fin (n + 1), w s t * f x s t * (1 - f x s t))) =
              lam * ∑ s : Fin 2, ∑ t : Fin (n + 1),
                w s t * P d s t * (2 * ((k s t : ℤ) : ℚ) + 1 - 2 * b s t) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro s _
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => hterm s t
          simp only [Phi, L, slope]
          linarith
        have hmul_le : lam * slope d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam_pos) hslope_le
        linarith
      obtain ⟨y, hy01, hyfix, hyP, hyL⟩ := ih (F'.card + N'.card) hm'_lt x' hx'_bounds rfl
      refine ⟨y, hy01, fun i h01 => (hyfix i (by rw [hx'_fix01 i h01]; exact h01)).trans (hx'_fix01 i h01),
        fun s t => ?_, le_trans hyL hPhi_le⟩
      have hb1 := hPx'_bounds s t
      have hb2 : ((⌊P x' s t⌋ : ℤ) : ℚ) ≤ P y s t ∧ P y s t ≤ ((⌊P x' s t⌋ : ℤ) : ℚ) + 1 ∧
          (P x' s t = ((⌊P x' s t⌋ : ℤ) : ℚ) → P y s t = P x' s t) := hyP s t
      by_cases hkeq : P x s t = ((k s t : ℤ) : ℚ)
      · have hPx' : P x' s t = P x s t := hb1.2.2 hkeq
        have hfl' : ((⌊P x' s t⌋ : ℤ) : ℚ) = ((k s t : ℤ) : ℚ) := by rw [hPx']
        have hy_eq : P y s t = P x s t := by
          rw [← hPx']
          exact hb2.2.2 (by rw [hPx']; exact hkeq)
        exact ⟨by linarith, by linarith, fun _ => hy_eq⟩
      · by_cases htop : P x' s t = ((k s t : ℤ) : ℚ) + 1
        · have htop' : P x' s t = (((k s t + 1 : ℤ)) : ℚ) := by push_cast; exact htop
          have hfl' : ⌊P x' s t⌋ = k s t + 1 := by rw [htop', Int.floor_intCast]
          have hy_eq : P y s t = P x' s t := hb2.2.2 (by rw [hfl']; exact htop')
          exact ⟨by linarith, by linarith, fun h => (hkeq h).elim⟩
        · have hlt : P x' s t < ((k s t : ℤ) : ℚ) + 1 := lt_of_le_of_ne hb1.2.1 htop
          have hfl' : ⌊P x' s t⌋ = k s t := Int.floor_eq_iff.mpr ⟨hb1.1, hlt⟩
          rw [hfl'] at hb2
          exact ⟨hb2.1, hb2.2.1, fun h => (hkeq h).elim⟩
    · have hx01 : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
        intro i
        have hi_nF : i ∉ F := fun h => hFne ⟨i, h⟩
        have hb := hx i
        by_contra h
        push Not at h
        exact hi_nF (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          lt_of_le_of_ne hb.1 (Ne.symm h.1), lt_of_le_of_ne hb.2 h.2⟩)
      have hPhi_ge : L x ≤ Phi x := by
        have hnn : 0 ≤ ∑ s : Fin 2, ∑ t : Fin (n + 1), w s t * f x s t * (1 - f x s t) := by
          apply Finset.sum_nonneg; intro s _
          apply Finset.sum_nonneg; intro t _
          have hfl : ((⌊P x s t⌋ : ℤ) : ℚ) ≤ P x s t := Int.floor_le (P x s t)
          have hlt1 : P x s t < ((⌊P x s t⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one (P x s t)
          have hf0 : 0 ≤ f x s t := by simp only [f]; linarith
          have hf1 : 0 ≤ 1 - f x s t := by simp only [f]; linarith
          exact mul_nonneg (mul_nonneg (hw s t) hf0) hf1
        simp only [Phi]; linarith
      refine ⟨x, hx01, fun _ _ => rfl, fun s t => ?_, hPhi_ge⟩
      have hfl := Int.floor_le (P x s t)
      have hlt1 := Int.lt_floor_add_one (P x s t)
      exact ⟨hfl, le_of_lt hlt1, fun _ => rfl⟩

private lemma binary_sum_nat {n : ℕ} (p : Fin 2 → Equiv.Perm (Fin n))
    (u : Fin n → ℚ) (hu : ∀ i, u i = 0 ∨ u i = 1) (s : Fin 2) (t : Fin (n + 1)) :
    ∃ N : ℕ, (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), u (p s i)) = (N : ℚ) := by
  classical
  let b : Fin n → ℕ := fun i => if u i = 1 then 1 else 0
  refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), b (p s i), ?_⟩
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases hu (p s i) with h0 | h1
  · simp [b, h0]
  · simp [b, h1]

private lemma split_ind {n : ℕ} (p : Fin 2 → Equiv.Perm (Fin n)) :
    let P := fun (x : Fin n → ℚ) (s : Fin 2) (t : Fin (n + 1)) =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), x (p s i)
    ∀ m : ℕ, 0 < m → ∀ a : Fin n → ℕ, (∀ i, a i ≤ m) →
      let x := fun i => (a i : ℚ) / (m : ℚ)
      ∃ y : Fin m → Fin n → ℚ,
        (∀ j i, y j i = 0 ∨ y j i = 1) ∧
        (∀ i, (∑ j, y j i) = (a i : ℚ)) ∧
        ∀ j s t, |P (y j) s t - P x s t| < 1 := by
  classical
  dsimp only
  set P : (Fin n → ℚ) → Fin 2 → Fin (n + 1) → ℚ := fun y s t =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), y (p s i)
  intro m
  induction m with
  | zero =>
    intro h0; omega
  | succ k ih =>
    intro _ a ha
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun _ i => (a i : ℚ), ?_, ?_, ?_⟩
      · intro _ i
        have hi := ha i
        have hcase : a i = 0 ∨ a i = 1 := by omega
        rcases hcase with h0 | h1
        · left; simp [h0]
        · right; simp [h1]
      · intro i; simp
      · intro j s t
        simp only [Nat.zero_add, Nat.cast_one, div_one, sub_self, abs_zero]
        linarith
    · have hk_pos : 0 < k := by omega
      have hk_pos_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk_pos
      have hk1_pos : 0 < k + 1 := Nat.zero_lt_succ k
      have hk1_pos_q : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr hk1_pos
      let x : Fin n → ℚ := fun i => (a i : ℚ) / ((k + 1 : ℕ) : ℚ)
      have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
        intro i
        have haq : (a i : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := Nat.cast_le.mpr (ha i)
        exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hk1_pos_q),
          (div_le_one hk1_pos_q).mpr haq⟩
      obtain ⟨y0, hy0_01, hy0_fix, hy0_P, _⟩ :=
        round_budget_ind p (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => le_refl 0) _ x hx rfl
      let b0 : Fin n → ℕ := fun i => if y0 i = 1 then 1 else 0
      have hb0_cast : ∀ i, (b0 i : ℚ) = y0 i := by
        intro i
        rcases hy0_01 i with h0 | h1
        · simp [b0, h0]
        · simp [b0, h1]
      have hb0_le_a : ∀ i, b0 i ≤ a i := by
        intro i
        by_cases ha0 : a i = 0
        · have hx0 : x i = 0 := by simp [x, ha0]
          have hy0 : y0 i = 0 := (hy0_fix i (Or.inl hx0)).trans hx0
          simp [b0, hy0]
        · have : b0 i ≤ 1 := by by_cases h : y0 i = 1 <;> simp [b0, h]
          omega
      let a' : Fin n → ℕ := fun i => a i - b0 i
      have ha'_le : ∀ i, a' i ≤ k := by
        intro i
        have hai := ha i
        by_cases htop : a i = k + 1
        · have hx1 : x i = 1 := by
            simp only [x, htop]
            exact div_self (ne_of_gt hk1_pos_q)
          have hy1 : y0 i = 1 := (hy0_fix i (Or.inr hx1)).trans hx1
          have hb1 : b0 i = 1 := by simp [b0, hy1]
          simp only [a', htop, hb1]; omega
        · simp only [a']; omega
      obtain ⟨y', hy'_01, hy'_sum, hy'_P⟩ := ih hk_pos a' ha'_le
      let y : Fin (k + 1) → Fin n → ℚ := Fin.cons y0 y'
      refine ⟨y, ?_, ?_, ?_⟩
      · intro j i
        exact Fin.cases (hy0_01 i) (fun j' => hy'_01 j' i) j
      · intro i
        rw [Fin.sum_univ_succ]
        simp only [y, Fin.cons_zero, Fin.cons_succ]
        rw [hy'_sum i, ← hb0_cast i]
        have hadd : b0 i + a' i = a i := by
          have := hb0_le_a i
          simp only [a']; omega
        exact_mod_cast hadd
      · intro j s t
        set I := Finset.univ.filter (fun i : Fin n => i.val < t.val)
        set A : ℕ := ∑ i ∈ I, a (p s i)
        set B0 : ℕ := ∑ i ∈ I, b0 (p s i)
        set A' : ℕ := ∑ i ∈ I, a' (p s i)
        have hAB : A' + B0 = A := by
          simp only [A', B0, A]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          have := hb0_le_a (p s i)
          simp only [a']; omega
        have hPx : P x s t = (A : ℚ) / ((k + 1 : ℕ) : ℚ) := by
          simp only [P, x, A, I, Nat.cast_sum, div_eq_mul_inv, ← Finset.sum_mul]
        have hPy0 : P y0 s t = (B0 : ℚ) := by
          simp only [P, B0, I, Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ => (hb0_cast (p s i)).symm
        have hPx' : P (fun i => (a' i : ℚ) / (k : ℚ)) s t = (A' : ℚ) / (k : ℚ) := by
          simp only [P, A', I, Nat.cast_sum, div_eq_mul_inv, ← Finset.sum_mul]
        set q : ℕ := A / (k + 1)
        set r : ℕ := A % (k + 1)
        have hqr : (k + 1) * q + r = A := Nat.div_add_mod A (k + 1)
        have hr_lt : r < k + 1 := Nat.mod_lt A hk1_pos
        have hfl_x : ⌊P x s t⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff, hPx]
          constructor
          · rw [le_div_iff₀ hk1_pos_q]
            have hle : q * (k + 1) ≤ A := by rw [Nat.mul_comm]; omega
            exact_mod_cast hle
          · rw [div_lt_iff₀ hk1_pos_q]
            have hlt : A < (q + 1) * (k + 1) := by
              rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
            push_cast
            exact_mod_cast hlt
        have hb0_P := hy0_P s t
        dsimp only at hb0_P
        change ((⌊P x s t⌋ : ℤ) : ℚ) ≤ P y0 s t ∧ P y0 s t ≤ ((⌊P x s t⌋ : ℤ) : ℚ) + 1 ∧
          (P x s t = ((⌊P x s t⌋ : ℤ) : ℚ) → P y0 s t = P x s t) at hb0_P
        rw [hfl_x, hPy0] at hb0_P
        have hB0_ge : q ≤ B0 := by
          have : (q : ℚ) ≤ (B0 : ℚ) := by simpa using hb0_P.1
          exact_mod_cast this
        have hB0_le : B0 ≤ q + 1 := by
          have : (B0 : ℚ) ≤ ((q + 1 : ℕ) : ℚ) := by push_cast; simpa using hb0_P.2.1
          exact_mod_cast this
        have hr0_B0 : r = 0 → B0 = q := by
          intro hr0
          have hAx : P x s t = (q : ℚ) := by
            rw [hPx, div_eq_iff (ne_of_gt hk1_pos_q)]
            have hAeq : A = q * (k + 1) := by rw [Nat.mul_comm]; omega
            exact_mod_cast hAeq
          have hBeq : (B0 : ℚ) = (q : ℚ) := (hb0_P.2.2 (by simpa using hAx)).trans hAx
          exact_mod_cast hBeq
        change |P (y j) s t - P x s t| < 1
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [y, Fin.cons_zero]
          rw [hPy0, hPx]
          by_cases hr0 : r = 0
          · have hBq := hr0_B0 hr0
            have hAx : (A : ℚ) / ((k + 1 : ℕ) : ℚ) = (q : ℚ) := by
              rw [div_eq_iff (ne_of_gt hk1_pos_q)]
              have : A = q * (k + 1) := by rw [Nat.mul_comm]; omega
              exact_mod_cast this
            rw [hBq, hAx, sub_self, abs_zero]
            linarith
          · have hq_lt : (q : ℚ) < (A : ℚ) / ((k + 1 : ℕ) : ℚ) := by
              rw [lt_div_iff₀ hk1_pos_q]
              have : q * (k + 1) < A := by rw [Nat.mul_comm]; omega
              exact_mod_cast this
            have hlt_q1 : (A : ℚ) / ((k + 1 : ℕ) : ℚ) < (q : ℚ) + 1 := by
              rw [div_lt_iff₀ hk1_pos_q]
              have : A < (q + 1) * (k + 1) := by rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
              push_cast; exact_mod_cast this
            have hBq1 : (q : ℚ) ≤ (B0 : ℚ) := Nat.cast_le.mpr hB0_ge
            have hBq2 : (B0 : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hB0_le
            rw [abs_lt]
            exact ⟨by linarith, by linarith⟩
        · simp only [y, Fin.cons_succ]
          obtain ⟨N, hN⟩ := binary_sum_nat p (y' j') (hy'_01 j') s t
          change P (y' j') s t = (N : ℚ) at hN
          have hih_bd := hy'_P j' s t
          change |P (y' j') s t - P (fun i => (a' i : ℚ) / (k : ℚ)) s t| < 1 at hih_bd
          rw [hN, hPx', abs_lt] at hih_bd
          have h1 : (A' : ℚ) < ((k * (N + 1) : ℕ) : ℚ) := by
            have := hih_bd.1
            have hmul : ((N : ℚ) - (A' : ℚ) / (k : ℚ)) * (k : ℚ) > -1 * (k : ℚ) := by
              nlinarith
            have hdiv : ((A' : ℚ) / (k : ℚ)) * (k : ℚ) = (A' : ℚ) := div_mul_cancel₀ _ (ne_of_gt hk_pos_q)
            push_cast; linarith
          have h2 : ((k * N : ℕ) : ℚ) < ((A' + k : ℕ) : ℚ) := by
            have := hih_bd.2
            have hmul : ((N : ℚ) - (A' : ℚ) / (k : ℚ)) * (k : ℚ) < 1 * (k : ℚ) := by
              nlinarith
            have hdiv : ((A' : ℚ) / (k : ℚ)) * (k : ℚ) = (A' : ℚ) := div_mul_cancel₀ _ (ne_of_gt hk_pos_q)
            push_cast; linarith
          have h1_nat : A' < k * (N + 1) := by exact_mod_cast h1
          have h2_nat : k * N < A' + k := by exact_mod_cast h2
          rw [hN, hPx]
          by_cases hr0 : r = 0
          · have hBq := hr0_B0 hr0
            have hA'eq : A' = k * q := by
              have hmul : (k + 1) * q = k * q + q := by rw [Nat.add_mul, one_mul]
              omega
            have hqN : q ≤ N := by
              have : k * q < k * (N + 1) := by omega
              have := Nat.lt_of_mul_lt_mul_left this
              omega
            have hNq : N ≤ q := by
              have : k * N < k * (q + 1) := by
                rw [Nat.mul_add, mul_one]; omega
              have := Nat.lt_of_mul_lt_mul_left this
              omega
            have hNeq : N = q := by omega
            have hAx : (A : ℚ) / ((k + 1 : ℕ) : ℚ) = (q : ℚ) := by
              rw [div_eq_iff (ne_of_gt hk1_pos_q)]
              have : A = q * (k + 1) := by rw [Nat.mul_comm]; omega
              exact_mod_cast this
            rw [hNeq, hAx, sub_self, abs_zero]
            linarith
          · have hA'_lo : k * q ≤ A' := by
              have hmul : (k + 1) * q = k * q + q := by rw [Nat.add_mul, one_mul]
              omega
            have hA'_hi : A' ≤ k * (q + 1) := by
              have hmul1 : (k + 1) * q = k * q + q := by rw [Nat.add_mul, one_mul]
              have hmul2 : k * (q + 1) = k * q + k := by rw [Nat.mul_add, mul_one]
              omega
            have hqN : q ≤ N := by
              have : k * q < k * (N + 1) := by omega
              have := Nat.lt_of_mul_lt_mul_left this
              omega
            have hNq1 : N ≤ q + 1 := by
              have : k * N < k * (q + 2) := by
                have hm1 : k * (q + 1) + k = k * (q + 2) := by ring
                omega
              have := Nat.lt_of_mul_lt_mul_left this
              omega
            have hq_lt : (q : ℚ) < (A : ℚ) / ((k + 1 : ℕ) : ℚ) := by
              rw [lt_div_iff₀ hk1_pos_q]
              have : q * (k + 1) < A := by rw [Nat.mul_comm]; omega
              exact_mod_cast this
            have hlt_q1 : (A : ℚ) / ((k + 1 : ℕ) : ℚ) < (q : ℚ) + 1 := by
              rw [div_lt_iff₀ hk1_pos_q]
              have : A < (q + 1) * (k + 1) := by rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
              push_cast; exact_mod_cast this
            have hNq_q : (q : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hqN
            have hNq1_q : (N : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hNq1
            rw [abs_lt]
            exact ⟨by linarith, by linarith⟩

theorem Conjectures.Goldbach.Hpz67aSplit : (by
  classical
  exact
    ∀ (n : ℕ) (p : Fin 2 → Equiv.Perm (Fin n)),
      let P := fun (x : Fin n → ℚ) (s : Fin 2) (t : Fin (n+1)) =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), x (p s i)
      ∀ (m : ℕ) (a : Fin n → ℕ), 0 < m → (∀ i, a i ≤ m) →
        let x := fun i => (a i : ℚ) / m
        ∃ y : Fin m → Fin n → ℚ, (∀ j i, y j i = 0 ∨ y j i = 1) ∧
          (∀ i, (∑ j, y j i) = (a i : ℚ)) ∧
          ∀ j s t, |P (y j) s t - P x s t| < 1) := by
  classical
  intro n p
  dsimp only
  intro m a hm ha
  exact split_ind p m hm a ha
