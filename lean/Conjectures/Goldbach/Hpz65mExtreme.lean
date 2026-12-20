import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma sum_disjoint_intervals_le {k : ℕ} (hk : 0 < k) (m M : Fin k → ℚ)
    (hmM : ∀ j : Fin k, m j ≤ M j)
    (hstep : ∀ j l : Fin k, j < l → M j ≤ m l) :
    (∑ j : Fin k, (M j - m j)) ≤ M ⟨k - 1, Nat.sub_lt hk one_pos⟩ - m ⟨0, hk⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ k' =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih (Nat.succ_pos k')
        (fun j => m j.castSucc) (fun j => M j.castSucc)
        (fun j => hmM j.castSucc)
        (fun j l hjl => hstep j.castSucc l.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjl))
      have hlink : M ⟨k', Nat.lt_succ_of_lt (Nat.lt_succ_self k')⟩ ≤ m (Fin.last (k' + 1)) :=
        hstep ⟨k', Nat.lt_succ_of_lt (Nat.lt_succ_self k')⟩ (Fin.last (k' + 1))
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))
      have hlast : (Fin.last (k' + 1) : Fin (k' + 2)) = ⟨k' + 1 + 1 - 1, Nat.sub_lt hk one_pos⟩ :=
        Fin.ext rfl
      have h0 : (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)).castSucc = ⟨0, hk⟩ := Fin.ext rfl
      have hlast' : (⟨k' + 1 - 1, Nat.sub_lt (Nat.succ_pos k') one_pos⟩ : Fin (k' + 1)).castSucc =
          ⟨k', Nat.lt_succ_of_lt (Nat.lt_succ_self k')⟩ := Fin.ext rfl
      rw [h0, hlast'] at hih
      rw [hlast] at hlink ⊢
      linarith

private lemma sq_sum_eq_sum_sq_add_cross {k : ℕ} (d : Fin k → ℚ) :
    (∑ j : Fin k, d j) ^ 2 =
      (∑ j : Fin k, (d j) ^ 2) + ∑ j : Fin k, ∑ l ∈ Finset.univ.erase j, d j * d l := by
  rw [sq, Finset.sum_mul]
  have hrew : (∑ j : Fin k, d j * ∑ l : Fin k, d l) =
      ∑ j : Fin k, ((d j) ^ 2 + ∑ l ∈ Finset.univ.erase j, d j * d l) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun l => d j * d l) (Finset.mem_univ j), sq]
  rw [hrew, Finset.sum_add_distrib]

theorem Conjectures.Goldbach.Hpz65mExtreme : (by
  classical
  exact
    ∀ (n k : ℕ) (x : Fin n → ℚ) (B : Fin n → Fin k → ℚ),
      0 < k → Monotone x → (∀ i, -1 ≤ x i ∧ x i ≤ 1) →
      (∀ i j, 0 ≤ B i j) → (∀ j, (∑ i, B i j) = 1) →
      (∀ i u : Fin n, ∀ j l : Fin k, i < u → j < l → B i l * B u j = 0) →
      let w := fun i => ∑ j, B i j
      let L := (∑ i, w i * (x i)^2) - ∑ j, (∑ i, B i j * x i)^2
      0 ≤ L ∧ L ≤ 1 ∧ (L = 1 ↔
        (∀ i, 0 < w i → x i = -1 ∨ x i = 1) ∧
        ∃ h : ℕ, (∑ i, if x i = 1 then w i else 0) = (h : ℚ)+1/2)) := by
  classical
  intro n k x B hk hmono hx hB0 hBcol hBmono
  dsimp only
  let w : Fin n → ℚ := fun i => ∑ j, B i j
  let b : Fin k → ℚ := fun j => ∑ i, B i j * x i
  let V : Fin k → ℚ := fun j => ∑ i, B i j * (x i - b j) ^ 2
  let L : ℚ := (∑ i, w i * (x i) ^ 2) - ∑ j, (b j) ^ 2
  have hL_eq : L = ∑ j : Fin k, V j := by
    have hVj : ∀ j : Fin k, V j = (∑ i, B i j * (x i) ^ 2) - (b j) ^ 2 := by
      intro j
      dsimp only [V]
      have hexp : ∑ i, B i j * (x i - b j) ^ 2 =
          ∑ i, (B i j * (x i) ^ 2 - (2 * b j) * (B i j * x i) + (b j) ^ 2 * B i j) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hBcol j]
      change (∑ i, B i j * (x i) ^ 2) - 2 * b j * b j + (b j) ^ 2 * 1 =
        (∑ i, B i j * (x i) ^ 2) - (b j) ^ 2
      ring
    rw [Finset.sum_congr rfl (fun j _ => hVj j), Finset.sum_sub_distrib, Finset.sum_comm]
    dsimp only [L, w]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
  have hL_nn : 0 ≤ L := by
    rw [hL_eq]
    exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => mul_nonneg (hB0 i j) (sq_nonneg _)))
  let S : Fin k → Finset (Fin n) := fun j => Finset.univ.filter (fun i : Fin n => 0 < B i j)
  have hSne : ∀ j : Fin k, (S j).Nonempty := by
    intro j
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ i : Fin n, B i j = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hnot : i ∉ S j := by rw [hemp]; simp
      have hle : B i j ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      exact le_antisymm hle (hB0 i j)
    linarith [hBcol j]
  let lo : Fin k → Fin n := fun j => (S j).min' (hSne j)
  let hi : Fin k → Fin n := fun j => (S j).max' (hSne j)
  let m : Fin k → ℚ := fun j => x (lo j)
  let M : Fin k → ℚ := fun j => x (hi j)
  let d : Fin k → ℚ := fun j => M j - m j
  let c : Fin k → ℚ := fun j => (M j + m j) / 2
  have hmM : ∀ j : Fin k, m j ≤ M j := fun j =>
    hmono (Finset.min'_le (S j) (hi j) (Finset.max'_mem (S j) (hSne j)))
  have hd_nn : ∀ j : Fin k, 0 ≤ d j := fun j => sub_nonneg.mpr (hmM j)
  have hstep : ∀ j l : Fin k, j < l → M j ≤ m l := by
    intro j l hjl
    have hhi_pos : 0 < B (hi j) j := (Finset.mem_filter.mp (Finset.max'_mem (S j) (hSne j))).2
    have hlo_pos : 0 < B (lo l) l := (Finset.mem_filter.mp (Finset.min'_mem (S l) (hSne l))).2
    have hle : hi j ≤ lo l := by
      by_contra hlt
      push Not at hlt
      have hmul0 := hBmono (lo l) (hi j) j l hlt hjl
      have hmul_pos := mul_pos hlo_pos hhi_pos
      linarith
    exact hmono hle
  have hsum_d_le : (∑ j : Fin k, d j) ≤ 2 := by
    have h1 := sum_disjoint_intervals_le hk m M hmM hstep
    have hM1 : M ⟨k - 1, Nat.sub_lt hk one_pos⟩ ≤ 1 := (hx _).2
    have hm1 : -1 ≤ m ⟨0, hk⟩ := (hx _).1
    linarith
  have hpop : ∀ j : Fin k,
      (d j) ^ 2 / 4 - V j =
        (∑ i : Fin n, B i j * ((M j - x i) * (x i - m j))) + (b j - c j) ^ 2 := by
    intro j
    have hvar : (∑ i : Fin n, B i j * (x i - c j) ^ 2) = V j + (b j - c j) ^ 2 := by
      dsimp only [V]
      have hexp :
          ∑ i : Fin n, B i j * (x i - c j) ^ 2 =
            ∑ i : Fin n, (B i j * (x i - b j) ^ 2 + (2 * (b j - c j)) * (B i j * x i) -
              (2 * (b j - c j) * b j) * B i j + (b j - c j) ^ 2 * B i j) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hBcol j]
      change (∑ i, B i j * (x i - b j) ^ 2) + 2 * (b j - c j) * b j -
        2 * (b j - c j) * b j * 1 + (b j - c j) ^ 2 * 1 =
        (∑ i, B i j * (x i - b j) ^ 2) + (b j - c j) ^ 2
      ring
    have hmid : (d j) ^ 2 / 4 - (∑ i : Fin n, B i j * (x i - c j) ^ 2) =
        ∑ i : Fin n, B i j * ((M j - x i) * (x i - m j)) := by
      have h1 : (d j) ^ 2 / 4 = ∑ i : Fin n, B i j * ((d j) ^ 2 / 4) := by
        rw [← Finset.sum_mul, hBcol j, one_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [d, c]
      ring
    linarith
  have hpop_term_nn : ∀ j : Fin k, ∀ i : Fin n, 0 ≤ B i j * ((M j - x i) * (x i - m j)) := by
    intro j i
    by_cases hpos : 0 < B i j
    · have hiS : i ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      have h1 : m j ≤ x i := hmono (Finset.min'_le (S j) i hiS)
      have h2 : x i ≤ M j := hmono (Finset.le_max' (S j) i hiS)
      exact mul_nonneg (le_of_lt hpos) (mul_nonneg (by linarith) (by linarith))
    · have h0 : B i j = 0 := le_antisymm (not_lt.mp hpos) (hB0 i j)
      rw [h0, zero_mul]
  have hVj_le : ∀ j : Fin k, V j ≤ (d j) ^ 2 / 4 := by
    intro j
    have h1 := hpop j
    have hnn1 : 0 ≤ ∑ i : Fin n, B i j * ((M j - x i) * (x i - m j)) :=
      Finset.sum_nonneg (fun i _ => hpop_term_nn j i)
    have hnn2 : 0 ≤ (b j - c j) ^ 2 := sq_nonneg _
    linarith
  have hsum_V_le : L ≤ (∑ j : Fin k, (d j) ^ 2) / 4 := by
    rw [hL_eq, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    simpa only [div_eq_mul_inv] using hVj_le j
  have hsq_cross := sq_sum_eq_sum_sq_add_cross d
  have hcross_nn : 0 ≤ ∑ j : Fin k, ∑ l ∈ Finset.univ.erase j, d j * d l :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => mul_nonneg (hd_nn j) (hd_nn l)))
  have hsum_d_nn : 0 ≤ ∑ j : Fin k, d j := Finset.sum_nonneg (fun j _ => hd_nn j)
  have hsq_le4 : (∑ j : Fin k, d j) ^ 2 ≤ 4 := by
    have hdiff : (4 : ℚ) - (∑ j : Fin k, d j) ^ 2 = (2 - ∑ j : Fin k, d j) * (2 + ∑ j : Fin k, d j) := by ring
    have hnn := mul_nonneg (show 0 ≤ 2 - ∑ j : Fin k, d j by linarith)
      (show 0 ≤ 2 + ∑ j : Fin k, d j by linarith)
    linarith
  have hL_le1 : L ≤ 1 := by linarith
  refine ⟨hL_nn, hL_le1, ?_⟩
  constructor
  · intro hL1
    have hsum_d2 : ∑ j : Fin k, (d j) ^ 2 = 4 := by linarith
    have hcross0 : ∑ j : Fin k, ∑ l ∈ Finset.univ.erase j, d j * d l = 0 := by linarith
    have hsum_d_eq2 : ∑ j : Fin k, d j = 2 := by
      have hsq4 : (∑ j : Fin k, d j) ^ 2 = 4 := by linarith
      have hfac : ((∑ j : Fin k, d j) - 2) * ((∑ j : Fin k, d j) + 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with ha | hb
      · linarith
      · linarith
    have hprod0 : ∀ j l : Fin k, j ≠ l → d j * d l = 0 := by
      intro j l hjl
      have hout := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        Finset.sum_nonneg (fun l' _ => mul_nonneg (hd_nn j') (hd_nn l')))).mp hcross0 j (Finset.mem_univ j)
      have hin := (Finset.sum_eq_zero_iff_of_nonneg (fun l' _ => mul_nonneg (hd_nn j) (hd_nn l'))).mp hout
      exact hin l (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩)
    have hex_j0 : ∃ j0 : Fin k, 0 < d j0 := by
      by_contra hno
      push Not at hno
      have h0 : ∑ j : Fin k, d j = 0 :=
        Finset.sum_eq_zero (fun j _ => le_antisymm (hno j) (hd_nn j))
      linarith
    rcases hex_j0 with ⟨j0, hj0_pos⟩
    have hd_other : ∀ j : Fin k, j ≠ j0 → d j = 0 := by
      intro j hj
      rcases mul_eq_zero.mp (hprod0 j0 j hj.symm) with h1 | h2
      · linarith
      · exact h2
    have hdj0 : d j0 = 2 := by
      have hsum := Finset.add_sum_erase Finset.univ d (Finset.mem_univ j0)
      have her0 : ∑ j ∈ Finset.univ.erase j0, d j = 0 :=
        Finset.sum_eq_zero (fun j hj => hd_other j (Finset.mem_erase.mp hj).1)
      linarith
    have hmj0 : m j0 = -1 := by
      have h1 := (hx (lo j0)).1
      have h2 := (hx (hi j0)).2
      dsimp only [d] at hdj0
      linarith
    have hMj0 : M j0 = 1 := by
      dsimp only [d] at hdj0
      linarith
    have hVj_eq : ∀ j : Fin k, V j = (d j) ^ 2 / 4 := by
      have hdiff0 : ∑ j : Fin k, ((d j) ^ 2 / 4 - V j) = 0 := by
        rw [Finset.sum_sub_distrib, ← hL_eq]
        have hsd : ∑ j : Fin k, (d j) ^ 2 / 4 = (∑ j : Fin k, (d j) ^ 2) / 4 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
        rw [hsd]
        linarith
      intro j
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sub_nonneg.mpr (hVj_le j'))).mp
        hdiff0 j (Finset.mem_univ j)
      linarith
    have hj0_extr : ∀ i ∈ S j0, x i = -1 ∨ x i = 1 := by
      intro i hi
      have h0 : (∑ i' : Fin n, B i' j0 * ((M j0 - x i') * (x i' - m j0))) + (b j0 - c j0) ^ 2 = 0 := by
        rw [← hpop j0, hVj_eq j0, sub_self]
      have hs0 : ∑ i' : Fin n, B i' j0 * ((M j0 - x i') * (x i' - m j0)) = 0 := by
        have h1 : 0 ≤ ∑ i' : Fin n, B i' j0 * ((M j0 - x i') * (x i' - m j0)) :=
          Finset.sum_nonneg (fun i' _ => hpop_term_nn j0 i')
        have h2 : 0 ≤ (b j0 - c j0) ^ 2 := sq_nonneg _
        linarith
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => hpop_term_nn j0 i')).mp
        hs0 i (Finset.mem_univ i)
      have hBi : 0 < B i j0 := (Finset.mem_filter.mp hi).2
      rcases mul_eq_zero.mp hterm0 with h1 | h2
      · linarith
      · rcases mul_eq_zero.mp h2 with h2a | h2b
        · right; linarith
        · left; linarith
    have hbj0 : b j0 = 0 := by
      have h0 : (∑ i' : Fin n, B i' j0 * ((M j0 - x i') * (x i' - m j0))) + (b j0 - c j0) ^ 2 = 0 := by
        rw [← hpop j0, hVj_eq j0, sub_self]
      have h1 : 0 ≤ ∑ i' : Fin n, B i' j0 * ((M j0 - x i') * (x i' - m j0)) :=
        Finset.sum_nonneg (fun i' _ => hpop_term_nn j0 i')
      have hsq0 : (b j0 - c j0) ^ 2 = 0 := by
        have h2 : 0 ≤ (b j0 - c j0) ^ 2 := sq_nonneg _
        linarith
      have hbc : b j0 - c j0 = 0 := sq_eq_zero_iff.mp hsq0
      have hcj0 : c j0 = 0 := by dsimp only [c]; linarith
      linarith
    have hlt_j0 : ∀ j : Fin k, j < j0 → ∀ i ∈ S j, x i = -1 := by
      intro j hjj0 i hi
      have h1 : -1 ≤ x i := (hx i).1
      have h2 : x i ≤ M j := hmono (Finset.le_max' (S j) i hi)
      have h3 : M j ≤ m j0 := hstep j j0 hjj0
      linarith
    have hgt_j0 : ∀ j : Fin k, j0 < j → ∀ i ∈ S j, x i = 1 := by
      intro j hj0j i hi
      have h1 : x i ≤ 1 := (hx i).2
      have h2 : m j ≤ x i := hmono (Finset.min'_le (S j) i hi)
      have h3 : M j0 ≤ m j := hstep j0 j hj0j
      linarith
    constructor
    · intro i hwi
      have hex_j : ∃ j : Fin k, 0 < B i j := by
        by_contra hno
        push Not at hno
        have h0 : w i = 0 := Finset.sum_eq_zero (fun j _ => le_antisymm (hno j) (hB0 i j))
        linarith
      rcases hex_j with ⟨j, hBij⟩
      have hiS : i ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hBij⟩
      rcases lt_trichotomy j j0 with hlt | rfl | hgt
      · left; exact hlt_j0 j hlt i hiS
      · exact hj0_extr i hiS
      · right; exact hgt_j0 j hgt i hiS
    · refine ⟨(Finset.univ.filter (fun j : Fin k => j0 < j)).card, ?_⟩
      have hswap : (∑ i : Fin n, if x i = 1 then w i else 0) =
          ∑ j : Fin k, ∑ i : Fin n, if x i = 1 then B i j else 0 := by
        have h1 : ∀ i : Fin n, (if x i = 1 then w i else 0) =
            ∑ j : Fin k, if x i = 1 then B i j else 0 := by
          intro i
          by_cases hxi : x i = 1
          · simp only [hxi, ite_true]; rfl
          · simp only [hxi, ite_false, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
      change (∑ i : Fin n, if x i = 1 then w i else 0) = _
      rw [hswap]
      have hcol_val : ∀ j : Fin k,
          (∑ i : Fin n, if x i = 1 then B i j else 0) =
            if j0 < j then 1 else if j = j0 then 1 / 2 else 0 := by
        intro j
        rcases lt_trichotomy j j0 with hlt | heq | hgt
        · have hnot1 : ¬(j0 < j) := not_lt.mpr (le_of_lt hlt)
          have hnot2 : j ≠ j0 := ne_of_lt hlt
          simp only [hnot1, hnot2, ite_false]
          refine Finset.sum_eq_zero (fun i _ => ?_)
          by_cases hpos : 0 < B i j
          · have hxi : x i = -1 := hlt_j0 j hlt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
            have hne1 : x i ≠ 1 := by linarith
            simp only [hne1, ite_false]
          · have h0 : B i j = 0 := le_antisymm (not_lt.mp hpos) (hB0 i j)
            simp only [h0, ite_self]
        · subst heq
          have hnot1 : ¬(j < j) := lt_irrefl j
          simp only [hnot1, ite_false, ite_true]
          have hrew : ∀ i : Fin n,
              B i j * x i = (if x i = 1 then B i j else 0) - (B i j - if x i = 1 then B i j else 0) := by
            intro i
            by_cases hpos : 0 < B i j
            · rcases hj0_extr i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩) with hm1 | hp1
              · have hne : (-1 : ℚ) ≠ 1 := by linarith
                simp [hm1, hne]
              · simp [hp1]
            · have h0 : B i j = 0 := le_antisymm (not_lt.mp hpos) (hB0 i j)
              simp only [h0, zero_mul, ite_self, sub_zero]
          have hsum_b : b j = 2 * (∑ i : Fin n, if x i = 1 then B i j else 0) - 1 := by
            dsimp only [b]
            rw [Finset.sum_congr rfl (fun i _ => hrew i)]
            simp only [Finset.sum_sub_distrib, hBcol j]
            ring
          linarith
        · simp only [hgt, ite_true]
          conv_rhs => rw [← hBcol j]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hpos : 0 < B i j
          · have hxi : x i = 1 := hgt_j0 j hgt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
            simp [hxi]
          · have h0 : B i j = 0 := le_antisymm (not_lt.mp hpos) (hB0 i j)
            simp only [h0, ite_self]
      rw [Finset.sum_congr rfl (fun j _ => hcol_val j)]
      have hsplit :
          (∑ j : Fin k, if j0 < j then (1 : ℚ) else if j = j0 then 1 / 2 else 0) =
            (∑ j : Fin k, if j0 < j then (1 : ℚ) else 0) +
              ∑ j : Fin k, if j = j0 then (1 / 2 : ℚ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h1 : j0 < j
        · have h2 : j ≠ j0 := ne_of_gt h1
          simp only [h1, h2, ite_true, ite_false, add_zero]
        · simp only [h1, ite_false, zero_add]
      rw [hsplit, Finset.sum_ite_eq' Finset.univ j0 (fun _ => (1 / 2 : ℚ))]
      simp only [Finset.mem_univ, ite_true, Finset.sum_boole]
  · rintro ⟨hextr, h, hhalf⟩
    let p : Fin k → ℚ := fun j => ∑ i : Fin n, if x i = 1 then B i j else 0
    have hp_bounds : ∀ j : Fin k, 0 ≤ p j ∧ p j ≤ 1 := by
      intro j
      constructor
      · exact Finset.sum_nonneg (fun i _ => by by_cases h1 : x i = 1 <;> simp [h1, hB0 i j])
      · rw [← hBcol j]
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases h1 : x i = 1
        · simp only [h1, ite_true, le_rfl]
        · simp only [h1, ite_false, hB0 i j]
    have hB_extr : ∀ i : Fin n, ∀ j : Fin k, 0 < B i j → x i = -1 ∨ x i = 1 := by
      intro i j hpos
      have hwi : 0 < w i :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun j' _ => hB0 i j') (Finset.mem_univ j))
      exact hextr i hwi
    have hbj_eq : ∀ j : Fin k, b j = 2 * p j - 1 := by
      intro j
      dsimp only [b, p]
      have hrew : ∀ i : Fin n,
          B i j * x i = 2 * (if x i = 1 then B i j else 0) - B i j := by
        intro i
        by_cases hpos : 0 < B i j
        · rcases hB_extr i j hpos with hm1 | hp1
          · have hne : (-1 : ℚ) ≠ 1 := by linarith
            simp [hm1, hne]
          · simp [hp1]
            ring
        · have h0 : B i j = 0 := le_antisymm (not_lt.mp hpos) (hB0 i j)
          simp only [h0, zero_mul, ite_self, mul_zero, sub_zero]
      rw [Finset.sum_congr rfl (fun i _ => hrew i), Finset.sum_sub_distrib, ← Finset.mul_sum, hBcol j]
    have hL_p : L = ∑ j : Fin k, 4 * p j * (1 - p j) := by
      have hsq1 : ∑ i : Fin n, w i * (x i) ^ 2 = (k : ℚ) := by
        have hterm : ∀ i : Fin n, w i * (x i) ^ 2 = w i := by
          intro i
          by_cases hpos : 0 < w i
          · rcases hextr i hpos with h1 | h1 <;> rw [h1] <;> ring
          · have h0 : w i = 0 :=
              le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg (fun j _ => hB0 i j))
            rw [h0, zero_mul]
        rw [Finset.sum_congr rfl (fun i _ => hterm i)]
        dsimp only [w]
        rw [Finset.sum_comm]
        simp only [hBcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hk_sum : (k : ℚ) = ∑ _j : Fin k, (1 : ℚ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      dsimp only [L]
      rw [hsq1, hk_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hbj_eq j]
      ring
    have hsum_p : (∑ j : Fin k, p j) = (h : ℚ) + 1 / 2 := by
      have hswap : (∑ j : Fin k, p j) = ∑ i : Fin n, if x i = 1 then w i else 0 := by
        dsimp only [p]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases h1 : x i = 1
        · simp only [h1, ite_true]; rfl
        · simp only [h1, ite_false, Finset.sum_const_zero]
      rw [hswap, hhalf]
    have hp_step : ∀ j l : Fin k, j < l → p j = 0 ∨ p l = 1 := by
      intro j l hjl
      by_contra hboth
      push Not at hboth
      have hpj_pos : 0 < p j := lt_of_le_of_ne (hp_bounds j).1 (Ne.symm hboth.1)
      have hpl_lt : p l < 1 := lt_of_le_of_ne (hp_bounds l).2 hboth.2
      have hex_u : ∃ u : Fin n, x u = 1 ∧ 0 < B u j := by
        by_contra hno
        push Not at hno
        have h0 : p j = 0 := by
          refine Finset.sum_eq_zero (fun u _ => ?_)
          by_cases hu : x u = 1
          · simp only [hu, ite_true]
            exact le_antisymm (hno u hu) (hB0 u j)
          · simp only [hu, ite_false]
        linarith
      have hex_i : ∃ i : Fin n, x i = -1 ∧ 0 < B i l := by
        by_contra hno
        push Not at hno
        have h1 : p l = 1 := by
          rw [← hBcol l]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hpos : 0 < B i l
          · rcases hB_extr i l hpos with hm1 | hp1
            · exfalso; linarith [hno i hm1]
            · simp only [hp1, ite_true]
          · have h0 : B i l = 0 := le_antisymm (not_lt.mp hpos) (hB0 i l)
            simp only [h0, ite_self]
        linarith
      rcases hex_u with ⟨u, hxu, hBuj⟩
      rcases hex_i with ⟨i, hxi, hBil⟩
      have hiu : i < u := by
        by_contra hle
        push Not at hle
        have := hmono hle
        linarith
      have hmul0 := hBmono i u j l hiu hjl
      have hmul_pos := mul_pos hBil hBuj
      linarith
    have hex_mid : ∃ j0 : Fin k, 0 < p j0 ∧ p j0 < 1 := by
      by_contra hno
      push Not at hno
      have hall : ∀ j : Fin k, p j = 0 ∨ p j = 1 := by
        intro j
        have hb := hp_bounds j
        have := hno j
        by_cases h0 : p j = 0
        · left; exact h0
        · right
          have hpos : 0 < p j := lt_of_le_of_ne hb.1 (Ne.symm h0)
          exact le_antisymm hb.2 (this hpos)
      have hint : ∑ j : Fin k, p j = ((Finset.univ.filter (fun j : Fin k => p j = 1)).card : ℚ) := by
        have hrew : ∀ j : Fin k, p j = if p j = 1 then 1 else 0 := by
          intro j
          rcases hall j with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [Finset.sum_congr rfl (fun j _ => hrew j), Finset.sum_boole]
      rw [hint] at hsum_p
      set m_card := (Finset.univ.filter (fun j : Fin k => p j = 1)).card
      have h2 : (2 * m_card : ℕ) = 2 * h + 1 := by
        have h2q : ((2 * m_card : ℕ) : ℚ) = ((2 * h + 1 : ℕ) : ℚ) := by
          push_cast
          linarith
        exact_mod_cast h2q
      omega
    rcases hex_mid with ⟨j0, hj0_pos, hj0_lt⟩
    have hp_other : ∀ j : Fin k, j ≠ j0 → p j = 0 ∨ p j = 1 := by
      intro j hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · rcases hp_step j j0 hlt with h0 | h1
        · left; exact h0
        · linarith
      · rcases hp_step j0 j hgt with h0 | h1
        · linarith
        · right; exact h1
    have hpj0_half : p j0 = 1 / 2 := by
      have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ j0)
      have hrest : ∑ j ∈ Finset.univ.erase j0, p j =
          (((Finset.univ.erase j0).filter (fun j : Fin k => p j = 1)).card : ℚ) := by
        have hrew : ∀ j ∈ Finset.univ.erase j0, p j = if p j = 1 then 1 else 0 := by
          intro j hj
          rcases hp_other j (Finset.mem_erase.mp hj).1 with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [Finset.sum_congr rfl hrew, Finset.sum_boole]
      rw [hrest, hsum_p] at hsplit
      set m_card := ((Finset.univ.erase j0).filter (fun j : Fin k => p j = 1)).card
      have hlt1 : (m_card : ℚ) < (h : ℚ) + 1 / 2 := by linarith
      have hlt2 : (h : ℚ) + 1 / 2 < (m_card : ℚ) + 1 := by linarith
      have hle1 : m_card ≤ h := by
        by_contra hgt
        push Not at hgt
        have hq : ((h + 1 : ℕ) : ℚ) ≤ (m_card : ℚ) := Nat.cast_le.mpr hgt
        push_cast at hq
        linarith
      have hle2 : h ≤ m_card := by
        by_contra hgt
        push Not at hgt
        have hq : ((m_card + 1 : ℕ) : ℚ) ≤ (h : ℚ) := Nat.cast_le.mpr hgt
        push_cast at hq
        linarith
      have heq_hm : m_card = h := le_antisymm hle1 hle2
      rw [heq_hm] at hsplit
      linarith
    change L = 1
    rw [hL_p, ← Finset.add_sum_erase Finset.univ (fun j => 4 * p j * (1 - p j)) (Finset.mem_univ j0)]
    have hrest0 : ∑ j ∈ Finset.univ.erase j0, 4 * p j * (1 - p j) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rcases hp_other j (Finset.mem_erase.mp hj).1 with h0 | h1
      · rw [h0]; ring
      · rw [h1]; ring
    rw [hrest0, hpj0_half]
    ring
