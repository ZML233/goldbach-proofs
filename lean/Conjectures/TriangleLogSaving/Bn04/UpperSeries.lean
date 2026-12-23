import Conjectures.TriangleLogSaving.Bi02.Defs

/-!
The combinatorial convolution proof, the elementary estimate for the
prime-power weights and the residual-integral bound below are adapted from
fed4, Conjectures.TriangleLogSaving.Is1, commit 4fd4a84ee (Apache-2.0).
We use the common BI02 definitions and retain only the needed lemmas.
The ensuing complex half-plane identity uses Abel summation directly and
the logarithmic derivative of H, subtracting the ordinary von Mangoldt series.
-/

noncomputable section
namespace VariationBN04
open VariationBI
open scoped Classical

private def dCFn (P : ℕ → Bool) (n : ℕ) : ℂ := (counts P n : ℂ)
private def LCFn (P : ℕ → Bool) (n : ℕ) : ℂ := (weight P n : ℂ)

private theorem part1_dFn_zero (P : ℕ → Bool) : counts P 0 = 0 := by
  simp [counts]

private theorem part1_LFn_bounds (P : ℕ → Bool) (n : ℕ) :
    0 ≤ weight P n ∧ weight P n ≤ (n : ℝ) ^ 2 := by
  constructor
  · refine Finset.sum_nonneg fun p hp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    · exact le_rfl
  · have hsum : weight P n ≤ ∑ _p ∈ Finset.Icc 2 n, (n : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      split_ifs
      · have hlog : Real.log (p : ℝ) ≤ (p : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < p))
        have hpnR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
        linarith
      · exact Nat.cast_nonneg n
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : (Finset.Icc 2 n).card ≤ n := by
      rw [Nat.card_Icc]
      omega
    have hcardR : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

private def validSet (P : ℕ → Bool) (N m : ℕ) : Finset (Fin (N - 1) → Fin (N + 1)) :=
  Finset.univ.filter fun f =>
    (∏ i : Fin (N - 1), (i.val + 2) ^ (f i).val) = m ∧
    ∀ i : Fin (N - 1), (f i).val ≠ 0 → P (i.val + 2)

private def extVec {N m : ℕ} (hmN : m ≤ N) (g : Fin (m - 1) → Fin (m + 1)) :
    Fin (N - 1) → Fin (N + 1) :=
  fun i =>
    if hi : i.val < m - 1 then
      ⟨(g ⟨i.val, hi⟩).val, by
        have hlt := (g ⟨i.val, hi⟩).isLt
        omega⟩
    else
      ⟨0, by omega⟩

private def resVec {N m : ℕ} (hmN : m ≤ N) (f : Fin (N - 1) → Fin (N + 1)) :
    Fin (m - 1) → Fin (m + 1) :=
  fun j =>
    let i : Fin (N - 1) := ⟨j.val, by omega⟩
    if hf : (f i).val < m + 1 then ⟨(f i).val, hf⟩ else ⟨0, by omega⟩

private theorem extVec_prod {N m : ℕ} (hmN : m ≤ N) (g : Fin (m - 1) → Fin (m + 1)) :
    (∏ i : Fin (N - 1), (i.val + 2) ^ (extVec hmN g i).val) =
      ∏ j : Fin (m - 1), (j.val + 2) ^ (g j).val := by
  let F : ℕ → ℕ := fun k => if hk : k < m - 1 then (k + 2) ^ (g ⟨k, hk⟩).val else 1
  have hL : (∏ i : Fin (N - 1), (i.val + 2) ^ (extVec hmN g i).val) =
      ∏ k ∈ Finset.range (N - 1), F k := by
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [extVec, F]
    split_ifs with hi
    · rfl
    · simp
  have hR : (∏ j : Fin (m - 1), (j.val + 2) ^ (g j).val) =
      ∏ k ∈ Finset.range (m - 1), F k := by
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [F, j.isLt, dite_true]
  rw [hL, hR]
  symm
  refine Finset.prod_subset (Finset.range_mono (by omega : m - 1 ≤ N - 1)) fun k _ hk => ?_
  have hnk : ¬ k < m - 1 := by simpa [Finset.mem_range] using hk
  simp [F, hnk]

private theorem validSet_bounds {P : ℕ → Bool} {N m : ℕ} (hm1 : 1 ≤ m)
    {f : Fin (N - 1) → Fin (N + 1)} (hf : f ∈ validSet P N m) (i : Fin (N - 1)) :
    (f i).val < m + 1 ∧ ((f i).val ≠ 0 → i.val < m - 1) := by
  have hprod : (∏ j : Fin (N - 1), (j.val + 2) ^ (f j).val) = m :=
    (Finset.mem_filter.mp hf).2.1
  have hdvd : (i.val + 2) ^ (f i).val ∣ m := by
    have hdvd_prod : (i.val + 2) ^ (f i).val ∣
        ∏ j : Fin (N - 1), (j.val + 2) ^ (f j).val :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rwa [hprod] at hdvd_prod
  have hle : (i.val + 2) ^ (f i).val ≤ m := Nat.le_of_dvd (by omega : 0 < m) hdvd
  constructor
  · have h2pow : 2 ^ (f i).val ≤ (i.val + 2) ^ (f i).val :=
      Nat.pow_le_pow_left (by omega : 2 ≤ i.val + 2) _
    have hlt2 : (f i).val < 2 ^ (f i).val := (f i).val.lt_two_pow_self
    omega
  · intro hne
    have h1pow : i.val + 2 ≤ (i.val + 2) ^ (f i).val := by
      calc i.val + 2 = (i.val + 2) ^ 1 := (pow_one _).symm
        _ ≤ (i.val + 2) ^ (f i).val :=
          Nat.pow_le_pow_right (by omega : 0 < i.val + 2) (by omega : 1 ≤ (f i).val)
    omega

private theorem validSet_card_eq_dFn (P : ℕ → Bool) {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (validSet P N m).card = counts P m := by
  have hm0 : m ≠ 0 := by omega
  have hd : counts P m = (validSet P m m).card := by
    simp [counts, validSet, hm0]
  rw [hd]
  symm
  refine Finset.card_nbij' (extVec hmN) (resVec hmN) ?_ ?_ ?_ ?_
  · intro g hg
    have hg_mem := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [extVec_prod hmN g, hg_mem.1]
    · intro i hne
      simp only [extVec] at hne
      split_ifs at hne with hi
      · exact hg_mem.2 ⟨i.val, hi⟩ hne
      · exact False.elim (hne rfl)
  · intro f hf
    have hf_mem := (Finset.mem_filter.mp hf).2
    have hrinv : extVec hmN (resVec hmN f) = f := by
      funext i
      ext
      simp only [extVec, resVec]
      split_ifs with hi hlt
      · rfl
      · exfalso
        exact hlt (validSet_bounds hm1 hf ⟨i.val, by omega⟩).1
      · symm
        by_contra hne
        exact hi ((validSet_bounds hm1 hf i).2 hne)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← extVec_prod hmN (resVec hmN f), hrinv, hf_mem.1]
    · intro j hne
      simp only [resVec] at hne
      split_ifs at hne with hlt
      · exact hf_mem.2 ⟨j.val, by omega⟩ hne
      · exact False.elim (hne rfl)
  · intro g _
    funext j
    ext
    simp [resVec, extVec, j.isLt, (g j).isLt]
  · intro f hf
    funext i
    ext
    simp only [extVec, resVec]
    split_ifs with hi hlt
    · rfl
    · exfalso
      exact hlt (validSet_bounds hm1 hf ⟨i.val, by omega⟩).1
    · symm
      by_contra hne
      exact hi ((validSet_bounds hm1 hf i).2 hne)

private theorem LFn_eq_double_sum (P : ℕ → Bool) {n b : ℕ} (hb : b ≤ n) :
    weight P b = ∑ p ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
      if P p ∧ p ^ k = b then Real.log (p : ℝ) else 0 := by
  unfold weight
  have hsub : ∑ p ∈ Finset.Icc 2 b,
        (if P p ∧ ((Finset.Icc 1 b).filter fun k : ℕ => p ^ k = b).card > 0
          then Real.log (p : ℝ) else 0) =
      ∑ p ∈ Finset.Icc 2 n,
        (if P p ∧ ((Finset.Icc 1 b).filter fun k : ℕ => p ^ k = b).card > 0
          then Real.log (p : ℝ) else 0) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hb) fun p hp hnp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hbp : b < p := by
      simp only [Finset.mem_Icc, not_and] at hnp
      have := hnp hp2
      omega
    have hemp : ((Finset.Icc 1 b).filter fun k : ℕ => p ^ k = b) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun k hk heq => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpk : p ≤ p ^ k := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right (by omega : 0 < p) hk1
      omega
    simp [hemp]
  rw [hsub]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
  split_ifs with hcond
  · obtain ⟨hP, hpos⟩ := hcond
    obtain ⟨k0, hk0⟩ := Finset.card_pos.mp hpos
    have hk0_mem : k0 ∈ Finset.Icc 1 b := (Finset.mem_filter.mp hk0).1
    have hk0eq : p ^ k0 = b := (Finset.mem_filter.mp hk0).2
    have hk0n : k0 ∈ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hb hk0_mem
    symm
    rw [Finset.sum_eq_single k0]
    · simp [hP, hk0eq]
    · intro k _ hne
      have hneq : p ^ k ≠ b := by
        intro heq
        exact hne (Nat.pow_right_injective hp2 (heq.trans hk0eq.symm))
      simp [hneq]
    · intro hnot
      exact False.elim (hnot hk0n)
  · symm
    refine Finset.sum_eq_zero fun k hk => ?_
    split_ifs with hpk
    · exfalso
      obtain ⟨hP, heq⟩ := hpk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkb : k ≤ b := by
        have h1 : k < 2 ^ k := k.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
        omega
      have hpos : ((Finset.Icc 1 b).filter fun j : ℕ => p ^ j = b).card > 0 :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkb⟩, heq⟩⟩
      exact hcond ⟨hP, hpos⟩
    · rfl

private theorem conv_eq_div_sum (P : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) :
    ∑ x ∈ n.divisorsAntidiagonal, (counts P x.1 : ℝ) * weight P x.2 =
      ∑ p ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
        (if P p ∧ p ^ k ∣ n then (counts P (n / p ^ k) : ℝ) else 0) * Real.log (p : ℝ) := by
  have hstep1 : ∑ x ∈ n.divisorsAntidiagonal, (counts P x.1 : ℝ) * weight P x.2 =
      ∑ x ∈ n.divisorsAntidiagonal, ∑ p ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
        if P p ∧ p ^ k = x.2 then (counts P x.1 : ℝ) * Real.log (p : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx2_le : x.2 ≤ n := by
      have hdvd : x.2 ∣ n := ⟨x.1, by linarith⟩
      exact Nat.le_of_dvd (by omega : 0 < n) hdvd
    rw [LFn_eq_double_sum P hx2_le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
  have _ := hp2
  have hpk_pos : 0 < p ^ k := Nat.pos_of_ne_zero (by positivity)
  split_ifs with hcond
  · obtain ⟨hP, hdvd⟩ := hcond
    let x0 : ℕ × ℕ := (n / p ^ k, p ^ k)
    have hx0 : x0 ∈ n.divisorsAntidiagonal := by
      refine Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hdvd, by omega⟩
    rw [Finset.sum_eq_single x0]
    · simp [x0, hP]
    · intro x hx hne
      have hneq : p ^ k ≠ x.2 := by
        intro heq
        have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
        rw [← heq] at hmul
        have hx1 : x.1 = n / p ^ k := by
          rw [← hmul, Nat.mul_div_cancel x.1 hpk_pos]
        apply hne
        ext
        · exact hx1
        · exact heq.symm
      simp [hneq]
    · intro hnot
      exact False.elim (hnot hx0)
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    split_ifs with hpx
    · exfalso
      obtain ⟨hP, heq⟩ := hpx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hdvd : p ^ k ∣ n := ⟨x.1, by rw [← hmul, heq, mul_comm]⟩
      exact hcond ⟨hP, hdvd⟩
    · rfl

private def decVec {n : ℕ} (i : Fin (n - 1)) (k : ℕ) (f : Fin (n - 1) → Fin (n + 1)) :
    Fin (n - 1) → Fin (n + 1) :=
  fun j =>
    if j = i then
      ⟨(f i).val - k, by
        have hlt := (f i).isLt
        omega⟩
    else f j

private def incVec {n : ℕ} (i : Fin (n - 1)) (k : ℕ) (g : Fin (n - 1) → Fin (n + 1)) :
    Fin (n - 1) → Fin (n + 1) :=
  fun j =>
    if j = i then
      if h : (g i).val + k < n + 1 then ⟨(g i).val + k, h⟩ else ⟨0, by omega⟩
    else g j

private theorem filter_validSet_card (P : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n - 1)) {k : ℕ} (hk1 : 1 ≤ k) :
    ((validSet P n n).filter fun f => k ≤ (f i).val).card =
      if P (i.val + 2) ∧ (i.val + 2) ^ k ∣ n then counts P (n / (i.val + 2) ^ k) else 0 := by
  split_ifs with hcond
  · obtain ⟨hP, hdvd⟩ := hcond
    let pk := (i.val + 2) ^ k
    have hpk_pos : 0 < pk := by positivity
    let m := n / pk
    have hm_mul : m * pk = n := Nat.div_mul_cancel hdvd
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, zero_mul] at hm_mul
      omega
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
    have hm_le : m ≤ n := Nat.div_le_self n pk
    rw [← validSet_card_eq_dFn P hm1 hm_le]
    have hg_bound : ∀ g ∈ validSet P n m, (g i).val + k < n + 1 := by
      intro g hg
      have hg_prod : (∏ j : Fin (n - 1), (j.val + 2) ^ (g j).val) = m :=
        (Finset.mem_filter.mp hg).2.1
      have hdvd_m : (i.val + 2) ^ (g i).val ∣ m := by
        have hdvd_prod : (i.val + 2) ^ (g i).val ∣
            ∏ j : Fin (n - 1), (j.val + 2) ^ (g j).val :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        rwa [hg_prod] at hdvd_prod
      have hle_m : (i.val + 2) ^ (g i).val ≤ m := Nat.le_of_dvd (by omega : 0 < m) hdvd_m
      have hpow_le : (i.val + 2) ^ ((g i).val + k) ≤ n := by
        calc (i.val + 2) ^ ((g i).val + k)
            = (i.val + 2) ^ (g i).val * pk := pow_add (i.val + 2) (g i).val k
          _ ≤ m * pk := Nat.mul_le_mul_right pk hle_m
          _ = n := hm_mul
      have h2pow : 2 ^ ((g i).val + k) ≤ (i.val + 2) ^ ((g i).val + k) :=
        Nat.pow_le_pow_left (by omega : 2 ≤ i.val + 2) _
      have hlt2 : (g i).val + k < 2 ^ ((g i).val + k) := ((g i).val + k).lt_two_pow_self
      omega
    refine Finset.card_nbij' (decVec i k) (incVec i k) ?_ ?_ ?_ ?_
    · intro f hf
      have hf_valid := (Finset.mem_filter.mp hf).1
      have hkf : k ≤ (f i).val := (Finset.mem_filter.mp hf).2
      have hf_mem := (Finset.mem_filter.mp hf_valid).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have herase : (∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (decVec i k f j).val) =
            ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (f j).val := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [decVec, hji]
        have hmul_eq : (∏ j : Fin (n - 1), (j.val + 2) ^ (decVec i k f j).val) * pk = n := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j : Fin (n - 1) => (j.val + 2) ^ (decVec i k f j).val) (Finset.mem_univ i), herase]
          have hdec_i : (decVec i k f i).val = (f i).val - k := by simp [decVec]
          rw [hdec_i]
          calc ((i.val + 2) ^ ((f i).val - k) *
                ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (f j).val) * pk
              = ((i.val + 2) ^ ((f i).val - k) * pk) *
                ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (f j).val := by ring
            _ = (i.val + 2) ^ (f i).val *
                ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (f j).val := by
                rw [← pow_add, Nat.sub_add_cancel hkf]
            _ = ∏ j : Fin (n - 1), (j.val + 2) ^ (f j).val :=
                Finset.mul_prod_erase Finset.univ
                  (fun j : Fin (n - 1) => (j.val + 2) ^ (f j).val) (Finset.mem_univ i)
            _ = n := hf_mem.1
        exact Nat.mul_right_cancel hpk_pos (hmul_eq.trans hm_mul.symm)
      · intro j hne
        by_cases hji : j = i
        · subst hji
          exact hP
        · simp only [decVec, hji, ite_false] at hne
          exact hf_mem.2 j hne
    · intro g hg
      have hg_mem := (Finset.mem_filter.mp hg).2
      have hlt : (g i).val + k < n + 1 := hg_bound g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · have herase : (∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (incVec i k g j).val) =
            ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (g j).val := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [incVec, hji]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin (n - 1) => (j.val + 2) ^ (incVec i k g j).val) (Finset.mem_univ i), herase]
        have hinc_i : (incVec i k g i).val = (g i).val + k := by simp [incVec, hlt]
        have hg_erase := Finset.mul_prod_erase Finset.univ
          (fun j : Fin (n - 1) => (j.val + 2) ^ (g j).val) (Finset.mem_univ i)
        rw [hinc_i, pow_add]
        calc ((i.val + 2) ^ (g i).val * pk) *
              ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (g j).val
            = ((i.val + 2) ^ (g i).val *
                ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (g j).val) * pk := by ring
          _ = (∏ j : Fin (n - 1), (j.val + 2) ^ (g j).val) * pk := by rw [hg_erase]
          _ = m * pk := by rw [hg_mem.1]
          _ = n := hm_mul
      · intro j hne
        by_cases hji : j = i
        · subst hji
          exact hP
        · simp only [incVec, hji, ite_false] at hne
          exact hg_mem.2 j hne
      · simp [incVec, hlt]
    · intro f hf
      have hkf : k ≤ (f i).val := (Finset.mem_filter.mp hf).2
      funext j
      by_cases hji : j = i
      · subst hji
        ext
        have hle : (f j).val ≤ n := Nat.lt_succ_iff.mp (f j).isLt
        simp [incVec, decVec, Nat.sub_add_cancel hkf, hle]
      · simp [incVec, decVec, hji]
    · intro g hg
      have hlt : (g i).val + k < n + 1 := hg_bound g hg
      funext j
      by_cases hji : j = i
      · subst hji
        ext
        simp [decVec, incVec, hlt]
      · simp [decVec, incVec, hji]
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf hkf => ?_)
    have hf_mem := (Finset.mem_filter.mp hf).2
    have hne0 : (f i).val ≠ 0 := by omega
    have hP : P (i.val + 2) := hf_mem.2 i hne0
    have hdvd1 : (i.val + 2) ^ k ∣ (i.val + 2) ^ (f i).val :=
      Nat.pow_dvd_pow (i.val + 2) hkf
    have hdvd2 : (i.val + 2) ^ (f i).val ∣ n := by
      have hdvd_prod : (i.val + 2) ^ (f i).val ∣
          ∏ j : Fin (n - 1), (j.val + 2) ^ (f j).val :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rwa [hf_mem.1] at hdvd_prod
    exact hcond ⟨hP, dvd_trans hdvd1 hdvd2⟩

private theorem conv_real_eq (P : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) :
    ∑ x ∈ n.divisorsAntidiagonal, (counts P x.1 : ℝ) * weight P x.2 =
      (counts P n : ℝ) * Real.log (n : ℝ) := by
  rw [conv_eq_div_sum P hn]
  have hfin : ∑ p ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
        (if P p ∧ p ^ k ∣ n then (counts P (n / p ^ k) : ℝ) else 0) * Real.log (p : ℝ) =
      ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        (if P (i.val + 2) ∧ (i.val + 2) ^ k ∣ n
          then (counts P (n / (i.val + 2) ^ k) : ℝ) else 0) *
          Real.log ((i.val + 2 : ℕ) : ℝ) := by
    symm
    refine Finset.sum_bij (fun (i : Fin (n - 1)) _ => i.val + 2) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_Icc]
      omega
    · intro i1 _ i2 _ heq
      ext
      omega
    · intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      exact ⟨⟨p - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      rfl
  rw [hfin]
  have hcard_rw : ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        (if P (i.val + 2) ∧ (i.val + 2) ^ k ∣ n
          then (counts P (n / (i.val + 2) ^ k) : ℝ) else 0) *
          Real.log ((i.val + 2 : ℕ) : ℝ) =
      ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        ∑ f ∈ validSet P n n,
          if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfc := filter_validSet_card P hn i hk1
    have hcast :
        (if P (i.val + 2) ∧ (i.val + 2) ^ k ∣ n
          then (counts P (n / (i.val + 2) ^ k) : ℝ) else 0) =
        (((validSet P n n).filter fun f => k ≤ (f i).val).card : ℝ) := by
      rw [hfc]
      split_ifs <;> simp
    rw [hcast, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  rw [hcard_rw]
  have hswap1 : ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        ∑ f ∈ validSet P n n,
          (if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) =
      ∑ f ∈ validSet P n n, ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        (if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) := by
    trans ∑ i : Fin (n - 1), ∑ f ∈ validSet P n n, ∑ k ∈ Finset.Icc 1 n,
        (if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0)
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap1]
  have hf_sum : ∀ f ∈ validSet P n n,
      (∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) =
      Real.log (n : ℝ) := by
    intro f hf
    have hf_prod : (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n :=
      (Finset.mem_filter.mp hf).2.1
    have hk_eval : ∀ i : Fin (n - 1),
        (∑ k ∈ Finset.Icc 1 n,
          if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) =
        Real.log ((((i.val + 2 : ℕ) : ℝ)) ^ (f i).val) := by
      intro i
      rw [← Finset.sum_filter]
      have hfil : ((Finset.Icc 1 n).filter fun k => k ≤ (f i).val) =
          Finset.Icc 1 (f i).val := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hfi := (f i).isLt
        omega
      rw [hfil, Finset.sum_const, Nat.card_Icc]
      have hsub : (f i).val + 1 - 1 = (f i).val := by omega
      rw [hsub, nsmul_eq_mul, Real.log_pow]
    have hsum_eq : (∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
          if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) =
        ∑ i : Fin (n - 1), Real.log ((((i.val + 2 : ℕ) : ℝ)) ^ (f i).val) :=
      Finset.sum_congr rfl fun i _ => hk_eval i
    rw [hsum_eq, ← Real.log_prod]
    · congr 1
      have hcast_prod : (∏ i : Fin (n - 1), (((i.val + 2 : ℕ) : ℝ)) ^ (f i).val) =
          ((∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val : ℕ) : ℝ) := by
        push_cast
        rfl
      rw [hcast_prod, hf_prod]
    · intro i _
      positivity
  rw [Finset.sum_congr rfl hf_sum, Finset.sum_const, nsmul_eq_mul]
  have hd : counts P n = (validSet P n n).card := by
    have hn0 : n ≠ 0 := by omega
    simp [counts, validSet, hn0]
  rw [hd]

private theorem part1_convolution_eq_logMul (P : ℕ → Bool) :
    LSeries.convolution (dCFn P) (LCFn P) = LSeries.logMul (dCFn P) := by
  funext n
  by_cases hn0 : n = 0
  · subst hn0
    simp [LSeries.logMul, dCFn, part1_dFn_zero]
  · by_cases hn1 : n = 1
    · subst hn1
      rw [LSeries.convolution_def]
      have hL1 : weight P 1 = 0 := by simp [weight]
      simp [LSeries.logMul, LCFn, hL1]
    · have hn2 : 2 ≤ n := by omega
      rw [LSeries.convolution_def]
      dsimp only
      have hLHS : (∑ p ∈ n.divisorsAntidiagonal, dCFn P p.1 * LCFn P p.2) =
          (((∑ p ∈ n.divisorsAntidiagonal, (counts P p.1 : ℝ) * weight P p.2) : ℝ) : ℂ) := by
        unfold dCFn LCFn
        push_cast
        rfl
      rw [hLHS, conv_real_eq P hn2]
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.natCast_log, mul_comm]
      rfl

private lemma p2_measurable_AFn (P : ℕ → Bool) : Measurable (acc P) := by
  change Measurable ((fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (counts P n : ℝ)) ∘ Nat.floor)
  exact Measurable.of_discrete.comp Nat.measurable_floor

private lemma p2_aestronglyMeasurable_fFn (P : ℕ → Bool) (s : ℂ) :
    MeasureTheory.AEStronglyMeasurable (remInt P s)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have h1 : Measurable (fun x : ℝ => ((acc P x - x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((p2_measurable_AFn P).sub measurable_id)
  have h2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
    exact ((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hx0)).hasDerivAt.continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)

private lemma p2_norm_fFn_le (P : ℕ → Bool) (θ C : ℝ)
    (hA : ∀ x : ℝ, 1 ≤ x → |acc P x - x| ≤ C * x ^ θ)
    (s : ℂ) {x : ℝ} (hx : 1 < x) :
    ‖remInt P s x‖ ≤ C * x ^ (θ - s.re - 1) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hpow : 0 ≤ x ^ (-s.re - 1) := Real.rpow_nonneg hx0.le _
  unfold remInt
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [hre]
  calc
    |acc P x - x| * x ^ (-s.re - 1) ≤ (C * x ^ θ) * x ^ (-s.re - 1) :=
      mul_le_mul_of_nonneg_right (hA x hx.le) hpow
    _ = C * (x ^ θ * x ^ (-s.re - 1)) := by ring
    _ = C * x ^ (θ - s.re - 1) := by
      rw [← Real.rpow_add hx0]
      ring_nf

private lemma p2_integrableOn_fFn (P : ℕ → Bool) (θ C : ℝ)
    (hθ14 : θ < 1 / 4) (hA : ∀ x : ℝ, 1 ≤ x → |acc P x - x| ≤ C * x ^ θ)
    (s : ℂ) (hs : 1 / 2 < s.re) :
    MeasureTheory.IntegrableOn (remInt P s) (Set.Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => C * x ^ (θ - s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C
  refine hdom.mono' (p2_aestronglyMeasurable_fFn P s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  exact p2_norm_fFn_le P θ C hA s hx

open Asymptotics Filter MeasureTheory

private lemma growthBI (P : ℕ → Bool) (θ C : ℝ)
    (hθ : θ < 1/4) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |acc P x - x| ≤ C*x^θ) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖dCFn P k‖) =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
  refine IsBigO.of_bound (1+C) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ)^θ ≤ (n : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show θ ≤ 1 by linarith)
  have hsum := (abs_le.mp (hA n hn')).2
  simp only [acc, Nat.floor_natCast] at hsum
  simp only [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  simp only [dCFn, Complex.norm_natCast]
  linarith [mul_le_mul_of_nonneg_left hpow hC.le]

/-- Abel summation recovers the regularized series on its half-plane of
absolute convergence. -/
private lemma reg_eq_seriesBI (P : ℕ → Bool) (θ C : ℝ)
    (hθ : θ < 1/4) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |acc P x - x| ≤ C*x^θ)
    (s : ℂ) (hs : 1 < s.re) :
    reg P s = (s-1) * LSeries (dCFn P) s := by
  have hsn : s - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, Complex.one_re] at hs
    exact lt_irrefl _ hs
  have hneg : (-s).re < -1 := by simp only [Complex.neg_re]; linarith
  have hint : (∫ x in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, dCFn P k) * (x : ℂ) ^ (-(s + 1))) =
      (∫ x in Set.Ioi (1 : ℝ), remInt P s x + (x : ℂ) ^ (-s)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp : 0 < x := lt_trans zero_lt_one hx
    have hxn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxp.ne'
    have hpow : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s-1) * x := by
      calc
        _ = (x : ℂ) ^ ((-s-1)+1) := by rw [sub_add_cancel]
        _ = _ := by rw [Complex.cpow_add _ _ hxn, Complex.cpow_one]
    simp only [remInt, acc, dCFn, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast,
      show -(s + 1) = -s-1 by ring, hpow]
    ring
  have h1 := p2_integrableOn_fFn P θ C hθ hA s (by linarith)
  have h2 := integrableOn_Ioi_cpow_of_lt hneg zero_lt_one
  rw [reg, integral_Ici_eq_integral_Ioi, LSeries_eq_mul_integral' _ zero_le_one hs
    (growthBI P θ C hθ hC hA), hint, integral_add h1 h2, integral_Ioi_cpow_of_lt hneg zero_lt_one,
    Complex.ofReal_one, Complex.one_cpow, show -s + 1 = -(s-1) by ring]
  field_simp
  ring

private lemma weight_summableBI (P : ℕ → Bool) {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable (LCFn P) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 3) hs ⟨1, fun n _ => ?_⟩
  obtain ⟨h0,h1⟩ := part1_LFn_bounds P n
  rw [LCFn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, one_mul,
    show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  exact h1

theorem upperSeriesBN04 (P : ℕ → Bool) (θ C Y0 : ℝ) (hθ : 0 < θ) (hθ' : θ < 1/4) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ)
    (H : ℂ → ℂ)
    (hH : ∀ s : ℂ, θ < s.re → Y0 < s.im → AnalyticAt ℂ H s ∧ H s ≠ 0 ∧ reg P s = H s * zreg s) :
    LSeriesSummable (fun n => (delta P n : ℂ)) 4 ∧
    ∀ s : ℂ, 3 < s.re → Y0 < s.im →
      -(deriv H s / H s) = LSeries (fun n => (delta P n : ℂ)) s := by
  have hdelta : (fun n => (delta P n : ℂ)) = LCFn P -
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) := by
    funext n
    simp [delta, LCFn]
  rw [hdelta]
  constructor
  · exact (weight_summableBI P (by norm_num)).sub
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  intro s hs hsim
  have h1 : 1 < s.re := by linarith
  have hsn : s ≠ 1 := by intro h; simp [h] at h1
  have hz := riemannZeta_ne_zero_of_one_lt_re h1
  obtain ⟨hHa, hHn, _⟩ := hH s (by linarith) hsim
  have heq : LSeries (dCFn P) =ᶠ[nhds s] (fun t => H t * riemannZeta t) := by
    have hopen : IsOpen ({t : ℂ | 1 < t.re} ∩ {t : ℂ | Y0 < t.im}) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    filter_upwards [hopen.mem_nhds ⟨h1, hsim⟩] with t ht
    have ht1 : 1 < t.re := ht.1
    have htim : Y0 < t.im := ht.2
    have htn : t ≠ 1 := by intro h; simp [h] at ht1
    have he := (hH t (by linarith) htim).2.2
    rw [reg_eq_seriesBI P θ C hθ' hC hA t ht1, zreg, ite_eq_right htn, mul_left_comm (H t)] at he
    exact mul_left_cancel₀ (sub_ne_zero.mpr htn) he
  have ha := growthBI P θ C hθ' hC hA
  have hc : LSeriesSummable (dCFn P) 2 :=
    LSeriesSummable_of_sum_norm_bigO ha zero_le_one (by norm_num)
  have hconv : LSeries.abscissaOfAbsConv (dCFn P) < s.re :=
    hc.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num; linarith))
  have hd := LSeriesSummable_of_sum_norm_bigO ha zero_le_one h1
  have hw := weight_summableBI P (s := s) (by linarith)
  have he := heq.deriv_eq
  rw [deriv_fun_mul hHa.differentiableAt (differentiableAt_riemannZeta hsn),
    LSeries_deriv hconv, ← part1_convolution_eq_logMul, LSeries_convolution' hd hw,
    heq.eq_of_nhds] at he
  rw [LSeries_sub hw (ArithmeticFunction.LSeriesSummable_vonMangoldt h1),
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1]
  field_simp
  linear_combination he

end VariationBN04
end
