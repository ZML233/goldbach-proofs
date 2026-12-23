import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

lemma center_even {k h : ℕ} (hk : 1 ≤ k) : Even (center k h) := by
  refine ⟨2 ^ (k - 1) + h, ?_⟩
  unfold center X
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk1, pow_succ]
  omega

lemma X_le_center (k h : ℕ) : X k ≤ center k h :=
  Nat.le_add_right (X k) (2 * h)

lemma center_le_X_add_2H {k h : ℕ} (hh : h ≤ H k) : center k h ≤ X k + 2 * H k := by
  unfold center
  omega

lemma win_inter_JW_eq {k h : ℕ} (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hh : h ≤ H k) :
    JW k ∩ win (center k h) = (win (center k h)).filter fun q => Nat.Coprime q (W k) := by
  have _ : 1 ≤ k := by omega
  ext q
  simp only [Finset.mem_inter, Finset.mem_filter, JW, J, win, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hcop⟩, hwin⟩
    exact ⟨hwin, hcop⟩
  · rintro ⟨⟨hq_lt, hq_lo, hq_hi⟩, hcop⟩
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, hcop⟩, ⟨hq_lt, hq_lo, hq_hi⟩⟩
    · have hle : center k h ≤ X k + 2 * H k := center_le_X_add_2H hh
      omega
    · have hcop2 : Nat.Coprime q 2 := hcop.coprime_dvd_right h2W
      have hndvd : ¬ 2 ∣ q := by
        intro h2q
        have hdvd1 : 2 ∣ Nat.gcd q 2 := Nat.dvd_gcd h2q dvd_rfl
        rw [hcop2] at hdvd1
        omega
      rw [Nat.odd_iff]
      omega
    · unfold lo
      have hXle : X k ≤ center k h := X_le_center k h
      have hlt_nat : X k < 2 * q := lt_of_le_of_lt hXle hq_lo
      have hlt_real : (X k : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hlt_nat
      linarith only [hlt_real]
    · unfold hi
      have hle : center k h ≤ X k + 2 * H k := center_le_X_add_2H hh
      have hhi_nat : 4 * q ≤ 3 * (X k + 2 * H k) := le_trans hq_hi (Nat.mul_le_mul_left 3 hle)
      have hhi_real : (4 : ℝ) * (q : ℝ) ≤ 3 * ((X k : ℝ) + 2 * (H k : ℝ)) := by
        exact_mod_cast hhi_nat
      linarith only [hhi_real]

private lemma prime_dvd_lcm_iff {s : Finset ℕ} {p : ℕ} (hp : Nat.Prime p) :
    p ∣ s.lcm id ↔ ∃ m ∈ s, p ∣ m := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hdvd
    have h1 : p = 1 := Nat.dvd_one.mp hdvd
    have h2 : 2 ≤ p := hp.two_le
    omega
  | @insert a s ha ih =>
    rw [Finset.lcm_insert]
    change p ∣ Nat.lcm a (s.lcm id) ↔ ∃ m ∈ insert a s, p ∣ m
    constructor
    · intro hdvd
      have hlcm_dvd : Nat.lcm a (s.lcm id) ∣ a * s.lcm id :=
        Nat.lcm_dvd (dvd_mul_right a (s.lcm id)) (dvd_mul_left (s.lcm id) a)
      have hmul : p ∣ a * s.lcm id := dvd_trans hdvd hlcm_dvd
      rcases hp.dvd_mul.mp hmul with hpa | hps
      · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
      · obtain ⟨m, hm, hpm⟩ := ih.mp hps
        exact ⟨m, Finset.mem_insert_of_mem hm, hpm⟩
    · rintro ⟨m, hm, hpm⟩
      rcases Finset.mem_insert.mp hm with rfl | hms
      · exact dvd_trans hpm (Nat.dvd_lcm_left m (s.lcm id))
      · exact dvd_trans (ih.mpr ⟨m, hms, hpm⟩) (Nat.dvd_lcm_right a (s.lcm id))

lemma coprime_W_of_rough {k h q : ℕ} (hW : 0 < W k) (hw3 : (w k) ^ 3 ≤ X k) (hwX : w k ≤ X k)
    (hq : q ∈ win (center k h)) (hr : rough (center k h) (center k h - q)) :
    Nat.Coprime (center k h - q) (W k) := by
  have _ : 0 < W k := hW
  have _ : q < center k h := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp_sub : p ∣ center k h - q := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hp_W : p ∣ W k := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  obtain ⟨m, hm, hpm⟩ := (prime_dvd_lcm_iff hp).mp hp_W
  have hm_bounds : 1 ≤ m ∧ m ≤ w k := Finset.mem_Icc.mp hm
  have hp_le_m : p ≤ m := Nat.le_of_dvd (by omega) hpm
  have hp_le_w : p ≤ w k := le_trans hp_le_m hm_bounds.2
  have hX_le : X k ≤ center k h := X_le_center k h
  have hp_mem : p ∈ Finset.Icc 2 (center k h) :=
    Finset.mem_Icc.mpr ⟨hp.two_le, le_trans hp_le_w (le_trans hwX hX_le)⟩
  have hp3 : p ^ 3 ≤ center k h :=
    le_trans (Nat.pow_le_pow_left hp_le_w 3) (le_trans hw3 hX_le)
  exact hr p hp_mem hp hp3 hp_sub

private lemma coprime_mod_left_iff (x m : ℕ) : Nat.Coprime (x % m) m ↔ Nat.Coprime x m := by
  simp only [Nat.Coprime]
  rw [← Nat.gcd_rec m x, Nat.gcd_comm m x]

private lemma sub_mod_eq_nat_sub_mod_of_le {m n q : ℕ} (hm : 0 < m) (hqn : q ≤ n) :
    (n + m - q % m) % m = (n - q) % m := by
  have hqm : q % m < m := Nat.mod_lt q hm
  have hdiv : m * (q / m) + q % m = q := Nat.div_add_mod q m
  have hmul : m * (q / m + 1) = m * (q / m) + m := by ring
  have hEq : n + m - q % m = (n - q) + m * (q / m + 1) := by omega
  rw [hEq, Nat.add_mul_mod_self_left]

lemma pairwiseDisjoint_mod_filter (S : Finset ℕ) (m : ℕ) (A : Set ℕ) :
    A.PairwiseDisjoint fun a => S.filter fun q => q % m = a := by
  intro a₁ _ a₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro q h1 h2
  have ha1 : q % m = a₁ := (Finset.mem_filter.mp h1).2
  have ha2 : q % m = a₂ := (Finset.mem_filter.mp h2).2
  exact hne (ha1.symm.trans ha2)

lemma keep_JW_win_eq_biUnion_valid {k h : ℕ} (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hW : 0 < W k)
    (hw3 : (w k) ^ 3 ≤ X k) (hwX : w k ≤ X k) (hWn : W k ≤ center k h) (hh : h ≤ H k)
    (P : ℕ → Prop) [DecidablePred P] :
    ((keep (center k h) (JW k ∩ win (center k h))).filter P) =
      ((Finset.range (W k)).filter fun a =>
        Nat.Coprime a (W k) ∧ Nat.Coprime ((center k h + W k - a % W k) % W k) (W k)).biUnion
        fun a => ((keep (center k h) (JW k ∩ win (center k h))).filter P).filter fun q =>
          q % W k = a := by
  have _ : W k ≤ center k h := hWn
  have _ : JW k ∩ win (center k h) = (win (center k h)).filter fun q => Nat.Coprime q (W k) :=
    win_inter_JW_eq hk h2W hh
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hq
    have hq_keep : q ∈ keep (center k h) (JW k ∩ win (center k h)) := hq.1
    simp only [keep, Finset.mem_filter] at hq_keep
    refine ⟨q % W k, ⟨Nat.mod_lt q hW, ?_, ?_⟩, hq, rfl⟩
    · have hqJW : q ∈ JW k := (Finset.mem_inter.mp hq_keep.1).1
      have hcopq : Nat.Coprime q (W k) := (Finset.mem_filter.mp hqJW).2
      exact (coprime_mod_left_iff q (W k)).mpr hcopq
    · have hqwin : q ∈ win (center k h) := (Finset.mem_inter.mp hq_keep.1).2
      have hr : rough (center k h) (center k h - q) := hq_keep.2
      have hcop_sub : Nat.Coprime (center k h - q) (W k) :=
        coprime_W_of_rough hW hw3 hwX hqwin hr
      have hq_le : q ≤ center k h :=
        le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hqwin).1)
      rw [Nat.mod_mod, sub_mod_eq_nat_sub_mod_of_le hW hq_le, coprime_mod_left_iff]
      exact hcop_sub
  · rintro ⟨_, _, hq, _⟩
    exact hq

lemma card_keep_JW_win_filter_eq_sum {k h : ℕ} (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hW : 0 < W k)
    (hw3 : (w k) ^ 3 ≤ X k) (hwX : w k ≤ X k) (hWn : W k ≤ center k h) (hh : h ≤ H k)
    (P : ℕ → Prop) [DecidablePred P] :
    ((keep (center k h) (JW k ∩ win (center k h))).filter P).card =
      ∑ a ∈ ((Finset.range (W k)).filter fun a =>
        Nat.Coprime a (W k) ∧ Nat.Coprime ((center k h + W k - a % W k) % W k) (W k)),
        (((keep (center k h) (JW k ∩ win (center k h))).filter P).filter fun q =>
          q % W k = a).card := by
  conv_lhs => rw [keep_JW_win_eq_biUnion_valid hk h2W hW hw3 hwX hWn hh P]
  exact Finset.card_biUnion (pairwiseDisjoint_mod_filter _ (W k) _)

lemma sum_keep_JW_win_filter_eq_sum {β : Type*} [AddCommMonoid β] {k h : ℕ}
    (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hW : 0 < W k) (hw3 : (w k) ^ 3 ≤ X k) (hwX : w k ≤ X k)
    (hWn : W k ≤ center k h) (hh : h ≤ H k) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → β) :
    ∑ q ∈ (keep (center k h) (JW k ∩ win (center k h))).filter P, f q =
      ∑ a ∈ ((Finset.range (W k)).filter fun a =>
        Nat.Coprime a (W k) ∧ Nat.Coprime ((center k h + W k - a % W k) % W k) (W k)),
        ∑ q ∈ ((keep (center k h) (JW k ∩ win (center k h))).filter P).filter fun q =>
          q % W k = a, f q := by
  conv_lhs => rw [keep_JW_win_eq_biUnion_valid hk h2W hW hw3 hwX hWn hh P]
  exact Finset.sum_biUnion (pairwiseDisjoint_mod_filter _ (W k) _)

lemma keep_JW_win_fiber_eq_keep_win_fiber {k h a : ℕ} (hk : 11 ≤ k) (h2W : 2 ∣ W k)
    (hh : h ≤ H k) (ha : Nat.Coprime a (W k)) (P : ℕ → Prop) [DecidablePred P] :
    (((keep (center k h) (JW k ∩ win (center k h))).filter P).filter fun q => q % W k = a) =
      (((keep (center k h) (win (center k h))).filter P).filter fun q => q % W k = a) := by
  rw [win_inter_JW_eq hk h2W hh]
  ext q
  simp only [keep, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨⟨hqw, _⟩, hr⟩, hP⟩, hmod⟩
    exact ⟨⟨⟨hqw, hr⟩, hP⟩, hmod⟩
  · rintro ⟨⟨⟨hqw, hr⟩, hP⟩, hmod⟩
    have hcop : Nat.Coprime q (W k) := by
      rw [← coprime_mod_left_iff q (W k), hmod]
      exact ha
    exact ⟨⟨⟨⟨hqw, hcop⟩, hr⟩, hP⟩, hmod⟩

lemma card_keep_JW_win_eq_sum {k h : ℕ} (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hW : 0 < W k)
    (hw3 : (w k) ^ 3 ≤ X k) (hwX : w k ≤ X k) (hWn : W k ≤ center k h) (hh : h ≤ H k) :
    (keep (center k h) (JW k ∩ win (center k h))).card =
      ∑ a ∈ ((Finset.range (W k)).filter fun a =>
        Nat.Coprime a (W k) ∧ Nat.Coprime ((center k h + W k - a % W k) % W k) (W k)),
        ((keep (center k h) (JW k ∩ win (center k h))).filter fun q => q % W k = a).card := by
  simpa using card_keep_JW_win_filter_eq_sum hk h2W hW hw3 hwX hWn hh (fun _ => True)

lemma sum_keep_JW_win_eq_sum {β : Type*} [AddCommMonoid β] {k h : ℕ}
    (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hW : 0 < W k) (hw3 : (w k) ^ 3 ≤ X k) (hwX : w k ≤ X k)
    (hWn : W k ≤ center k h) (hh : h ≤ H k) (f : ℕ → β) :
    ∑ q ∈ keep (center k h) (JW k ∩ win (center k h)), f q =
      ∑ a ∈ ((Finset.range (W k)).filter fun a =>
        Nat.Coprime a (W k) ∧ Nat.Coprime ((center k h + W k - a % W k) % W k) (W k)),
        ∑ q ∈ (keep (center k h) (JW k ∩ win (center k h))).filter fun q =>
          q % W k = a, f q := by
  simpa using sum_keep_JW_win_filter_eq_sum hk h2W hW hw3 hwX hWn hh (fun _ => True) f

lemma card_keep_JW_win_filter_eq_sum_win {k h : ℕ} (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hW : 0 < W k)
    (hw3 : (w k) ^ 3 ≤ X k) (hwX : w k ≤ X k) (hWn : W k ≤ center k h) (hh : h ≤ H k)
    (P : ℕ → Prop) [DecidablePred P] :
    ((keep (center k h) (JW k ∩ win (center k h))).filter P).card =
      ∑ a ∈ ((Finset.range (W k)).filter fun a =>
        Nat.Coprime a (W k) ∧ Nat.Coprime ((center k h + W k - a % W k) % W k) (W k)),
        (((keep (center k h) (win (center k h))).filter P).filter fun q =>
          q % W k = a).card := by
  rw [card_keep_JW_win_filter_eq_sum hk h2W hW hw3 hwX hWn hh P]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hcop : Nat.Coprime a (W k) := (Finset.mem_filter.mp ha).2.1
  rw [keep_JW_win_fiber_eq_keep_win_fiber hk h2W hh hcop P]

lemma sum_keep_JW_win_filter_eq_sum_win {β : Type*} [AddCommMonoid β] {k h : ℕ}
    (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hW : 0 < W k) (hw3 : (w k) ^ 3 ≤ X k) (hwX : w k ≤ X k)
    (hWn : W k ≤ center k h) (hh : h ≤ H k) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → β) :
    ∑ q ∈ (keep (center k h) (JW k ∩ win (center k h))).filter P, f q =
      ∑ a ∈ ((Finset.range (W k)).filter fun a =>
        Nat.Coprime a (W k) ∧ Nat.Coprime ((center k h + W k - a % W k) % W k) (W k)),
        ∑ q ∈ ((keep (center k h) (win (center k h))).filter P).filter fun q =>
          q % W k = a, f q := by
  rw [sum_keep_JW_win_filter_eq_sum hk h2W hW hw3 hwX hWn hh P f]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hcop : Nat.Coprime a (W k) := (Finset.mem_filter.mp ha).2.1
  rw [keep_JW_win_fiber_eq_keep_win_fiber hk h2W hh hcop P]

private lemma cube_le_two_pow {k : ℕ} (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by
      have h1 : 10 * m ^ 2 ≤ m ^ 3 := by
        calc
          10 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hm
          _ = m ^ 3 := by ring
      have h2 : 3 * m + 1 ≤ 7 * m ^ 2 := by
        have hm1 : 1 ≤ m ^ 2 := by nlinarith only [hm]
        have hm2 : m ≤ m ^ 2 := by nlinarith only [hm]
        omega
      omega
    have hpow : (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
    have hsucc : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [pow_succ]
      omega
    omega

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith only [Real.add_one_le_exp (1 : ℝ)]

private lemma one_le_L {k : ℕ} (hk : 2 ≤ k) : 1 ≤ L k := by
  unfold L X
  have h4 : (4 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have hnat : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have h4' : (4 : ℕ) ≤ 2 ^ k := by simpa using hnat
    exact_mod_cast h4'
  have hexp : Real.exp 1 ≤ 4 := by
    linarith only [Real.exp_one_lt_d9]
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) hexp
    _ ≤ Real.log ((2 ^ k : ℕ) : ℝ) := Real.log_le_log (by norm_num) h4

private lemma L_le_nat (k : ℕ) : L k ≤ (k : ℝ) := by
  unfold L X
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith only [hk0, log_two_le_one]

private lemma L_nonneg (k : ℕ) : 0 ≤ L k := by
  unfold L X
  apply Real.log_nonneg
  have h1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  exact_mod_cast h1

private lemma H_le_sq (k : ℕ) : H k ≤ k ^ 2 := by
  unfold H
  rw [Nat.ceil_le]
  have hL0 : 0 ≤ L k := L_nonneg k
  have hLk : L k ≤ (k : ℝ) := L_le_nat k
  have hsq : (L k) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith only [hL0, hLk]
  simpa [Nat.cast_pow] using hsq

private lemma two_H_div_X_le {k : ℕ} (hk : 10 ≤ k) :
    2 * (H k : ℝ) / (X k : ℝ) ≤ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hX_pos : (0 : ℝ) < (X k : ℝ) := by
    unfold X
    positivity
  have hH : (H k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have := H_le_sq k
    exact_mod_cast this
  have hcube : (k : ℝ) ^ 3 ≤ (X k : ℝ) := by
    unfold X
    exact_mod_cast cube_le_two_pow hk
  rw [div_le_div_iff₀ hX_pos hk_pos]
  calc
    2 * (H k : ℝ) * (k : ℝ) ≤ 2 * (k : ℝ) ^ 2 * (k : ℝ) := by
      nlinarith only [hH, hk_pos]
    _ = 2 * (k : ℝ) ^ 3 := by ring
    _ ≤ 2 * (X k : ℝ) := by linarith only [hcube]

private lemma center_le_mul_X {k h : ℕ} (hk : 10 ≤ k) (hh : h ≤ H k) :
    (center k h : ℝ) ≤ (1 + 2 / (k : ℝ)) * (X k : ℝ) := by
  have hX_pos : (0 : ℝ) < (X k : ℝ) := by
    unfold X
    positivity
  have hle_nat : center k h ≤ X k + 2 * H k := center_le_X_add_2H hh
  have hle : (center k h : ℝ) ≤ (X k : ℝ) + 2 * (H k : ℝ) := by exact_mod_cast hle_nat
  have hratio : 2 * (H k : ℝ) / (X k : ℝ) ≤ 2 / (k : ℝ) := two_H_div_X_le hk
  have hmul : 2 * (H k : ℝ) ≤ (2 / (k : ℝ)) * (X k : ℝ) :=
    (div_le_iff₀ hX_pos).mp hratio
  linarith only [hle, hmul]

private lemma log_center_bounds {k h : ℕ} (hk : 10 ≤ k) (hh : h ≤ H k) :
    L k ≤ Real.log (center k h : ℝ) ∧
      Real.log (center k h : ℝ) ≤ (1 + 2 / (k : ℝ)) * L k := by
  have hX_pos : (0 : ℝ) < (X k : ℝ) := by
    unfold X
    positivity
  have hX_le : (X k : ℝ) ≤ (center k h : ℝ) := by exact_mod_cast X_le_center k h
  have hc_pos : (0 : ℝ) < (center k h : ℝ) := lt_of_lt_of_le hX_pos hX_le
  have hu_nonneg : (0 : ℝ) ≤ 2 / (k : ℝ) := by positivity
  have h1u_pos : (0 : ℝ) < 1 + 2 / (k : ℝ) := by linarith only [hu_nonneg]
  constructor
  · exact Real.log_le_log hX_pos hX_le
  · have hc_le : (center k h : ℝ) ≤ (1 + 2 / (k : ℝ)) * (X k : ℝ) := center_le_mul_X hk hh
    have hlog_le :
        Real.log (center k h : ℝ) ≤ Real.log ((1 + 2 / (k : ℝ)) * (X k : ℝ)) :=
      Real.log_le_log hc_pos hc_le
    rw [Real.log_mul h1u_pos.ne' hX_pos.ne'] at hlog_le
    change Real.log (center k h : ℝ) ≤ Real.log (1 + 2 / (k : ℝ)) + L k at hlog_le
    have hlog1u : Real.log (1 + 2 / (k : ℝ)) ≤ 2 / (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos h1u_pos
      linarith only [h]
    have hL1 : 1 ≤ L k := one_le_L (by omega)
    have hmul_L : 2 / (k : ℝ) ≤ (2 / (k : ℝ)) * L k := by nlinarith only [hu_nonneg, hL1]
    linarith only [hlog_le, hlog1u, hmul_L]

theorem log_center_ratio (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ h ∈ Finset.range (H k + 1),
      L k ≤ Real.log (center k h : ℝ) ∧ Real.log (center k h : ℝ) ≤ (1 + ε) * L k := by
  rw [Filter.eventually_atTop]
  refine ⟨max 10 (⌈2 / ε⌉₊ + 1), fun k hk h hh => ?_⟩
  have hk10 : 10 ≤ k := le_trans (le_max_left _ _) hk
  have hk_ceil : ⌈2 / ε⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hh_le : h ≤ H k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  obtain ⟨hlo, hhi⟩ := log_center_bounds hk10 hh_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h2k_le : 2 / (k : ℝ) ≤ ε := by
    have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil (2 / ε)
    have h2 : (⌈2 / ε⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast (show ⌈2 / ε⌉₊ < k by omega)
    have h3 : 2 / ε ≤ (k : ℝ) := le_of_lt (lt_of_le_of_lt h1 h2)
    have h4 : 2 ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp h3
    exact (div_le_iff₀ hk_pos).mpr (by linarith only [h4])
  have hL0 : 0 ≤ L k := L_nonneg k
  exact ⟨hlo, le_trans hhi (by nlinarith only [h2k_le, hL0])⟩

theorem scale_center_ratio (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ h ∈ Finset.range (H k + 1),
      (1 - ε) * scale (X k) ≤ scale (center k h) ∧
        scale (center k h) ≤ (1 + ε) * scale (X k) := by
  rw [Filter.eventually_atTop]
  refine ⟨max 10 (⌈4 / ε⌉₊ + 1), fun k hk h hh => ?_⟩
  have hk10 : 10 ≤ k := le_trans (le_max_left _ _) hk
  have hk_ceil : ⌈4 / ε⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hh_le : h ≤ H k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set u : ℝ := 2 / (k : ℝ)
  have hu_nonneg : 0 ≤ u := by positivity
  have h2u_le : 2 * u ≤ ε := by
    have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil (4 / ε)
    have h2 : (⌈4 / ε⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast (show ⌈4 / ε⌉₊ < k by omega)
    have h3 : 4 / ε ≤ (k : ℝ) := le_of_lt (lt_of_le_of_lt h1 h2)
    have h4 : 4 ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp h3
    have h5 : 2 * u = 4 / (k : ℝ) := by
      dsimp [u]
      ring
    rw [h5]
    exact (div_le_iff₀ hk_pos).mpr (by linarith only [h4])
  have hu_le : u ≤ ε := by linarith only [h2u_le, hu_nonneg]
  have hX_pos : (0 : ℝ) < (X k : ℝ) := by
    unfold X
    positivity
  have hL_pos : 0 < L k := lt_of_lt_of_le zero_lt_one (one_le_L (by omega))
  have hLsq_pos : 0 < (L k) ^ 2 := sq_pos_of_pos hL_pos
  have hscale_nonneg : 0 ≤ scale (X k) := by
    unfold scale
    exact div_nonneg hX_pos.le (sq_nonneg _)
  obtain ⟨hlog_lo, hlog_hi⟩ := log_center_bounds hk10 hh_le
  have hlogc_pos : 0 < Real.log (center k h : ℝ) := lt_of_lt_of_le hL_pos hlog_lo
  have hlogc_sq_pos : 0 < (Real.log (center k h : ℝ)) ^ 2 := sq_pos_of_pos hlogc_pos
  have hc_lo : (X k : ℝ) ≤ (center k h : ℝ) := by exact_mod_cast X_le_center k h
  have hc_hi : (center k h : ℝ) ≤ (1 + u) * (X k : ℝ) := center_le_mul_X hk10 hh_le
  constructor
  · have hlog_sq_le : (Real.log (center k h : ℝ)) ^ 2 ≤ ((1 + u) * L k) ^ 2 := by
      nlinarith only [hlogc_pos, hlog_hi, hL_pos, hu_nonneg]
    have h1u_sq_pos : 0 < (1 + u) ^ 2 := by positivity
    have hpoly : (1 - 2 * u) * (1 + u) ^ 2 ≤ 1 := by
      have hid : (1 - 2 * u) * (1 + u) ^ 2 = 1 - 3 * u ^ 2 - 2 * u ^ 3 := by ring
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu_nonneg 3
      linarith only [hid, hu2, hu3]
    have hinv : 1 - 2 * u ≤ 1 / (1 + u) ^ 2 := (le_div_iff₀ h1u_sq_pos).mpr hpoly
    have hstep1 : (1 - ε) * scale (X k) ≤ (1 - 2 * u) * scale (X k) := by
      nlinarith only [h2u_le, hscale_nonneg]
    have hstep2 : (1 - 2 * u) * scale (X k) ≤ (1 / (1 + u) ^ 2) * scale (X k) := by
      nlinarith only [hinv, hscale_nonneg]
    have hstep3 : (1 / (1 + u) ^ 2) * scale (X k) = (X k : ℝ) / ((1 + u) * L k) ^ 2 := by
      unfold scale L
      rw [one_div, inv_mul_eq_div, div_div, mul_pow, mul_comm ((Real.log (X k : ℝ)) ^ 2)]
    have hstep4 : (X k : ℝ) / ((1 + u) * L k) ^ 2 ≤ scale (center k h) := by
      unfold scale
      calc
        (X k : ℝ) / ((1 + u) * L k) ^ 2 ≤ (X k : ℝ) / (Real.log (center k h : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hX_pos.le hlogc_sq_pos hlog_sq_le
        _ ≤ (center k h : ℝ) / (Real.log (center k h : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hc_lo hlogc_sq_pos.le
    linarith only [hstep1, hstep2, hstep3, hstep4]
  · have hlog_sq_ge : (L k) ^ 2 ≤ (Real.log (center k h : ℝ)) ^ 2 := by
      nlinarith only [hL_pos, hlog_lo]
    have hstep1 : scale (center k h) ≤ ((1 + u) * (X k : ℝ)) / (L k) ^ 2 := by
      unfold scale
      calc
        (center k h : ℝ) / (Real.log (center k h : ℝ)) ^ 2
            ≤ ((1 + u) * (X k : ℝ)) / (Real.log (center k h : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_right hc_hi hlogc_sq_pos.le
        _ ≤ ((1 + u) * (X k : ℝ)) / (L k) ^ 2 :=
              div_le_div_of_nonneg_left (by nlinarith only [hu_nonneg, hX_pos]) hLsq_pos hlog_sq_ge
    have hstep2 : ((1 + u) * (X k : ℝ)) / (L k) ^ 2 = (1 + u) * scale (X k) := by
      unfold scale L
      ring
    have hstep3 : (1 + u) * scale (X k) ≤ (1 + ε) * scale (X k) := by
      nlinarith only [hu_le, hscale_nonneg]
    linarith only [hstep1, hstep2, hstep3]

end Fb09
