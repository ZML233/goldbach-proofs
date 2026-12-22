import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

private lemma exists_max_on (a : ℕ → ℝ) (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ q ∈ s, ∀ p ∈ s, a p ≤ a q := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert x t hx ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨q, hq, hmax⟩ := ih ht
      by_cases hxq : a x ≤ a q
      · refine ⟨q, Finset.mem_insert_of_mem hq, ?_⟩
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpt
        · exact hxq
        · exact hmax p hpt
      · refine ⟨x, Finset.mem_insert_self x t, ?_⟩
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpt
        · exact le_rfl
        · exact le_trans (hmax p hpt) (le_of_not_ge hxq)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨x, Finset.mem_singleton_self x, fun p hp => by rw [Finset.mem_singleton.mp hp]⟩

private lemma exists_prefix_bound (a : ℕ → ℝ) (γ : ℝ) (hγ : 0 ≤ γ) (s : Finset ℕ)
    (hsum : γ < ∑ p ∈ s, a p) :
    ∃ S ⊆ s, ∃ p₀ ∈ S,
      γ < ∑ p ∈ S, a p ∧
      ∑ p ∈ S, a p ≤ γ + a p₀ ∧
      (∀ p ∈ S, a p ≤ a p₀) ∧
      (∀ p ∈ s \ S, a p₀ ≤ a p) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    have hs : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp at hsum
      linarith
    obtain ⟨q, hq, hmax⟩ := exists_max_on a s hs
    by_cases her : ∑ p ∈ s.erase q, a p ≤ γ
    · refine ⟨s, Finset.Subset.refl s, q, hq, hsum, ?_, hmax, ?_⟩
      · have hsplit := Finset.sum_erase_add s a hq
        linarith
      · intro p hp
        simp at hp
    · have hgt : γ < ∑ p ∈ s.erase q, a p := lt_of_not_ge her
      have hcard : (s.erase q).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hq
      obtain ⟨S, hS, p₀, hp₀, hSgt, hSle, hSmax, hRmin⟩ := ih (s.erase q).card hcard (s.erase q) hgt rfl
      refine ⟨S, hS.trans (Finset.erase_subset q s), p₀, hp₀, hSgt, hSle, hSmax, ?_⟩
      intro p hp
      rw [Finset.mem_sdiff] at hp
      by_cases hpq : p = q
      · rw [hpq]
        exact hmax p₀ (Finset.erase_subset q s (hS hp₀))
      · exact hRmin p (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hpq, hp.1⟩, hp.2⟩)

private lemma exists_level (D : ℕ → ℝ) (k : ℕ) (x : ℝ)
    (hlow : D k < x) (hhigh : x ≤ D 0) :
    ∃ j ∈ Finset.Icc 1 k, D j < x ∧ x ≤ D (j - 1) := by
  induction k with
  | zero => linarith
  | succ m ih =>
    by_cases hm : D m < x
    · obtain ⟨j, hj, h1, h2⟩ := ih hm
      rw [Finset.mem_Icc] at hj
      exact ⟨j, Finset.mem_Icc.mpr ⟨hj.1, Nat.le_succ_of_le hj.2⟩, h1, h2⟩
    · refine ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩, hlow, ?_⟩
      simpa using le_of_not_gt hm

private lemma prod_one_add_eq_sum_powerset (P : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ P, (1 + f p) = ∑ S ∈ P.powerset, ∏ p ∈ S, f p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.powerset_insert, Finset.sum_union]
    · rw [ih, add_mul, one_mul, Finset.sum_image, Finset.mul_sum]
      · congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert hxS]
      · intro S₁ hS₁ S₂ hS₂ hEq
        have hx₁ : x ∉ S₁ := fun h => hx (Finset.mem_powerset.mp hS₁ h)
        have hx₂ : x ∉ S₂ := fun h => hx (Finset.mem_powerset.mp hS₂ h)
        have h := congrArg (fun t => t.erase x) hEq
        simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using h
    · rw [Finset.disjoint_left]
      intro S hS hIm
      rcases Finset.mem_image.mp hIm with ⟨T, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hS (Finset.mem_insert_self x T))

private lemma exists_rankin_cover
    (P : Finset ℕ) (Fi : Finset ℕ) (a D σ : ℕ → ℝ) (k : ℕ) (γ : ℝ)
    (hγ : 0 ≤ γ) (hDpos : ∀ j ≤ k, 0 < D j) (hσ : ∀ j ≤ k, 0 ≤ σ j)
    (hP : ∀ p ∈ P, D k < a p ∧ a p ≤ D 0)
    (hFi_sub : Fi ⊆ P) (hFi_sum : ∑ p ∈ Fi, a p ≤ 1)
    (hgt : γ < ∑ p ∈ Fi, a p) :
    ∃ j ∈ Finset.Icc 1 k, ∃ S ⊆ Fi,
      S ⊆ P.filter (fun p => a p ≤ D (j - 1)) ∧
      ∑ p ∈ S, a p ≤ γ + D 0 ∧
      (2 : ℝ) ^ Fi.card ≤
        Real.exp (Real.log 2 / D j - γ * σ j) *
          ((2 : ℝ) ^ S.card * ∏ p ∈ S, Real.exp (σ j * a p)) := by
  obtain ⟨S, hS_sub, p₀, hp₀_S, hS_gt, hS_le, hS_max, hR_min⟩ :=
    exists_prefix_bound a γ hγ Fi hgt
  have hp₀_P : p₀ ∈ P := hFi_sub (hS_sub hp₀_S)
  have hp₀_bounds := hP p₀ hp₀_P
  obtain ⟨j, hj, hDj_lt, hap₀_le⟩ := exists_level D k (a p₀) hp₀_bounds.1 hp₀_bounds.2
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hDj_pos : 0 < D j := hDpos j hjk
  have hσj : 0 ≤ σ j := hσ j hjk
  refine ⟨j, hj, S, hS_sub, ?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter]
    exact ⟨hFi_sub (hS_sub hp), le_trans (hS_max p hp) hap₀_le⟩
  · linarith [hp₀_bounds.2]
  · set R := Fi \ S
    have hcard : Fi.card = S.card + R.card := by
      have h : R.card + S.card = Fi.card := Finset.card_sdiff_add_card_eq_card hS_sub
      omega
    have hR_sum_le : ∑ p ∈ R, a p ≤ 1 := by
      refine le_trans ?_ hFi_sum
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
      intro p hp _
      have hDk_pos : 0 < D k := hDpos k le_rfl
      linarith [(hP p (hFi_sub hp)).1]
    have hR_card_mul : (R.card : ℝ) * D j ≤ 1 := by
      have h1 : (R.card : ℝ) * D j = ∑ _p ∈ R, D j := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ _p ∈ R, D j ≤ ∑ p ∈ R, a p := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact le_of_lt (lt_of_lt_of_le hDj_lt (hR_min p hp))
      linarith
    have hR_card_le : (R.card : ℝ) ≤ 1 / D j := by
      rw [le_div_iff₀ hDj_pos]
      exact hR_card_mul
    have h2R : (2 : ℝ) ^ R.card ≤ Real.exp (Real.log 2 / D j) := by
      have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hpow_eq : (2 : ℝ) ^ R.card = Real.exp ((R.card : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [hpow_eq]
      apply Real.exp_le_exp.mpr
      have hmul : (R.card : ℝ) * Real.log 2 ≤ (1 / D j) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hR_card_le hlog2_pos
      simpa [div_eq_mul_inv, mul_comm] using hmul
    have hrankin : (1 : ℝ) ≤ Real.exp (-(γ * σ j)) * ∏ p ∈ S, Real.exp (σ j * a p) := by
      have hnonneg : 0 ≤ σ j * ((∑ p ∈ S, a p) - γ) :=
        mul_nonneg hσj (by linarith)
      have h1 := Real.one_le_exp hnonneg
      have hexp_eq :
          Real.exp (σ j * ((∑ p ∈ S, a p) - γ)) =
            Real.exp (-(γ * σ j)) * ∏ p ∈ S, Real.exp (σ j * a p) := by
        rw [← Real.exp_sum, ← Real.exp_add]
        congr 1
        rw [mul_sub, Finset.mul_sum]
        ring
      rwa [hexp_eq] at h1
    have hprod_le :
        (2 : ℝ) ^ R.card ≤
          Real.exp (Real.log 2 / D j - γ * σ j) * ∏ p ∈ S, Real.exp (σ j * a p) := by
      calc
        (2 : ℝ) ^ R.card = (2 : ℝ) ^ R.card * 1 := (mul_one _).symm
        _ ≤ Real.exp (Real.log 2 / D j) * (Real.exp (-(γ * σ j)) * ∏ p ∈ S, Real.exp (σ j * a p)) :=
          mul_le_mul h2R hrankin zero_le_one (Real.exp_pos _).le
        _ = (Real.exp (Real.log 2 / D j) * Real.exp (-(γ * σ j))) * ∏ p ∈ S, Real.exp (σ j * a p) := by
          ring
        _ = Real.exp (Real.log 2 / D j - γ * σ j) * ∏ p ∈ S, Real.exp (σ j * a p) := by
          rw [← Real.exp_add, sub_eq_add_neg]
    calc
      (2 : ℝ) ^ Fi.card = (2 : ℝ) ^ S.card * (2 : ℝ) ^ R.card := by
        rw [hcard, pow_add]
      _ ≤ (2 : ℝ) ^ S.card * (Real.exp (Real.log 2 / D j - γ * σ j) * ∏ p ∈ S, Real.exp (σ j * a p)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = Real.exp (Real.log 2 / D j - γ * σ j) * ((2 : ℝ) ^ S.card * ∏ p ∈ S, Real.exp (σ j * a p)) := by
        ring

theorem Conjectures.Goldbach.RoughAdaptiveShortDivisorCoverWithARankinBound : (by
  classical
  exact
    ∀ (P I : Finset ℕ) (F : ℕ → Finset ℕ) (a ν w D σ : ℕ → ℝ)
      (k : ℕ) (A γ : ℝ),
    0 ≤ A → 0 ≤ γ → (∀ j ≤ k, 0 < D j) → Antitone D →
    (∀ j ≤ k, 0 ≤ σ j) →
    (∀ p ∈ P, D k < a p ∧ a p ≤ D 0 ∧ 0 ≤ ν p) →
    (∀ i ∈ I, F i ⊆ P ∧ 0 ≤ w i ∧ (∑ p ∈ F i, a p) ≤ 1) →
    (∀ S ∈ P.powerset, (∑ p ∈ S, a p) ≤ γ + D 0 →
      (∑ i ∈ I.filter (fun i => S ⊆ F i), w i) ≤ A * ∏ p ∈ S, ν p) →
    (∑ i ∈ I, w i * (2:ℝ) ^ (F i).card) ≤
      A * ((∏ p ∈ P, (1 + 2 * ν p)) +
        ∑ j ∈ Finset.Icc 1 k, Real.exp (Real.log 2 / D j - γ * σ j) *
          ∏ p ∈ P.filter (fun p => a p ≤ D (j-1)), (1 + 2 * ν p * Real.exp (σ j * a p)))) := by
  classical
  intro P I F a ν w D σ k A γ hA hγ hDpos _hDanti hσ hP hI hcov
  have hD0_pos : 0 < D 0 := hDpos 0 (Nat.zero_le k)
  let I₀ := I.filter (fun i => ∑ p ∈ F i, a p ≤ γ)
  let I₁ := I.filter (fun i => ¬ (∑ p ∈ F i, a p ≤ γ))
  have hsplit_I :
      ∑ i ∈ I, w i * (2 : ℝ) ^ (F i).card =
        (∑ i ∈ I₀, w i * (2 : ℝ) ^ (F i).card) +
        (∑ i ∈ I₁, w i * (2 : ℝ) ^ (F i).card) :=
    (Finset.sum_filter_add_sum_filter_not I (fun i => ∑ p ∈ F i, a p ≤ γ)
      (fun i => w i * (2 : ℝ) ^ (F i).card)).symm
  have hpart0 : ∑ i ∈ I₀, w i * (2 : ℝ) ^ (F i).card ≤ A * ∏ p ∈ P, (1 + 2 * ν p) := by
    rw [prod_one_add_eq_sum_powerset, Finset.mul_sum]
    have hmaps : ∀ i ∈ I₀, F i ∈ P.powerset := fun i hi =>
      Finset.mem_powerset.mpr (hI i (Finset.mem_filter.mp hi).1).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun S hS => ?_
    have hfiber_eq :
        ∑ i ∈ I₀.filter (fun i => F i = S), w i * (2 : ℝ) ^ (F i).card =
          (∑ i ∈ I₀.filter (fun i => F i = S), w i) * (2 : ℝ) ^ S.card := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfiber_eq]
    have hweight : ∑ i ∈ I₀.filter (fun i => F i = S), w i ≤ A * ∏ p ∈ S, ν p := by
      by_cases hne : (I₀.filter (fun i => F i = S)).Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne
        have hi₀_I₀ := (Finset.mem_filter.mp hi₀).1
        have hFi₀ : F i₀ = S := (Finset.mem_filter.mp hi₀).2
        have hS_sum : ∑ p ∈ S, a p ≤ γ + D 0 := by
          rw [← hFi₀]
          linarith [(Finset.mem_filter.mp hi₀_I₀).2]
        have hsub : I₀.filter (fun i => F i = S) ⊆ I.filter (fun i => S ⊆ F i) := by
          intro i hi
          have hi_I₀ := (Finset.mem_filter.mp hi).1
          have hFi_eq := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi_I₀).1, hFi_eq ▸ Finset.Subset.refl S⟩
        refine le_trans ?_ (hcov S hS hS_sum)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
          (hI i (Finset.mem_filter.mp hi).1).2.1
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.sum_empty]
        refine mul_nonneg hA (Finset.prod_nonneg fun p hp => ?_)
        exact (hP p (Finset.mem_powerset.mp hS hp)).2.2
    have hprod_eq : A * ∏ p ∈ S, (2 * ν p) = (A * ∏ p ∈ S, ν p) * (2 : ℝ) ^ S.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right hweight (by positivity)
  have hcov_ex : ∀ i, i ∈ I₁ →
      ∃ j ∈ Finset.Icc 1 k, ∃ S ⊆ F i,
        S ⊆ P.filter (fun p => a p ≤ D (j - 1)) ∧
        ∑ p ∈ S, a p ≤ γ + D 0 ∧
        (2 : ℝ) ^ (F i).card ≤
          Real.exp (Real.log 2 / D j - γ * σ j) *
            ((2 : ℝ) ^ S.card * ∏ p ∈ S, Real.exp (σ j * a p)) := by
    intro i hi
    have hi_I : i ∈ I := (Finset.mem_filter.mp hi).1
    have hi_gt : γ < ∑ p ∈ F i, a p := lt_of_not_ge (Finset.mem_filter.mp hi).2
    exact exists_rankin_cover P (F i) a D σ k γ hγ hDpos hσ
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
      (hI i hi_I).1 (hI i hi_I).2.2 hi_gt
  let J : ℕ → ℕ := fun i => if hi : i ∈ I₁ then Classical.choose (hcov_ex i hi) else 0
  let Sof : ℕ → Finset ℕ := fun i =>
    if hi : i ∈ I₁ then Classical.choose (Classical.choose_spec (hcov_ex i hi)).2 else ∅
  have hspec : ∀ i (hi : i ∈ I₁),
      J i ∈ Finset.Icc 1 k ∧
      Sof i ⊆ F i ∧
      Sof i ⊆ P.filter (fun p => a p ≤ D (J i - 1)) ∧
      ∑ p ∈ Sof i, a p ≤ γ + D 0 ∧
      (2 : ℝ) ^ (F i).card ≤
        Real.exp (Real.log 2 / D (J i) - γ * σ (J i)) *
          ((2 : ℝ) ^ (Sof i).card * ∏ p ∈ Sof i, Real.exp (σ (J i) * a p)) := by
    intro i hi
    have h1 := Classical.choose_spec (hcov_ex i hi)
    have h2 := Classical.choose_spec h1.2
    have hJ : J i = Classical.choose (hcov_ex i hi) := by simp only [J, hi, ↓reduceDIte]
    have hSof : Sof i = Classical.choose h1.2 := by simp only [Sof, hi, ↓reduceDIte]
    rw [hJ, hSof]
    exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  have hpart1 :
      ∑ i ∈ I₁, w i * (2 : ℝ) ^ (F i).card ≤
        A * ∑ j ∈ Finset.Icc 1 k, Real.exp (Real.log 2 / D j - γ * σ j) *
          ∏ p ∈ P.filter (fun p => a p ≤ D (j - 1)), (1 + 2 * ν p * Real.exp (σ j * a p)) := by
    rw [Finset.mul_sum]
    have hmapsJ : ∀ i ∈ I₁, J i ∈ Finset.Icc 1 k := fun i hi => (hspec i hi).1
    rw [← Finset.sum_fiberwise_of_maps_to hmapsJ]
    refine Finset.sum_le_sum fun j _hj => ?_
    let Ij := I₁.filter (fun i => J i = j)
    let Pj := P.filter (fun p => a p ≤ D (j - 1))
    have hstep1 :
        ∑ i ∈ Ij, w i * (2 : ℝ) ^ (F i).card ≤
          Real.exp (Real.log 2 / D j - γ * σ j) *
            ∑ i ∈ Ij, w i * ((2 : ℝ) ^ (Sof i).card * ∏ p ∈ Sof i, Real.exp (σ j * a p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi1 : i ∈ I₁ := (Finset.mem_filter.mp hi).1
      have hJi : J i = j := (Finset.mem_filter.mp hi).2
      have hwi : 0 ≤ w i := (hI i (Finset.mem_filter.mp hi1).1).2.1
      have hbd := (hspec i hi1).2.2.2.2
      rw [hJi] at hbd
      calc
        w i * (2 : ℝ) ^ (F i).card
            ≤ w i * (Real.exp (Real.log 2 / D j - γ * σ j) *
                ((2 : ℝ) ^ (Sof i).card * ∏ p ∈ Sof i, Real.exp (σ j * a p))) :=
          mul_le_mul_of_nonneg_left hbd hwi
        _ = Real.exp (Real.log 2 / D j - γ * σ j) *
              (w i * ((2 : ℝ) ^ (Sof i).card * ∏ p ∈ Sof i, Real.exp (σ j * a p))) := by
          ring
    have hstep2 :
        ∑ i ∈ Ij, w i * ((2 : ℝ) ^ (Sof i).card * ∏ p ∈ Sof i, Real.exp (σ j * a p)) ≤
          A * ∏ p ∈ Pj, (1 + 2 * ν p * Real.exp (σ j * a p)) := by
      rw [prod_one_add_eq_sum_powerset, Finset.mul_sum]
      have hmapsS : ∀ i ∈ Ij, Sof i ∈ Pj.powerset := by
        intro i hi
        have hi1 : i ∈ I₁ := (Finset.mem_filter.mp hi).1
        have hJi : J i = j := (Finset.mem_filter.mp hi).2
        have hsub := (hspec i hi1).2.2.1
        rw [hJi] at hsub
        exact Finset.mem_powerset.mpr hsub
      rw [← Finset.sum_fiberwise_of_maps_to hmapsS]
      refine Finset.sum_le_sum fun S hS => ?_
      have hS_P : S ∈ P.powerset :=
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hS).trans (Finset.filter_subset _ P))
      have hfiber_eq :
          ∑ i ∈ Ij.filter (fun i => Sof i = S),
              w i * ((2 : ℝ) ^ (Sof i).card * ∏ p ∈ Sof i, Real.exp (σ j * a p)) =
            (∑ i ∈ Ij.filter (fun i => Sof i = S), w i) *
              ((2 : ℝ) ^ S.card * ∏ p ∈ S, Real.exp (σ j * a p)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hfiber_eq]
      have hweight : ∑ i ∈ Ij.filter (fun i => Sof i = S), w i ≤ A * ∏ p ∈ S, ν p := by
        by_cases hne : (Ij.filter (fun i => Sof i = S)).Nonempty
        · obtain ⟨i₀, hi₀⟩ := hne
          have hi₀_Ij : i₀ ∈ Ij := (Finset.mem_filter.mp hi₀).1
          have hi₀_I1 : i₀ ∈ I₁ := (Finset.mem_filter.mp hi₀_Ij).1
          have hSof₀ : Sof i₀ = S := (Finset.mem_filter.mp hi₀).2
          have hS_sum : ∑ p ∈ S, a p ≤ γ + D 0 := hSof₀ ▸ (hspec i₀ hi₀_I1).2.2.2.1
          have hsub : Ij.filter (fun i => Sof i = S) ⊆ I.filter (fun i => S ⊆ F i) := by
            intro i hi
            have hi_Ij : i ∈ Ij := (Finset.mem_filter.mp hi).1
            have hi_I1 : i ∈ I₁ := (Finset.mem_filter.mp hi_Ij).1
            have hi_I : i ∈ I := (Finset.mem_filter.mp hi_I1).1
            have hSofi : Sof i = S := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨hi_I, hSofi ▸ (hspec i hi_I1).2.1⟩
          refine le_trans ?_ (hcov S hS_P hS_sum)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
            (hI i (Finset.mem_filter.mp hi).1).2.1
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.sum_empty]
          refine mul_nonneg hA (Finset.prod_nonneg fun p hp => ?_)
          exact (hP p (Finset.mem_powerset.mp hS_P hp)).2.2
      have hfac_nonneg : 0 ≤ (2 : ℝ) ^ S.card * ∏ p ∈ S, Real.exp (σ j * a p) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun p _ => (Real.exp_pos _).le)
      have hprod_eq :
          A * ∏ p ∈ S, (2 * ν p * Real.exp (σ j * a p)) =
            (A * ∏ p ∈ S, ν p) * ((2 : ℝ) ^ S.card * ∏ p ∈ S, Real.exp (σ j * a p)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
        ring
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_right hweight hfac_nonneg
    calc
      ∑ i ∈ Ij, w i * (2 : ℝ) ^ (F i).card
          ≤ Real.exp (Real.log 2 / D j - γ * σ j) *
              (A * ∏ p ∈ Pj, (1 + 2 * ν p * Real.exp (σ j * a p))) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le)
      _ = A * (Real.exp (Real.log 2 / D j - γ * σ j) *
            ∏ p ∈ Pj, (1 + 2 * ν p * Real.exp (σ j * a p))) := by
        ring
  rw [hsplit_I, mul_add]
  exact add_le_add hpart0 hpart1
