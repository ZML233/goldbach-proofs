import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

open scoped Classical

def prodWeight (U : Finset ℕ) (p : ℕ → ℝ) (Q : Finset ℕ) : ℝ :=
  (∏ q ∈ Q, p q) * (∏ q ∈ U \ Q, (1 - p q))

lemma prodWeight_nonneg {U : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ q ∈ U, 0 ≤ p q ∧ p q ≤ 1) {Q : Finset ℕ} (hQ : Q ⊆ U) :
    0 ≤ prodWeight U p Q := by
  unfold prodWeight
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro q hq
    exact (hp q (hQ hq)).1
  · apply Finset.prod_nonneg
    intro q hq
    exact sub_nonneg.mpr (hp q (Finset.mem_sdiff.mp hq).1).2

private lemma sum_powerset_prod_mul_prod (U : Finset ℕ) (f g : ℕ → ℝ) :
    ∑ Q ∈ U.powerset, (∏ q ∈ Q, f q) * (∏ q ∈ U \ Q, g q) = ∏ q ∈ U, (f q + g q) := by
  rw [Finset.prod_add]

lemma sum_prodWeight_eq_one (U : Finset ℕ) (p : ℕ → ℝ) :
    ∑ Q ∈ U.powerset, prodWeight U p Q = 1 := by
  unfold prodWeight
  rw [sum_powerset_prod_mul_prod]
  apply Finset.prod_eq_one
  intro q _
  ring

lemma prodWeight_eq_zero_of_exists_zero {U Q : Finset ℕ} {p : ℕ → ℝ}
    (hQ : Q ⊆ U) {q : ℕ} (hqQ : q ∈ Q) (hp0 : p q = 0) :
    prodWeight U p Q = 0 := by
  have _ := hQ
  unfold prodWeight
  rw [Finset.prod_eq_zero hqQ hp0, zero_mul]

private lemma hoeffding_bernoulli_mgf_open {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p) ≤ Real.exp (lam ^ 2 / 8) := by
  let u : ℝ → ℝ := fun t => 1 - p + p * Real.exp t
  let ψ : ℝ → ℝ := fun t => Real.log (u t) - p * t
  let g : ℝ → ℝ := fun t => t ^ 2 / 8 - ψ t
  let g' : ℝ → ℝ := fun t => t / 4 - ((p * Real.exp t) / u t - p)
  let g'' : ℝ → ℝ := fun t => 1 / 4 - (p * Real.exp t) * (1 - p) / (u t) ^ 2
  have hu_pos : ∀ t : ℝ, 0 < u t := by
    intro t
    have hpe : 0 < p * Real.exp t := mul_pos hp0 (Real.exp_pos t)
    dsimp only [u]
    linarith only [hp1, hpe]
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (p * Real.exp t) t := by
    intro t
    simpa [u] using ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ((p * Real.exp t) / u t - p) t := by
    intro t
    have h1 : HasDerivAt (fun x => Real.log (u x)) ((p * Real.exp t) / u t) t :=
      (hu_deriv t).log (hu_pos t).ne'
    have h2 : HasDerivAt (fun x => p * x) p t := by
      simpa using (hasDerivAt_id t).const_mul p
    exact h1.sub h2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (t / 4) t := by
      have hsq := (hasDerivAt_pow 2 t).div_const 8
      convert hsq using 1
      ring
    exact h1.sub (hψ_deriv t)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const 4
    have hnum : HasDerivAt (fun x : ℝ => p * Real.exp x) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hdiv := hnum.div (hu_deriv t) (hu_pos t).ne'
    have h2 := hdiv.sub_const p
    have hsub := h1.sub h2
    convert hsub using 1
    dsimp only [g'', u]
    ring
  have hg''_nonneg : ∀ t : ℝ, 0 ≤ g'' t := by
    intro t
    dsimp only [g'']
    rw [sub_nonneg]
    have hsq_pos : 0 < (u t) ^ 2 := sq_pos_of_pos (hu_pos t)
    rw [div_le_iff₀ hsq_pos]
    have hsq : 0 ≤ ((1 - p) - p * Real.exp t) ^ 2 := sq_nonneg _
    dsimp only [u]
    nlinarith only [hsq]
  have hg'_diff : Differentiable ℝ g' := fun t => (hg'_deriv t).differentiableAt
  have hg_diff : Differentiable ℝ g := fun t => (hg_deriv t).differentiableAt
  have hg'_mono : Monotone g' := by
    apply monotone_of_deriv_nonneg hg'_diff
    intro t
    rw [(hg'_deriv t).deriv]
    exact hg''_nonneg t
  have hg'_zero : g' 0 = 0 := by
    dsimp only [g', u]
    rw [Real.exp_zero]
    have h1 : 1 - p + p * 1 = 1 := by ring
    rw [h1]
    ring
  have hg_zero : g 0 = 0 := by
    dsimp only [g, ψ, u]
    rw [Real.exp_zero]
    have h1 : 1 - p + p * 1 = 1 := by ring
    rw [h1, Real.log_one]
    ring
  have hg_nonneg : 0 ≤ g lam := by
    rcases le_total 0 lam with hlam | hlam
    · have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_diff.continuous.continuousOn
          hg_diff.differentiableOn
        intro x hx
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hg_deriv x).deriv]
        have hx' := hg'_mono hx0
        linarith only [hx', hg'_zero]
      have hge := hmono (le_refl (0 : ℝ)) hlam hlam
      linarith only [hge, hg_zero]
    · have hanti : AntitoneOn g (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hg_diff.continuous.continuousOn
          hg_diff.differentiableOn
        intro x hx
        have hx0 : x ≤ 0 := interior_subset hx
        rw [(hg_deriv x).deriv]
        have hx' := hg'_mono hx0
        linarith only [hx', hg'_zero]
      have hge := hanti hlam (le_refl (0 : ℝ)) hlam
      linarith only [hge, hg_zero]
  have hψ_le : ψ lam ≤ lam ^ 2 / 8 := by
    dsimp only [g] at hg_nonneg
    linarith only [hg_nonneg]
  have hexp_eq :
      p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p) = Real.exp (ψ lam) := by
    dsimp only [ψ, u]
    rw [Real.exp_sub, Real.exp_log (hu_pos lam)]
    have h1 : Real.exp (lam * (1 - p)) = Real.exp lam / Real.exp (p * lam) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have h2 : Real.exp (-lam * p) = 1 / Real.exp (p * lam) := by
      rw [← Real.exp_zero, ← Real.exp_sub]
      congr 1
      ring
    rw [h1, h2]
    ring
  rw [hexp_eq]
  exact Real.exp_le_exp.mpr hψ_le

lemma hoeffding_bernoulli_mgf {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p) ≤ Real.exp (lam ^ 2 / 8) := by
  have hsq : 0 ≤ lam ^ 2 / 8 := by positivity
  rcases hp0.eq_or_lt with rfl | hp0'
  · simp only [zero_mul, sub_zero, mul_zero, Real.exp_zero, one_mul, zero_add]
    exact Real.one_le_exp hsq
  · rcases hp1.eq_or_lt with rfl | hp1'
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul, add_zero]
      exact Real.one_le_exp hsq
    · exact hoeffding_bernoulli_mgf_open hp0' hp1'

private lemma prod_le_prod_of_nonneg {s : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hgs : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hga hgs hfs (le_trans hfa hga)

private lemma centered_sum_split {U A Q : Finset ℕ} (hAU : A ⊆ U)
    (p : ℕ → ℝ) (lam : ℝ) :
    lam * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q) =
      (∑ q ∈ Q, if q ∈ A then lam * (1 - p q) else 0) +
      (∑ q ∈ U \ Q, if q ∈ A then -lam * p q else 0) := by
  have hdisj : Disjoint (Q ∩ A) ((U \ Q) ∩ A) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
  have hunion : (Q ∩ A) ∪ ((U \ Q) ∩ A) = A := by
    ext q
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, hqA⟩ | ⟨_, hqA⟩) <;> exact hqA
    · intro hqA
      by_cases hqQ : q ∈ Q
      · exact Or.inl ⟨hqQ, hqA⟩
      · exact Or.inr ⟨⟨hAU hqA, hqQ⟩, hqA⟩
  have hsum1 :
      (∑ q ∈ Q, if q ∈ A then lam * (1 - p q) else 0) =
        ∑ q ∈ Q ∩ A, lam * (1 - p q) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have hsum2 :
      (∑ q ∈ U \ Q, if q ∈ A then -lam * p q else 0) =
        ∑ q ∈ (U \ Q) ∩ A, (-lam * p q) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  rw [hsum1, hsum2]
  have hA_split : ∑ q ∈ A, p q = (∑ q ∈ Q ∩ A, p q) + (∑ q ∈ (U \ Q) ∩ A, p q) := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
  have h1 :
      ∑ q ∈ Q ∩ A, lam * (1 - p q) =
        lam * ((Q ∩ A).card : ℝ) - lam * ∑ q ∈ Q ∩ A, p q := by
    have hcard : lam * ((Q ∩ A).card : ℝ) = ∑ _q ∈ Q ∩ A, lam := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcard, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have h2 : ∑ q ∈ (U \ Q) ∩ A, (-lam * p q) = -(lam * ∑ q ∈ (U \ Q) ∩ A, p q) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [h1, h2, hA_split]
  ring

lemma sum_prodWeight_exp_centered_le {U A : Finset ℕ} (hAU : A ⊆ U) {p : ℕ → ℝ}
    (hp : ∀ q ∈ U, 0 ≤ p q ∧ p q ≤ 1) (lam : ℝ) :
    ∑ Q ∈ U.powerset,
        prodWeight U p Q * Real.exp (lam * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q)) ≤
      Real.exp (lam ^ 2 * (A.card : ℝ) / 8) := by
  let f : ℕ → ℝ := fun q => p q * Real.exp (if q ∈ A then lam * (1 - p q) else 0)
  let g : ℕ → ℝ := fun q => (1 - p q) * Real.exp (if q ∈ A then -lam * p q else 0)
  have hterm :
      ∑ Q ∈ U.powerset,
          prodWeight U p Q * Real.exp (lam * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q)) =
        ∑ Q ∈ U.powerset, (∏ q ∈ Q, f q) * (∏ q ∈ U \ Q, g q) := by
    apply Finset.sum_congr rfl
    intro Q _
    rw [centered_sum_split hAU p lam, Real.exp_add, Real.exp_sum, Real.exp_sum]
    unfold prodWeight
    dsimp only [f, g]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [hterm, sum_powerset_prod_mul_prod]
  have hsplit :
      ∏ q ∈ U, (f q + g q) = ∏ q ∈ A, (f q + g q) := by
    symm
    apply Finset.prod_subset hAU
    intro q _ hqA
    dsimp only [f, g]
    simp only [hqA, ↓reduceIte, Real.exp_zero]
    ring
  rw [hsplit]
  have hprod_le : ∏ q ∈ A, (f q + g q) ≤ ∏ _q ∈ A, Real.exp (lam ^ 2 / 8) := by
    apply prod_le_prod_of_nonneg
    · intro q hqA
      dsimp only [f, g]
      have hqU := hAU hqA
      have h1 : 0 ≤ p q * Real.exp (if q ∈ A then lam * (1 - p q) else 0) :=
        mul_nonneg (hp q hqU).1 (Real.exp_pos _).le
      have h2 : 0 ≤ (1 - p q) * Real.exp (if q ∈ A then -lam * p q else 0) :=
        mul_nonneg (sub_nonneg.mpr (hp q hqU).2) (Real.exp_pos _).le
      linarith only [h1, h2]
    · intro q hqA
      dsimp only [f, g]
      simp only [hqA, ↓reduceIte]
      exact hoeffding_bernoulli_mgf (hp q (hAU hqA)).1 (hp q (hAU hqA)).2
  calc
    ∏ q ∈ A, (f q + g q) ≤ ∏ _q ∈ A, Real.exp (lam ^ 2 / 8) := hprod_le
    _ = Real.exp (∑ _q ∈ A, (lam ^ 2 / 8)) := (Real.exp_sum A _).symm
    _ = Real.exp (lam ^ 2 * (A.card : ℝ) / 8) := by
      congr 1
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

private lemma hoeffding_one_sided {U A : Finset ℕ} (hAU : A ⊆ U) {p : ℕ → ℝ}
    (hp : ∀ q ∈ U, 0 ≤ p q ∧ p q ≤ 1) {t : ℝ} (ht : 0 < t)
    {N : ℝ} (hN : 0 < N) (hAN : (A.card : ℝ) ≤ N) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    ∑ Q ∈ U.powerset with t ≤ sgn * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q), prodWeight U p Q ≤
      Real.exp (-2 * t ^ 2 / N) := by
  let lam : ℝ := 4 * t / N
  have hlam : 0 < lam := by positivity
  have hmul :
      (∑ Q ∈ U.powerset with t ≤ sgn * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q), prodWeight U p Q) *
          Real.exp (lam * t) ≤
        Real.exp (lam ^ 2 * N / 8) := by
    rw [Finset.sum_mul]
    calc
      ∑ Q ∈ U.powerset with t ≤ sgn * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q),
            prodWeight U p Q * Real.exp (lam * t)
          ≤ ∑ Q ∈ U.powerset with t ≤ sgn * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q),
              prodWeight U p Q *
                Real.exp ((lam * sgn) * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q)) := by
            apply Finset.sum_le_sum
            intro Q hQ
            have hmem := Finset.mem_filter.mp hQ
            have hw : 0 ≤ prodWeight U p Q :=
              prodWeight_nonneg hp (Finset.mem_powerset.mp hmem.1)
            apply mul_le_mul_of_nonneg_left _ hw
            apply Real.exp_le_exp.mpr
            have hle := mul_le_mul_of_nonneg_left hmem.2 hlam.le
            linarith only [hle]
      _ ≤ ∑ Q ∈ U.powerset,
            prodWeight U p Q *
              Real.exp ((lam * sgn) * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro Q hQ _
            exact mul_nonneg (prodWeight_nonneg hp (Finset.mem_powerset.mp hQ))
              (Real.exp_pos _).le
      _ ≤ Real.exp ((lam * sgn) ^ 2 * (A.card : ℝ) / 8) :=
            sum_prodWeight_exp_centered_le hAU hp (lam * sgn)
      _ ≤ Real.exp (lam ^ 2 * N / 8) := by
            apply Real.exp_le_exp.mpr
            have hls : (lam * sgn) ^ 2 = lam ^ 2 := by
              rw [mul_pow, hsgn, mul_one]
            rw [hls]
            have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
            nlinarith only [hAN, hlam2]
  have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
  have hdiv :
      ∑ Q ∈ U.powerset with t ≤ sgn * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q), prodWeight U p Q ≤
        Real.exp (lam ^ 2 * N / 8) / Real.exp (lam * t) :=
    (le_div_iff₀ hexp_pos).mpr hmul
  calc
    ∑ Q ∈ U.powerset with t ≤ sgn * (((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q), prodWeight U p Q
        ≤ Real.exp (lam ^ 2 * N / 8) / Real.exp (lam * t) := hdiv
    _ = Real.exp (lam ^ 2 * N / 8 - lam * t) := (Real.exp_sub _ _).symm
    _ = Real.exp (-2 * t ^ 2 / N) := by
      congr 1
      dsimp only [lam]
      have hN0 : N ≠ 0 := hN.ne'
      field_simp [hN0]
      ring

theorem hoeffding_two_sided {U A : Finset ℕ} (hAU : A ⊆ U) {p : ℕ → ℝ}
    (hp : ∀ q ∈ U, 0 ≤ p q ∧ p q ≤ 1) {t : ℝ} (ht : 0 < t)
    {N : ℝ} (hN : 0 < N) (hAN : (A.card : ℝ) ≤ N) :
    ∑ Q ∈ U.powerset with t ≤ |((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q|, prodWeight U p Q ≤
      2 * Real.exp (-2 * t ^ 2 / N) := by
  let D : Finset ℕ → ℝ := fun Q => ((Q ∩ A).card : ℝ) - ∑ q ∈ A, p q
  let sPos := U.powerset.filter fun Q => t ≤ 1 * D Q
  let sNeg := U.powerset.filter fun Q => t ≤ (-1) * D Q
  let sAbs := U.powerset.filter fun Q => t ≤ |D Q|
  have hsub : sAbs ⊆ sPos ∪ sNeg := by
    intro Q hQ
    have hmem := Finset.mem_filter.mp hQ
    rw [Finset.mem_union]
    rcases le_abs.mp hmem.2 with h1 | h2
    · left
      exact Finset.mem_filter.mpr ⟨hmem.1, by linarith only [h1]⟩
    · right
      exact Finset.mem_filter.mpr ⟨hmem.1, by linarith only [h2]⟩
  have hle_union :
      ∑ Q ∈ sAbs, prodWeight U p Q ≤ ∑ Q ∈ sPos ∪ sNeg, prodWeight U p Q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro Q hQ _
    have hQU : Q ∈ U.powerset := by
      rcases Finset.mem_union.mp hQ with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    exact prodWeight_nonneg hp (Finset.mem_powerset.mp hQU)
  have hunion_le :
      ∑ Q ∈ sPos ∪ sNeg, prodWeight U p Q ≤
        (∑ Q ∈ sPos, prodWeight U p Q) + (∑ Q ∈ sNeg, prodWeight U p Q) := by
    have hEq := Finset.sum_union_inter (s₁ := sPos) (s₂ := sNeg) (f := prodWeight U p)
    have hinter_nonneg : 0 ≤ ∑ Q ∈ sPos ∩ sNeg, prodWeight U p Q := by
      apply Finset.sum_nonneg
      intro Q hQ
      have hQU := (Finset.mem_filter.mp (Finset.mem_inter.mp hQ).1).1
      exact prodWeight_nonneg hp (Finset.mem_powerset.mp hQU)
    linarith only [hEq, hinter_nonneg]
  have hpos : ∑ Q ∈ sPos, prodWeight U p Q ≤ Real.exp (-2 * t ^ 2 / N) :=
    hoeffding_one_sided hAU hp ht hN hAN 1 (by norm_num)
  have hneg : ∑ Q ∈ sNeg, prodWeight U p Q ≤ Real.exp (-2 * t ^ 2 / N) :=
    hoeffding_one_sided hAU hp ht hN hAN (-1) (by norm_num)
  change ∑ Q ∈ sAbs, prodWeight U p Q ≤ 2 * Real.exp (-2 * t ^ 2 / N)
  linarith only [hle_union, hunion_le, hpos, hneg]

theorem exists_good_of_sum_bad_lt_one {U : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ q ∈ U, 0 ≤ p q ∧ p q ≤ 1) {ι : Type*} (I : Finset ι)
    (bad : ι → Finset ℕ → Prop)
    (hsum : (∑ i ∈ I, ∑ Q ∈ U.powerset with bad i Q, prodWeight U p Q) < 1) :
    ∃ Q ∈ U.powerset, (∀ q ∈ Q, p q ≠ 0) ∧ ∀ i ∈ I, ¬ bad i Q := by
  have hunion_bound :
      (∑ Q ∈ U.powerset with ∃ i ∈ I, bad i Q, prodWeight U p Q) ≤
        ∑ i ∈ I, ∑ Q ∈ U.powerset with bad i Q, prodWeight U p Q := by
    rw [Finset.sum_filter]
    have hrhs :
        (∑ i ∈ I, ∑ Q ∈ U.powerset with bad i Q, prodWeight U p Q) =
          ∑ Q ∈ U.powerset, ∑ i ∈ I, if bad i Q then prodWeight U p Q else 0 := by
      trans ∑ i ∈ I, ∑ Q ∈ U.powerset, if bad i Q then prodWeight U p Q else 0
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_filter]
      · exact Finset.sum_comm
    rw [hrhs]
    apply Finset.sum_le_sum
    intro Q hQ
    have hw : 0 ≤ prodWeight U p Q := prodWeight_nonneg hp (Finset.mem_powerset.mp hQ)
    by_cases hbad : ∃ i ∈ I, bad i Q
    · simp only [hbad, ↓reduceIte]
      rcases hbad with ⟨i₀, hi₀, hbi₀⟩
      have hsingle :=
        Finset.single_le_sum
          (f := fun i => if bad i Q then prodWeight U p Q else 0)
          (fun i _ => by split_ifs <;> linarith only [hw]) hi₀
      simpa only [hbi₀, ↓reduceIte] using hsingle
    · simp only [hbad, ↓reduceIte]
      apply Finset.sum_nonneg
      intro i _
      split_ifs <;> linarith only [hw]
  have hpart :
      (∑ Q ∈ U.powerset with ∃ i ∈ I, bad i Q, prodWeight U p Q) +
        (∑ Q ∈ U.powerset with ¬ ∃ i ∈ I, bad i Q, prodWeight U p Q) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_prodWeight_eq_one]
  have hgood_pos :
      0 < ∑ Q ∈ U.powerset with ¬ ∃ i ∈ I, bad i Q, prodWeight U p Q := by
    linarith only [hunion_bound, hsum, hpart]
  have hex :
      ∃ Q ∈ U.powerset.filter (fun Q => ¬ ∃ i ∈ I, bad i Q), 0 < prodWeight U p Q := by
    by_contra hno
    have hle0 :
        ∑ Q ∈ U.powerset with ¬ ∃ i ∈ I, bad i Q, prodWeight U p Q ≤ 0 := by
      apply Finset.sum_nonpos
      intro Q hQ
      by_contra hpos
      exact hno ⟨Q, hQ, lt_of_not_ge hpos⟩
    linarith only [hgood_pos, hle0]
  rcases hex with ⟨Q, hQmem, hQpos⟩
  have hQfilt := Finset.mem_filter.mp hQmem
  refine ⟨Q, hQfilt.1, ?_, ?_⟩
  · intro q hqQ hp0
    have hzero := prodWeight_eq_zero_of_exists_zero (Finset.mem_powerset.mp hQfilt.1) hqQ hp0
    linarith only [hQpos, hzero]
  · intro i hi hbi
    exact hQfilt.2 ⟨i, hi, hbi⟩

end Fb09
