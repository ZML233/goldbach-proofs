import Conjectures.Erdos.P114.M0430
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Conjectures.Erdos.P114.M0299
import Conjectures.Erdos.P114.M0117
import Mathlib.Analysis.Polynomial.CauchyBound
import Conjectures.Erdos.P114.M0318
import Conjectures.Erdos.P114.M0428
import Mathlib.Algebra.Polynomial.EraseLead
import Conjectures.Erdos.P114.M0455
import Conjectures.Erdos.P114.M0454
import Conjectures.Erdos.P114.M0137
section
noncomputable section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem exists_positive_sine_product (N M a b : ℝ) (hN : 2 < N)
    (hM : 0 < M) (hMN : M < N) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ θ ∈ Ioo 0 Real.pi,
      0 < Real.sin (N * θ) * (a * Real.sin (M * θ) + b * Real.cos (M * θ)) := by
  by_contra hnot
  have hneg : ∀ θ ∈ Ioo 0 Real.pi,
      Real.sin (N * θ) * (a * Real.sin (M * θ) + b * Real.cos (M * θ)) ≤ 0 := by
    intro θ hθ
    exact le_of_not_gt (fun h => hnot ⟨θ, hθ, h⟩)
  let g := fun θ : ℝ => a * Real.sin (M * θ) + b * Real.cos (M * θ)
  let f := fun θ : ℝ => Real.sin (N * θ) * g θ
  have hNpos : 0 < N := by linarith
  have hd (θ : ℝ) : HasDerivAt f
      (Real.cos (N * θ) * N * g θ + Real.sin (N * θ) *
        (a * (Real.cos (M * θ) * M) + b * (-Real.sin (M * θ) * M))) θ := by
    simpa only [f, g, mul_one, id_eq, Pi.mul_apply, Pi.add_apply] using!
      (((hasDerivAt_id θ).const_mul N).sin).mul
      ((((hasDerivAt_id θ).const_mul M).sin.const_mul a).add
        (((hasDerivAt_id θ).const_mul M).cos.const_mul b))
  have hz (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi)
      (hs : Real.sin (N * θ) = 0) (hc : Real.cos (N * θ) ≠ 0) : g θ = 0 := by
    have hfzero : f θ = 0 := by simp only [f, hs, zero_mul]
    have hmax : IsLocalMax f θ := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      rw [hfzero]
      exact hneg t ht
    have H := hmax.deriv_eq_zero
    rw [(hd θ).deriv, hs, zero_mul, add_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hc hNpos.ne')
  have hx1 : Real.pi / N ∈ Ioo 0 Real.pi := by
    constructor
    · positivity
    · apply (div_lt_iff₀ hNpos).mpr
      nlinarith [Real.pi_pos]
  have hx2 : 2 * Real.pi / N ∈ Ioo 0 Real.pi := by
    constructor
    · positivity
    · apply (div_lt_iff₀ hNpos).mpr
      nlinarith [Real.pi_pos]
  have hN1 : N * (Real.pi / N) = Real.pi := by field_simp
  have hN2 : N * (2 * Real.pi / N) = 2 * Real.pi := by field_simp
  have h1 := hz (Real.pi / N) hx1 (by rw [hN1, Real.sin_pi])
    (by rw [hN1, Real.cos_pi]; norm_num)
  have h2 := hz (2 * Real.pi / N) hx2 (by rw [hN2, Real.sin_two_pi])
    (by rw [hN2, Real.cos_two_pi]; norm_num)
  let δ := M * (Real.pi / N)
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδπ : δ < Real.pi := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hNpos).mpr
    nlinarith [Real.pi_pos]
  have hspos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  change a * Real.sin δ + b * Real.cos δ = 0 at h1
  change a * Real.sin (M * (2 * Real.pi / N)) + b * Real.cos (M * (2 * Real.pi / N)) = 0 at h2
  rw [show M * (2 * Real.pi / N) = 2 * δ by dsimp only [δ]; ring,
    Real.sin_two_mul, Real.cos_two_mul] at h2
  have hb : b = 0 := by linear_combination 2 * Real.cos δ * h1 - h2
  have ha : a = 0 := by rw [hb, zero_mul, add_zero] at h1; exact (mul_eq_zero.mp h1).resolve_right hspos.ne'
  exact hab.elim (fun h => h ha) (fun h => h hb)
theorem exists_same_sign_slice_direction (n m : ℕ) (hn : 3 ≤ n) (hm : 0 < m)
    (hmn : m < n) (a : ℂ) (ha : a ≠ 0) :
    ∃ θ ∈ Ioo 0 Real.pi,
      0 < (Complex.exp ((θ : ℂ) * Complex.I) ^ n).im *
        (a * Complex.exp ((θ : ℂ) * Complex.I) ^ m).im := by
  have hab : a.re ≠ 0 ∨ a.im ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (Complex.ext h.1 h.2)
  obtain ⟨θ, hθ, hpos⟩ := exists_positive_sine_product n m a.re a.im
    (by exact_mod_cast hn) (by exact_mod_cast hm) (by exact_mod_cast hmn) hab
  refine ⟨θ, hθ, ?_⟩
  have he (k : ℕ) : Complex.exp ((θ : ℂ) * Complex.I) ^ k =
      Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simpa only [he, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] using hpos
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
theorem binomial_real_root_negative (a b : ℝ) (j : ℕ) (hab : 0 < a * b)
    (x : ℝ) (hx : (C a * X ^ j + C b).eval x = 0) : x < 0 := by
  have hdiv : 0 < b / a := by
    rcases mul_pos_iff.mp hab with h | h
    · exact div_pos h.2 h.1
    · exact div_pos_of_neg_of_neg h.2 h.1
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp hab.ne').1
  have hxpow : x ^ j = -b / a := by
    apply (eq_div_iff ha).mpr
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
    nlinarith [hx]
  by_contra hn
  have hpow := pow_nonneg (le_of_not_gt hn) j
  rw [hxpow, neg_div] at hpow
  linarith
theorem binomial_real_roots_card_le_one (a b : ℝ) (j : ℕ) (hj : 0 < j)
    (hab : 0 < a * b) : (C a * X ^ j + C b).roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
  have hy0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)
  have hxneg := binomial_real_root_negative a b j hab x hx0
  have hyneg := binomial_real_root_negative a b j hab y hy0
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp hab.ne').1
  have he : x ^ j = y ^ j := by
    apply mul_left_cancel₀ ha
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx0 hy0
    linarith
  have habs : |x| = |y| := (pow_left_inj₀ (abs_nonneg x) (abs_nonneg y) hj.ne').mp (by
    rw [← abs_pow, ← abs_pow, he])
  rw [abs_of_neg hxneg, abs_of_neg hyneg] at habs
  linarith
theorem binomial_real_roots_simple (a b : ℝ) (j : ℕ) (hj : 0 < j)
    (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ)
    (hx : (C a * X ^ j + C b).eval x = 0) :
    (C a * X ^ j + C b).derivative.eval x ≠ 0 := by
  have hxne : x ≠ 0 := by
    intro he
    simp only [he, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      zero_pow hj.ne', mul_zero, zero_add] at hx
    exact hb hx
  simp only [derivative_add, derivative_C_mul, derivative_X_pow, derivative_C, add_zero, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero ha (mul_ne_zero (Nat.cast_ne_zero.mpr hj.ne') (pow_ne_zero _ hxne))
end EHP
end
end
section
noncomputable section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem real_root_bound_of_coefficient_bounds (p : ℝ[X]) (d : ℕ)
    (hd : p.natDegree ≤ d) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (htop : c ≤ |p.coeff d|) (hcoeff : ∀ j < d, |p.coeff j| ≤ C)
    (x : ℝ) (hx : p.eval x = 0) : |x| ≤ C / c + 1 := by
  have ht : p.coeff d ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc htop)
  have he : p.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hd ht
  have hp : p ≠ 0 := by intro hz; exact ht (by simp [hz])
  have hs : (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) ≤
      (⟨C, hC⟩ : ℝ≥0) := by
    apply Finset.sup_le
    intro j hj
    exact hcoeff j (by simpa [he] using hj)
  have hl : c ≤ ‖p.leadingCoeff‖ := by simpa [leadingCoeff, he, Real.norm_eq_abs] using htop
  have hb : (p.cauchyBound : ℝ) ≤ C / c + 1 := by
    simp only [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
      coe_nnNorm]
    gcongr
    · exact_mod_cast hs
  exact (show |x| < (p.cauchyBound : ℝ) from
    Polynomial.IsRoot.norm_lt_cauchyBound hp hx).le.trans hb
theorem eventually_real_root_count_le_nhds {E : Type*} [TopologicalSpace E]
    (x₀ : E) [(𝓝 x₀).IsCountablyGenerated] (P : E → ℝ[X]) (d : ℕ)
    (hd : ∀ x, (P x).natDegree ≤ d)
    (hc : ∀ j, ContinuousAt (fun x => (P x).coeff j) x₀)
    (htop : (P x₀).coeff d ≠ 0)
    (hsimple : ∀ y, (P x₀).eval y = 0 → (P x₀).derivative.eval y ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, (P x).roots.toFinset.card ≤ (P x₀).roots.toFinset.card := by
  classical
  let C : ℝ := (∑ j ∈ Finset.range (d + 1), |(P x₀).coeff j|) + 1
  let c : ℝ := |(P x₀).coeff d| / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcpos : 0 < c := half_pos (abs_pos.mpr htop)
  have htopbound : ∀ᶠ x in 𝓝 x₀, c ≤ |(P x).coeff d| := by
    have h := (hc d).abs.eventually (lt_mem_nhds (show c < |(P x₀).coeff d| by
      dsimp [c]; exact half_lt_self (abs_pos.mpr htop)))
    exact h.mono (fun x hx => hx.le)
  have hcoefficient : ∀ᶠ x in 𝓝 x₀, ∀ j < d, |(P x).coeff j| ≤ C := by
    have hsingle (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :
        ∀ᶠ x in 𝓝 x₀, |(P x).coeff j| ≤ C := by
      have hsum : |(P x₀).coeff j| ≤ ∑ i ∈ Finset.range (d + 1), |(P x₀).coeff i| :=
        Finset.single_le_sum (f := fun i => |(P x₀).coeff i|) (fun i _ => abs_nonneg _) hj
      have hless : |(P x₀).coeff j| < C := by dsimp [C]; linarith
      exact ((hc j).abs.eventually (gt_mem_nhds hless)).mono (fun x hx => hx.le)
    have hall := (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (d + 1)))).mpr hsingle
    filter_upwards [hall] with x hx j hj
    exact hx j (by simp; omega)
  by_contra hnot
  have hfreq : ∃ᶠ x in 𝓝 x₀, ¬ (P x).roots.toFinset.card ≤ (P x₀).roots.toFinset.card :=
    Filter.not_eventually.mp hnot
  have hgoodbad := hfreq.and_eventually (htopbound.and hcoefficient)
  obtain ⟨s, hs, hsb⟩ := exists_seq_forall_of_frequently hgoodbad
  have hzero : P x₀ ≠ 0 := by intro hz; exact htop (by simp [hz])
  have he := eventually_real_root_count_le (fun k => P (s k)) (P x₀) d
    (fun k => hd _) (hd _) hzero (fun j => (hc j).tendsto.comp hs)
    (C / c + 1) (by positivity)
    (fun k y hy => real_root_bound_of_coefficient_bounds (P (s k)) d (hd _) C c hC
      hcpos (hsb k).2.1 (hsb k).2.2 y hy) hsimple
  obtain ⟨k, hk⟩ := he.exists
  exact (hsb k).1 hk
end EHP
end
end
section
noncomputable section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem realSlice_derivative_binomial (p : ℂ[X]) (hp : p.Monic) (m : ℕ)
    (hmn : m < p.natDegree)
    (hgap : ∀ j, m < j → j < p.natDegree → p.coeff j = 0) (u : ℂ) :
    derivative^[m] (realSlice p u 0) =
      C ((p.natDegree.descFactorial m : ℝ) * (u ^ p.natDegree).im) * X ^ (p.natDegree - m) +
      C ((m.factorial : ℝ) * (p.coeff m * u ^ m).im) := by
  ext j
  rw [coeff_iterate_derivative, realSlice_zero_coeff]
  simp only [nsmul_eq_mul, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  by_cases hj : j = 0
  · subst j
    simp [Nat.descFactorial_self, show 0 ≠ p.natDegree - m by omega]
  by_cases ht : j = p.natDegree - m
  · subst j
    simp [Nat.sub_add_cancel hmn.le, hp.coeff_natDegree,
      show p.natDegree - m ≠ 0 by omega]
  · have hz : p.coeff (j + m) = 0 := by
      by_cases hlt : j + m < p.natDegree
      · exact hgap (j + m) (by omega) hlt
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hj, ht, hz]
theorem exists_open_missing_intersections_of_coefficient (p : ℂ[X]) (hp : p.Monic)
    (m : ℕ) (hm : 0 < m) (hmn : m + 2 ≤ p.natDegree) (ha : p.coeff m ≠ 0)
    (hgap : ∀ j, m < j → j < p.natDegree → p.coeff j = 0) :
    ∃ θ ∈ Ioo 0 Real.pi, ∀ᶠ t : ℝ × ℝ in 𝓝 (θ, 0),
      realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2 ≠ 0 ∧
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).roots.toFinset.card
        ≤ p.natDegree - 1 := by
  obtain ⟨θ, hθ, hphase⟩ := exists_same_sign_slice_direction p.natDegree m
    (by omega) hm (by omega) (p.coeff m) ha
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let a : ℝ := (p.natDegree.descFactorial m : ℝ) * (u ^ p.natDegree).im
  let b : ℝ := (m.factorial : ℝ) * (p.coeff m * u ^ m).im
  let S : ℝ × ℝ → ℝ[X] := fun t =>
    realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2
  let P : ℝ × ℝ → ℝ[X] := fun t => derivative^[m] (S t)
  have hfac : 0 < (p.natDegree.descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : m ≤ p.natDegree)
  have hmfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hab : 0 < a * b := by
    have H := mul_pos (mul_pos hfac hmfac) hphase
    dsimp only [a, b, u]
    nlinarith [H]
  have hane : a ≠ 0 := (mul_ne_zero_iff.mp hab.ne').1
  have hbne : b ≠ 0 := (mul_ne_zero_iff.mp hab.ne').2
  have he : P (θ, 0) = C a * X ^ (p.natDegree - m) + C b :=
    realSlice_derivative_binomial p hp m (by omega) hgap u
  have hd (t : ℝ × ℝ) : (P t).natDegree ≤ p.natDegree - m :=
    (natDegree_iterate_derivative (S t) m).trans
      (Nat.sub_le_sub_right (realSlice_natDegree_le p _ _) m)
  have htop : (P (θ, 0)).coeff (p.natDegree - m) ≠ 0 := by
    rw [he]
    simpa only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C,
      ite_true, mul_one, ite_eq_right (by omega : p.natDegree - m ≠ 0), add_zero] using! hane
  have hlocal := eventually_real_root_count_le_nhds (θ, (0 : ℝ)) P
    (p.natDegree - m) hd (fun j => (continuous_realSlice_derivative_coeff p m j).continuousAt)
    htop (by rw [he]; exact binomial_real_roots_simple a b _ (by omega) hane hbne)
  have hone : (P (θ, 0)).roots.toFinset.card ≤ 1 := by
    rw [he]
    exact binomial_real_roots_card_le_one a b _ (by omega) hab
  have hs0 : (S (θ, 0)).coeff p.natDegree ≠ 0 := by
    change (realSlice p u 0).coeff p.natDegree ≠ 0
    rw [realSlice_top_coeff p hp (Complex.exp_ne_zero _) 0]
    exact (mul_ne_zero_iff.mp hphase.ne').1
  have hnonzero : ∀ᶠ t in 𝓝 (θ, (0 : ℝ)), S t ≠ 0 := by
    have h := (continuous_realSlice_coeff p p.natDegree).continuousAt.eventually_ne hs0
    exact h.mono (fun t ht hz => ht (by change (S t).coeff p.natDegree = 0; rw [hz]; simp))
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hlocal, hnonzero] with t ht hst
  refine ⟨hst, ?_⟩
  have hr := real_root_count_le_iterated_derivative (S t) m
  change (S t).roots.toFinset.card ≤ (P t).roots.toFinset.card + m at hr
  change (S t).roots.toFinset.card ≤ p.natDegree - 1
  change (P t).roots.toFinset.card ≤ (P (θ, 0)).roots.toFinset.card at ht
  omega
end EHP
end
end
section
noncomputable section
open Polynomial Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_highest_nonconstant_lower_coefficient (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hnot : p ≠ X ^ p.natDegree + C (p.coeff 0)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ≤ p.natDegree ∧ p.coeff m ≠ 0 ∧
      ∀ j, m < j → j < p.natDegree → p.coeff j = 0 := by
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega)]
    exact hcenter
  have hd := natDegree_eraseLead_le_of_nextCoeff_eq_zero hnext
  have hm : 0 < p.eraseLead.natDegree := by
    by_contra h
    have hz : p.eraseLead.natDegree = 0 := by omega
    have he : p.eraseLead = C (p.coeff 0) := by
      rw [eq_C_of_natDegree_eq_zero hz, eraseLead_coeff_of_ne 0 (by omega)]
    have H := eraseLead_add_C_mul_X_pow p
    rw [he, hp.leadingCoeff, map_one, one_mul] at H
    exact hnot (by simpa only [add_comm] using H.symm)
  refine ⟨p.eraseLead.natDegree, hm, by omega, ?_, ?_⟩
  · have H := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hm)
    rwa [leadingCoeff, eraseLead_coeff_of_ne _ (by omega)] at H
  · intro j hj hjn
    rw [← eraseLead_coeff_of_ne j hjn.ne]
    exact coeff_eq_zero_of_natDegree_lt hj
theorem lineDeficit_pos_of_open_missing_intersections (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p)
    (θ₀ : ℝ) (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    (hopen : ∀ᶠ t : ℝ × ℝ in 𝓝 (θ₀, 0),
      realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2 ≠ 0 ∧
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).roots.toFinset.card
        ≤ p.natDegree - 1) : 0 < lineDeficit p := by
  classical
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp
    (show {t : ℝ × ℝ | realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2 ≠ 0 ∧
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).roots.toFinset.card
        ≤ p.natDegree - 1} ∈ (𝓝 θ₀) ×ˢ (𝓝 (0 : ℝ)) by
      simpa only [← nhds_prod_eq, Filter.Eventually] using! hopen)
  obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨c, d, hcd, hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let a' := max a 0
  let b' := min b Real.pi
  have hab' : a' < b' := by
    dsimp [a', b']
    exact max_lt_iff.mpr ⟨lt_min (hab.1.trans hab.2) (hab.1.trans hθ₀.2),
      lt_min (hθ₀.1.trans hab.2) Real.pi_pos⟩
  have harea : 0 < ENNReal.ofReal (b' - a') * ENNReal.ofReal (d - c) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hab'.le)]
    exact ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hab')
      (sub_pos.mpr (hcd.1.trans hcd.2)))
  have hbound := lineDeficit_ge_intersection_bound p hp hn hcenter
    (fun θ h => (1 / 2 : ℝ≥0∞) * sliceRectangleIndicator a' b' c d θ h) (by
      apply Filter.Eventually.of_forall
      intro θ h
      by_cases ht : θ ∈ Ioo a' b'
      · by_cases hh : h ∈ Ioo c d
        · have hu : θ ∈ U := hI ⟨lt_of_le_of_lt (le_max_left _ _) ht.1,
            lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
          have Hv := hUV (show (θ, h) ∈ U ×ˢ V from ⟨hu, hJ hh⟩)
          simp only [mem_ofPred_eq] at Hv
          rw [polynomial_intersection_count_eq_root_card p θ h Hv.1]
          simp only [sliceRectangleIndicator, ite_eq_left ht, ite_eq_left hh, mul_one]
          rw [one_div, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
          apply ENNReal.le_sub_of_add_le_left (by simp)
          have Hc : ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞)
              + 1 ≤ (p.natDegree : ℝ≥0∞) := by
            exact_mod_cast (show (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card + 1
                ≤ p.natDegree by omega)
          exact Hc
        · simp [sliceRectangleIndicator, ht, hh]
      · simp [sliceRectangleIndicator, ht])
  have hi : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (1 / 2 : ℝ≥0∞) * sliceRectangleIndicator a' b' c d θ h) =
      (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (b' - a') * ENNReal.ofReal (d - c)) := by
    simp_rw [lintegral_const_mul' _ _ (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)]
    rw [lintegral_sliceRectangleIndicator a' b' c d (le_max_right _ _) (min_le_right _ _)]
  rw [hi] at hbound
  have hpositive : (0 : ℝ≥0∞) < (1 / 2) *
      (ENNReal.ofReal (b' - a') * ENNReal.ofReal (d - c)) := by
    apply pos_iff_ne_zero.mpr
    exact mul_ne_zero (by norm_num) harea.ne'
  exact ENNReal.ofReal_pos.mp (hpositive.trans_le hbound)
theorem lineDeficit_pos_of_not_power_plus_constant (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hnot : p ≠ X ^ p.natDegree + C (p.coeff 0)) : 0 < lineDeficit p := by
  obtain ⟨m, hm, hmn, ha, hgap⟩ :=
    exists_highest_nonconstant_lower_coefficient p hp hn hcenter hnot
  obtain ⟨θ, hθ, hopen⟩ :=
    exists_open_missing_intersections_of_coefficient p hp m hm hmn ha hgap
  exact lineDeficit_pos_of_open_missing_intersections p hp (by omega) hcenter θ hθ hopen
end EHP
end
end
section
noncomputable section
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem critical_value_power_add_C (n : ℕ) (hn : 2 ≤ n) (v ζ : ℂ)
    (hζ : IsCriticalPoint (X ^ n + C v) ζ) :
    (X ^ n + C v).eval ζ = v := by
  have hnz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (n : ℂ) * ζ ^ (n - 1) = 0 := by
    simpa only [IsCriticalPoint, derivative_add, derivative_X_pow, derivative_C, add_zero, eval_mul, eval_C, eval_pow, eval_X] using hζ
  have hz : ζ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left hnz)
  simp [hz, show n ≠ 0 by omega]
theorem criticalValues_power_add_C_diam (n : ℕ) (hn : 2 ≤ n) (v : ℂ) :
    diam (criticalValues (X ^ n + C v)) = 0 := by
  apply diam_subsingleton
  rintro x ⟨ζ, hζ, rfl⟩ y ⟨η, hη, rfl⟩
  exact (critical_value_power_add_C n hn v ζ hζ).trans
    (critical_value_power_add_C n hn v η hη).symm
theorem lineDeficit_pos_of_critical_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hdiam : 0 < diam (criticalValues p)) : 0 < lineDeficit p := by
  apply lineDeficit_pos_of_not_power_plus_constant p hp hn hcenter
  intro he
  have hd := criticalValues_power_add_C_diam p.natDegree hn (p.coeff 0)
  have hz : diam (criticalValues p) = 0 := by rw [he]; exact hd
  linarith
theorem lineDeficit_eq_affine_zero_one (p : ℂ[X]) :
    lineDeficit p = affineLineDeficit p 0 1 := by
  have he (R : ℝ) : affineLineTruncation p 0 1 R = inverseLineTruncation p R := by
    simp only [affineLineTruncation, inverseLineTruncation, zero_add, one_mul]
  simp only [lineDeficit, affineLineDeficit, he]
theorem affineLineDeficit_pos_of_critical_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hdiam : 0 < diam (criticalValues p)) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    0 < affineLineDeficit p w₀ u := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0 < p.natDegree)
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) (by omega : p.natDegree ≠ 0)).mp
      (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hvnorm]; norm_num)
  let q := p - C w₀
  let Q := affineNormalizedPolynomial q v 0
  have hq : q.Monic := hp.sub_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hdq : q.natDegree = p.natDegree := natDegree_sub_C
  have hdQ : Q.natDegree = p.natDegree :=
    (affineNormalizedPolynomial_natDegree q v 0 hv0).trans hdq
  have hQ : Q.Monic := affineNormalizedPolynomial_monic q hq v 0 hv0
  have hcQ : IsCentered Q := by
    unfold IsCentered
    rw [hdQ]
    simp only [Q, affineNormalizedPolynomial, map_zero, add_zero, coeff_C_mul,
      comp_C_mul_X_coeff, q, coeff_sub, coeff_C,
      ite_eq_right (by omega : p.natDegree - 1 ≠ 0)]
    change (v ^ (p - C w₀).natDegree)⁻¹ *
      ((p.coeff (p.natDegree - 1) - 0) * v ^ (p.natDegree - 1)) = 0
    rw [hcenter, sub_self, zero_mul, mul_zero]
  have hdia : diam (criticalValues Q) = diam (criticalValues p) := by
    rw [criticalValues_diam_affineNormalizedPolynomial q v 0 hv0, hvnorm, one_pow,
      inv_one, one_mul]
    simpa only [q, sub_eq_add_neg, ← map_neg] using criticalValues_diam_add_C p (-w₀)
  have hpositive := lineDeficit_pos_of_critical_diameter Q hQ (by omega) hcQ (by rwa [hdia])
  rw [lineDeficit_eq_affine_zero_one Q] at hpositive
  have hs := affineLineDeficit_normalized q hq (by omega) v 0 0 u hv0 hu
  have hdir : normalizedTargetDirection q.natDegree v u = 1 := by
    simp [normalizedTargetDirection, hdq, hv, hvnorm, hu0]
  rw [mul_zero, hdir, hvnorm, inv_one, one_mul] at hs
  change affineLineDeficit Q 0 1 = affineLineDeficit q 0 u at hs
  rw [hs] at hpositive
  have hadd : affineLineDeficit q 0 u = affineLineDeficit p w₀ u := by
    simpa only [q, sub_eq_add_neg, ← map_neg, add_neg_cancel] using
      affineLineDeficit_add_C p (-w₀) w₀ u
  rwa [hadd] at hpositive
end EHP
end
end
