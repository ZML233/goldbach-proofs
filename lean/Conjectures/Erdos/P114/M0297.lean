import Conjectures.Erdos.P114.M0291
noncomputable section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def realPart (p : ℂ[X]) : ℝ[X] :=
  ⟨(p : AddMonoidAlgebra ℂ ℕ).coeff.mapRange Complex.re (by simp)⟩
@[simp] theorem realPart_coeff (p : ℂ[X]) (j : ℕ) :
    (realPart p).coeff j = (p.coeff j).re := rfl
theorem realPart_natDegree_le (p : ℂ[X]) : (realPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]
theorem realPart_eval (p : ℂ[X]) (x : ℝ) :
    (realPart p).eval x = (p.eval (x : ℂ)).re := by
  rw [eval_eq_sum_range' ((realPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [realPart_coeff, Complex.re_sum, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
def circleSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  let q := p.comp (C u * X + C (u * (h : ℂ) * Complex.I))
  realPart q ^ 2 + imaginaryPart q ^ 2 - 1
theorem circleSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (circleSlice p u h).eval x =
      ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 - 1 := by
  simp only [circleSlice, eval_sub, eval_add, eval_pow, eval_one, realPart_eval, imaginaryPart_eval]
  have H := Complex.normSq_eq_norm_sq
    ((p.comp (C u * X + C (u * (h : ℂ) * Complex.I))).eval (x : ℂ))
  simp only [Complex.normSq_apply] at H
  have he : (p.comp (C u * X + C (u * (h : ℂ) * Complex.I))).eval (x : ℂ) =
      p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  rw [he] at H ⊢
  nlinarith
theorem circleSlice_degree_and_top_coeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (circleSlice p u h).natDegree ≤ 2 * p.natDegree ∧
      (circleSlice p u h).coeff (2 * p.natDegree) = 1 := by
  let q := p.comp (C u * X + C (u * (h : ℂ) * Complex.I))
  have hq : q.natDegree ≤ p.natDegree := by
    refine natDegree_comp_le.trans ?_
    have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 := natDegree_linear_le
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.natDegree hl
  have hre : (realPart q).natDegree ≤ p.natDegree := (realPart_natDegree_le q).trans hq
  have him : (imaginaryPart q).natDegree ≤ p.natDegree := (imaginaryPart_natDegree_le q).trans hq
  have hu0 : u ≠ 0 := by intro he; simp only [he, norm_zero, zero_ne_one] at hu
  have htop : q.coeff p.natDegree = u ^ p.natDegree := by
    have H := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
      (by rw [natDegree_linear (b := u * (h : ℂ) * Complex.I) hu0]; decide)
    simpa only [natDegree_linear (b := u * (h : ℂ) * Complex.I) hu0, Nat.mul_one,
      hp.leadingCoeff, leadingCoeff_linear hu0, one_mul] using H
  constructor
  · change (realPart q ^ 2 + imaginaryPart q ^ 2 - 1).natDegree ≤ 2 * p.natDegree
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le <;> apply natDegree_pow_le.trans <;> omega
    · simp
  · change (realPart q ^ 2 + imaginaryPart q ^ 2 - 1).coeff _ = 1
    rw [coeff_sub, coeff_add, coeff_pow_of_natDegree_le hre,
      coeff_pow_of_natDegree_le him, realPart_coeff, imaginaryPart_coeff, htop,
      coeff_one, ite_eq_right (by omega), sub_zero]
    have H := Complex.normSq_eq_norm_sq (u ^ p.natDegree)
    rw [norm_pow, hu, one_pow, one_pow] at H
    simpa only [Complex.normSq_apply, ← pow_two] using H
theorem circleSlice_roots_bound (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}.Finite ∧
    {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}.ncard ≤
      2 * p.natDegree := by
  classical
  obtain ⟨hdeg, htop⟩ := circleSlice_degree_and_top_coeff p hp hn u hu h
  have hne : circleSlice p u h ≠ 0 := by
    intro he
    simp only [he, coeff_zero, zero_ne_one] at htop
  have hset : {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} =
      ((circleSlice p u h).roots.toFinset : Set ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne,
      IsRoot, circleSlice_eval]
    have H := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)))
    constructor <;> intro he <;> nlinarith
  rw [hset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg)
theorem lemniscate_intersection_count_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (θ h : ℝ) :
    curveIntersectionCount (lemniscate p) θ h ≤ 2 * p.natDegree := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * Complex.I)
  let T := {x : ℝ | ‖p.eval (g x)‖ = 1}
  have hgi : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z | z ∈ lemniscate p ∧ normalProjection θ z = h} = g '' T := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [T, g, u, Set.mem_ofPred_eq, hx, lemniscate] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  obtain ⟨hfinite, hcard⟩ := circleSlice_roots_bound p hp hn u
    (Complex.norm_exp_ofReal_mul_I θ) h
  unfold curveIntersectionCount
  rw [heq, hgi.encard_image, ← hfinite.cast_ncard_eq]
  exact_mod_cast hcard
end EHP
