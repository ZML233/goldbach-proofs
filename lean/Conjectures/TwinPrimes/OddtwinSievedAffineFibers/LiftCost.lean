import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Lifting

section
open Polynomial Finset OddTwin Filter
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open scoped Classical Polynomial Topology

noncomputable section
namespace FruitG1Affine.Reduction

lemma eventually_linear {q θ : ℝ} (hq : 1 < q) (hθ : 0 < θ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ) < q^(θ*(n:ℝ)) := by
  have hp := zero_lt_one.trans hq
  let r := q^(-θ)
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hr1 : |r| < 1 := by
    rw [abs_of_pos hr]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hh := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr1).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change C * ((n:ℝ)^1 * r^n) < 1 at hn
  rw [pow_one, ← mul_assoc] at hn
  have he : r^n = (q^(θ*(n:ℝ)))⁻¹ := by
    rw [show r = q^(-θ) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul hp.le, neg_mul, Real.rpow_neg hp.le]
  rw [he, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hp _), one_mul] at hn
  exact hn

lemma lift_absorb {q θ δ : ℝ} {n l : ℕ} (hq : 1 < q) (hθ : 0 < θ)
    (hδ : 2*θ ≤ δ) (he : 2 ≤ q^(θ*(n:ℝ))) (hl : 4*θ*n ≤ (l:ℝ)) :
    q^(-δ*(n:ℝ)) + q^(2*θ*(n:ℝ)) * q^(-(l:ℝ)) ≤ q^(-θ*(n:ℝ)) := by
  have hq0 := zero_lt_one.trans hq
  have hθn := mul_nonneg hθ.le (Nat.cast_nonneg n)
  have hd := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)
  rw [← Real.rpow_add hq0]
  calc
    _ ≤ q^(-2*θ*(n:ℝ)) + q^(-2*θ*(n:ℝ)) := add_le_add
        (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith))
    _ ≤ q^(θ*(n:ℝ)) * q^(-2*θ*(n:ℝ)) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos hq0 _).le
    _ = _ := by rw [← Real.rpow_add hq0]; congr 1; ring

variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
lemma Good.degree {s : Fˣ} {h : F[X]} {n : ℕ} (hh : Good n s h) :
    h.natDegree ≤ n := by
  have hd := (Polynomial.mem_degreeLT.mp hh.2).le
  apply natDegree_le_of_degree_le
  have he : h = (h - C (1-(s:F))*X^n) + C (1-(s:F))*X^n := (sub_add_cancel _ _).symm
  rw [he]
  exact (degree_add_le _ _).trans (max_le hd (degree_C_mul_X_pow_le n _))

def LiftRoom (q : ℕ) (τ θ : ℝ) (n N m d : ℕ) : Prop :=
  2*d ≤ N ∧ ∃ l : ℕ, (l = 0 ∨ 4*θ*n ≤ (l:ℝ)) ∧ Near q τ n N (m+l) d

set_option maxHeartbeats 2000000 in
lemma small_on_lifts (ho : Odd (Fintype.card F)) (hq : 3 ≤ Fintype.card F)
    {τ δ θ : ℝ} (hθ : 0 < θ) (hδ : 2*θ ≤ δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Fˣ) (h : F[X]), Good n s h → Small τ δ n h →
      ∀ (N m d : ℕ), LiftRoom (Fintype.card F) τ θ n N m d →
        ∀ (g U : F[X]), g.Monic → Squarefree g → g.natDegree = m →
          IsCoprime U g → IsCoprime h g →
            ‖productSum d (N-d) g U h‖ ≤
              (Fintype.card F:ℝ)^(-θ*(n:ℝ)) * (Fintype.card F:ℝ)^(N-m) := by
  let q : ℝ := Fintype.card F
  have h1 : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have h0 : 0 < q := zero_lt_one.trans h1
  obtain ⟨C₀, hc, hdiv⟩ := card_monicDivisors_le_rpow (F := F) hθ
  filter_upwards [eventually_linear h1 hθ (2*C₀+2), eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/θ))]
    with n hlin hn hlarge
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hθn : 1 ≤ θ * (n:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp hlarge
  have he : 2 ≤ q^(θ*(n:ℝ)) := by nlinarith
  have hCe : C₀ ≤ q^(θ*(n:ℝ)) := by nlinarith
  intro s h hh hs N m d hroom g U hg hsq hm hu hcop
  obtain ⟨h2, l, hl, hnear⟩ := hroom
  have hNn := hnear.2.1
  have hml := hnear.2.2.2.2.1
  obtain ⟨a, ha, heq⟩ := solve_unit hu hcop
  rw [productSum_congr _ _ hu heq]
  rcases hl with rfl | hl
  · have hfit : Fits τ n N m d g h := ⟨hnear,h2,hg,hsq,hm,hcop⟩
    exact (hs N m d g hfit a ha).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1.le
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))) (by positivity))
  have hl4 : 4 ≤ l := by exact_mod_cast (show (4:ℝ) ≤ l by linarith)
  have hln : (l:ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
  have hgh : g*h ≠ 0 := mul_ne_zero hg.ne_zero hh.1
  have hdeg : ((g*h).natDegree : ℝ) ≤ 2*(n:ℝ) := by
    have hhdeg := hh.degree
    rw [natDegree_mul hg.ne_zero hh.1, hm]
    exact_mod_cast (show m + h.natDegree ≤ 2*n by omega)
  have hz : 2*l*(monicDivisors (g*h)).card < Fintype.card F^l := by
    suffices 2*(l:ℝ)*((monicDivisors (g*h)).card:ℝ) < q^l by
      dsimp only [q] at this
      exact_mod_cast this
    calc
      _ ≤ 2*(n:ℝ)*(C₀*q^(θ*(2*n))) := by
        apply mul_le_mul (by gcongr) ((hdiv _ hgh).trans ?_) (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1.le
          (mul_le_mul_of_nonneg_left hdeg hθ.le)) hc.le
      _ = 2*n*C₀*q^(θ*(2*n)) := by ring
      _ < q^(θ*(n:ℝ))*q^(θ*(2*n)) :=
        mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos h0 _)
      _ ≤ q^l := by
        rw [← Real.rpow_add h0, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
  obtain ⟨P,hP,hPl,hi,hhP⟩ := fresh_prime hq hl4 hgh hz
  obtain ⟨hgp,hhp⟩ := IsCoprime.mul_left_iff.mp hhP
  have fp : Fits τ n N (m+l) d (g*P) h :=
    ⟨hnear, h2, hg.mul hP, squarefree_mul_iff.mpr ⟨hgp.isRelPrime,hsq,hi.squarefree⟩,
      by rw [hg.natDegree_mul hP, hm, hPl], hcop.mul_right hhp⟩
  have hdv : ∀ Y : M F N, ((monicDivisors Y.val).card : ℝ) ≤ q^(2*θ*(n:ℝ)) := by
    intro Y
    apply (hdiv Y.val Y.property.1.ne_zero).trans
    rw [Y.property.2, show 2*θ*(n:ℝ) = θ*n + θ*n by ring, Real.rpow_add h0]
    exact mul_le_mul hCe (Real.rpow_le_rpow_of_exponent_le h1.le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hNn) hθ.le))
      (by positivity) (by positivity)
  have hlift := lift_product ho (show d ≤ N by omega) hg hm hP hPl hi hgp hml
    (Real.rpow_pos_of_pos h0 (-δ*(n:ℝ))).le (Real.rpow_pos_of_pos h0 _).le hdv
    (hs N (m+l) d (g*P) fp) a ha
  exact hlift.trans (mul_le_mul_of_nonneg_right (lift_absorb h1 hθ hδ he hl) (by positivity))

end FruitG1Affine.Reduction
end
end
