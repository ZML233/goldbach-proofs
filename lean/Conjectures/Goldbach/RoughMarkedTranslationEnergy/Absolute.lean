import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Core

/- The square estimate uses the exponential vectors of carl-joseph-lee
   in RoughAllRankHingeIsometry and xiaoshihou514’s RoughSimplexLaplaceGram. -/
open MeasureTheory HingeSpace
noncomputable section
namespace QMark
open Finset Filter Real
open scoped Classical ENNReal
local instance fibersAbsolute : MeasurableSpace HingeSpace.Ω := HingeSpace.fibers

private def prodMass (a : ℝ) (w : Ω) :=
  mass w.1 1 (fun x => (P a w.1 x)^2) w.2

private lemma prodMassNN (a : ℝ) (w : Ω) : 0 ≤ prodMass a w :=
  massNN (fun _ => sq_nonneg _) _

set_option maxHeartbeats 1000000 in
private lemma prodMassBound {a : ℝ} (ha : 0 < a) :
    Integrable (prodMass a) μ ∧ (∫ w, prodMass a w ∂μ) ≤ a := by
  have eq : prodMass a = fun w => a^2 * (B 1 (E a) w * B 1 (E a) w) := by
    funext ⟨k,y⟩
    change mass k 1 (fun x => (P a k x)^2) y =
      a^2 * (B 1 (E a) (inc k y) * B 1 (E a) (inc k y))
    rw [exp_pair ha ha]
    unfold T mass
    dsimp only
    split
    · unfold P phi
      field_simp
    · simp
  rw [eq]
  have hm := exp_mem (gram zero_lt_one) ha
  refine ⟨(hm.integrable_mul hm).const_mul _, ?_⟩
  rw [integral_const_mul,exp_gram zero_lt_one (gram zero_lt_one) ha ha]
  have e (z : ℝ) : E a z * E a z = E (a+a) z := by
    unfold E; rw [← exp_add]; congr 1; ring
  simp_rw [e]
  rw [ν,primitive (add_pos ha ha) zero_le_one]
  have hp : 0 < E (a+a) 1 := exp_pos _
  rw [← mul_div_assoc,div_le_iff₀ (add_pos ha ha)]
  nlinarith [mul_pos (sq_pos_of_pos ha) hp]

private def charge (C : ℝ) (n : ℕ) (w : Ω) :=
  (C / 32^n) * prodMass (16^n) w

private lemma chargeInt (C : ℝ) (n : ℕ) : Integrable (charge C n) μ :=
  (prodMassBound (a := 16^n) (by positivity)).1.const_mul _

private lemma chargeFinite {C : ℝ} (hC : 0 < C) :
    (∫⁻ w, ∑' n, ENNReal.ofReal (charge C n w) ∂μ) < ∞ := by
  have hm (n : ℕ) : AEMeasurable (fun w => ENNReal.ofReal (charge C n w)) μ :=
    (chargeInt C n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_tsum hm]
  refine lt_of_le_of_lt (b := ∑' n : ℕ, ENNReal.ofReal (C * (1/2)^n))
    (tsum_le_tsum fun n => ?_) ?_
  · have hn : ∀ w, 0 ≤ charge C n w :=
      fun w => mul_nonneg (by positivity) (prodMassNN _ w)
    rw [← ofReal_integral_eq_lintegral_ofReal (chargeInt C n) (Eventually.of_forall hn)]
    apply ENNReal.ofReal_le_ofReal
    unfold charge
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (prodMassBound (a := 16^n) (by positivity)).2
      (by positivity : 0 ≤ C / 32^n)).trans_eq ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    norm_num
  · have hs : Summable (fun n : ℕ => C * (1/2)^n) :=
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_lt_top

private lemma scalarCharge {z v p C q : ℝ} (hv : 0 < v) (hq : 0 < q)
    (h : q ≤ C * v * p^2) : |z| ≤ z^2 * v + C/q * p^2 := by
  have h1 : 1 ≤ C/q * p^2 * v := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hq]
    linarith
  apply le_of_mul_le_mul_right _ hv
  have h2 := sq_nonneg (|z| * v - 1)
  rw [sub_sq, mul_pow, sq_abs] at h2
  nlinarith [mul_nonneg (abs_nonneg z) hv.le]

set_option maxHeartbeats 1000000 in
private lemma chargePoint {d C : ℝ} (hd : 0 < d) (f : ℝ → ℝ)
    (dy : ∀ (k : ℕ) (x : Fin (k+1) → ℝ), (∀ i, 0 < x i) → (∑ i, x i) = 1 →
      ∃ n : ℕ, (32:ℝ)^n ≤ C * W d k x * (P (16^n) k x)^2)
    (w : Ω) : ENNReal.ofReal ‖A f w.1 w.2‖ ≤ ENNReal.ofReal ‖HH f d w.1 w.2‖ +
      ∑' n, ENNReal.ofReal (charge C n w) := by
  obtain ⟨k,y⟩ := w
  dsimp only
  by_cases hx : ∀ i, 0 < up k 1 y i
  · obtain ⟨n,hn⟩ := dy k _ hx (totalUp 1 y)
    have e : ‖A f k y‖ ≤ HH f d k y + charge C n ⟨k,y⟩ := by
      have hden : 0 < ((k+1).factorial:ℝ) * ∏ i, up k 1 y i :=
        mul_pos (by positivity) (prod_pos fun i _ => hx i)
      simp only [norm_eq_abs,A,HH,charge,prodMass,mass,hx,forall_const,↓reduceIte]
      rw [abs_div,abs_of_pos hden,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right
        (scalarCharge (wpos hd k _) (by positivity) hn) hden.le
    refine (ENNReal.ofReal_le_ofReal e).trans (ENNReal.ofReal_add_le.trans ?_)
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _ |>.trans_eq (norm_eq_abs _).symm))
      (le_tsum (fun j => ENNReal.ofReal (charge C j ⟨k,y⟩)) n)
  · simp [A,mass,hx]

theorem absolute {f : ℝ → ℝ} (hf : ContinuousOn f D) {d : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1/25) (hh : Integrable (fun w : Ω => HH f d w.1 w.2) μ)
    (dy : ∀ (k : ℕ) (x : Fin (k+1) → ℝ), (∀ i, 0 < x i) → (∑ i, x i) = 1 →
      ∃ n : ℕ, (32:ℝ)^n ≤ (512 * (2 + 4/d)) * W d k x * (P (16^n) k x)^2) :
    Integrable (fun w : Ω => A f w.1 w.2) μ := by
  have hC : 0 < 512 * (2 + 4/d) := by
    have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) hd hd1
    linarith
  have hm : Measurable (fun w : Ω => A f w.1 w.2) := fun _ hs k => Ameas hf k hs
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  apply lt_of_le_of_lt (lintegral_mono (chargePoint hd f dy))
  rw [lintegral_add_left' hh.norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  exact ENNReal.add_lt_top.mpr ⟨(hasFiniteIntegral_iff_norm _).mp hh.2,chargeFinite hC⟩

end QMark
end
