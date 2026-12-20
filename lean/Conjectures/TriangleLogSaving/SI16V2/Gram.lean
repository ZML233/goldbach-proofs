import Mathlib
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Selected lemmas from TriangleLogSaving.SI9 by owt22 (35b70a639),
exposed here for direct use with the first frequency. -/

namespace Sixteen
open MeasureTheory
open scoped ComplexConjugate
noncomputable section

def E (x : ℝ) := Complex.exp (Complex.I * (x : ℂ))
lemma en (x : ℝ) : ‖E x‖ = 1 := by simp [E]
lemma ea (x y : ℝ) : E (x+y) = E x * E y := by
  simp [E, mul_add, Complex.exp_add]

lemma ec (x : ℝ) : conj (E x) = E (-x) := by
  simp [E, ← Complex.exp_conj]
def T (w : ℝ → ℝ) (f : ℝ → ℂ) := ∫ u, (w u : ℂ)*f u
def b (j : ℕ) (u : ℝ) := E (u*Real.log j)

variable {w : ℝ → ℝ}
lemma ti (hw : Continuous w) (hs : HasCompactSupport w)
    {f : ℝ → ℂ} (hf : Continuous f) : Integrable (fun u => (w u : ℂ)*f u) :=
  (by fun_prop : Continuous (fun u => (w u : ℂ)*f u)).integrable_of_hasCompactSupport
    ((hs.comp_left (show (↑(0:ℝ):ℂ) = 0 by simp)).mul_right)

lemma ts (hw : Continuous w) (hs : HasCompactSupport w)
    (s : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ → ℂ) (hf : ∀ j ∈ s, Continuous (f j)) :
    T w (fun u => ∑ j ∈ s, c j * f j u) = ∑ j ∈ s, c j * T w (f j) := by
  unfold T
  simp_rw [Finset.mul_sum, mul_left_comm (↑(w _) : ℂ) (c _)]
  exact (integral_finsetSum s (fun j hj => (ti hw hs (hf j hj)).const_mul (c j))).trans
    (Finset.sum_congr rfl fun _ _ => integral_const_mul _ _)

lemma ir {f : ℝ → ℂ} (h : Integrable f) :
    (∫ u, f u).re = ∫ u, (f u).re := (integral_re h).symm

lemma gram (hw : Continuous w) (hs : HasCompactSupport w)
    (J : Finset ℕ) (p : ℕ → ℂ) (c : ℝ)
    (row : ∀ j ∈ J, ∑ m ∈ J, ‖T w (fun u => b j u * conj (b m u))‖ ≤ c) :
    let G := fun u => ∑ j ∈ J, conj (p j)*b j u
    (T w (fun u => G u*conj (G u))).re ≤ c * ∑ j ∈ J, ‖p j‖^2 := by
  intro G
  let q := fun j m => T w (fun u => b j u * conj (b m u))
  have sym (j m) : ‖q j m‖ = ‖q m j‖ := by
    have e : q j m = conj (q m j) := by
      unfold q T
      rw [← integral_conj]
      simp [mul_comm]
    rw [e, RCLike.norm_conj]
  have cg : Continuous G := by unfold G b E; fun_prop
  have eq : T w (fun u => G u*conj (G u)) =
      ∑ j ∈ J, conj (p j)*T w (fun u => b j u*conj (G u)) := by
    rw [← ts hw hs J (fun j => conj (p j)) (fun j u => b j u*conj (G u))
      (by intros; unfold b E; fun_prop)]
    simp [G, Finset.sum_mul, mul_assoc]
  have e2 (j) : T w (fun u => b j u*conj (G u)) = ∑ m ∈ J, p m*q j m := by
    unfold q
    rw [← ts hw hs J p (fun m u => b j u*conj (b m u)) (by intros; unfold b E; fun_prop)]
    simp [G, Finset.mul_sum, mul_left_comm]
  let r := fun j m => ‖p j‖^2*‖q j m‖
  have bd : (∑ j ∈ J, ∑ m ∈ J, r j m) ≤ c * ∑ j ∈ J, ‖p j‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    unfold r
    rw [← Finset.mul_sum, mul_comm c]
    exact mul_le_mul_of_nonneg_left (row j hj) (sq_nonneg _)
  rw [eq]
  simp_rw [e2, Finset.mul_sum, Complex.re_sum]
  apply le_trans (b := ∑ j ∈ J, ∑ m ∈ J, (r j m + r m j)/2)
  · refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => ?_
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    unfold r
    rw [sym m j]
    linarith only [mul_nonneg (sq_nonneg (‖p j‖ - ‖p m‖)) (norm_nonneg (q j m))]
  · simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j m => r m j)]
    rw [Finset.mul_sum] at bd
    linarith


lemma splitP (hw : Continuous w) (hs : HasCompactSupport w)
    (R : Finset ℕ) (a : ℕ → ℂ) (B : ℝ → ℝ) (hb : Continuous B)
    (j : ℕ) (hj : 1 ≤ j) (hr : ∀ m ∈ R, 1 ≤ m) :
    let F := fun u => ∑ n ∈ R, a n*E (-(Real.log n)*u)/(Real.sqrt n:ℂ)
    T w (fun u => (F u-E (B u)*star (F u))*b j u) =
      (∑ m ∈ R, a m*T w (fun u => b j u * conj (b m u))/(Real.sqrt m:ℂ)) -
      ∑ m ∈ R, conj (a m)*T w (fun u => E (B u+u*Real.log ((j*m:ℕ):ℝ)))/(Real.sqrt m:ℂ) := by
  intro F
  let f := fun m u => b j u * conj (b m u)
  let g := fun (m : ℕ) (u : ℝ) => E (B u+u*Real.log ((j*m:ℕ):ℝ))
  have cf (m) : Continuous (f m) := by unfold f b E; fun_prop
  have cg (m) : Continuous (g m) := by unfold g E; fun_prop
  let c := fun m => a m/(Real.sqrt m:ℂ)
  have eq (u) : F u = ∑ m ∈ R, c m*conj (b m u) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold c b
    rw [ec, neg_mul, mul_comm (Real.log _)]
    ring1
  have e1 (u) : F u*b j u = ∑ m ∈ R, c m*f m u := by
    rw [eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by unfold f; ring1
  have e2 (u) : E (B u)*star (F u)*b j u = ∑ m ∈ R, conj (c m)*g m u := by
    rw [eq, Complex.star_def, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h := hr m hm
    unfold g b
    rw [map_mul, starRingEnd_self_apply, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      mul_add, ea, ea]
    ring1
  have i := ti hw hs (f := fun u => ∑ m ∈ R, c m*f m u) (by fun_prop)
  have k := ti hw hs (f := fun u => ∑ m ∈ R, conj (c m)*g m u) (by fun_prop)
  simp_rw [sub_mul, e1, e2]
  rw [show T w (fun u => (∑ m ∈ R, c m*f m u) - ∑ m ∈ R, conj (c m)*g m u) =
      T w (fun u => ∑ m ∈ R, c m*f m u) - T w (fun u => ∑ m ∈ R, conj (c m)*g m u) by
        unfold T; simp_rw [mul_sub]; exact integral_sub i k,
    ts hw hs R c f (fun m _ => cf m), ts hw hs R (fun m => conj (c m)) g (fun m _ => cg m)]
  simp [c, f, g, div_mul_eq_mul_div]


end
end Sixteen
