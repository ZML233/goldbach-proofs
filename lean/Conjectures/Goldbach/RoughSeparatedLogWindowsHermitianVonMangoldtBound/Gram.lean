import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Defs

noncomputable section
open Finset Filter
open scoped Classical
namespace LWin

open MeasureTheory
open scoped ComplexConjugate

def FT : Prop :=
  ∀ {b : ℝ}, 0 < b → ∀ u : ℝ, Integrable (fun s => (K b s : ℂ) * e (s*u)) ∧
    (∫ s : ℝ, (K b s : ℂ) * e (s*u)) = ((b * tent 0 b u : ℝ) : ℂ)

def Sep {k : ℕ} (x : Fin k → ℝ) (b : ℝ) := ∀ i j, i < j → b ≤ x j - x i

private theorem wt_eq {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ) (b u s : ℝ) :
    (wt x c b s : ℂ) * e (s*(-u)) =
    ∑ i, ∑ j, (star (c i) * c j) * ((K b s : ℂ) * e (s*(x j - x i - u))) := by
  have h (i j : Fin k) : e (s*(x j - x i - u)) =
      conj (e (s*x i)) * e (s*x j) * e (s*(-u)) := by
    rw [← e_neg,← e_add,← e_add]
    congr 1
    ring
  have hm : ((‖amp x c s‖^2 : ℝ):ℂ) = conj (amp x c s) * amp x c s := by
    rw [mul_comm, Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [wt,Complex.ofReal_mul,hm,amp,map_sum]
  simp only [sum_mul, mul_sum, map_mul, h, Complex.star_def]
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem wt_integral (ft : FT) {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ)
    {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Integrable (fun s => (wt x c b s : ℂ) * e (s*(-u))) ∧
    (∫ s, (wt x c b s : ℂ) * e (s*(-u))) =
      (b:ℂ) * ∑ i, ∑ j, star (c i) * c j * (tent (x j - x i) b u:ℂ) := by
  have hi (i j : Fin k) :
      Integrable (fun s => (star (c i) * c j) * ((K b s:ℂ) * e (s*(x j - x i - u)))) :=
    (ft hb _).1.const_mul _
  have hi' (i : Fin k) :
      Integrable (fun s => ∑ j, (star (c i) * c j) * ((K b s:ℂ) * e (s*(x j - x i - u)))) :=
    integrable_finsetSum _ fun j _ => hi i j
  simp_rw [wt_eq]
  refine ⟨integrable_finsetSum _ (fun i _ => hi' i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi' i),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (ft hb _).2]
  have he : tent 0 b (x j - x i - u) = tent (x j - x i) b u := by
    unfold tent
    rw [sub_zero,abs_sub_comm]
  rw [he,Complex.ofReal_mul]
  ring

theorem tent_zero {a b x : ℝ} (hb : 0 < b) (h : b ≤ |x-a|) : tent a b x = 0 := by
  rw [tent,max_eq_left (sub_nonpos.mpr ((one_le_div hb).mpr h))]

theorem wt_mass (ft : FT) {k : ℕ} {x : Fin k → ℝ} (c : Fin k → ℂ)
    {b : ℝ} (hb : 0 < b) (hs : Sep x b) :
    Integrable (wt x c b) ∧ (∫ s, wt x c b s) = b * mass c := by
  obtain ⟨hi,he⟩ := wt_integral ft x c hb 0
  have he0 : e 0 = 1 := by simp [e]
  simp only [neg_zero,mul_zero,he0,mul_one] at hi he
  have ht (i : Fin k) : ∑ j, star (c i) * c j * (tent (x j - x i) b 0:ℂ) =
      ((‖c i‖^2:ℝ):ℂ) := by
    rw [sum_eq_single i]
    · simp only [sub_self,tent,abs_zero,zero_div,sub_zero, max_eq_right zero_le_one,
         Complex.ofReal_one, mul_one,Complex.star_def]
      rw [mul_comm, Complex.mul_conj,Complex.normSq_eq_norm_sq]
    · intro j _ hj
      have h : b ≤ |0 - (x j - x i)| := by
        rw [zero_sub,abs_neg]
        rcases lt_or_gt_of_ne hj with h | h
        · rw [abs_sub_comm]
          exact (hs _ _ h).trans (le_abs_self _)
        · exact (hs _ _ h).trans (le_abs_self _)
      rw [tent_zero hb h,Complex.ofReal_zero,mul_zero]
    · simp
  simp_rw [ht] at he
  rw [integral_complex_ofReal,← Complex.ofReal_sum,← Complex.ofReal_mul] at he
  exact ⟨by simpa using hi.re,Complex.ofReal_injective he⟩
