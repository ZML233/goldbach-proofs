import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.RootsOfUnity.Complex

open Finset

namespace FerrG
noncomputable section

def e (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def x (n p : ℕ) := (2 * (p : ℝ) - (n : ℝ)) / ((4*n+1:ℕ) : ℝ)

lemma add (s t : ℝ) : e (s+t) = e s * e t := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma orth {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (∑ k ∈ range m, e ((((a:ℝ) - b) / m) * k)) = if a = b then (m:ℂ) else 0 := by
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)
  have hp : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp _ (by omega)
  by_cases h : a = b
  · subst b
    simp [e]
  rw [ite_eq_right h]
  have hz : ζ ≠ 0 := Complex.exp_ne_zero _
  have hne : ζ ^ a / ζ ^ b ≠ 1 := fun eq =>
    h (hp.pow_inj ha hb ((div_eq_one_iff_eq (pow_ne_zero _ hz)).mp eq))
  have hm : (ζ ^ a / ζ ^ b) ^ m = 1 := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm a m, mul_comm b m, pow_mul, pow_mul,
      hp.pow_eq_one]
    simp
  have hs : (∑ k ∈ range m, (ζ ^ a / ζ ^ b)^k) = 0 := by
    rw [geom_sum_eq hne, hm, sub_self, zero_div]
  refine Eq.trans (sum_congr rfl ?_) hs
  intro k _
  unfold e ζ
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma orthoSum {n p q : ℕ} (hp : p < n) (hq : q < n) :
    (∑ k ∈ range (4*n+1), e (x n p * k) * e (x n q * k)) =
      if p + q = n then ((4*n+1 : ℕ) : ℂ) else 0 := by
  have h := orth (m := 4*n+1) (a := 2*(p+q)) (b := 2*n) (by omega) (by omega)
  simp only [show 2*(p+q) = 2*n ↔ p+q = n by omega] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro k _
  rw [← add]
  congr 1
  unfold x
  push_cast
  ring

lemma trace (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p < n)
    (hp0 : ∀ p ∈ P, 0 < p) (f g : ℕ → ℂ) (hz : ∀ p ∈ P, n-p ∉ P → f (n-p) = 0) :
    (∑ k ∈ range (4*n+1), (∑ q ∈ P, f q * e (x n q * k)) *
      (∑ p ∈ P, g p * e (x n p * k))) =
      ((4*n+1:ℕ):ℂ) * ∑ p ∈ P, g p * f (n-p) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hP
  simp only [sum_mul]
  rw [sum_comm]
  rw [sum_eq_single (n-p)]
  · have hpp := hp p hP
    have hn := orthoSum (p := n-p) (q := p) (by have := hp0 p hP; omega) hpp
    rw [ite_eq_left (Nat.sub_add_cancel hpp.le)] at hn
    rw [← hn, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  · intro q hq hne
    have hn := orthoSum (hp q hq) (hp p hP)
    rw [ite_eq_right (by omega : q + p ≠ n)] at hn
    calc
      _ = f q * g p * (∑ k ∈ range (4*n+1), e (x n q * k) * e (x n p * k)) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hn, mul_zero]
  · intro h
    simp [hz p hP h]

end
end FerrG

theorem Conjectures.Goldbach.FerrCenteredPrimeTwoBinDeficit : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → Even n →
    let m := 4*n+1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => if p.Prime then Real.log (p : ℝ) else (0 : ℝ)
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let x := fun p : ℕ => (2 * (p : ℝ) - (n : ℝ)) / (m : ℝ)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * e (x p * (k : ℝ))
    let R := ∑ p ∈ P, w p * w (n-p)
    ∀ h : ℕ, ∀ u : ℝ,
      let A := fun k : ℕ => Z k + (u : ℂ) * Z (k+h)
      ((A 0)^2).re ≤ (m : ℝ)*R*(1+|u|)^2 +
        ∑ k ∈ J.erase 0, max 0 (-((A k)^2).re)) := by
  classical
  intro n hn he m J P w e x Z R h u A
  have hp (p : ℕ) (hP : p ∈ P) : p < n := mem_range.mp (mem_filter.mp hP).1
  have hp0 (p : ℕ) (hP : p ∈ P) : 0 < p := (mem_filter.mp hP).2.pos
  have hw (p : ℕ) : 0 ≤ w p := by
    unfold w
    split
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  let f := fun p => (w p : ℂ) * (1 + (u : ℂ) * e (x p * h))
  have hzf (p : ℕ) (hP : p ∈ P) (h : n-p ∉ P) : f (n-p) = 0 := by
    have hnp : ¬ (n-p).Prime := fun hg => h (mem_filter.mpr
      ⟨mem_range.mpr (by have := hp0 p hP; omega),hg⟩)
    simp [f,w,hnp]
  have ht := FerrG.trace n P hp hp0 f f hzf
  have heq (k : ℕ) : A k = ∑ p ∈ P, f p * FerrG.e (FerrG.x n p * k) := by
    unfold A Z
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [Nat.cast_add,mul_add,show e (x p * k + x p * h) = e (x p * k) * e (x p * h) from FerrG.add _ _]
    change _ = f p * e (x p * k)
    unfold f
    ring
  have bound (p : ℕ) : ‖f p‖ ≤ w p * (1+|u|) := by
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw p)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hw p)
    have hne (t : ℝ) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp]
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, hne, mul_one]
  let D := fun k => ((A k)^2).re
  have hsum : (∑ k ∈ J, D k) ≤ (m:ℝ)*R*(1+|u|)^2 := by
    have hT : (∑ k ∈ J, (A k)^2) = (m:ℂ) * ∑ p ∈ P, f p * f (n-p) := by
      simp_rw [sq,heq]
      exact ht
    unfold D
    rw [← Complex.re_sum,hT]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_natCast,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg m)
    unfold R
    rw [sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [norm_mul]
    refine (mul_le_mul (bound p) (bound (n-p)) (norm_nonneg _)
      (mul_nonneg (hw p) (by positivity))).trans_eq ?_
    ring
  have hzero : 0 ∈ J := mem_range.mpr (by unfold m; omega)
  rw [← add_sum_erase J D hzero] at hsum
  have hneg : -(∑ k ∈ J.erase 0, D k) ≤ ∑ k ∈ J.erase 0, max 0 (-D k) := by
    rw [← sum_neg_distrib]
    exact sum_le_sum (fun _ _ => le_max_right _ _)
  change D 0 ≤ _ + ∑ k ∈ J.erase 0, max 0 (-D k)
  exact (le_sub_iff_add_le.mpr hsum).trans ((sub_eq_add_neg _ _).le.trans
    (add_le_add_right hneg _))
