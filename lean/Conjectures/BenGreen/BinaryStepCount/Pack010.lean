import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/SwapNorm.lean
section
open scoped BigOperators
namespace Green17
open Complex

 
def exchange {I S : Type*} [DecidableEq I] (mask : Finset I) (x y : I → S) : I → S :=
  fun i => if i ∈ mask then y i else x i

 
def exchangePair {I S : Type*} [DecidableEq I] (mask : Finset I) (p : (I → S) × (I → S)) :
    (I → S) × (I → S) :=
  (exchange mask p.1 p.2, exchange mask p.2 p.1)

lemma exchangePair_involutive {I S : Type*} [DecidableEq I] (mask : Finset I) :
    Function.Involutive (exchangePair (S := S) mask) := by
  intro p
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ mask <;> simp [exchangePair, exchange, hi]

lemma exchangePair_comp {I S : Type*} [DecidableEq I] (s t : Finset I) (p : (I → S) × (I → S)) :
    exchangePair s (exchangePair t p) = exchangePair (s \ t ∪ t \ s) p := by
  apply Prod.ext <;> funext i <;> by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [exchangePair, exchange, hs, ht]

 
theorem norm_square_weighted_gram_le {I : Type*} (s : Finset I) (w : I → ℝ)
    (f g : I → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖∑ i ∈ s, (w i : ℂ) * (f i * star (g i))‖ ^ 2 ≤
      (∑ i ∈ s, w i * ‖f i‖ ^ 2) * (∑ i ∈ s, w i * ‖g i‖ ^ 2) := by
  let a := fun i => √(w i) * ‖f i‖
  let b := fun i => √(w i) * ‖g i‖
  have h0 : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hx : ‖∑ i ∈ s, (w i : ℂ) * (f i * star (g i))‖ ≤ ∑ i ∈ s, a i * b i := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i hi
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi),
      norm_star, a, b]
    nth_rw 1 [← Real.sq_sqrt (hw i hi)]
    ring
  have ha : (∑ i ∈ s, (a i)^2) = ∑ i ∈ s, w i * ‖f i‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [a, mul_pow, Real.sq_sqrt (hw i hi)]
  have hb : (∑ i ∈ s, (b i)^2) = ∑ i ∈ s, w i * ‖g i‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [b, mul_pow, Real.sq_sqrt (hw i hi)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  rw [ha, hb] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans hcs

open scoped symmDiff

 
noncomputable def swapAverage {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (p : (I → S) × (I → S)) : ℂ :=
  (∑ s : Finset I, f (exchangePair s p)) / (Fintype.card (Finset I) : ℂ)

theorem swapAverage_exchangePair {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (s : Finset I) (p : (I → S) × (I → S)) :
    swapAverage f (exchangePair s p) = swapAverage f p := by
  unfold swapAverage
  congr 1
  let e : Finset I ≃ Finset I := (symmDiff_left_involutive s).toPerm _
  apply Fintype.sum_equiv e
  intro t
  change f (exchangePair t (exchangePair s p)) = f (exchangePair (t ∆ s) p)
  rw [exchangePair_comp, Finset.symmDiff_def]

 
theorem swap_inner_eq_gram {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : ((I → S) × (I → S)) → ℝ)
    (f g : ((I → S) × (I → S)) → ℂ)
    (hw : ∀ s p, w (exchangePair s p) = w p) :
    (∑ p, (w p : ℂ) * (f p * star (swapAverage g p))) =
      ∑ p, (w p : ℂ) * (swapAverage f p * star (swapAverage g p)) := by
  classical
  let J := (I → S) × (I → S)
  have hstep (s : Finset I) :
      (∑ p : J, (w p : ℂ) * (f (exchangePair s p) * star (swapAverage g p))) =
      ∑ p : J, (w p : ℂ) * (f p * star (swapAverage g p)) := by
    let e : J ≃ J := (exchangePair_involutive s).toPerm _
    apply Fintype.sum_equiv e
    intro p
    change (w p : ℂ) * (f (exchangePair s p) * star (swapAverage g p)) =
      (w (exchangePair s p) : ℂ) * (f (exchangePair s p) * star (swapAverage g (exchangePair s p)))
    rw [hw, swapAverage_exchangePair]
  let N : ℂ := Fintype.card (Finset I)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  symm
  calc
    _ = (∑ p : J, ∑ s : Finset I,
           (w p : ℂ) * (f (exchangePair s p) * star (swapAverage g p))) / N := by
      rw [div_eq_mul_inv]
      
      change (∑ p : J, (w p : ℂ) *
          (((∑ s : Finset I, f (exchangePair s p)) * N⁻¹) * star (swapAverage g p))) = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ((∑ s : Finset I, f (exchangePair s p)) *
            ((w p : ℂ) * star (swapAverage g p))) * N⁻¹ := by ring
        _ = (∑ s : Finset I, (w p : ℂ) *
            (f (exchangePair s p) * star (swapAverage g p))) * N⁻¹ := by
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [hstep]
      (simp [N, nsmul_eq_mul]; rfl)

 
theorem swap_inner_cauchy_schwarz {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : ((I → S) × (I → S)) → ℝ)
    (f g : ((I → S) × (I → S)) → ℂ)
    (hw : ∀ s p, w (exchangePair s p) = w p) (h0 : ∀ p, 0 ≤ w p) :
    ‖∑ p, (w p : ℂ) * (f p * star (swapAverage g p))‖ ^ 2 ≤
      (∑ p, w p * ‖swapAverage f p‖ ^ 2) *
      (∑ p, w p * ‖swapAverage g p‖ ^ 2) := by
  rw [swap_inner_eq_gram w f g hw]
  exact norm_square_weighted_gram_le _ w _ _ (fun p _ => h0 p)

 
theorem prod_pair_weight_exchange_invariant {I S : Type*}
    [Fintype I] [DecidableEq I] (w : I → S → ℝ)
    (s : Finset I) (p : (I → S) × (I → S)) :
    (∏ i, w i ((exchangePair s p).1 i) * w i ((exchangePair s p).2 i)) =
      ∏ i, w i (p.1 i) * w i (p.2 i) := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [exchangePair, exchange, hi, mul_comm]

end Green17
end

-- Green17/TernaryPath.lean
section
namespace Green17

abbrev Sym3 := Fin 3
abbrev Triple (A : Type*) := A × A × A

 
def ternaryAtomSupport (x y z : Sym3) : Prop :=
  (y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)

instance (x y z : Sym3) : Decidable (ternaryAtomSupport x y z) :=
  inferInstanceAs (Decidable ((y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)))

 
def path3 {L X Y : Type*} (R : L → X → Y → Prop) (l : Triple L) (x : X) (y : Y) : Prop :=
  ∃ y' : Y, ∃ x' : X, R l.1 x y' ∧ R l.2.1 x' y' ∧ R l.2.2 x' y

instance {L X Y : Type*} [Fintype X] [Fintype Y] (R : L → X → Y → Prop)
    [∀ l x y, Decidable (R l x y)] (l : Triple L) (x : X) (y : Y) :
    Decidable (path3 R l x y) :=
  inferInstanceAs (Decidable (∃ y' : Y, ∃ x' : X, R l.1 x y' ∧ R l.2.1 x' y' ∧ R l.2.2 x' y))

 
theorem first_path_full_xz :
    ∀ x z : Sym3, ∃ y : Triple Sym3, path3 (fun l x z => ternaryAtomSupport x l z) y x z := by
  decide

 
theorem first_path_x_pair_common_y :
    ∀ x x' : Sym3, ∃ (y : Triple Sym3) (z z' : Sym3),
      path3 (fun l x z => ternaryAtomSupport x l z) y x z ∧
      path3 (fun l x z => ternaryAtomSupport x l z) y x' z' := by
  decide

def firstPath (x : Sym3) (y : Triple Sym3) (z : Sym3) : Prop :=
  path3 (fun l x z => ternaryAtomSupport x l z) y x z

def secondPath (x : Sym3) (y : Triple Sym3) (z : Triple Sym3) : Prop :=
  path3 (fun l x y => firstPath x y l) z x y

theorem second_path_full_xy (x : Sym3) (y : Triple Sym3)
    (hy : ∃ a z : Sym3, firstPath a y z) : ∃ z : Triple Sym3, secondPath x y z := by
  obtain ⟨a,za,ha⟩ := hy
  obtain ⟨y',zx,zx',h1,h2⟩ := first_path_x_pair_common_y x a
  exact ⟨(zx,zx',za), y', a, h1, h2, ha⟩

 
theorem third_path_symmetric_support (a b : Sym3) :
    ∃ y : Triple Sym3, ∃ z : Triple Sym3,
      path3 (fun l y z => secondPath l y z) (a,a,b) y z ∧
      path3 (fun l y z => secondPath l y z) (b,a,a) y z := by
  obtain ⟨ya,hya⟩ := first_path_full_xz a 0
  obtain ⟨yb,hyb⟩ := first_path_full_xz b 0
  obtain ⟨z',hz'⟩ := second_path_full_xy a yb ⟨b,0,hyb⟩
  have hA : secondPath a ya (0,0,0) := ⟨ya,a,hya,hya,hya⟩
  have hB : secondPath b yb (0,0,0) := ⟨yb,b,hyb,hyb,hyb⟩
  exact ⟨yb,(0,0,0), ⟨z',yb,hz',hz',hB⟩, ⟨(0,0,0),ya,hB,hA,hA⟩⟩

end Green17
end

-- Green17/BoxNorm.lean
section
open scoped BigOperators
namespace Green17

 
noncomputable def rectGram {X Y : Type*} [Fintype Y]
    (v : Y → ℝ) (f g : X → Y → ℂ) (x x' : X) : ℂ :=
  ∑ y, (v y : ℂ) * (f x y * star (g x' y))

 
noncomputable def rectEnergy {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ) : ℝ :=
  ∑ x, ∑ x', u x * u x' * ‖rectGram v f g x x'‖ ^ 2

 
theorem rectEnergy_cast_eq_column {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ) :
    (rectEnergy u v f g : ℂ) =
      ∑ y, ∑ y', ((v y * v y' : ℝ) : ℂ) *
        (rectGram u (Function.swap f) (Function.swap f) y y' *
          star (rectGram u (Function.swap g) (Function.swap g) y y')) := by
  classical
  let T (x x' : X) (y y' : Y) :=
    ((u x : ℂ) * (u x' : ℂ) * (v y : ℂ) * (v y' : ℂ)) *
      (f x y * star (f x y') * star (g x' y) * g x' y')
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    exact mul_comm _ _
  calc
    _ = ∑ x, ∑ x', ∑ y, ∑ y', T x x' y y' := by
      simp only [rectEnergy, Complex.ofReal_sum, Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      simp only [hsq, rectGram, star_sum, star_mul, star_star, hstar,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro y' _
      dsimp [T]
      ring
    _ = ∑ y, ∑ y', ∑ x, ∑ x', T x x' y y' := by
      calc
        _ = ∑ x, ∑ y, ∑ x', ∑ y', T x x' y y' := by
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y, ∑ x, ∑ x', ∑ y', T x x' y y' := Finset.sum_comm
        _ = ∑ y, ∑ x, ∑ y', ∑ x', T x x' y y' := by
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro y' _
      simp only [rectGram, Function.swap, star_sum, star_mul, hstar, star_star,
        Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      dsimp [T]
      ring

theorem rectEnergy_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ rectEnergy u v f g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
    mul_nonneg (mul_nonneg (hu x) (hu x')) (sq_nonneg _)

 
theorem rectEnergy_mixed_sq_le {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    rectEnergy u v f g ^ 2 ≤ rectEnergy u v f f * rectEnergy u v g g := by
  let w (p : Y × Y) := v p.1 * v p.2
  let F (p : Y × Y) := rectGram u (Function.swap f) (Function.swap f) p.1 p.2
  let G (p : Y × Y) := rectGram u (Function.swap g) (Function.swap g) p.1 p.2
  have hg := norm_square_weighted_gram_le (Finset.univ : Finset (Y × Y)) w F G
    (fun p _ => mul_nonneg (hv p.1) (hv p.2))
  have H (a b : X → Y → ℂ) :
      (rectEnergy u v a b : ℂ) =
      ∑ p : Y × Y, (w p : ℂ) *
        (rectGram u (Function.swap a) (Function.swap a) p.1 p.2 *
          star (rectGram u (Function.swap b) (Function.swap b) p.1 p.2)) := by
    rw [Fintype.sum_prod_type]
    exact rectEnergy_cast_eq_column u v a b
  have Hdiag (a : X → Y → ℂ) :
      rectEnergy u v a a =
        ∑ p : Y × Y, w p * ‖rectGram u (Function.swap a) (Function.swap a) p.1 p.2‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [H]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]; ring
  change ‖∑ p : Y × Y, (w p : ℂ) * (F p * star (G p))‖ ^ 2 ≤
      (∑ p : Y × Y, w p * ‖F p‖ ^ 2) * (∑ p : Y × Y, w p * ‖G p‖ ^ 2) at hg
  rw [← H f g] at hg
  simpa only [F, G, ← Hdiag, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rectEnergy_nonneg u v f g hu)] using hg

 
noncomputable def rectBox {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f₁ f₂ f₃ f₄ : X → Y → ℂ) : ℂ :=
  ∑ p : X × X, ((u p.1 * u p.2 : ℝ) : ℂ) *
    (rectGram v f₁ f₃ p.1 p.2 * star (rectGram v f₄ f₂ p.1 p.2))

theorem rectBox_sq_le {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f₁ f₂ f₃ f₄ : X → Y → ℂ)
    (hu : ∀ x, 0 ≤ u x) :
    ‖rectBox u v f₁ f₂ f₃ f₄‖ ^ 2 ≤
      rectEnergy u v f₁ f₃ * rectEnergy u v f₄ f₂ := by
  let w (p : X × X) := u p.1 * u p.2
  let F (p : X × X) := rectGram v f₁ f₃ p.1 p.2
  let G (p : X × X) := rectGram v f₄ f₂ p.1 p.2
  have h := norm_square_weighted_gram_le (Finset.univ : Finset (X × X)) w F G
    (fun p _ => mul_nonneg (hu p.1) (hu p.2))
  simpa only [rectBox, rectEnergy, w, F, G, Fintype.sum_prod_type] using h

 
theorem rectBox_fourth_le {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f₁ f₂ f₃ f₄ : X → Y → ℂ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    ‖rectBox u v f₁ f₂ f₃ f₄‖ ^ 4 ≤
      rectEnergy u v f₁ f₁ * rectEnergy u v f₂ f₂ *
        rectEnergy u v f₃ f₃ * rectEnergy u v f₄ f₄ := by
  calc
    _ = (‖rectBox u v f₁ f₂ f₃ f₄‖ ^ 2) ^ 2 := by ring
    _ ≤ (rectEnergy u v f₁ f₃ * rectEnergy u v f₄ f₂) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (rectBox_sq_le u v f₁ f₂ f₃ f₄ hu) 2
    _ = rectEnergy u v f₁ f₃ ^ 2 * rectEnergy u v f₄ f₂ ^ 2 := by rw [mul_pow]
    _ ≤ (rectEnergy u v f₁ f₁ * rectEnergy u v f₃ f₃) *
          (rectEnergy u v f₄ f₄ * rectEnergy u v f₂ f₂) :=
      mul_le_mul (rectEnergy_mixed_sq_le u v f₁ f₃ hu hv)
        (rectEnergy_mixed_sq_le u v f₄ f₂ hu hv) (sq_nonneg _)
        (mul_nonneg (rectEnergy_nonneg u v f₁ f₁ hu) (rectEnergy_nonneg u v f₃ f₃ hu))
    _ = _ := by ring

end Green17
end

-- Green17/PathCorrelation.lean
section
open scoped BigOperators
namespace Green17

noncomputable def forwardKernel {Y Z : Type*} [Fintype Z]
    (q : Z → ℝ) (K : Y → Z → ℂ) (h : Z → ℂ) (y : Y) : ℂ :=
  ∑ z, (q z : ℂ) * (K y z * h z)

noncomputable def adjointKernel {Y Z : Type*} [Fintype Y]
    (p : Y → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (z : Z) : ℂ :=
  ∑ y, (p y : ℂ) * (star (K y z) * g y)

 
theorem kernel_weighted_adjoint {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (h : Z → ℂ) :
    (∑ y, (p y : ℂ) * (forwardKernel q K h y * star (g y))) =
      ∑ z, (q z : ℂ) * (h z * star (adjointKernel p K g z)) := by
  classical
  unfold forwardKernel adjointKernel
  have hc (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_sum, star_mul, star_star, hc]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ring

 
theorem kernel_path_first_square {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (h : Z → ℂ)
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖∑ y, (p y : ℂ) * (forwardKernel q K h y * star (g y))‖ ^ 2 ≤
      ∑ z, q z * ‖adjointKernel p K g z‖ ^ 2 := by
  rw [kernel_weighted_adjoint]
  have hx := norm_square_weighted_gram_le Finset.univ q h (adjointKernel p K g)
    (fun z _ => hq0 z)
  have h₁ : (∑ z, q z * ‖h z‖^2) ≤ 1 := by
    calc
      _ ≤ ∑ z, q z := Finset.sum_le_sum fun z _ => by
        have hz := pow_le_pow_left₀ (norm_nonneg _) (hh z) 2
        simpa using mul_le_mul_of_nonneg_left hz (hq0 z)
      _ = 1 := hq1
  have h₂ : 0 ≤ ∑ z, q z * ‖adjointKernel p K g z‖ ^ 2 :=
    Finset.sum_nonneg (fun z _ => mul_nonneg (hq0 z) (sq_nonneg _))
  exact hx.trans ((mul_le_mul_of_nonneg_right h₁ h₂).trans_eq (one_mul _))

 
theorem kernel_path_second_square {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ)
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hg : ∀ y, ‖g y‖ ≤ 1) :
    (∑ z, q z * ‖adjointKernel p K g z‖ ^ 2) ^ 2 ≤
      ∑ y, p y * ‖forwardKernel q K (adjointKernel p K g) y‖ ^ 2 := by
  have he : (∑ y, (p y : ℂ) *
      (forwardKernel q K (adjointKernel p K g) y * star (g y))) =
      ((∑ z, q z * ‖adjointKernel p K g z‖ ^ 2 : ℝ) : ℂ) := by
    rw [kernel_weighted_adjoint]
    push_cast
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (adjointKernel p K g z)
  have hx := norm_square_weighted_gram_le Finset.univ p
    (forwardKernel q K (adjointKernel p K g)) g (fun y _ => hp0 y)
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hx
  have h₁ : (∑ y, p y * ‖g y‖^2) ≤ 1 := by
    calc
      _ ≤ ∑ y, p y := Finset.sum_le_sum fun y _ => by
        have hy := pow_le_pow_left₀ (norm_nonneg _) (hg y) 2
        simpa using mul_le_mul_of_nonneg_left hy (hp0 y)
      _ = 1 := hp1
  have h₂ : 0 ≤ ∑ y, p y * ‖forwardKernel q K (adjointKernel p K g) y‖ ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hp0 y) (sq_nonneg _))
  exact hx.trans ((mul_le_mul_of_nonneg_left h₁ h₂).trans_eq (mul_one _))

 
theorem kernel_three_edge_path {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (h : Z → ℂ)
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1)
    (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖∑ y, (p y : ℂ) * (forwardKernel q K h y * star (g y))‖ ^ 4 ≤
      ∑ y, p y * ‖forwardKernel q K (adjointKernel p K g) y‖ ^ 2 := by
  have h1 := kernel_path_first_square p q K g h hq0 hq1 hh
  have h2 := kernel_path_second_square p q K g hp0 hp1 hg
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [← pow_mul] at h3
  exact h3.trans h2

 
theorem adjointKernel_norm_le_one {Y Z : Type*} [Fintype Y]
    (p : Y → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ)
    (hp : ∀ y, 0 ≤ p y) (hg : ∀ y, ‖g y‖ ≤ 1)
    (hc : ∀ z, ∑ y, p y * ‖K y z‖ ≤ 1)
    (z : Z) : ‖adjointKernel p K g z‖ ≤ 1 := by
  unfold adjointKernel
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans (hc z))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp y),
    norm_star, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (hp y) (norm_nonneg _)) (hg y)

 
theorem kernel_path_terminal_identity {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) :
    (∑ y, (p y : ℂ) *
      (forwardKernel q K (adjointKernel p K
        (forwardKernel q K (adjointKernel p K g))) y * star (g y))) =
      ((∑ y, p y * ‖forwardKernel q K (adjointKernel p K g) y‖^2 : ℝ) : ℂ) := by
  let L := adjointKernel p K g
  let A := forwardKernel q K L
  rw [kernel_weighted_adjoint]
  change (∑ z, (q z : ℂ) * (adjointKernel p K A z * star (L z))) = _
  have hh := kernel_weighted_adjoint p q K A L
  change (∑ y, (p y : ℂ) * (A y * star (A y))) =
    ∑ z, (q z : ℂ) * (L z * star (adjointKernel p K A z)) at hh
  have he := congrArg star hh
  have hc (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_sum, star_mul, star_star, hc] at he
  rw [show (∑ z, (q z : ℂ) * (adjointKernel p K A z * star (L z))) =
      ∑ z, (adjointKernel p K A z * star (L z)) * (q z : ℂ) by
    apply Finset.sum_congr rfl
    intro z _
    ring, ← he]
  push_cast
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm (A y * star (A y))]
  congr 1
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (A y)

 
theorem kernel_path_correlation_transfer {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (h : Z → ℂ)
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1)
    (hc : ∀ z, ∑ y, p y * ‖K y z‖ ≤ 1)
    (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ∃ h' : Z → ℂ, (∀ z, ‖h' z‖ ≤ 1) ∧
      ‖∑ y, (p y : ℂ) * (forwardKernel q K h y * star (g y))‖ ^ 4 ≤
        ‖∑ y, (p y : ℂ) * (forwardKernel q K
          (adjointKernel p K (forwardKernel q K h')) y * star (g y))‖ := by
  refine ⟨adjointKernel p K g, adjointKernel_norm_le_one p K g hp0 hg hc, ?_⟩
  rw [kernel_path_terminal_identity, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hp0 y) (sq_nonneg _))]
  exact kernel_three_edge_path p q K g h hp0 hp1 hq0 hq1 hg hh

 
noncomputable def path3Mass {L X Y : Type*} [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (l : Triple L) (x : X) (y : Y) : ℝ :=
  ∑ y', ∑ x', w l.1 x y' * w l.2.1 x' y' * w l.2.2 x' y /
    (q y' * p x')

 
theorem path3Mass_pos_of_support {L X Y : Type*} [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (l : Triple L) (x : X) (y : Y)
    (hs : path3 (fun l x y => 0 < w l x y) l x y) :
    0 < path3Mass w p q l x y := by
  classical
  obtain ⟨y',x',h1,h2,h3⟩ := hs
  unfold path3Mass
  have h0 (v : Y) (u : X) : 0 ≤
      w l.1 x v * w l.2.1 u v * w l.2.2 u y / (q v * p u) :=
    div_nonneg (mul_nonneg (mul_nonneg (hw _ _ _) (hw _ _ _)) (hw _ _ _))
      (mul_nonneg (hq _).le (hp _).le)
  have hh : 0 < w l.1 x y' * w l.2.1 x' y' * w l.2.2 x' y / (q y' * p x') :=
    div_pos (mul_pos (mul_pos h1 h2) h3) (mul_pos (hq _) (hp _))
  have hf : 0 < (∑ u : X, w l.1 x y' * w l.2.1 u y' * w l.2.2 u y / (q y' * p u)) :=
    hh.trans_le (Finset.single_le_sum (fun u _ => h0 y' u) (Finset.mem_univ x'))
  exact hf.trans_le (Finset.single_le_sum
    (fun v _ => Finset.sum_nonneg (fun u _ => h0 v u)) (Finset.mem_univ y'))

end Green17
end

-- Green17/BoxAverage.lean
section
open scoped BigOperators
namespace Green17

 
theorem sum_sq_le_sum_mul_sum_of_pointwise {J : Type*} (s : Finset J)
    (w a b c : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (ha : ∀ j ∈ s, 0 ≤ a j)
    (hb : ∀ j ∈ s, 0 ≤ b j) (hc : ∀ j ∈ s, 0 ≤ c j)
    (h : ∀ j ∈ s, a j ^ 2 ≤ b j * c j) :
    (∑ j ∈ s, w j * a j) ^ 2 ≤
      (∑ j ∈ s, w j * b j) * (∑ j ∈ s, w j * c j) := by
  let B := fun j => √(w j * b j)
  let C := fun j => √(w j * c j)
  have hB (j) (hj : j ∈ s) : B j ^ 2 = w j * b j := Real.sq_sqrt (mul_nonneg (hw j hj) (hb j hj))
  have hC (j) (hj : j ∈ s) : C j ^ 2 = w j * c j := Real.sq_sqrt (mul_nonneg (hw j hj) (hc j hj))
  have hloc : ∀ j ∈ s, w j * a j ≤ B j * C j := by
    intro j hj
    have hp : (w j * a j) ^ 2 ≤ (B j * C j) ^ 2 := by
      rw [mul_pow, mul_pow, hB j hj, hC j hj]
      calc
        _ ≤ w j ^ 2 * (b j * c j) := mul_le_mul_of_nonneg_left (h j hj) (sq_nonneg _)
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hp
  have hn : 0 ≤ ∑ j ∈ s, w j * a j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (ha j hj)
  calc
    _ ≤ (∑ j ∈ s, B j * C j) ^ 2 := pow_le_pow_left₀ hn (Finset.sum_le_sum hloc) 2
    _ ≤ (∑ j ∈ s, B j ^ 2) * (∑ j ∈ s, C j ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s B C
    _ = _ := by
      rw [Finset.sum_congr rfl hB, Finset.sum_congr rfl hC]

 
theorem rectEnergy_average_mixed_sq_le {J X Y : Type*} [Fintype X] [Fintype Y]
    (s : Finset J) (w : J → ℝ) (u : J → X → ℝ) (v : J → Y → ℝ)
    (f g : J → X → Y → ℂ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y) :
    (∑ j ∈ s, w j * rectEnergy (u j) (v j) (f j) (g j)) ^ 2 ≤
      (∑ j ∈ s, w j * rectEnergy (u j) (v j) (f j) (f j)) *
      (∑ j ∈ s, w j * rectEnergy (u j) (v j) (g j) (g j)) :=
  sum_sq_le_sum_mul_sum_of_pointwise s w _ _ _ hw
    (fun j _ => rectEnergy_nonneg _ _ _ _ (hu j))
    (fun j _ => rectEnergy_nonneg _ _ _ _ (hu j))
    (fun j _ => rectEnergy_nonneg _ _ _ _ (hu j))
    (fun j _ => rectEnergy_mixed_sq_le _ _ _ _ (hu j) (hv j))

end Green17
end

-- Green17/PathLaw.lean
section
open scoped BigOperators
namespace Green17

 
noncomputable def labelledKernel {L X Y : Type*} [Fintype L]
    (w : L → X → Y → ℂ) (f : L → ℂ) (x : X) (y : Y) : ℂ :=
  ∑ l, w l x y * f l

 
theorem labelled_path_three_edges {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (w : L → X → Y → ℝ) (f : L → ℂ) (h : Y → ℂ) (x : X) :
    forwardKernel q (labelledKernel (fun l x y => (w l x y : ℂ)) f)
      (adjointKernel p (labelledKernel (fun l x y => (w l x y : ℂ)) f)
        (forwardKernel q (labelledKernel (fun l x y => (w l x y : ℂ)) f) h)) x =
      ∑ y₁ : Y, ∑ x₂ : X, ∑ y₂ : Y,
        ((q y₁ * p x₂ * q y₂ : ℝ) : ℂ) *
          ((∑ a : L, ∑ b : L, ∑ c : L,
            ((w a x y₁ * w b x₂ y₁ * w c x₂ y₂ : ℝ) : ℂ) *
              (f a * star (f b) * f c)) * h y₂) := by
  classical
  unfold forwardKernel adjointKernel labelledKernel
  have hc (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_sum, star_mul, hc, Complex.ofReal_mul]
  
  apply Finset.sum_congr rfl
  intro y₁ _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x₂ _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y₂ _
  have hprod :
      (∑ a : L, (w a x y₁ : ℂ) * f a) *
      (∑ b : L, star (f b) * (w b x₂ y₁ : ℂ)) *
      (∑ c : L, (w c x₂ y₂ : ℂ) * f c) =
      ∑ a : L, ∑ b : L, ∑ c : L,
        (w a x y₁ : ℂ) * (w b x₂ y₁ : ℂ) * (w c x₂ y₂ : ℂ) *
          (f a * star (f b) * f c) := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [← hprod]
  ring

 
theorem sum_two_words_prod {I X Y R : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    [CommSemiring R] (k : I → X → Y → R) :
    (∑ x : I → X, ∑ y : I → Y, ∏ i, k i (x i) (y i)) =
      ∏ i, ∑ x : X, ∑ y : Y, k i x y := by
  classical
  calc
    _ = ∑ x : I → X, ∏ i, ∑ y : Y, k i (x i) y := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Fintype.prod_sum (fun i y => k i (x i) y)).symm
    _ = _ := (Fintype.prod_sum (fun i x => ∑ y, k i x y)).symm

 
theorem path3Mass_tensor {I L X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (w : I → L → X → Y → ℝ) (p : I → X → ℝ) (q : I → Y → ℝ)
    (l : Triple (I → L)) (x : I → X) (y : I → Y) :
    path3Mass (fun l' x' y' => ∏ i, w i (l' i) (x' i) (y' i))
      (fun x' => ∏ i, p i (x' i)) (fun y' => ∏ i, q i (y' i)) l x y =
        ∏ i, path3Mass (w i) (p i) (q i) (l.1 i,l.2.1 i,l.2.2 i) (x i) (y i) := by
  classical
  unfold path3Mass
  calc
    _ = ∑ b : I → Y, ∑ a : I → X, ∏ i,
        w i (l.1 i) (x i) (b i) * w i (l.2.1 i) (a i) (b i) *
          w i (l.2.2 i) (a i) (y i) / (q i (b i) * p i (a i)) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_div_distrib]
      simp only [Finset.prod_mul_distrib]
    _ = _ := sum_two_words_prod (fun i (b : Y) (a : X) =>
      w i (l.1 i) (x i) b * w i (l.2.1 i) a b * w i (l.2.2 i) a (y i) / (q i b * p i a))

 
theorem path3_density_factor (p₀ p₁ q₀ q₁ e₀ e₁ e₂ : ℝ)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) :
    p₀ * q₀ * p₁ * q₁ *
        ((e₀ / (p₀*q₀)) * (e₁ / (p₁*q₀)) * (e₂ / (p₁*q₁))) =
      e₀ * e₁ * e₂ / (q₀*p₁) := by
  field_simp

 
theorem sum_conditioned_edge_mass {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (x : X)
    (hp : 0 < p x) (hm : ∑ l, ∑ y, w l x y = p x) :
    ∑ l, ∑ y, w l x y / p x = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hm, mul_inv_cancel₀ hp.ne']

 
theorem consecutive_path_retains_first_edge {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y)
    (a : L) (x : X) (y : Y) :
    (∑ b : L, ∑ x' : X, ∑ c : L, ∑ y' : Y,
      w a x y * (w b x' y / q y) * (w c x' y' / p x')) = w a x y := by
  have hpN (x' : X) : (∑ c : L, ∑ y' : Y, w c x' y' / p x') = 1 :=
    sum_conditioned_edge_mass w p x' (hp x') (hpM x')
  have hqN : (∑ b : L, ∑ x' : X, w b x' y / q y) = 1 :=
    sum_conditioned_edge_mass (fun l y' x' => w l x' y') q y (hq y) (hqM y)
  simp_rw [← Finset.mul_sum, hpN, mul_one]
  simp_rw [← Finset.mul_sum, hqN, mul_one]

end Green17
end

-- Green17/PathBridge.lean
section
open scoped BigOperators
namespace Green17

noncomputable def marginalDensity {L X Y : Type*}
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) (a : L) (x : X) (y : Y) : ℝ :=
  w a x y / (p x * q y)

private lemma commute_two {Y Z T : Type*} [Fintype Y] [Fintype Z] [Fintype T]
    (j : Y → Z → T → ℂ) :
    (∑ y, ∑ z, ∑ t, j y z t) = ∑ t, ∑ y, ∑ z, j y z t := by
  calc
    _ = ∑ y, ∑ t, ∑ z, j y z t := by
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

set_option maxHeartbeats 800000 in
lemma commute_two_with_four {Y Z B C D E : Type*}
    [Fintype Y] [Fintype Z] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (k : Y → Z → B → C → D → E → ℂ) :
    (∑ y, ∑ z, ∑ b, ∑ c, ∑ d, ∑ e, k y z b c d e) =
      ∑ b, ∑ c, ∑ d, ∑ e, ∑ y, ∑ z, k y z b c d e := by
  classical
  calc
    _ = ∑ b, ∑ y, ∑ z, ∑ c, ∑ d, ∑ e, k y z b c d e :=
      commute_two (fun y z b => ∑ c, ∑ d, ∑ e, k y z b c d e)
    _ = ∑ b, ∑ c, ∑ y, ∑ z, ∑ d, ∑ e, k y z b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      exact commute_two (fun y z c => ∑ d, ∑ e, k y z b c d e)
    _ = ∑ b, ∑ c, ∑ d, ∑ y, ∑ z, ∑ e, k y z b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      exact commute_two (fun y z d => ∑ e, k y z b c d e)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      exact commute_two (fun y z e => k y z b c d e)

 
theorem three_edge_path_kernel_eq_experiment {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ) :
    let K := labelledKernel (fun a x y => (marginalDensity w p q a x y : ℂ)) f
    (∑ x, (p x : ℂ) * (forwardKernel q K
        (adjointKernel p K (forwardKernel q K h)) x * star (g x))) =
      ∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
        (path3Mass w p q (a,b,c) x y : ℂ) *
          (f a * star (f b) * f c * star (g x) * h y) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  rw [labelled_path_three_edges]
  simp only [path3Mass, Complex.ofReal_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [commute_two_with_four (fun b a y u v z =>
    (p x : ℂ) *
      ((↑(q b * p a * q y) *
        (↑(marginalDensity w p q u x b * marginalDensity w p q v a b *
          marginalDensity w p q z a y) * (f u * star (f v) * f z) * h y)) * star (g x)))]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro y₁ _
  apply Finset.sum_congr rfl
  intro x₂ _
  have hr := congrArg (fun r : ℝ => (r : ℂ))
    (path3_density_factor (p x) (p x₂) (q y₁) (q y)
      (w a x y₁) (w b x₂ y₁) (w c x₂ y)
      (hp x) (hp x₂) (hq y₁) (hq y))
  simp only [Complex.ofReal_mul] at hr
  unfold marginalDensity
  push_cast at hr ⊢
  linear_combination (f a * star (f b) * f c * star (g x) * h y) * hr

 
theorem labelledKernel_density_column_le {L X Y : Type*}
    [Fintype L] [Fintype X]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hm : ∀ y, ∑ l, ∑ x, w l x y = q y)
    (f : L → ℂ) (hf : ∀ l, ‖f l‖ ≤ 1) (y : Y) :
    ∑ x, p x * ‖labelledKernel (fun a x z => (marginalDensity w p q a x z : ℂ)) f x y‖ ≤ 1 := by
  have hlocal (x : X) :
      ‖labelledKernel (fun a x z => (marginalDensity w p q a x z : ℂ)) f x y‖ ≤
        ∑ l, w l x y / (p x * q y) := by
    unfold labelledKernel
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have h0 := div_nonneg (hw l x y) (mul_nonneg (hp x).le (hq y).le)
    simp only [marginalDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (hf l)
  calc
    _ ≤ ∑ x, p x * ∑ l, w l x y / (p x * q y) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlocal x) (hp x).le
    _ = ∑ x, ∑ l, w l x y / q y := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro l _
      field_simp [(hp x).ne',(hq y).ne']
    _ = ∑ l, ∑ x, w l x y / q y := Finset.sum_comm
    _ = 1 := sum_conditioned_edge_mass (fun l y' x => w l x y') q y (hq y) (hm y)

 
theorem one_edge_kernel_eq_experiment {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ) :
    let K := labelledKernel (fun a x y => (marginalDensity w p q a x y : ℂ)) f
    (∑ x, (p x : ℂ) * (forwardKernel q K h x * star (g x))) =
      ∑ x, ∑ y, ∑ a, (w a x y : ℂ) * (f a * star (g x) * h y) := by
  dsimp only
  unfold forwardKernel labelledKernel marginalDensity
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_div, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  have hx : (p x : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
  have hy : (q y : ℂ) ≠ 0 := by exact_mod_cast (hq y).ne'
  field_simp [hx, hy]

 
theorem three_edge_path_correlation {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1)
    (hm : ∀ y, ∑ l, ∑ x, w l x y = q y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ)
    (hf : ∀ l, ‖f l‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ y, ‖h y‖ ≤ 1) :
    ∃ h' : Y → ℂ, (∀ y, ‖h' y‖ ≤ 1) ∧
      ‖∑ x, ∑ y, ∑ a, (w a x y : ℂ) * (f a * star (g x) * h y)‖^4 ≤
        ‖∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
          (path3Mass w p q (a,b,c) x y : ℂ) *
            (f a * star (f b) * f c * star (g x) * h' y)‖ := by
  let K := labelledKernel (fun a x y => (marginalDensity w p q a x y : ℂ)) f
  obtain ⟨h', h'1, h'cor⟩ := kernel_path_correlation_transfer p q K g h
    (fun x => (hp x).le) hp1 (fun y => (hq y).le) hq1
    (labelledKernel_density_column_le w p q hw hp hq hm f hf) hg hh
  refine ⟨h', h'1, ?_⟩
  have ha := one_edge_kernel_eq_experiment w p q hp hq f g h
  have hb := three_edge_path_kernel_eq_experiment w p q hp hq f g h'
  change (∑ x, (p x : ℂ) * (forwardKernel q K h x * star (g x))) = _ at ha
  change (∑ x, (p x : ℂ) *
    (forwardKernel q K (adjointKernel p K (forwardKernel q K h')) x * star (g x))) = _ at hb
  rwa [← ha, ← hb]

end Green17
end

-- Green17/PathNormalization.lean
section
open scoped BigOperators
namespace Green17

theorem edge_le_left_marginal {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (hw : ∀ l x y, 0 ≤ w l x y)
    (hm : ∀ x, ∑ l, ∑ y, w l x y = p x) (l : L) (x : X) (y : Y) :
    w l x y ≤ p x := by
  classical
  rw [← hm]
  have hy : w l x y ≤ ∑ y', w l x y' :=
    Finset.single_le_sum (fun a _ => hw l x a) (Finset.mem_univ y)
  exact hy.trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hw a x b)
    (Finset.mem_univ l))

 
theorem incident_scale_sum {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (hw : ∀ l x y, 0 ≤ w l x y)
    (hm : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (l : L) (x : X) (y : Y) (c : ℝ) :
    (w l x y / c) * (∑ k, ∑ z, w k x z / p x) = w l x y / c := by
  have hp : 0 ≤ p x := (hw l x y).trans (edge_le_left_marginal w p hw hm l x y)
  rcases hp.eq_or_lt with hz | hpos
  · have he : w l x y = 0 :=
      le_antisymm ((edge_le_left_marginal w p hw hm l x y).trans_eq hz.symm) (hw l x y)
    simp [he]
  · rw [sum_conditioned_edge_mass w p x hpos (hm x), mul_one]

 
theorem consecutive_path_retains_first_edge_zero_ok {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y)
    (a : L) (x : X) (y : Y) :
    (∑ b : L, ∑ x' : X, ∑ c : L, ∑ y' : Y,
      w a x y * (w b x' y / q y) * (w c x' y' / p x')) = w a x y := by
  have ht (b : L) (x' : X) :
      (∑ c : L, ∑ y' : Y, (w b x' y / q y) * (w c x' y' / p x')) =
        w b x' y / q y := by
    simp only [← Finset.mul_sum]
    exact incident_scale_sum w p hw hpM b x' y (q y)
  simp only [mul_assoc, ← Finset.mul_sum] at *
  have H : w a x y * (∑ b : L, ∑ x' : X, w b x' y / q y) = w a x y := by
    simpa using incident_scale_sum (fun l y x => w l x y) q (fun l y x => hw l x y)
      hqM a y x 1
  simp_rw [ht]
  exact H

 
theorem path3Mass_first_pair_marginal {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y) (a : L) (x : X) :
    (∑ b : L, ∑ c : L, ∑ z : Y, path3Mass w p q (a,b,c) x z) =
      ∑ y : Y, w a x y := by
  let F (b c : L) (z y : Y) (x' : X) :=
    w a x y * (w b x' y / q y) * (w c x' z / p x')
  calc
    _ = ∑ b, ∑ c, ∑ z, ∑ y, ∑ x', F b c z y x' := by
      unfold path3Mass
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun x' _ => ?_
      simp only [F, div_eq_mul_inv, mul_inv]
      ring
    _ = ∑ b, ∑ c, ∑ y, ∑ z, ∑ x', F b c z y x' :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ b, ∑ y, ∑ c, ∑ z, ∑ x', F b c z y x' :=
      Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ y, ∑ b, ∑ c, ∑ z, ∑ x', F b c z y x' := Finset.sum_comm
    _ = ∑ y, ∑ b, ∑ c, ∑ x', ∑ z, F b c z y x' :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ y, ∑ b, ∑ x', ∑ c, ∑ z, F b c z y x' :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun y _ =>
      consecutive_path_retains_first_edge_zero_ok w p q hw hpM hqM a x y

theorem path3Mass_total_eq {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y) :
    (∑ l : Triple L, ∑ x : X, ∑ y : Y, path3Mass w p q l x y) =
      ∑ l : L, ∑ x : X, ∑ y : Y, w l x y := by
  calc
    _ = ∑ a : L, ∑ b : L, ∑ c : L, ∑ x : X, ∑ y : Y,
        path3Mass w p q (a,b,c) x y := by simp only [Fintype.sum_prod_type, Triple]
    _ = ∑ a : L, ∑ b : L, ∑ x : X, ∑ c : L, ∑ y : Y,
        path3Mass w p q (a,b,c) x y :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : L, ∑ x : X, ∑ b : L, ∑ c : L, ∑ y : Y,
        path3Mass w p q (a,b,c) x y :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
      path3Mass_first_pair_marginal w p q hw hpM hqM a x

theorem path3Mass_reverse {L X Y : Type*} [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (a b c : L) (x : X) (z : Y) :
    path3Mass (fun l y x => w l x y) q p (c,b,a) z x =
      path3Mass w p q (a,b,c) x z := by
  unfold path3Mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x' _
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem path3Mass_last_pair_marginal {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y) (c : L) (z : Y) :
    (∑ b : L, ∑ a : L, ∑ x : X, path3Mass w p q (a,b,c) x z) =
      ∑ x : X, w c x z := by
  have h := path3Mass_first_pair_marginal (fun l y x => w l x y) q p
    (fun l y x => hw l x y) hqM hpM c z
  simp_rw [path3Mass_reverse] at h
  exact h

end Green17
end

-- Green17/PathMarginals.lean
section
open scoped BigOperators
namespace Green17

noncomputable def leftMass {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (x : X) : ℝ :=
  ∑ l, ∑ y, w l x y

noncomputable def rightMass {L X Y : Type*} [Fintype L] [Fintype X]
    (w : L → X → Y → ℝ) (y : Y) : ℝ :=
  ∑ l, ∑ x, w l x y

noncomputable def canonicalPathMass {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y] (w : L → X → Y → ℝ) :=
  path3Mass w (leftMass w) (rightMass w)

theorem canonicalPathMass_nonneg {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (l : Triple L) (x : X) (y : Y) :
    0 ≤ canonicalPathMass w l x y := by
  unfold canonicalPathMass path3Mass
  exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ =>
    div_nonneg (mul_nonneg (mul_nonneg (hw _ _ _) (hw _ _ _)) (hw _ _ _))
      (mul_nonneg
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a b v)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a u b))

theorem canonicalPathMass_pos_iff {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (l : Triple L) (x : X) (y : Y) :
    0 < canonicalPathMass w l x y ↔ path3 (fun a u v => 0 < w a u v) l x y := by
  classical
  let G (v : Y) (u : X) :=
    w l.1 x v * w l.2.1 u v * w l.2.2 u y / (rightMass w v * leftMass w u)
  have h0 (v u) : 0 ≤ G v u := by
    apply div_nonneg (mul_nonneg (mul_nonneg (hw _ _ _) (hw _ _ _)) (hw _ _ _))
    exact mul_nonneg
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a b v)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a u b)
  change (0 < ∑ v, ∑ u, G v u) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun v _ => Finset.sum_nonneg fun u _ => h0 v u)]
  simp only [Finset.sum_pos_iff_of_nonneg (fun u _ => h0 _ u), Finset.mem_univ, true_and]
  unfold path3
  refine exists_congr fun v => exists_congr fun u => ?_
  constructor
  · intro h
    have h1 : w l.1 x v ≠ 0 := by
      intro hh; simp [G, hh] at h
    have h2 : w l.2.1 u v ≠ 0 := by
      intro hh; simp [G, hh] at h
    have h3 : w l.2.2 u y ≠ 0 := by
      intro hh; simp [G, hh] at h
    exact ⟨lt_of_le_of_ne (hw _ _ _) h1.symm, lt_of_le_of_ne (hw _ _ _) h2.symm,
      lt_of_le_of_ne (hw _ _ _) h3.symm⟩
  · rintro ⟨h1,h2,h3⟩
    have hL := h2.trans_le (edge_le_left_marginal w (leftMass w) hw (fun _ => rfl) l.2.1 u v)
    have hR := h2.trans_le (edge_le_left_marginal (fun a v u => w a u v) (rightMass w)
      (fun a v u => hw a u v) (fun _ => rfl) l.2.1 v u)
    exact div_pos (mul_pos (mul_pos h1 h2) h3) (mul_pos hR hL)

theorem canonicalPathMass_total {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) :
    (∑ a : Triple L, ∑ x : X, ∑ y : Y, canonicalPathMass w a x y) = ∑ l, ∑ x, ∑ y, w l x y :=
  path3Mass_total_eq w _ _ hw (fun _ => rfl) (fun _ => rfl)

theorem leftMass_canonicalPathMass {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y] (w : L → X → Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y) (x : X) :
    leftMass (canonicalPathMass w) x = leftMass w x := by
  unfold leftMass
  simp only [Fintype.sum_prod_type, Triple]
  apply Finset.sum_congr rfl
  intro a _
  exact path3Mass_first_pair_marginal w _ _ hw (fun _ => rfl) (fun _ => rfl) a x

theorem rightMass_canonicalPathMass {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y] (w : L → X → Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y) (y : Y) :
    rightMass (canonicalPathMass w) y = rightMass w y := by
  calc
    _ = ∑ a : L, ∑ b : L, ∑ c : L, ∑ x : X, canonicalPathMass w (a,b,c) x y := by
      simp only [rightMass, Fintype.sum_prod_type, Triple]
    _ = ∑ a : L, ∑ c : L, ∑ b : L, ∑ x : X, canonicalPathMass w (a,b,c) x y :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : L, ∑ a : L, ∑ b : L, ∑ x : X, canonicalPathMass w (a,b,c) x y :=
      Finset.sum_comm
    _ = ∑ c : L, ∑ b : L, ∑ a : L, ∑ x : X, canonicalPathMass w (a,b,c) x y :=
      Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ =>
      path3Mass_last_pair_marginal w _ _ hw (fun _ => rfl) (fun _ => rfl) c y

end Green17
end

-- Green17/PathBridgeFinite.lean
section
open scoped BigOperators
namespace Green17

private theorem left_nonnegative {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (x : X) : 0 ≤ leftMass w x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _ _ _

private theorem right_nonnegative {L X Y : Type*} [Fintype L] [Fintype X]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (y : Y) : 0 ≤ rightMass w y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _ _ _

private theorem clamp_left {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (a : L) (x : X) (y : Y) :
    leftMass w x = 0 → w a x y = 0 := by
  intro h
  exact le_antisymm ((edge_le_left_marginal w _ hw (fun _ => rfl) a x y).trans_eq h) (hw _ _ _)

private theorem clamp_right {L X Y : Type*} [Fintype L] [Fintype X]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (a : L) (x : X) (y : Y) :
    rightMass w y = 0 → w a x y = 0 :=
  clamp_left (fun a y x => w a x y) (fun a y x => hw a x y) a y x

private theorem canonical_density_factor {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y)
    (x₀ x₁ : X) (y₀ y₁ : Y) (a b c : L) :
    leftMass w x₀ * rightMass w y₀ * leftMass w x₁ * rightMass w y₁ *
      (marginalDensity w (leftMass w) (rightMass w) a x₀ y₀ *
       marginalDensity w (leftMass w) (rightMass w) b x₁ y₀ *
       marginalDensity w (leftMass w) (rightMass w) c x₁ y₁) =
      w a x₀ y₀ * w b x₁ y₀ * w c x₁ y₁ /
        (rightMass w y₀ * leftMass w x₁) := by
  by_cases h₀ : leftMass w x₀ = 0
  · simp [h₀, clamp_left w hw a x₀ y₀ h₀]
  by_cases h₁ : rightMass w y₀ = 0
  · simp [h₁]
  by_cases h₂ : leftMass w x₁ = 0
  · simp [h₂]
  by_cases h₃ : rightMass w y₁ = 0
  · simp [h₃, clamp_right w hw c x₁ y₁ h₃]
  exact path3_density_factor _ _ _ _ _ _ _
    (lt_of_le_of_ne (left_nonnegative w hw x₀) (fun he => h₀ he.symm))
    (lt_of_le_of_ne (left_nonnegative w hw x₁) (fun he => h₂ he.symm))
    (lt_of_le_of_ne (right_nonnegative w hw y₀) (fun he => h₁ he.symm))
    (lt_of_le_of_ne (right_nonnegative w hw y₁) (fun he => h₃ he.symm))

theorem canonical_three_edge_kernel_eq_experiment {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ a x y, 0 ≤ w a x y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ) :
    let K := labelledKernel (fun a x y => (marginalDensity w (leftMass w) (rightMass w) a x y : ℂ)) f
    (∑ x, ((leftMass w) x : ℂ) * (forwardKernel (rightMass w) K
        (adjointKernel (leftMass w) K (forwardKernel (rightMass w) K h)) x * star (g x))) =
      ∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
        (path3Mass w (leftMass w) (rightMass w) (a,b,c) x y : ℂ) *
          (f a * star (f b) * f c * star (g x) * h y) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  rw [labelled_path_three_edges]
  simp only [path3Mass, Complex.ofReal_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [commute_two_with_four (fun b a y u v z =>
    ((leftMass w) x : ℂ) *
      ((↑((rightMass w) b * (leftMass w) a * (rightMass w) y) *
        (↑(marginalDensity w (leftMass w) (rightMass w) u x b * marginalDensity w (leftMass w) (rightMass w) v a b *
          marginalDensity w (leftMass w) (rightMass w) z a y) * (f u * star (f v) * f z) * h y)) * star (g x)))]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro y₁ _
  apply Finset.sum_congr rfl
  intro x₂ _
  have hr := congrArg (fun r : ℝ => (r : ℂ))
    (canonical_density_factor w hw x x₂ y₁ y a b c)
  simp only [Complex.ofReal_mul] at hr
  unfold marginalDensity at hr ⊢
  push_cast at hr ⊢
  linear_combination (f a * star (f b) * f c * star (g x) * h y) * hr

theorem canonical_one_edge_kernel_eq_experiment {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ a x y, 0 ≤ w a x y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ) :
    let K := labelledKernel (fun a x y => (marginalDensity w (leftMass w) (rightMass w) a x y : ℂ)) f
    (∑ x, (leftMass w x : ℂ) * (forwardKernel (rightMass w) K h x * star (g x))) =
      ∑ x, ∑ y, ∑ a, (w a x y : ℂ) * (f a * star (g x) * h y) := by
  dsimp only
  unfold forwardKernel labelledKernel marginalDensity
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_div, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hx : leftMass w x = 0
  · simp [hx, clamp_left w hw a x y hx]
  by_cases hy : rightMass w y = 0
  · simp [hy, clamp_right w hw a x y hy]
  have hx' : ((leftMass w x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  have hy' : ((rightMass w y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy
  field_simp

theorem canonical_density_column_le {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ a x y, 0 ≤ w a x y)
    (f : L → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (y : Y) :
    ∑ x, leftMass w x *
      ‖labelledKernel (fun a x z => (marginalDensity w (leftMass w) (rightMass w) a x z : ℂ)) f x y‖ ≤ 1 := by
  have hl (x : X) : 0 ≤ leftMass w x := left_nonnegative w hw x
  have hr : 0 ≤ rightMass w y := right_nonnegative w hw y
  have hlocal (x : X) :
      ‖labelledKernel (fun a x z => (marginalDensity w (leftMass w) (rightMass w) a x z : ℂ)) f x y‖ ≤
        ∑ l, w l x y / (leftMass w x * rightMass w y) := by
    unfold labelledKernel
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have h0 := div_nonneg (hw l x y) (mul_nonneg (hl x) hr)
    simp only [marginalDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (hf l)
  calc
    _ ≤ ∑ x, leftMass w x * ∑ l, w l x y / (leftMass w x * rightMass w y) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlocal x) (hl x)
    _ = ∑ x, ∑ l, w l x y / rightMass w y := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro l _
      by_cases hx : leftMass w x = 0
      · simp [hx, clamp_left w hw l x y hx]
      by_cases hy : rightMass w y = 0
      · simp [hy]
      field_simp
    _ = ∑ l, ∑ x, w l x y / rightMass w y := Finset.sum_comm
    _ ≤ 1 := by
      rcases hr.eq_or_lt with he | hpos
      · simp [he.symm]
      · rw [sum_conditioned_edge_mass (fun a y x => w a x y) (rightMass w) y hpos rfl]

 
theorem canonical_three_edge_path_correlation {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ)
    (hw : ∀ a x y, 0 ≤ w a x y) (hw₁ : (∑ a, ∑ x, ∑ y, w a x y) = 1)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ)
    (hf : ∀ l, ‖f l‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ y, ‖h y‖ ≤ 1) :
    ∃ h' : Y → ℂ, (∀ y, ‖h' y‖ ≤ 1) ∧
      ‖∑ x, ∑ y, ∑ a, (w a x y : ℂ) * (f a * star (g x) * h y)‖ ^ 4 ≤
        ‖∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
          (canonicalPathMass w (a,b,c) x y : ℂ) *
            (f a * star (f b) * f c * star (g x) * h' y)‖ := by
  let p := leftMass w
  let q := rightMass w
  let K := labelledKernel (fun a x y => (marginalDensity w p q a x y : ℂ)) f
  have hp₁ : (∑ x, p x) = 1 := by
    dsimp only [p, leftMass]
    rwa [Finset.sum_comm]
  have hq₁ : (∑ y, q y) = 1 := by
    dsimp only [q, rightMass]
    rw [Finset.sum_comm]
    simp_rw [show ∀ a : L, (∑ y, ∑ x, w a x y) = ∑ x, ∑ y, w a x y from fun _ => Finset.sum_comm]
    exact hw₁
  obtain ⟨h',hb,hcor⟩ := kernel_path_correlation_transfer p q K g h
    (left_nonnegative w hw) hp₁ (right_nonnegative w hw) hq₁
    (canonical_density_column_le w hw f hf) hg hh
  refine ⟨h',hb,?_⟩
  have ha := canonical_one_edge_kernel_eq_experiment w hw f g h
  have hb' := canonical_three_edge_kernel_eq_experiment w hw f g h'
  change (∑ x, (p x : ℂ) * (forwardKernel q K h x * star (g x))) = _ at ha
  change (∑ x, (p x : ℂ) *
    (forwardKernel q K (adjointKernel p K (forwardKernel q K h')) x * star (g x))) = _ at hb'
  change ‖_‖ ^ 4 ≤ ‖∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
          (path3Mass w p q (a,b,c) x y : ℂ) *
            (f a * star (f b) * f c * star (g x) * h' y)‖
  rwa [← ha, ← hb']

end Green17
end
