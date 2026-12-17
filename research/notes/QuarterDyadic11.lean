import Conjectures.EmberEdisonNumberTheory.BuchstabSharpPrimitiveCharacterBilinearBound

namespace QuarterFifth.Dyadic11
open Finset
open scoped Classical
noncomputable section

def energy (m l : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Ico m (m+l), ‖a n‖ ^ 2

def weight (D r : ℕ) : ℝ :=
  if D ≤ r ∧ r < 2*D then 1 / (Nat.totient r : ℝ) else 0

theorem weight_bound {D r : ℕ} (hD : 0 < D) (hr : 0 < r) :
    (Nat.totient r : ℝ) / r * |weight D r| ≤ 1 / (D : ℝ) := by
  have hp : 0 < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  unfold weight
  split
  next h =>
    rw [abs_of_pos (by positivity)]
    calc
      _ = 1 / (r : ℝ) := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h.1)
  next => simp

def block (m l n k D : ℕ) (a b : ℕ → ℂ) : ℝ :=
  ∑ r ∈ Icc 1 (2*D), |weight D r| *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
      ‖∑ x ∈ Ico m (m+l), a x * ψ x‖ * ‖∑ y ∈ Ico n (n+k), b y * ψ y‖

def factor (l k D : ℕ) : ℝ :=
  1 / (D : ℝ) * Real.sqrt ((l : ℝ) + ((2*D : ℕ) : ℝ)^2) *
    Real.sqrt ((k : ℝ) + ((2*D : ℕ) : ℝ)^2)

theorem single (m l n k D : ℕ) (a b : ℕ → ℂ) (hD : 0 < D) :
    block m l n k D a b ≤ factor l k D * (Real.sqrt (energy m l a) * Real.sqrt (energy n k b)) := by
  refine (Conjectures.EmberEdisonNumberTheory.BuchstabSharpPrimitiveCharacterBilinearBound
    m l n k (2*D) a b (weight D) (1 / (D : ℝ)) (by positivity)
    (fun _ hr => weight_bound hD (mem_Icc.mp hr).1)).trans_eq ?_
  unfold energy factor
  ring

theorem grouped {ι : Type} (T : Finset ι) (m l n k D : ℕ)
    (a b : ι → ℕ → ℂ) (hD : 0 < D) :
    ∑ i ∈ T, block m l n k D (a i) (b i) ≤ factor l k D *
      (Real.sqrt (∑ i ∈ T, energy m l (a i)) * Real.sqrt (∑ i ∈ T, energy n k (b i))) := by
  refine (sum_le_sum (s := T) (fun i _ => single m l n k D (a i) (b i) hD)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by unfold factor; positivity)
  let f := fun i => Real.sqrt (energy m l (a i))
  let g := fun i => Real.sqrt (energy n k (b i))
  have h := sum_mul_sq_le_sq_mul_sq T f g
  have ep : ∀ x y c, 0 ≤ energy x y c := by
    intro x y c
    exact sum_nonneg fun _ _ => sq_nonneg _
  simp only [f, g, Real.sq_sqrt (ep _ _ _)] at h
  apply Real.le_sqrt_of_sq_le at h
  rw [Real.sqrt_mul (sum_nonneg fun i _ => ep _ _ _)] at h
  exact h

#print axioms grouped
theorem factor_bound (l k D : ℕ) :
    factor l k D ≤ 1 / (D : ℝ) * (Real.sqrt l + 2*D) * (Real.sqrt k + 2*D) := by
  have h (x : ℕ) : Real.sqrt ((x : ℝ) + ((2*D : ℕ) : ℝ)^2) ≤ Real.sqrt x + 2*D := by
    push_cast
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) x),
      mul_nonneg (Real.sqrt_nonneg (x : ℝ)) (Nat.cast_nonneg (α := ℝ) D)]
  unfold factor
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h l) (by positivity))
    (h k) (by positivity) (by positivity)

theorem scale {ι : Type} (T : Finset ι) (m l n k D : ℕ)
    (a b : ι → ℕ → ℂ) (hD : 0 < D) (A B : ℝ)
    (ha : (∑ i ∈ T, energy m l (a i)) ≤ A)
    (hb : (∑ i ∈ T, energy n k (b i)) ≤ B) :
    ∑ i ∈ T, block m l n k D (a i) (b i) ≤
      1 / (D : ℝ) * (Real.sqrt l + 2*D) * (Real.sqrt k + 2*D) *
        (Real.sqrt A * Real.sqrt B) := by
  refine (grouped T m l n k D a b hD).trans ?_
  exact mul_le_mul (factor_bound l k D)
    (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (by positivity)
      (by positivity)) (by positivity) (by positivity)

#print axioms scale
end
end QuarterFifth.Dyadic11
