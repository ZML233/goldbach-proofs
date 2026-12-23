import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Core
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Lift
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Sieve
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.TwinPrimes.OddmarkWeightedProducts

section
open Polynomial Finset OddTwin Filter
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve
open scoped Classical Polynomial

noncomputable section
namespace FruitG1Affine.Reduction

variable {F : Type} [Field F] [Fintype F]

def gamma (b : ℕ) (Y : F[X]) : ℝ :=
  ∑ B : Fin b → F, if enc b B ∣ Y then (OddTwin.moebius F (enc b B) : ℝ) else 0

lemma gamma_bound (b : ℕ) {Y : F[X]} (hY : Y ≠ 0) :
    ‖(gamma b Y : ℂ)‖ ≤ ((monicDivisors Y).card : ℝ) := by
  let S := (univ : Finset (Fin b → F)).filter (fun B => enc b B ∣ Y)
  have hcard : S.card ≤ (monicDivisors Y).card := by
    refine card_le_card_of_injOn (enc b) (fun B hB => ?_) (fun A _ B _ h => ?_)
    · apply (mem_monicDivisors_iff hY).mpr
      exact ⟨(coords_val b B) ▸ (coords F b B).property.1, (mem_filter.mp hB).2⟩
    · apply (coords F b).injective
      apply Subtype.ext
      simpa only [coords_val] using h
  rw [Complex.norm_real, Real.norm_eq_abs, gamma, ← sum_filter]
  calc
    _ ≤ ∑ B ∈ S, |(OddTwin.moebius F (enc b B) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _B ∈ S, (1:ℝ) := by
      refine sum_le_sum fun B _ => ?_
      unfold OddTwin.moebius
      by_cases h : Squarefree (enc b B)
      · rw [h.moebius_eq]
        simp
      · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h]
        simp
    _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard

lemma gamma_sum (ho : Odd (Fintype.card F)) {N d : ℕ} (hd : d ≤ N) (g a : F[X]) :
    (∑ Y : M F N, if g ∣ Y.val-a then (gamma (N-d) Y.val : ℂ) else 0) =
      productSum d (N-d) g 1 a := by
  let w : F[X] → ℝ := fun Y => if g ∣ Y-a then 1 else 0
  have he : (∑ Y : Fin N → F, gamma (N-d) (enc N Y) * w (enc N Y)) =
      ∑ B : Fin (N-d) → F, ∑ J : Fin d → F,
        (OddTwin.moebius F (enc _ B) : ℝ) * w (enc _ B * enc _ J) :=
    Conjectures.TwinPrimes.OddmarkWeightedProducts F ho N d w hd
  rw [sum_comm] at he
  simp only [w, mul_ite, mul_one, mul_zero] at he
  rw [← Equiv.sum_comp (coords F N), productSum_eq N d]
  simp only [coords_val, one_mul]
  rw [← show (∑ Y : Fin N → F, gamma (N-d) (enc N Y) *
        (if g ∣ enc N Y-a then (1:ℝ) else 0)) =
      ∑ J : Fin d → F, ∑ B : Fin (N-d) → F,
        if g ∣ enc d J * enc (N-d) B-a then (OddTwin.moebius F (enc _ B):ℝ) else 0 from by
    simp only [mul_ite, mul_one, mul_zero]
    rw [he]
    exact sum_congr rfl fun J _ => sum_congr rfl fun B _ => by rw [mul_comm]]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero]

lemma lift_product (ho : Odd (Fintype.card F)) {N m d l : ℕ} {g P : F[X]}
    (hd : d ≤ N) (hg : g.Monic) (hm : g.natDegree = m)
    (hP : P.Monic) (hl : P.natDegree = l) (hp : Irreducible P)
    (hcop : IsCoprime g P) (hN : m + l ≤ N)
    {U B : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hdiv : ∀ Y : M F N, ((monicDivisors Y.val).card : ℝ) ≤ B)
    (hlift : ∀ a : F[X], IsCoprime a (g*P) →
      ‖productSum d (N-d) (g*P) 1 a‖ ≤ U * (Fintype.card F:ℝ)^(N-(m+l)))
    (a : F[X]) (ha : IsCoprime a g) :
    ‖productSum d (N-d) g 1 a‖ ≤
      (U+B*(Fintype.card F:ℝ)^(-(l:ℝ))) * (Fintype.card F:ℝ)^(N-m) := by
  rw [← gamma_sum ho hd]
  refine Lift.unit_class_bound (fun Y : M F N => (gamma (N-d) Y.val : ℂ))
    hg hm hP hl hp hcop hN hU hB
    (fun Y => (gamma_bound _ Y.property.1.ne_zero).trans (hdiv Y)) ?_ a ha
  intro r hr
  rw [gamma_sum ho hd]
  exact hlift r hr

lemma fresh_prime (hq : 3 ≤ Fintype.card F) {l : ℕ} (hl : 4 ≤ l)
    {Z : F[X]} (hZ : Z ≠ 0)
    (hcount : 2 * l * (monicDivisors Z).card < (Fintype.card F)^l) :
    ∃ P : F[X], P.Monic ∧ P.natDegree = l ∧ Irreducible P ∧ IsCoprime Z P := by
  by_contra hex
  have sub : primesAtDegree F l ⊆ monicDivisors Z := by
    intro P hP
    obtain ⟨hm, hd, hi⟩ := mem_primesAtDegree_iff.mp hP
    refine (mem_monicDivisors_iff hZ).mpr ⟨hm, ?_⟩
    by_contra h
    exact hex ⟨P, hm, hd, hi, (hi.coprime_iff_not_dvd.mpr h).symm⟩
  have hb := (card_primesAtDegree_bounds (F := F) hq (show 0 < l by omega)).2
  have hc := Nat.mul_le_mul_left l (card_le_card sub)
  have hd : 2 * Fintype.card F ^ (l/2+1) ≤ Fintype.card F ^ l := by
    calc
      _ ≤ Fintype.card F ^ (l/2+1) * Fintype.card F := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [mul_assoc] at hcount
  omega

end FruitG1Affine.Reduction
end
end
