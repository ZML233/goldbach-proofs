import Mathlib

open Polynomial Finset
namespace PolyRows
noncomputable section
variable {F : Type} [Field F] {n i : ℕ}

def V (x : Fin n → F) := ∑ j, C (x j) * X ^ (j : ℕ)
def read (n : ℕ) (P : Polynomial F) (i : Fin n) := P.coeff i

lemma low (x : Fin n → F) (i : Fin n) : (V x).coeff i = x i := by
  simp [V,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj]

lemma high (x : Fin n → F) (h : n ≤ i) : (V x).coeff i = 0 := by
  rw [V,finsetSum_coeff]
  exact sum_eq_zero fun j _ => by rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

lemma inj : Function.Injective (V : (Fin n → F) → Polynomial F) := by
  intro x y e;funext i;rw [← low x i,← low y i,e]

lemma short {x : Fin n → F} (h : V x ≠ 0) : (V x).natDegree < n :=
  (natDegree_lt_iff_degree_lt h).mpr ((degree_lt_iff_coeff_zero _ _).mpr fun _ => high _)

lemma read_short {P : Polynomial F} (h : P.natDegree < n) : V (read n P) = P := by
  ext i
  by_cases hi : i < n
  · exact low _ ⟨i,hi⟩
  rw [high _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

end
end PolyRows
open PolyRows

theorem Conjectures.TwinPrimes.OddspecRowDilation : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      ∀ (B : Polynomial F) (i : ℕ) (w : Polynomial F → ℝ), B.Monic → B.natDegree < i →
        (∑ x ∈ (Finset.univ : Finset (Fin i → F)).filter
          (fun x => mkV i x ≠ 0 ∧ B ∣ mkV i x), w (mkV i x /ₘ B)) =
        ∑ y ∈ (Finset.univ : Finset (Fin (i-B.natDegree) → F)).filter
          (fun y => mkV _ y ≠ 0), w (mkV _ y)) := by
  classical
  intro F _ _ _ q mkV mkM B i w hB hi
  change (∑ x ∈ (univ : Finset (Fin i → F)).filter (fun x => V x ≠ 0 ∧ B ∣ V x),
    w (V x /ₘ B)) = ∑ y ∈ (univ : Finset (Fin (i-B.natDegree) → F)).filter
      (fun y => V y ≠ 0), w (V y)
  symm
  have he (y : Fin (i-B.natDegree) → F) (hy : V y ≠ 0) :
      V (PolyRows.read i (B * V y)) = B * V y := by
    apply read_short
    have := short hy
    rw [natDegree_mul hB.ne_zero hy];omega
  refine sum_bij (fun y _ => PolyRows.read i (B * V y)) ?_ ?_ ?_ ?_
  · intro y hy
    have hn := (mem_filter.mp hy).2
    rw [mem_filter,he y hn]
    exact ⟨mem_univ _,mul_ne_zero hB.ne_zero hn,dvd_mul_right _ _⟩
  · intro y hy z hz eq
    apply inj
    exact mul_left_cancel₀ hB.ne_zero (by rw [← he _ (mem_filter.mp hy).2,← he _ (mem_filter.mp hz).2,eq])
  · intro x hx
    obtain ⟨_,hn,P,hP⟩ := mem_filter.mp hx
    have hp : P ≠ 0 := by intro e;simp [e] at hP;exact hn hP
    have ht := short hn
    rw [hP,natDegree_mul hB.ne_zero hp] at ht
    have hq := read_short (n:=i-B.natDegree) (P:=P) (by omega)
    refine ⟨_,mem_filter.mpr ⟨mem_univ _,show V (PolyRows.read (i-B.natDegree) P) ≠ 0 by rwa [hq]⟩,?_⟩
    rw [hq,← hP];exact funext (fun j => low x j)
  intro y hy
  rw [he y (mem_filter.mp hy).2,mul_divByMonic_cancel_left _ hB]
