import Mathlib

open Polynomial Finset
namespace OddMonic15
noncomputable section
variable {F : Type} [Field F] {n i : ℕ}

def V (x : Fin n → F) := ∑ j, C (x j) * X ^ (j : ℕ)
def read (n : ℕ) (P : Polynomial F) (i : Fin n) := P.coeff i

lemma low (x : Fin n → F) (i : Fin n) : (V x).coeff i = x i := by
  simp [V,Fin.val_inj]

lemma high (x : Fin n → F) (h : n ≤ i) : (V x).coeff i = 0 := by
  rw [V,finsetSum_coeff]
  exact sum_eq_zero fun j _ => by rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

lemma inj : Function.Injective (V : (Fin n → F) → Polynomial F) := by
  intro x y e;funext i;rw [← low x i,← low y i,e]

def M (x : Fin n → F) := X ^ n + V x

lemma minj : Function.Injective (M : (Fin n → F) → Polynomial F) :=
  fun _ _ h => inj (add_left_cancel h)

lemma spec (x : Fin n → F) : (M x).Monic ∧ (M x).natDegree = n := by
  have hl : (M x).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [M,coeff_add,high x hi.le,coeff_X_pow,ite_eq_right hi.ne',add_zero]
  have ht : (M x).coeff n=1 := by rw [M,coeff_add,high x le_rfl,coeff_X_pow,ite_eq_left rfl,add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hl ht,
    natDegree_eq_of_le_of_coeff_ne_zero hl (ht.symm ▸ one_ne_zero)⟩

lemma recover {P : Polynomial F} (hp : P.Monic) (hn : P.natDegree=n) : M (read n P) = P := by
  ext i
  rw [M,coeff_add,coeff_X_pow]
  rcases lt_trichotomy i n with h|rfl|h
  · rw [ite_eq_right h.ne,zero_add];exact low _ ⟨i,h⟩
  · rw [ite_eq_left rfl,high _ le_rfl,add_zero,← hn,hp.coeff_natDegree]
  rw [ite_eq_right h.ne',high _ h.le,zero_add,coeff_eq_zero_of_natDegree_lt (by omega)]

end
end OddMonic15
open OddMonic15

theorem Conjectures.TwinPrimes.OddmarkZeroMark : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let gamma : ℕ → ℕ → Polynomial F → ℝ := fun N d Y =>
        ∑ C : Fin (N - d) → F, if mkM (N - d) C ∣ Y then (mu (mkM (N - d) C) : ℝ) else 0
      ∀ (N : ℕ) (Y : Polynomial F), Y.Monic → Y.natDegree = N →
        gamma N 0 Y = (mu Y : ℝ)) := by
  classical
  intro F _ _ _ _q _v _m mu gamma n Y hy hn
  change (∑ x : Fin n → F, if M x ∣ Y then (mu (M x) : ℝ) else 0) = _
  have hh := recover hy hn
  rw [sum_eq_single_of_mem (OddMonic15.read n Y) (mem_univ _)]
  · rw [hh,ite_eq_left (dvd_refl _)]
  intro x _ hx
  apply ite_eq_right
  intro hd
  exact hx (minj ((eq_of_monic_of_dvd_of_natDegree_le (spec x).1 hy hd
    (by rw [hn,(spec x).2])).symm.trans hh.symm))
