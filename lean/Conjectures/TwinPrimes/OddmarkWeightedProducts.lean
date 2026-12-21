import Mathlib

open Polynomial Finset
namespace OddMonic10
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
end OddMonic10
open OddMonic10

theorem Conjectures.TwinPrimes.OddmarkWeightedProducts : (by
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
      ∀ (N d : ℕ) (w : Polynomial F → ℝ), d ≤ N →
        (∑ Y : Fin N → F, gamma N d (mkM N Y) * w (mkM N Y)) =
          ∑ C : Fin (N-d) → F, ∑ B : Fin d → F,
            (mu (mkM _ C) : ℝ) * w (mkM _ C * mkM _ B)) := by
  classical
  intro F _ _ _ _q _v _m mu _gamma n d w hd
  change (∑ y : Fin n → F, (∑ c : Fin (n-d) → F,
      if M c ∣ M y then (mu (M c) : ℝ) else 0) * w (M y)) =
    ∑ c : Fin (n-d) → F, ∑ b : Fin d → F, (mu (M c) : ℝ) * w (M c * M b)
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_filter]
  symm
  have he (b : Fin d → F) : M (OddMonic10.read n (M c * M b)) = M c * M b := by
    apply recover ((spec c).1.mul (spec b).1)
    rw [(spec c).1.natDegree_mul (spec b).1,(spec c).2,(spec b).2];omega
  refine sum_bij (fun b _ => OddMonic10.read n (M c * M b)) ?_ ?_ ?_ ?_
  · intro b _
    exact mem_filter.mpr ⟨mem_univ _,by rw [he];exact dvd_mul_right _ _⟩
  · intro b _ a _ hh
    exact minj (mul_left_cancel₀ (spec c).1.ne_zero (by rw [← he b,← he a,hh]))
  · intro y hy
    obtain ⟨P,hP⟩ := (mem_filter.mp hy).2
    have hp := (spec c).1.of_mul_monic_left (hP ▸ (spec y).1)
    have ht := (spec y).2
    rw [hP,(spec c).1.natDegree_mul hp,(spec c).2] at ht
    refine ⟨OddMonic10.read d P,mem_univ _,minj ?_⟩
    rw [he,recover hp (by omega),← hP]
  intro b _
  rw [he]
