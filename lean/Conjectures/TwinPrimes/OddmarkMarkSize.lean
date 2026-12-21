import Mathlib

open Polynomial Finset
namespace BoundRows
noncomputable section
variable {F : Type} [Field F] {n i : ℕ}

def V (x : Fin n → F) := ∑ j, C (x j) * X ^ (j : ℕ)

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


/- Selecting a monic divisor amounts to selecting a submultiset of
   the roots over the algebraic closure, including multiplicities. -/
lemma divisor_bound (S : Finset (Fin n → F)) {Y : Polynomial F}
    (hy : Y.Monic) (hs : ∀ x ∈ S, M x ∣ Y) :
    S.card ≤ Y.natDegree.choose n := by
  classical
  let f := algebraMap F (AlgebraicClosure F)
  let R := fun P : Polynomial F => (P.map f).roots
  have hc (P : Polynomial F) : (R P).card = P.natDegree := by
    rw [show R P = (P.map f).roots from rfl,← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]
  let D := Multiset.powersetCard n (R Y)
  have hsize : D.card = Y.natDegree.choose n := by rw [show D = Multiset.powersetCard n (R Y) from rfl,Multiset.card_powersetCard,hc]
  rw [← hsize]
  refine le_trans ?_ (Multiset.toFinset_card_le D)
  apply card_le_card_of_injOn (fun x => R (M x))
  · intro x hx
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_powersetCard.mpr
    exact ⟨((IsAlgClosed.splits _).dvd_iff_roots_le_roots ((spec x).1.map f).ne_zero
      (hy.map f).ne_zero).mp (Polynomial.map_dvd f (hs x hx)),(hc _).trans (spec x).2⟩
  intro x _ y _ e
  apply minj
  apply Polynomial.map_injective f f.injective
  change ((M x).map f).roots = ((M y).map f).roots at e
  exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((spec x).1.map f)).trans
    (by rw [e];exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((spec y).1.map f)).symm)

end
end BoundRows
open BoundRows

theorem Conjectures.TwinPrimes.OddmarkMarkSize : (by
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
      ∀ (N d : ℕ) (Y : Polynomial F), d ≤ N → Y.Monic → Y.natDegree = N →
        |gamma N d Y| ≤ (N.choose d : ℝ)) := by
  classical
  intro F _ _ _ _q _v _m mu _gamma n d Y hd hy hn
  let S := (univ : Finset (Fin (n-d) → F)).filter fun x => M x ∣ Y
  have hs := divisor_bound (n:=n-d) (Y:=Y) S hy (fun x hx => (mem_filter.mp hx).2)
  rw [hn,Nat.choose_symm hd] at hs
  change |∑ x : Fin (n-d) → F, if M x ∣ Y then (mu (M x) : ℝ) else 0| ≤ _
  rw [← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_
  · intro x _
    unfold mu
    by_cases h : Squarefree (M x)
    · rw [h.moebius_eq];simp [abs_pow]
    rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h];simp
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hs
