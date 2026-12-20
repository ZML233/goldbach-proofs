import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.BaseRingAndMonic
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.GradedRingB
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-!
# Delta Multiplier Reduction on the Local Ring `R`

Original formalization of Lemma 3.1 (`lem:delta`) of the CC BY 4.0 paper:
Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra, GPT-6.3 Astra, and Tomoya Kobayashi,
*Weakly F-regular local domains that are not strongly F-regular* (December 2026),
specialized to characteristic 2 over `A = (ZMod 2)[t]_{(t)}`.

Main results exported:
- `deltaR : R`, the image of `deltaB = aB * bB * cB` in `R = B_{mB}`.
- `exists_psi_deltaR_pow`: for every nonzero `d0 : R`, there exist `e'`, `ell >= 1`, and an
  additive map `psi : R →+ R` satisfying `psi (a ^ (2 ^ e') * x) = a * psi x` and
  `psi d0 = deltaR ^ ell`.
- `delta_multiplier_reduction`: if `d0 != 0` and `d0 * w ^ (2 ^ e) ∈ I^{[2 ^ e]}` for all
  sufficiently large `e`, then there exist `ell >= 1` and `E` such that
  `deltaR ^ ell * w ^ (2 ^ e) ∈ I^{[2 ^ e]}` for all `e >= E`.
-/

/-!
## Part 1: Elementary characteristic-2 and power helpers
-/

private theorem pow_two_pow_add {α : Type*} [CommSemiring α] [CharP α 2]
    (x y : α) (e : ℕ) : (x + y) ^ (2 ^ e) = x ^ (2 ^ e) + y ^ (2 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h2 : (2 : α) = 0 := by exact_mod_cast CharP.cast_eq_zero α 2
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul]
    have hsq : ∀ u v : α, (u + v) ^ 2 = u ^ 2 + v ^ 2 + 2 * (u * v) := fun u v => by ring
    rw [hsq, h2, zero_mul, add_zero]

private theorem finset_sum_pow_two_pow {α ι : Type*} [CommSemiring α] [CharP α 2]
    [DecidableEq ι] (s : Finset ι) (f : ι → α) (e : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ e) = ∑ i ∈ s, (f i) ^ (2 ^ e) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero e (by decide : (2 : ℕ) ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pow_two_pow_add, ih, Finset.sum_insert ha]

private theorem zmod2_pow_two_pow (c : ZMod 2) (e : ℕ) : c ^ (2 ^ e) = c := by
  fin_cases c
  · exact zero_pow (pow_ne_zero e (by decide : (2 : ℕ) ≠ 0))
  · exact one_pow (2 ^ e)

private theorem zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

private theorem pow_pred_mul {M : Type*} [Monoid M] (a : M) {q : ℕ} (hq : 0 < q) :
    a ^ (q - 1) * a = a ^ q := by
  rw [← pow_succ, Nat.sub_add_cancel hq]

private theorem mul_pow_pred {M : Type*} [Monoid M] (a : M) {q : ℕ} (hq : 0 < q) :
    a * a ^ (q - 1) = a ^ q := by
  rw [← pow_succ', Nat.sub_add_cancel hq]

/-!
## Part 2: Four-variable polynomial subring `P4 = (ZMod 2)[t, a, b, c]` inside `B`
-/

/-- Four-variable polynomial ring `(ZMod 2)[t, a, b, c]`. -/
abbrev P4 : Type := MvPolynomial (Fin 4) (ZMod 2)

instance instCharPP4 : CharP P4 2 :=
  charP_of_injective_ringHom (MvPolynomial.C_injective (σ := Fin 4) (R := ZMod 2)) 2

private noncomputable def zmod2ToA : ZMod 2 →+* A :=
  (algebraMap P1 A).comp Polynomial.C

private noncomputable def zmod2ToB : ZMod 2 →+* B :=
  (algebraMap A B).comp zmod2ToA

private noncomputable def P1ToB : P1 →+* B :=
  (algebraMap A B).comp (algebraMap P1 A)

private noncomputable def embedP1 : P1 →+* P4 :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

private noncomputable def deltaP4 : P4 :=
  MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

/-- Canonical ring homomorphism `P4 →+* B` sending the four variables to `tB, aB, bB, cB`. -/
noncomputable def iotaP4 : P4 →+* B :=
  MvPolynomial.eval₂Hom zmod2ToB ![tB, aB, bB, cB]

/-- Image of `deltaB` in the local ring `R`. -/
noncomputable def deltaR : R := algebraMap B R deltaB

theorem deltaR_ne_zero : deltaR ≠ 0 := by
  intro h
  exact deltaB_ne_zero (algebraMap_B_R_injective (by rw [← deltaR, h, map_zero]))

private theorem P1ToB_injective : Function.Injective P1ToB :=
  algebraMap_A_B_injective.comp algebraMap_P1_A_injective

private theorem isUnit_P1ToB_of_mem {u : P1} (hu : u ∈ primeX.primeCompl) :
    IsUnit (P1ToB u) :=
  (IsLocalization.map_units A ⟨u, hu⟩).map (algebraMap A B)

private theorem P1ToB_ne_zero_of_mem {u : P1} (hu : u ∈ primeX.primeCompl) :
    P1ToB u ≠ 0 :=
  (isUnit_P1ToB_of_mem hu).ne_zero

private theorem iotaP4_C (c : ZMod 2) : iotaP4 (MvPolynomial.C c) = zmod2ToB c := by
  simp [iotaP4]

private theorem iotaP4_X0 : iotaP4 (MvPolynomial.X 0) = tB := by
  simp [iotaP4]

private theorem iotaP4_X1 : iotaP4 (MvPolynomial.X 1) = aB := by
  simp [iotaP4]

private theorem iotaP4_X2 : iotaP4 (MvPolynomial.X 2) = bB := by
  simp [iotaP4]

private theorem iotaP4_X3 : iotaP4 (MvPolynomial.X 3) = cB := by
  simp [iotaP4]

private theorem iotaP4_deltaP4 : iotaP4 deltaP4 = deltaB := by
  simp [deltaP4, deltaB, iotaP4_X1, iotaP4_X2, iotaP4_X3]

private theorem iotaP4_embedP1 (p : P1) : iotaP4 (embedP1 p) = P1ToB p := by
  have hhom : iotaP4.comp embedP1 = P1ToB := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, embedP1, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, iotaP4_C]
      rfl
    · simp only [RingHom.comp_apply, embedP1, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, iotaP4_X0]
      rfl
  exact RingHom.congr_fun hhom p

private noncomputable def expMap (i j k : ℕ) : Fin 3 →₀ ℕ :=
  mkMon (2 * i + j + k) (i + 2 * j + k) (i + j + 2 * k)

private theorem expMap_injective {i₁ j₁ k₁ i₂ j₂ k₂ : ℕ}
    (h : expMap i₁ j₁ k₁ = expMap i₂ j₂ k₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  obtain ⟨h0, h1, h2⟩ := mkMon_injective h
  omega

private theorem mkMon_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    mkMon a₁ b₁ c₁ + mkMon a₂ b₂ c₂ = mkMon (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i
  fin_cases i <;> rfl

private theorem nsmul_mkMon (n a b c : ℕ) :
    n • mkMon a b c = mkMon (n * a) (n * b) (n * c) := by
  ext i
  fin_cases i <;> rfl

private theorem xVar_eq_monomial : (xVar : S) = MvPolynomial.monomial (mkMon 1 0 0) 1 := by
  rw [xVar, MvPolynomial.X]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : A))
  ext i
  fin_cases i <;> simp

private theorem yVar_eq_monomial : (yVar : S) = MvPolynomial.monomial (mkMon 0 1 0) 1 := by
  rw [yVar, MvPolynomial.X]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : A))
  ext i
  fin_cases i <;> simp

private theorem zVar_eq_monomial : (zVar : S) = MvPolynomial.monomial (mkMon 0 0 1) 1 := by
  rw [zVar, MvPolynomial.X]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : A))
  ext i
  fin_cases i <;> simp

private theorem aS_eq_monomial : aS = MvPolynomial.monomial (mkMon 2 1 1) 1 := by
  rw [aS, deltaVar, xVar_eq_monomial, yVar_eq_monomial, zVar_eq_monomial]
  simp only [MvPolynomial.monomial_mul_monomial, mul_one, mkMon_add]

private theorem bS_eq_monomial : bS = MvPolynomial.monomial (mkMon 1 2 1) 1 := by
  rw [bS, deltaVar, xVar_eq_monomial, yVar_eq_monomial, zVar_eq_monomial]
  simp only [MvPolynomial.monomial_mul_monomial, mul_one, mkMon_add]

private theorem cS_eq_monomial : cS = MvPolynomial.monomial (mkMon 1 1 2) 1 := by
  rw [cS, deltaVar, xVar_eq_monomial, yVar_eq_monomial, zVar_eq_monomial]
  simp only [MvPolynomial.monomial_mul_monomial, mul_one, mkMon_add]

private theorem abc_pow_eq_monomial (i j k : ℕ) :
    aS ^ i * bS ^ j * cS ^ k = MvPolynomial.monomial (expMap i j k) 1 := by
  rw [aS_eq_monomial, bS_eq_monomial, cS_eq_monomial,
    MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
    one_pow, one_pow, one_pow,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
    nsmul_mkMon, nsmul_mkMon, nsmul_mkMon, mkMon_add, mkMon_add]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : A))
  ext idx
  fin_cases idx <;> simp [expMap] <;> ring

private theorem val_iotaP4_monomial (m : Fin 4 →₀ ℕ) (c : ZMod 2) :
    (iotaP4 (MvPolynomial.monomial m c) : S) =
      MvPolynomial.monomial (expMap (m 1) (m 2) (m 3))
        (algebraMap P1 A (Polynomial.monomial (m 0) c)) := by
  have hmon : MvPolynomial.monomial m c =
      MvPolynomial.C c * (MvPolynomial.X 0) ^ (m 0) * (MvPolynomial.X 1) ^ (m 1) *
        (MvPolynomial.X 2) ^ (m 2) * (MvPolynomial.X 3) ^ (m 3) := by
    rw [MvPolynomial.monomial_eq]
    have hprod : m.prod (fun i e => (MvPolynomial.X i : P4) ^ e) =
        ∏ i : Fin 4, (MvPolynomial.X i : P4) ^ (m i) :=
      Finsupp.prod_fintype m (fun i e => (MvPolynomial.X i : P4) ^ e) (fun _ => pow_zero _)
    rw [hprod, Fin.prod_univ_four]
    ring
  rw [hmon]
  simp only [map_mul, map_pow, iotaP4_C, iotaP4_X0, iotaP4_X1, iotaP4_X2, iotaP4_X3,
    Subalgebra.coe_mul, Subalgebra.coe_pow, val_tB, val_aB, val_bB, val_cB]
  have hz2 : (zmod2ToB c : S) = MvPolynomial.C (algebraMap P1 A (Polynomial.C c)) := rfl
  rw [hz2]
  have hC : MvPolynomial.C (algebraMap P1 A (Polynomial.C c)) * (MvPolynomial.C tA : S) ^ (m 0) =
      MvPolynomial.C (algebraMap P1 A (Polynomial.monomial (m 0) c)) := by
    rw [← map_pow, ← map_mul, tA, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
  calc
    MvPolynomial.C (algebraMap P1 A (Polynomial.C c)) * (MvPolynomial.C tA : S) ^ (m 0) *
        aS ^ (m 1) * bS ^ (m 2) * cS ^ (m 3)
      = (MvPolynomial.C (algebraMap P1 A (Polynomial.C c)) * (MvPolynomial.C tA : S) ^ (m 0)) *
          (aS ^ (m 1) * bS ^ (m 2) * cS ^ (m 3)) := by ring
    _ = MvPolynomial.C (algebraMap P1 A (Polynomial.monomial (m 0) c)) *
          MvPolynomial.monomial (expMap (m 1) (m 2) (m 3)) 1 := by
        rw [hC, abc_pow_eq_monomial]
    _ = MvPolynomial.monomial (expMap (m 1) (m 2) (m 3))
          (algebraMap P1 A (Polynomial.monomial (m 0) c)) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]

theorem iotaP4_injective : Function.Injective iotaP4 := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m0
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hm0 : m0 ∈ p.support
  · have hS0 : (iotaP4 p : S) = 0 := congrArg Subtype.val hp
    have hcoeff0 : (iotaP4 p : S).coeff (expMap (m0 1) (m0 2) (m0 3)) = 0 := by
      rw [hS0]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hpas : p = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := p.as_sum
    have hvalsum : (iotaP4 p : S) =
        ∑ m ∈ p.support,
          MvPolynomial.monomial (expMap (m 1) (m 2) (m 3))
            (algebraMap P1 A (Polynomial.monomial (m 0) (p.coeff m))) := by
      have h1 : iotaP4 p = ∑ m ∈ p.support, iotaP4 (MvPolynomial.monomial m (p.coeff m)) := by
        conv_lhs => rw [hpas]
        rw [map_sum]
      calc
        (iotaP4 p : S) = B.val (∑ m ∈ p.support, iotaP4 (MvPolynomial.monomial m (p.coeff m))) := by
          rw [h1]; rfl
        _ = ∑ m ∈ p.support, (iotaP4 (MvPolynomial.monomial m (p.coeff m)) : S) :=
          map_sum B.val _ _
        _ = ∑ m ∈ p.support,
              MvPolynomial.monomial (expMap (m 1) (m 2) (m 3))
                (algebraMap P1 A (Polynomial.monomial (m 0) (p.coeff m))) := by
          refine Finset.sum_congr rfl fun m _ => val_iotaP4_monomial m (p.coeff m)
    rw [hvalsum, MvPolynomial.coeff_sum] at hcoeff0
    simp only [MvPolynomial.coeff_monomial] at hcoeff0
    let F : Finset (Fin 4 →₀ ℕ) :=
      p.support.filter fun m => m 1 = m0 1 ∧ m 2 = m0 2 ∧ m 3 = m0 3
    have hsum_eq :
        ∑ m ∈ p.support,
            (if expMap (m 1) (m 2) (m 3) = expMap (m0 1) (m0 2) (m0 3) then
              algebraMap P1 A (Polynomial.monomial (m 0) (p.coeff m))
            else 0) =
          algebraMap P1 A (∑ m ∈ F, Polynomial.monomial (m 0) (p.coeff m)) := by
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hiff : expMap (m 1) (m 2) (m 3) = expMap (m0 1) (m0 2) (m0 3) ↔
          (m 1 = m0 1 ∧ m 2 = m0 2 ∧ m 3 = m0 3) :=
        ⟨expMap_injective, fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3]⟩
      by_cases hcond : m 1 = m0 1 ∧ m 2 = m0 2 ∧ m 3 = m0 3
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
      · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]
    rw [hsum_eq] at hcoeff0
    have hP10 : ∑ m ∈ F, Polynomial.monomial (m 0) (p.coeff m) = 0 :=
      algebraMap_P1_A_injective (by rw [hcoeff0, map_zero])
    have hcP1 := congrArg (fun q : P1 => q.coeff (m0 0)) hP10
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcP1
    have hm0F : m0 ∈ F := Finset.mem_filter.mpr ⟨hm0, rfl, rfl, rfl⟩
    rw [Finset.sum_eq_single m0] at hcP1
    · simpa [Polynomial.coeff_monomial] using hcP1
    · intro m hm hne
      have hmF := (Finset.mem_filter.mp hm).2
      have h0ne : m 0 ≠ m0 0 := by
        intro h0
        apply hne
        ext i
        fin_cases i
        · exact h0
        · exact hmF.1
        · exact hmF.2.1
        · exact hmF.2.2
      simp [Polynomial.coeff_monomial, h0ne]
    · intro hnot
      exact absurd hm0F hnot
  · exact MvPolynomial.notMem_support_iff.mp hm0

/-!
## Part 3: Clearing denominators into `P4` and `FractionRing P4 ≃+* FractionRing R`
-/

private theorem exists_deltaB_pow_mul_mem_adjoin_abc (x : B) :
    ∃ k : ℕ, deltaB ^ k * x ∈ Algebra.adjoin A ({aB, bB, cB} : Set B) := by
  have hx : x ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) := by
    rw [← B_eq_adjoin]
    trivial
  let SubABC : Subalgebra A B := Algebra.adjoin A ({aB, bB, cB} : Set B)
  have ha : aB ∈ SubABC := Algebra.subset_adjoin (by simp)
  have hb : bB ∈ SubABC := Algebra.subset_adjoin (by simp)
  have hc : cB ∈ SubABC := Algebra.subset_adjoin (by simp)
  have ht : tB ∈ SubABC := SubABC.algebraMap_mem tA
  have hdelta : deltaB ∈ SubABC := mul_mem (mul_mem ha hb) hc
  refine Algebra.adjoin_induction
    (p := fun y _ => ∃ k : ℕ, deltaB ^ k * y ∈ SubABC)
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simpa using ha⟩
    · exact ⟨0, by simpa using hb⟩
    · exact ⟨0, by simpa using hc⟩
    · refine ⟨1, ?_⟩
      rw [pow_one, deltaB_mul_XB]
      exact mul_mem ha (add_mem (add_mem (pow_mem hc 3) (mul_mem ht (pow_mem ha 3)))
        (mul_mem (pow_mem ht 2) (pow_mem hb 3)))
    · refine ⟨1, ?_⟩
      rw [pow_one, deltaB_mul_YB]
      exact mul_mem hb (add_mem (add_mem (pow_mem ha 3) (mul_mem ht (pow_mem hb 3)))
        (mul_mem (pow_mem ht 2) (pow_mem hc 3)))
    · refine ⟨1, ?_⟩
      rw [pow_one, deltaB_mul_ZB]
      exact mul_mem hc (add_mem (add_mem (pow_mem hb 3) (mul_mem ht (pow_mem hc 3)))
        (mul_mem (pow_mem ht 2) (pow_mem ha 3)))
  · intro r
    exact ⟨0, by rw [pow_zero, one_mul]; exact SubABC.algebraMap_mem r⟩
  · rintro y₁ y₂ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    have hEq : deltaB ^ (k₁ + k₂) * (y₁ + y₂) =
        deltaB ^ k₂ * (deltaB ^ k₁ * y₁) + deltaB ^ k₁ * (deltaB ^ k₂ * y₂) := by
      rw [pow_add]
      ring
    rw [hEq]
    exact add_mem (mul_mem (pow_mem hdelta k₂) hk₁) (mul_mem (pow_mem hdelta k₁) hk₂)
  · rintro y₁ y₂ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    have hEq : deltaB ^ (k₁ + k₂) * (y₁ * y₂) = (deltaB ^ k₁ * y₁) * (deltaB ^ k₂ * y₂) := by
      rw [pow_add]
      ring
    rw [hEq]
    exact mul_mem hk₁ hk₂

private theorem exists_clear_adjoin_abc {y : B}
    (hy : y ∈ Algebra.adjoin A ({aB, bB, cB} : Set B)) :
    ∃ (u : P1), u ∈ primeX.primeCompl ∧ ∃ f : P4, P1ToB u * y = iotaP4 f := by
  refine Algebra.adjoin_induction
    (p := fun z _ => ∃ (u : P1), u ∈ primeX.primeCompl ∧ ∃ f : P4, P1ToB u * z = iotaP4 f)
    ?_ ?_ ?_ ?_ hy
  · intro z hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨1, primeX.primeCompl.one_mem, MvPolynomial.X 1, by simp [iotaP4_X1]⟩
    · exact ⟨1, primeX.primeCompl.one_mem, MvPolynomial.X 2, by simp [iotaP4_X2]⟩
    · exact ⟨1, primeX.primeCompl.one_mem, MvPolynomial.X 3, by simp [iotaP4_X3]⟩
  · intro r
    obtain ⟨⟨p, u⟩, hpu⟩ := IsLocalization.mk'_surjective primeX.primeCompl r
    dsimp only at hpu
    refine ⟨u.1, u.2, embedP1 p, ?_⟩
    have hspec : algebraMap P1 A u.1 * r = algebraMap P1 A p := by
      rw [← hpu]
      exact IsLocalization.mk'_spec' A p u
    have hB := congrArg (algebraMap A B) hspec
    rw [map_mul] at hB
    rw [iotaP4_embedP1]
    exact hB
  · rintro z₁ z₂ _ _ ⟨u₁, hu₁, f₁, hf₁⟩ ⟨u₂, hu₂, f₂, hf₂⟩
    refine ⟨u₁ * u₂, primeX.primeCompl.mul_mem hu₁ hu₂,
      embedP1 u₂ * f₁ + embedP1 u₁ * f₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, iotaP4_embedP1, iotaP4_embedP1, ← hf₁, ← hf₂]
    ring
  · rintro z₁ z₂ _ _ ⟨u₁, hu₁, f₁, hf₁⟩ ⟨u₂, hu₂, f₂, hf₂⟩
    refine ⟨u₁ * u₂, primeX.primeCompl.mul_mem hu₁ hu₂, f₁ * f₂, ?_⟩
    rw [map_mul, map_mul, ← hf₁, ← hf₂]
    ring

private theorem exists_clear_B (x : B) :
    ∃ (u : P1), u ∈ primeX.primeCompl ∧ ∃ (k : ℕ) (f : P4),
      P1ToB u * deltaB ^ k * x = iotaP4 f := by
  obtain ⟨k, hk⟩ := exists_deltaB_pow_mul_mem_adjoin_abc x
  obtain ⟨u, hu, f, hf⟩ := exists_clear_adjoin_abc hk
  refine ⟨u, hu, k, f, ?_⟩
  rw [mul_assoc, hf]

/-- Canonical injective ring homomorphism `P4 →+* R`. -/
noncomputable def iotaR : P4 →+* R :=
  (algebraMap B R).comp iotaP4

theorem iotaR_injective : Function.Injective iotaR :=
  algebraMap_B_R_injective.comp iotaP4_injective

private theorem mem_nonZeroDivisors_P4_ne_zero {p : P4} (hp : p ∈ nonZeroDivisors P4) :
    p ≠ 0 :=
  nonZeroDivisors.ne_zero hp

private noncomputable def fracP4ToFracR : FractionRing P4 →+* FractionRing R :=
  IsLocalization.lift (M := nonZeroDivisors P4) (g := (algebraMap R (FractionRing R)).comp iotaR)
    fun y => by
      have hy0 : y.1 ≠ 0 := mem_nonZeroDivisors_P4_ne_zero y.2
      have hR0 : iotaR y.1 ≠ 0 := fun h => hy0 (iotaR_injective (by rw [h, map_zero]))
      have hF0 : algebraMap R (FractionRing R) (iotaR y.1) ≠ 0 := fun h =>
        hR0 (IsFractionRing.injective R (FractionRing R) (by rw [h, map_zero]))
      exact isUnit_iff_ne_zero.mpr hF0

private theorem fracP4ToFracR_algebraMap (p : P4) :
    fracP4ToFracR (algebraMap P4 (FractionRing P4) p) =
      algebraMap R (FractionRing R) (iotaR p) :=
  IsLocalization.lift_eq _ p

private theorem exists_preimage_B (b : B) :
    ∃ q : FractionRing P4,
      fracP4ToFracR q = algebraMap R (FractionRing R) (algebraMap B R b) := by
  obtain ⟨u, hu, k, f, hf⟩ := exists_clear_B b
  let denomP4 : P4 := embedP1 u * deltaP4 ^ k
  have hdenom_iota : iotaP4 denomP4 = P1ToB u * deltaB ^ k := by
    simp [denomP4, map_mul, map_pow, iotaP4_embedP1, iotaP4_deltaP4]
  have hdenom_B_ne : P1ToB u * deltaB ^ k ≠ 0 :=
    mul_ne_zero (P1ToB_ne_zero_of_mem hu) (pow_ne_zero k deltaB_ne_zero)
  have hdenom_R_ne : algebraMap R (FractionRing R) (iotaR denomP4) ≠ 0 := by
    intro h0
    have hR0 : iotaR denomP4 = 0 :=
      IsFractionRing.injective R (FractionRing R) (by rw [h0, map_zero])
    have hB0 : iotaP4 denomP4 = 0 :=
      algebraMap_B_R_injective (by change iotaR denomP4 = algebraMap B R 0; rw [hR0, map_zero])
    exact hdenom_B_ne (hdenom_iota ▸ hB0)
  refine ⟨algebraMap P4 (FractionRing P4) f / algebraMap P4 (FractionRing P4) denomP4, ?_⟩
  rw [map_div₀, fracP4ToFracR_algebraMap, fracP4ToFracR_algebraMap]
  rw [div_eq_iff hdenom_R_ne]
  rw [← map_mul]
  congr 1
  change iotaR f = algebraMap B R b * algebraMap B R (iotaP4 denomP4)
  rw [hdenom_iota, ← map_mul, mul_comm, hf]
  rfl

private theorem exists_preimage_R (r : R) :
    ∃ q : FractionRing P4,
      fracP4ToFracR q = algebraMap R (FractionRing R) r := by
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective mB.primeCompl r
  dsimp only at hbs
  obtain ⟨qb, hqb⟩ := exists_preimage_B b
  obtain ⟨qs, hqs⟩ := exists_preimage_B s.1
  have hs_ne_B : s.1 ≠ 0 := fun h0 => s.2 (h0 ▸ mB.zero_mem)
  have hs_ne_F : algebraMap R (FractionRing R) (algebraMap B R s.1) ≠ 0 := by
    intro h0
    have hR0 : algebraMap B R s.1 = 0 :=
      IsFractionRing.injective R (FractionRing R) (by rw [h0, map_zero])
    exact hs_ne_B (algebraMap_B_R_injective (by rw [hR0, map_zero]))
  refine ⟨qb / qs, ?_⟩
  rw [map_div₀, hqb, hqs, div_eq_iff hs_ne_F, ← map_mul]
  congr 1
  rw [mul_comm, ← hbs]
  exact (IsLocalization.mk'_spec' R b s).symm

private theorem fracP4ToFracR_surjective : Function.Surjective fracP4ToFracR := by
  intro z
  obtain ⟨⟨r₁, r₂⟩, hr⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
  dsimp only at hr
  obtain ⟨q₁, hq₁⟩ := exists_preimage_R r₁
  obtain ⟨q₂, hq₂⟩ := exists_preimage_R r₂.1
  have hr₂_ne : algebraMap R (FractionRing R) r₂.1 ≠ 0 := by
    intro h0
    have hR0 : r₂.1 = 0 :=
      IsFractionRing.injective R (FractionRing R) (by rw [h0, map_zero])
    exact nonZeroDivisors.ne_zero r₂.2 hR0
  refine ⟨q₁ / q₂, ?_⟩
  rw [map_div₀, hq₁, hq₂, div_eq_iff hr₂_ne]
  rw [mul_comm, ← hr]
  exact (IsLocalization.mk'_spec' (FractionRing R) r₁ r₂).symm

private noncomputable def fracP4EquivFracR : FractionRing P4 ≃+* FractionRing R :=
  RingEquiv.ofBijective fracP4ToFracR ⟨fracP4ToFracR.injective, fracP4ToFracR_surjective⟩

private theorem fracP4EquivFracR_algebraMap (p : P4) :
    fracP4EquivFracR (algebraMap P4 (FractionRing P4) p) =
      algebraMap R (FractionRing R) (iotaR p) :=
  fracP4ToFracR_algebraMap p

private theorem fracP4EquivFracR_symm_algebraMap (p : P4) :
    fracP4EquivFracR.symm (algebraMap R (FractionRing R) (iotaR p)) =
      algebraMap P4 (FractionRing P4) p := by
  rw [← fracP4EquivFracR_algebraMap p, RingEquiv.symm_apply_apply]

/-!
## Part 4: Explicit `q'`-semilinear projection on `P4`, `FractionRing P4`, and `FractionRing R`
-/

private noncomputable def divSub (q' : ℕ) (ν0 μ : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (μ i - ν0 i) / q'

private theorem divSub_apply (q' : ℕ) (ν0 μ : Fin 4 →₀ ℕ) (i : Fin 4) :
    divSub q' ν0 μ i = (μ i - ν0 i) / q' := rfl

private theorem divSub_shiftMul {q' : ℕ} (hq : 0 < q') (ν0 m : Fin 4 →₀ ℕ) :
    divSub q' ν0 (q' • m + ν0) = m := by
  ext i
  rw [divSub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.add_sub_cancel, Nat.mul_div_right _ hq]

private noncomputable def piP4Fun (q' : ℕ) (ν0 : Fin 4 →₀ ℕ) (p : P4) : P4 :=
  ∑ μ ∈ p.support,
    if q' • divSub q' ν0 μ + ν0 = μ then
      MvPolynomial.monomial (divSub q' ν0 μ) (p.coeff μ)
    else 0

private theorem piP4Fun_coeff {q' : ℕ} (hq : 0 < q') (ν0 : Fin 4 →₀ ℕ) (p : P4)
    (m : Fin 4 →₀ ℕ) :
    (piP4Fun q' ν0 p).coeff m = p.coeff (q' • m + ν0) := by
  rw [piP4Fun, MvPolynomial.coeff_sum]
  by_cases hmem : q' • m + ν0 ∈ p.support
  · rw [Finset.sum_eq_single (q' • m + ν0)]
    · rw [divSub_shiftMul hq ν0 m, ite_eq_left rfl, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro μ _ hne
      split_ifs with hcond
      · rw [MvPolynomial.coeff_monomial]
        have hdm : divSub q' ν0 μ ≠ m := by
          intro heq
          apply hne
          rw [← hcond, heq]
        exact ite_eq_right hdm
      · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    · intro hnot
      exact absurd hmem hnot
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    split_ifs with hcond
    · rw [MvPolynomial.coeff_monomial]
      have hdm : divSub q' ν0 μ ≠ m := by
        intro heq
        apply hmem
        rw [← heq, hcond]
        exact hμ
      exact ite_eq_right hdm
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

private noncomputable def piP4 (q' : ℕ) (hq : 0 < q') (ν0 : Fin 4 →₀ ℕ) : P4 →+ P4 where
  toFun := piP4Fun q' ν0
  map_zero' := by
    ext m
    rw [piP4Fun_coeff hq]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  map_add' p₁ p₂ := by
    ext m
    rw [piP4Fun_coeff hq]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, piP4Fun_coeff hq]

private theorem piP4_coeff {q' : ℕ} (hq : 0 < q') (ν0 : Fin 4 →₀ ℕ) (p : P4)
    (m : Fin 4 →₀ ℕ) :
    (piP4 q' hq ν0 p).coeff m = p.coeff (q' • m + ν0) :=
  piP4Fun_coeff hq ν0 p m

private theorem coeff_monomial_mul_P4 (k : Fin 4 →₀ ℕ) (c : ZMod 2) (p : P4)
    (n : Fin 4 →₀ ℕ) :
    (MvPolynomial.monomial k c * p).coeff n = if k ≤ n then c * p.coeff (n - k) else 0 := by
  rw [MvPolynomial.coeff_mul]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn]
    have hmem : (k, n - k) ∈ Finset.antidiagonal n :=
      Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hkn)
    rw [Finset.sum_eq_single (k, n - k)]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro x hx hne
      rw [MvPolynomial.coeff_monomial]
      have hx1 : k ≠ x.1 := by
        intro h1
        apply hne
        have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
        have h2 : x.2 = n - k := by
          ext i
          have hi : x.1 i + x.2 i = n i := congrArg (fun u => u i) hsum
          have hk1 : k i = x.1 i := congrArg (fun u => u i) h1
          simp only [Finsupp.tsub_apply]
          omega
        exact Prod.ext h1.symm h2
      rw [ite_eq_right hx1, zero_mul]
    · intro hnot
      exact absurd hmem hnot
  · rw [ite_eq_right hkn]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_monomial]
    have hx1 : k ≠ x.1 := by
      intro h1
      apply hkn
      have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      rw [h1, ← hsum]
      exact le_self_add
    rw [ite_eq_right hx1, zero_mul]

private theorem piP4_monomial_mul {q' : ℕ} (hq : 0 < q') {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < q') (m : Fin 4 →₀ ℕ) (c : ZMod 2) (b : P4) :
    piP4 q' hq ν0 (MvPolynomial.monomial (q' • m) c * b) =
      MvPolynomial.monomial m c * piP4 q' hq ν0 b := by
  ext d
  rw [piP4_coeff, coeff_monomial_mul_P4, coeff_monomial_mul_P4]
  have hle_iff : q' • m ≤ q' • d + ν0 ↔ m ≤ d := by
    constructor
    · intro h i
      have hi : q' * m i ≤ q' * d i + ν0 i := by
        simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h i
      have hνi : ν0 i < q' := hν i
      by_contra hlt
      have hstep : d i + 1 ≤ m i := by omega
      have hmul : q' * (d i + 1) ≤ q' * m i := Nat.mul_le_mul_left q' hstep
      rw [mul_add, mul_one] at hmul
      omega
    · intro h i
      have hi : m i ≤ d i := h i
      have hmul : q' * m i ≤ q' * d i := Nat.mul_le_mul_left q' hi
      change q' * m i ≤ q' * d i + ν0 i
      omega
  by_cases hmd : m ≤ d
  · rw [ite_eq_left (hle_iff.mpr hmd), ite_eq_left hmd, piP4_coeff]
    have hsub : (q' • d + ν0) - q' • m = q' • (d - m) + ν0 := by
      ext i
      have hi : m i ≤ d i := hmd i
      have hmul : q' * m i ≤ q' * d i := Nat.mul_le_mul_left q' hi
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [Nat.add_comm (q' * d i), Nat.add_sub_assoc hmul, Nat.mul_sub_left_distrib, Nat.add_comm]
    rw [hsub]
  · rw [ite_eq_right (mt hle_iff.mp hmd), ite_eq_right hmd]

private theorem P4_pow_two_pow (a : P4) (e' : ℕ) :
    a ^ (2 ^ e') = ∑ m ∈ a.support, MvPolynomial.monomial ((2 ^ e') • m) (a.coeff m) := by
  conv_lhs => rw [a.as_sum]
  rw [finset_sum_pow_two_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.monomial_pow, zmod2_pow_two_pow]

private theorem piP4_frob_mul (e' : ℕ) {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < 2 ^ e') (a b : P4) :
    piP4 (2 ^ e') (Nat.two_pow_pos e') ν0 (a ^ (2 ^ e') * b) =
      a * piP4 (2 ^ e') (Nat.two_pow_pos e') ν0 b := by
  rw [P4_pow_two_pow a e', Finset.sum_mul, map_sum]
  conv_rhs => rw [a.as_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact piP4_monomial_mul (Nat.two_pow_pos e') hν m (a.coeff m) b

private theorem piP4_eq_one_of_bound (e' : ℕ) {f0 : P4} {ν0 : Fin 4 →₀ ℕ}
    (hν0 : ν0 ∈ f0.support) (hbound : ∀ m ∈ f0.support, ∀ i : Fin 4, m i < 2 ^ e') :
    piP4 (2 ^ e') (Nat.two_pow_pos e') ν0 f0 = 1 := by
  ext d
  rw [piP4_coeff, MvPolynomial.coeff_one]
  by_cases hd : d = 0
  · subst hd
    rw [ite_eq_left rfl, smul_zero, zero_add]
    exact zmod2_eq_one_of_ne_zero (MvPolynomial.mem_support_iff.mp hν0)
  · rw [ite_eq_right (Ne.symm hd)]
    have hne_i : ∃ i : Fin 4, d i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hd
      ext i
      exact hall i
    rcases hne_i with ⟨i, hi⟩
    have hge : 2 ^ e' ≤ ((2 ^ e') • d + ν0) i := by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have h1 : 1 ≤ d i := Nat.pos_of_ne_zero hi
      have hmul : 2 ^ e' * 1 ≤ 2 ^ e' * d i := Nat.mul_le_mul_left (2 ^ e') h1
      omega
    have hnot : (2 ^ e') • d + ν0 ∉ f0.support := fun hmem =>
      not_lt_of_ge hge (hbound _ hmem i)
    exact MvPolynomial.notMem_support_iff.mp hnot

private noncomputable def piFracP4Fun (e' : ℕ) {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < 2 ^ e') : FractionRing P4 → FractionRing P4 :=
  fun x =>
    Localization.liftOn x
      (fun p s =>
        Localization.mk (piP4 (2 ^ e') (Nat.two_pow_pos e') ν0 (p * s.1 ^ (2 ^ e' - 1))) s)
      (by
        intro p₁ p₂ s₁ s₂ hr
        rw [Localization.r_iff_exists] at hr
        rcases hr with ⟨c, hc⟩
        have hcross : s₂.1 * p₁ = s₁.1 * p₂ := by
          have hc0 : c.1 ≠ 0 := mem_nonZeroDivisors_P4_ne_zero c.2
          exact mul_left_cancel₀ hc0 hc
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul]
        have hq : 0 < 2 ^ e' := Nat.two_pow_pos e'
        have hL : s₂.1 * piP4 (2 ^ e') hq ν0 (p₁ * s₁.1 ^ (2 ^ e' - 1)) =
            piP4 (2 ^ e') hq ν0 ((s₂.1 * p₁) * (s₁.1 ^ (2 ^ e' - 1) * s₂.1 ^ (2 ^ e' - 1))) := by
          rw [← piP4_frob_mul e' hν]
          congr 1
          have hs2 : s₂.1 ^ (2 ^ e') = s₂.1 * s₂.1 ^ (2 ^ e' - 1) := (mul_pow_pred s₂.1 hq).symm
          rw [hs2]
          ring
        have hR : s₁.1 * piP4 (2 ^ e') hq ν0 (p₂ * s₂.1 ^ (2 ^ e' - 1)) =
            piP4 (2 ^ e') hq ν0 ((s₁.1 * p₂) * (s₁.1 ^ (2 ^ e' - 1) * s₂.1 ^ (2 ^ e' - 1))) := by
          rw [← piP4_frob_mul e' hν]
          congr 1
          have hs1 : s₁.1 ^ (2 ^ e') = s₁.1 * s₁.1 ^ (2 ^ e' - 1) := (mul_pow_pred s₁.1 hq).symm
          rw [hs1]
          ring
        rw [hL, hR, hcross])

private theorem piFracP4Fun_mk (e' : ℕ) {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < 2 ^ e') (p : P4) (s : nonZeroDivisors P4) :
    piFracP4Fun e' hν (Localization.mk p s) =
      Localization.mk (piP4 (2 ^ e') (Nat.two_pow_pos e') ν0 (p * s.1 ^ (2 ^ e' - 1))) s :=
  Localization.liftOn_mk _ _ _ _

private noncomputable def piFracP4 (e' : ℕ) {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < 2 ^ e') : FractionRing P4 →+ FractionRing P4 where
  toFun := piFracP4Fun e' hν
  map_zero' := by
    have h0 : (0 : FractionRing P4) = Localization.mk 0 1 := Localization.mk_zero 1 |>.symm
    rw [h0, piFracP4Fun_mk, zero_mul, map_zero, Localization.mk_zero]
  map_add' x y := by
    refine Localization.induction_on₂ x y fun ⟨p₁, s₁⟩ ⟨p₂, s₂⟩ => ?_
    dsimp only
    rw [Localization.add_mk, piFracP4Fun_mk, piFracP4Fun_mk, piFracP4Fun_mk, Localization.add_mk]
    congr 1
    have hq : 0 < 2 ^ e' := Nat.two_pow_pos e'
    have harg : (s₁.1 * p₂ + s₂.1 * p₁) * (s₁ * s₂).1 ^ (2 ^ e' - 1) =
        s₁.1 ^ (2 ^ e') * (p₂ * s₂.1 ^ (2 ^ e' - 1)) +
          s₂.1 ^ (2 ^ e') * (p₁ * s₁.1 ^ (2 ^ e' - 1)) := by
      have hs1 : s₁.1 ^ (2 ^ e') = s₁.1 * s₁.1 ^ (2 ^ e' - 1) := (mul_pow_pred s₁.1 hq).symm
      have hs2 : s₂.1 ^ (2 ^ e') = s₂.1 * s₂.1 ^ (2 ^ e' - 1) := (mul_pow_pred s₂.1 hq).symm
      rw [Submonoid.coe_mul, mul_pow, hs1, hs2]
      ring
    rw [harg, map_add, piP4_frob_mul e' hν, piP4_frob_mul e' hν]

private theorem piFracP4_frob_mul (e' : ℕ) {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < 2 ^ e') (x y : FractionRing P4) :
    piFracP4 e' hν (x ^ (2 ^ e') * y) = x * piFracP4 e' hν y := by
  refine Localization.induction_on₂ x y fun ⟨a, s⟩ ⟨b, t⟩ => ?_
  dsimp only
  have hpow : (Localization.mk a s : FractionRing P4) ^ (2 ^ e') =
      Localization.mk (a ^ (2 ^ e')) (s ^ (2 ^ e')) :=
    Localization.mk_pow (2 ^ e') a s
  change piFracP4Fun e' hν ((Localization.mk a s) ^ (2 ^ e') * Localization.mk b t) =
    Localization.mk a s * piFracP4Fun e' hν (Localization.mk b t)
  rw [hpow, Localization.mk_mul, piFracP4Fun_mk, piFracP4Fun_mk, Localization.mk_mul]
  have hq : 0 < 2 ^ e' := Nat.two_pow_pos e'
  have harg : (a ^ (2 ^ e') * b) * (s ^ (2 ^ e') * t).1 ^ (2 ^ e' - 1) =
      (a * s.1 ^ (2 ^ e' - 1)) ^ (2 ^ e') * (b * t.1 ^ (2 ^ e' - 1)) := by
    rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul]
    rw [Nat.mul_comm (2 ^ e') (2 ^ e' - 1)]
    ring
  rw [harg, piP4_frob_mul e' hν, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  have hs : s.1 ^ (2 ^ e') = s.1 * s.1 ^ (2 ^ e' - 1) := (mul_pow_pred s.1 hq).symm
  rw [hs]
  ring

private theorem piFracP4_algebraMap (e' : ℕ) {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < 2 ^ e') (p : P4) :
    piFracP4 e' hν (algebraMap P4 (FractionRing P4) p) =
      algebraMap P4 (FractionRing P4) (piP4 (2 ^ e') (Nat.two_pow_pos e') ν0 p) := by
  have hmk : algebraMap P4 (FractionRing P4) p = Localization.mk p 1 :=
    (Localization.mk_one_eq_algebraMap p).symm
  have hmk2 : algebraMap P4 (FractionRing P4) (piP4 (2 ^ e') (Nat.two_pow_pos e') ν0 p) =
      Localization.mk (piP4 (2 ^ e') (Nat.two_pow_pos e') ν0 p) 1 :=
    (Localization.mk_one_eq_algebraMap _).symm
  change piFracP4Fun e' hν (algebraMap P4 (FractionRing P4) p) = _
  rw [hmk, piFracP4Fun_mk, hmk2]
  simp

private noncomputable def piFracR (e' : ℕ) {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < 2 ^ e') : FractionRing R →+ FractionRing R :=
  fracP4EquivFracR.toAddMonoidHom.comp
    ((piFracP4 e' hν).comp fracP4EquivFracR.symm.toAddMonoidHom)

private theorem piFracR_frob_mul (e' : ℕ) {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < 2 ^ e') (x y : FractionRing R) :
    piFracR e' hν (x ^ (2 ^ e') * y) = x * piFracR e' hν y := by
  change fracP4EquivFracR (piFracP4 e' hν (fracP4EquivFracR.symm (x ^ (2 ^ e') * y))) =
    x * fracP4EquivFracR (piFracP4 e' hν (fracP4EquivFracR.symm y))
  rw [map_mul, map_pow, piFracP4_frob_mul e' hν, map_mul, RingEquiv.apply_symm_apply]

private theorem piFracR_iotaR (e' : ℕ) {ν0 : Fin 4 →₀ ℕ}
    (hν : ∀ i : Fin 4, ν0 i < 2 ^ e') (p : P4) :
    piFracR e' hν (algebraMap R (FractionRing R) (iotaR p)) =
      algebraMap R (FractionRing R) (iotaR (piP4 (2 ^ e') (Nat.two_pow_pos e') ν0 p)) := by
  change fracP4EquivFracR
      (piFracP4 e' hν (fracP4EquivFracR.symm (algebraMap R (FractionRing R) (iotaR p)))) = _
  rw [fracP4EquivFracR_symm_algebraMap, piFracP4_algebraMap, fracP4EquivFracR_algebraMap]

/-!
## Part 5: Finite Frobenius spanning sets of `P1`, `A`, `B`, and `R`
-/

private theorem exists_P1_frob_span (e' : ℕ) (p : P1) :
    ∃ c : ℕ → P1, p = ∑ r ∈ Finset.range (2 ^ e'), (c r) ^ (2 ^ e') * Polynomial.X ^ r := by
  refine Polynomial.induction_on' p ?_ ?_
  · rintro p₁ p₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨fun r => c₁ r + c₂ r, ?_⟩
    rw [h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_two_pow_add, add_mul]
  · intro n a
    let q' := 2 ^ e'
    have hq : 0 < q' := Nat.two_pow_pos e'
    let k := n / q'
    let rem := Nat.mod n q'
    have hrem_lt : rem < q' := Nat.mod_lt n hq
    refine ⟨fun r => if r = rem then Polynomial.C a * Polynomial.X ^ k else 0, ?_⟩
    rw [Finset.sum_eq_single rem]
    · dsimp only
      rw [ite_eq_left rfl, mul_pow, ← Polynomial.C_pow, zmod2_pow_two_pow, ← pow_mul, mul_assoc,
        ← pow_add]
      have hdiv : k * q' + rem = n := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod n q'
      rw [hdiv, Polynomial.C_mul_X_pow_eq_monomial]
    · intro r _ hne
      dsimp only
      rw [ite_eq_right hne, zero_pow (pow_ne_zero e' (by decide : (2 : ℕ) ≠ 0)), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hrem_lt) hnot

private theorem exists_A_frob_span (e' : ℕ) (a : A) :
    ∃ c : ℕ → A, a = ∑ r ∈ Finset.range (2 ^ e'), (c r) ^ (2 ^ e') * tA ^ r := by
  obtain ⟨⟨p, u⟩, hpu⟩ := IsLocalization.mk'_surjective primeX.primeCompl a
  dsimp only at hpu
  let uInv : A := IsLocalization.mk' A 1 u
  have huInv : uInv * algebraMap P1 A u.1 = 1 := by
    rw [mul_comm]
    simp [uInv]
  have hq : 0 < 2 ^ e' := Nat.two_pow_pos e'
  have ha_eq : a = uInv ^ (2 ^ e') * algebraMap P1 A (p * u.1 ^ (2 ^ e' - 1)) := by
    have hspec : algebraMap P1 A u.1 * a = algebraMap P1 A p := by
      rw [← hpu]
      exact IsLocalization.mk'_spec' A p u
    have hmul : (algebraMap P1 A u.1) ^ (2 ^ e') * a =
        algebraMap P1 A (p * u.1 ^ (2 ^ e' - 1)) := by
      rw [← pow_pred_mul (algebraMap P1 A u.1) hq, mul_assoc, hspec, map_mul, map_pow, mul_comm]
    calc
      a = 1 * a := (one_mul a).symm
      _ = (uInv * algebraMap P1 A u.1) ^ (2 ^ e') * a := by rw [huInv, one_pow]
      _ = uInv ^ (2 ^ e') * ((algebraMap P1 A u.1) ^ (2 ^ e') * a) := by rw [mul_pow, mul_assoc]
      _ = uInv ^ (2 ^ e') * algebraMap P1 A (p * u.1 ^ (2 ^ e' - 1)) := by rw [hmul]
  obtain ⟨d, hd⟩ := exists_P1_frob_span e' (p * u.1 ^ (2 ^ e' - 1))
  refine ⟨fun r => uInv * algebraMap P1 A (d r), ?_⟩
  rw [ha_eq, hd, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, map_pow, mul_pow, mul_assoc]
  rfl

private noncomputable def gensB : Fin 7 → B :=
  ![tB, aB, bB, cB, XB, YB, ZB]

private noncomputable def genMonB (e' : ℕ) (v : Fin 7 → Fin (2 ^ e')) : B :=
  ∏ i : Fin 7, gensB i ^ (v i).val

private theorem genMonB_single {e' : ℕ} (j : Fin 7) (k : Fin (2 ^ e')) :
    genMonB e' (fun i => if i = j then k else ⟨0, Nat.two_pow_pos e'⟩) = gensB j ^ k.val := by
  unfold genMonB
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

private theorem genMonB_mul (e' : ℕ) (v w : Fin 7 → Fin (2 ^ e')) :
    ∃ (qB : B) (rem : Fin 7 → Fin (2 ^ e')),
      genMonB e' v * genMonB e' w = qB ^ (2 ^ e') * genMonB e' rem := by
  let q' := 2 ^ e'
  have hq : 0 < q' := Nat.two_pow_pos e'
  let quo : Fin 7 → ℕ := fun i => ((v i).val + (w i).val) / q'
  let rem : Fin 7 → Fin q' := fun i => ⟨Nat.mod ((v i).val + (w i).val) q', Nat.mod_lt _ hq⟩
  refine ⟨∏ i : Fin 7, gensB i ^ quo i, rem, ?_⟩
  unfold genMonB
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  rw [Nat.mul_comm (quo i) q']
  exact (Nat.div_add_mod ((v i).val + (w i).val) q').symm

private theorem exists_B_frob_span {e' : ℕ} (he' : 1 ≤ e') (x : B) :
    ∃ c : (Fin 7 → Fin (2 ^ e')) → B,
      x = ∑ v : Fin 7 → Fin (2 ^ e'), (c v) ^ (2 ^ e') * genMonB e' v := by
  let q' := 2 ^ e'
  have hq : 0 < q' := Nat.two_pow_pos e'
  have h1lt : 1 < q' := by
    have h2le : 2 ≤ 2 ^ e' := by
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ e' := Nat.pow_le_pow_right (by decide) he'
    omega
  let P : B → Prop := fun y =>
    ∃ c : (Fin 7 → Fin q') → B, y = ∑ v : Fin 7 → Fin q', (c v) ^ q' * genMonB e' v
  have hP_zero : P 0 := by
    refine ⟨fun _ => 0, ?_⟩
    symm
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [zero_pow (pow_ne_zero e' (by decide : (2 : ℕ) ≠ 0)), zero_mul]
  have hP_add : ∀ {y₁ y₂ : B}, P y₁ → P y₂ → P (y₁ + y₂) := by
    rintro y₁ y₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨fun v => c₁ v + c₂ v, ?_⟩
    rw [h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_two_pow_add, add_mul]
  have hP_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → B),
      (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hP_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hP_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hP_term : ∀ (b : B) (v : Fin 7 → Fin q'), P (b ^ q' * genMonB e' v) := by
    intro b v
    refine ⟨fun u => if u = v then b else 0, ?_⟩
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv
      dsimp only
      rw [ite_eq_right huv, zero_pow (pow_ne_zero e' (by decide : (2 : ℕ) ≠ 0)), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ v) hnot
  have hP_gen : ∀ j : Fin 7, P (gensB j) := by
    intro j
    have hEq : gensB j = (1 : B) ^ q' *
        genMonB e' (fun i => if i = j then ⟨1, h1lt⟩ else ⟨0, hq⟩) := by
      rw [one_pow, one_mul, genMonB_single, pow_one]
    rw [hEq]
    exact hP_term 1 _
  have hx : x ∈ Algebra.adjoin A ({aB, bB, cB, XB, YB, ZB} : Set B) := by
    rw [← B_eq_adjoin]
    trivial
  refine Algebra.adjoin_induction (p := fun y _ => P y) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hP_gen 1
    · exact hP_gen 2
    · exact hP_gen 3
    · exact hP_gen 4
    · exact hP_gen 5
    · exact hP_gen 6
  · intro r
    obtain ⟨c, hc⟩ := exists_A_frob_span e' r
    have hr : algebraMap A B r =
        ∑ k : Fin q', (algebraMap A B (c k.val)) ^ q' * tB ^ k.val := by
      rw [hc, map_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun k => algebraMap A B ((c k) ^ q' * tA ^ k)) q']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, map_pow]
      rfl
    rw [hr]
    refine hP_sum Finset.univ _ fun k _ => ?_
    have hEq : (algebraMap A B (c k.val)) ^ q' * tB ^ k.val =
        (algebraMap A B (c k.val)) ^ q' *
          genMonB e' (fun i => if i = 0 then k else ⟨0, hq⟩) := by
      rw [genMonB_single]
      rfl
    rw [hEq]
    exact hP_term _ _
  · intro y₁ y₂ _ _ h₁ h₂
    exact hP_add h₁ h₂
  · rintro y₁ y₂ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    rw [h₁, h₂, Finset.sum_mul]
    refine hP_sum Finset.univ _ fun v _ => ?_
    rw [Finset.mul_sum]
    refine hP_sum Finset.univ _ fun w _ => ?_
    obtain ⟨qB, rem, hmul⟩ := genMonB_mul e' v w
    have hterm : ((c₁ v) ^ q' * genMonB e' v) * ((c₂ w) ^ q' * genMonB e' w) =
        (c₁ v * c₂ w * qB) ^ q' * genMonB e' rem := by
      calc
        ((c₁ v) ^ q' * genMonB e' v) * ((c₂ w) ^ q' * genMonB e' w)
          = (c₁ v) ^ q' * (c₂ w) ^ q' * (genMonB e' v * genMonB e' w) := by ring
        _ = (c₁ v) ^ q' * (c₂ w) ^ q' * (qB ^ q' * genMonB e' rem) := by rw [hmul]
        _ = (c₁ v * c₂ w * qB) ^ q' * genMonB e' rem := by
            rw [mul_pow, mul_pow]
            ring
    rw [hterm]
    exact hP_term _ _

private theorem exists_R_frob_span {e' : ℕ} (he' : 1 ≤ e') (r : R) :
    ∃ c : (Fin 7 → Fin (2 ^ e')) → R,
      r = ∑ v : Fin 7 → Fin (2 ^ e'), (c v) ^ (2 ^ e') * algebraMap B R (genMonB e' v) := by
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective mB.primeCompl r
  dsimp only at hbs
  let sInv : R := IsLocalization.mk' R 1 s
  have hsInv : sInv * algebraMap B R s.1 = 1 := by
    rw [mul_comm]
    simp [sInv]
  have hq : 0 < 2 ^ e' := Nat.two_pow_pos e'
  have hr_eq : r = sInv ^ (2 ^ e') * algebraMap B R (b * s.1 ^ (2 ^ e' - 1)) := by
    have hspec : algebraMap B R s.1 * r = algebraMap B R b := by
      rw [← hbs]
      exact IsLocalization.mk'_spec' R b s
    have hmul : (algebraMap B R s.1) ^ (2 ^ e') * r =
        algebraMap B R (b * s.1 ^ (2 ^ e' - 1)) := by
      rw [← pow_pred_mul (algebraMap B R s.1) hq, mul_assoc, hspec, map_mul, map_pow, mul_comm]
    calc
      r = 1 * r := (one_mul r).symm
      _ = (sInv * algebraMap B R s.1) ^ (2 ^ e') * r := by rw [hsInv, one_pow]
      _ = sInv ^ (2 ^ e') * ((algebraMap B R s.1) ^ (2 ^ e') * r) := by rw [mul_pow, mul_assoc]
      _ = sInv ^ (2 ^ e') * algebraMap B R (b * s.1 ^ (2 ^ e' - 1)) := by rw [hmul]
  obtain ⟨d, hd⟩ := exists_B_frob_span he' (b * s.1 ^ (2 ^ e' - 1))
  refine ⟨fun v => sInv * algebraMap B R (d v), ?_⟩
  rw [hr_eq, hd, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul, map_pow, mul_pow, mul_assoc]

/-!
## Part 6: Clearing denominators of `psiFrac` and proving `delta_multiplier_reduction`
-/

private theorem pullback_psiFrac_of_clear
    {e' : ℕ} (he' : 1 ≤ e')
    (psiFrac : FractionRing R →+ FractionRing R)
    (hpsiFrac_frob : ∀ x y : FractionRing R, psiFrac (x ^ (2 ^ e') * y) = x * psiFrac y)
    (hclear_B : ∀ b : B, ∃ (k : ℕ) (y : R),
      (algebraMap R (FractionRing R) deltaR) ^ k *
          psiFrac (algebraMap R (FractionRing R) (algebraMap B R b)) =
        algebraMap R (FractionRing R) y)
    (d0 : R) (hpsiFrac_d0 : psiFrac (algebraMap R (FractionRing R) d0) = 1) :
    ∃ ell : ℕ, 1 ≤ ell ∧
      ∃ psi : R →+ R,
        (∀ a x : R, psi (a ^ (2 ^ e') * x) = a * psi x) ∧
        psi d0 = deltaR ^ ell := by
  obtain ⟨kFun, yFun, hyFun_spec⟩ :
      ∃ (kFun : (Fin 7 → Fin (2 ^ e')) → ℕ) (yFun : (Fin 7 → Fin (2 ^ e')) → R),
        ∀ v : Fin 7 → Fin (2 ^ e'),
          (algebraMap R (FractionRing R) deltaR) ^ (kFun v) *
              psiFrac (algebraMap R (FractionRing R) (algebraMap B R (genMonB e' v))) =
            algebraMap R (FractionRing R) (yFun v) :=
    ⟨fun v => Classical.choose (hclear_B (genMonB e' v)),
      fun v => Classical.choose (Classical.choose_spec (hclear_B (genMonB e' v))),
      fun v => Classical.choose_spec (Classical.choose_spec (hclear_B (genMonB e' v)))⟩
  obtain ⟨ell, hell, hk_le⟩ :
      ∃ ell : ℕ, 1 ≤ ell ∧ ∀ v : Fin 7 → Fin (2 ^ e'), kFun v ≤ ell :=
    ⟨max 1 (Finset.univ.sup kFun), le_max_left 1 _, fun v =>
      le_trans (Finset.le_sup (f := kFun) (Finset.mem_univ v)) (le_max_right 1 _)⟩
  have hgen_ell : ∀ v : Fin 7 → Fin (2 ^ e'),
      (algebraMap R (FractionRing R) deltaR) ^ ell *
          psiFrac (algebraMap R (FractionRing R) (algebraMap B R (genMonB e' v))) =
        algebraMap R (FractionRing R) (deltaR ^ (ell - kFun v) * yFun v) := by
    intro v
    have hsplit : (algebraMap R (FractionRing R) deltaR) ^ ell =
        (algebraMap R (FractionRing R) deltaR) ^ (ell - kFun v) *
          (algebraMap R (FractionRing R) deltaR) ^ (kFun v) := by
      rw [← pow_add, Nat.sub_add_cancel (hk_le v)]
    rw [hsplit, mul_assoc, hyFun_spec v, map_mul, map_pow]
  have hmem_range : ∀ r : R, ∃ y : R,
      (algebraMap R (FractionRing R) deltaR) ^ ell * psiFrac (algebraMap R (FractionRing R) r) =
        algebraMap R (FractionRing R) y := by
    intro r
    obtain ⟨c, hc⟩ := exists_R_frob_span he' r
    refine ⟨∑ v : Fin 7 → Fin (2 ^ e'), c v * (deltaR ^ (ell - kFun v) * yFun v), ?_⟩
    conv_lhs => rw [hc]
    rw [map_sum, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, hpsiFrac_frob]
    calc
      (algebraMap R (FractionRing R) deltaR) ^ ell *
          (algebraMap R (FractionRing R) (c v) *
            psiFrac (algebraMap R (FractionRing R) (algebraMap B R (genMonB e' v))))
        = algebraMap R (FractionRing R) (c v) *
            ((algebraMap R (FractionRing R) deltaR) ^ ell *
              psiFrac (algebraMap R (FractionRing R) (algebraMap B R (genMonB e' v)))) := by ring
      _ = algebraMap R (FractionRing R) (c v) *
            algebraMap R (FractionRing R) (deltaR ^ (ell - kFun v) * yFun v) := by
          rw [hgen_ell v]
      _ = algebraMap R (FractionRing R) (c v * (deltaR ^ (ell - kFun v) * yFun v)) := by
          rw [← map_mul]
  obtain ⟨psiFun, hpsiFun_spec⟩ :
      ∃ psiFun : R → R, ∀ r : R,
        algebraMap R (FractionRing R) (psiFun r) =
          (algebraMap R (FractionRing R) deltaR) ^ ell *
            psiFrac (algebraMap R (FractionRing R) r) :=
    ⟨fun r => Classical.choose (hmem_range r),
      fun r => (Classical.choose_spec (hmem_range r)).symm⟩
  let psi : R →+ R :=
    { toFun := psiFun
      map_zero' := by
        apply IsFractionRing.injective R (FractionRing R)
        rw [hpsiFun_spec 0, map_zero, map_zero, mul_zero]
      map_add' := fun r₁ r₂ => by
        apply IsFractionRing.injective R (FractionRing R)
        rw [hpsiFun_spec (r₁ + r₂), map_add, map_add, mul_add, map_add,
          hpsiFun_spec r₁, hpsiFun_spec r₂] }
  refine ⟨ell, hell, psi, ?_, ?_⟩
  · intro a x
    apply IsFractionRing.injective R (FractionRing R)
    change algebraMap R (FractionRing R) (psiFun (a ^ (2 ^ e') * x)) =
      algebraMap R (FractionRing R) (a * psiFun x)
    rw [hpsiFun_spec, map_mul (algebraMap R (FractionRing R)), map_pow, hpsiFrac_frob,
      map_mul (algebraMap R (FractionRing R)), hpsiFun_spec]
    ring
  · apply IsFractionRing.injective R (FractionRing R)
    change algebraMap R (FractionRing R) (psiFun d0) =
      algebraMap R (FractionRing R) (deltaR ^ ell)
    rw [hpsiFun_spec d0, hpsiFrac_d0, mul_one, map_pow]

/-- Existence of a `2 ^ e'`-semilinear additive map `psi : R →+ R` mapping `d0` to `deltaR ^ ell`. -/
theorem exists_psi_deltaR_pow (d0 : R) (hd0 : d0 ≠ 0) :
    ∃ (e' ell : ℕ), 1 ≤ ell ∧
      ∃ psi : R →+ R,
        (∀ a x : R, psi (a ^ (2 ^ e') * x) = a * psi x) ∧
        psi d0 = deltaR ^ ell := by
  -- Step 1: Write `d0 = b0 / s0` and clear `b0` into `iotaP4 f0` with `f0 ≠ 0`.
  obtain ⟨⟨b0, s0⟩, hb0s0⟩ := IsLocalization.mk'_surjective mB.primeCompl d0
  dsimp only at hb0s0
  have hb0_ne : b0 ≠ 0 := by
    intro h0
    apply hd0
    rw [← hb0s0, h0, IsLocalization.mk'_zero]
  obtain ⟨u0, hu0, k0, f0, hf0_eq⟩ := exists_clear_B b0
  have hf0_ne : f0 ≠ 0 := by
    intro h0
    have hB0 : P1ToB u0 * deltaB ^ k0 * b0 = 0 := by
      rw [hf0_eq, h0, map_zero]
    exact mul_ne_zero (mul_ne_zero (P1ToB_ne_zero_of_mem hu0) (pow_ne_zero k0 deltaB_ne_zero))
      hb0_ne hB0
  -- Step 2: Pick a monomial `ν0` in `f0.support` and choose `e' ≥ 1` with all exponents `< 2 ^ e'`.
  have hsupp_ne : f0.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf0_ne
    ext m
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact MvPolynomial.notMem_support_iff.mp (by rw [hemp]; exact Finset.notMem_empty m)
  obtain ⟨ν0, hν0⟩ := hsupp_ne
  obtain ⟨e', he', hbound⟩ :
      ∃ e' : ℕ, 1 ≤ e' ∧ ∀ m ∈ f0.support, ∀ i : Fin 4, m i < 2 ^ e' := by
    let M : ℕ := f0.support.sup fun m => Finset.univ.sup fun i : Fin 4 => m i
    refine ⟨M + 1, Nat.succ_le_succ (Nat.zero_le M), fun m hm i => ?_⟩
    have hmi : m i ≤ Finset.univ.sup (fun j : Fin 4 => m j) :=
      Finset.le_sup (f := fun j : Fin 4 => m j) (Finset.mem_univ i)
    have hmM : Finset.univ.sup (fun j : Fin 4 => m j) ≤ M :=
      Finset.le_sup (f := fun n => Finset.univ.sup fun j : Fin 4 => n j) hm
    have hlt : M < 2 ^ (M + 1) :=
      lt_trans (Nat.lt_succ_self M) (Nat.lt_two_pow_self (n := M + 1))
    omega
  have hq : 0 < 2 ^ e' := Nat.two_pow_pos e'
  have hν : ∀ i : Fin 4, ν0 i < 2 ^ e' := hbound ν0 hν0
  -- Step 3: Build `psiFrac : FractionRing R →+ FractionRing R` with `psiFrac d0 = 1`.
  let cClearB : B := P1ToB u0 * deltaB ^ k0 * s0.1
  let cClearR : R := algebraMap B R cClearB
  have hcClear_d0 : cClearR * d0 = iotaR f0 := by
    have hspec : algebraMap B R s0.1 * d0 = algebraMap B R b0 := by
      rw [← hb0s0]
      exact IsLocalization.mk'_spec' R b0 s0
    calc
      cClearR * d0
        = algebraMap B R (P1ToB u0 * deltaB ^ k0) * (algebraMap B R s0.1 * d0) := by
          simp only [cClearR, cClearB, map_mul, mul_assoc]
      _ = algebraMap B R (P1ToB u0 * deltaB ^ k0 * b0) := by
          rw [hspec, ← map_mul]
      _ = iotaR f0 := by
          rw [hf0_eq]
          rfl
  let psiFrac : FractionRing R →+ FractionRing R :=
    (piFracR e' hν).comp (AddMonoidHom.mulLeft (algebraMap R (FractionRing R) cClearR))
  have hpsiFrac_apply : ∀ x : FractionRing R,
      psiFrac x = piFracR e' hν (algebraMap R (FractionRing R) cClearR * x) :=
    fun _ => rfl
  have hpsiFrac_frob : ∀ x y : FractionRing R, psiFrac (x ^ (2 ^ e') * y) = x * psiFrac y := by
    intro x y
    rw [hpsiFrac_apply, hpsiFrac_apply]
    have hcomm : algebraMap R (FractionRing R) cClearR * (x ^ (2 ^ e') * y) =
        x ^ (2 ^ e') * (algebraMap R (FractionRing R) cClearR * y) := by ring
    rw [hcomm, piFracR_frob_mul e' hν]
  have hpsiFrac_d0 : psiFrac (algebraMap R (FractionRing R) d0) = 1 := by
    rw [hpsiFrac_apply, ← map_mul, hcClear_d0, piFracR_iotaR e' hν f0,
      piP4_eq_one_of_bound e' hν0 hbound, map_one, map_one]
  -- Step 4: For each `b : B`, some power of `deltaR` clears `psiFrac (b)` into `R`.
  have hclear_B : ∀ b : B, ∃ (k : ℕ) (y : R),
      (algebraMap R (FractionRing R) deltaR) ^ k *
          psiFrac (algebraMap R (FractionRing R) (algebraMap B R b)) =
        algebraMap R (FractionRing R) y := by
    intro b
    obtain ⟨u, hu, k, f, hf⟩ := exists_clear_B (cClearB * b)
    have hkle : k ≤ 2 ^ e' * k := by
      have h1 : 1 * k ≤ 2 ^ e' * k := Nat.mul_le_mul_right k hq
      simpa using h1
    let F : P4 := embedP1 u ^ (2 ^ e' - 1) * deltaP4 ^ (2 ^ e' * k - k) * f
    have hF_eq : (P1ToB u * deltaB ^ k) ^ (2 ^ e') * (cClearB * b) = iotaP4 F := by
      have hu_pow : P1ToB u ^ (2 ^ e' - 1) * P1ToB u = P1ToB u ^ (2 ^ e') :=
        pow_pred_mul (P1ToB u) hq
      have hd_pow : deltaB ^ (2 ^ e' * k - k) * deltaB ^ k = (deltaB ^ k) ^ (2 ^ e') := by
        rw [← pow_add, Nat.sub_add_cancel hkle, ← pow_mul, Nat.mul_comm]
      calc
        (P1ToB u * deltaB ^ k) ^ (2 ^ e') * (cClearB * b)
          = (P1ToB u ^ (2 ^ e' - 1) * deltaB ^ (2 ^ e' * k - k)) *
              (P1ToB u * deltaB ^ k * (cClearB * b)) := by
            rw [mul_pow, ← hu_pow, ← hd_pow]
            ring
        _ = (P1ToB u ^ (2 ^ e' - 1) * deltaB ^ (2 ^ e' * k - k)) * iotaP4 f := by rw [hf]
        _ = iotaP4 F := by
            simp [F, map_mul, map_pow, iotaP4_embedP1, iotaP4_deltaP4]
    have hpi_F := congrArg (piFracR e' hν)
      (congrArg (fun z : B => algebraMap R (FractionRing R) (algebraMap B R z)) hF_eq)
    have hpi_lhs : piFracR e' hν
        (algebraMap R (FractionRing R)
          (algebraMap B R ((P1ToB u * deltaB ^ k) ^ (2 ^ e') * (cClearB * b)))) =
        algebraMap R (FractionRing R) (algebraMap B R (P1ToB u)) *
          ((algebraMap R (FractionRing R) deltaR) ^ k *
            psiFrac (algebraMap R (FractionRing R) (algebraMap B R b))) := by
      rw [hpsiFrac_apply]
      simp only [map_mul, map_pow]
      rw [piFracR_frob_mul e' hν]
      simp only [deltaR, cClearR, mul_assoc]
    have hpi_rhs : piFracR e' hν (algebraMap R (FractionRing R) (algebraMap B R (iotaP4 F))) =
        algebraMap R (FractionRing R) (iotaR (piP4 (2 ^ e') hq ν0 F)) :=
      piFracR_iotaR e' hν F
    rw [hpi_lhs, hpi_rhs] at hpi_F
    obtain ⟨vU, hvU⟩ := isUnit_P1ToB_of_mem hu
    let vB : B := (vU⁻¹ : Bˣ)
    have hvB_mul : vB * P1ToB u = 1 := by
      simp [vB, ← hvU]
    refine ⟨k, algebraMap B R vB * iotaR (piP4 (2 ^ e') hq ν0 F), ?_⟩
    have hmul_vB := congrArg (fun z => algebraMap R (FractionRing R) (algebraMap B R vB) * z) hpi_F
    have hleft : algebraMap R (FractionRing R) (algebraMap B R vB) *
        (algebraMap R (FractionRing R) (algebraMap B R (P1ToB u)) *
          ((algebraMap R (FractionRing R) deltaR) ^ k *
            psiFrac (algebraMap R (FractionRing R) (algebraMap B R b)))) =
        (algebraMap R (FractionRing R) deltaR) ^ k *
          psiFrac (algebraMap R (FractionRing R) (algebraMap B R b)) := by
      rw [← mul_assoc, ← map_mul, ← map_mul, hvB_mul, map_one, map_one, one_mul]
    rw [hleft, ← map_mul] at hmul_vB
    exact hmul_vB
  obtain ⟨ell, hell, psi, hpsi_frob, hpsi_d0⟩ :=
    pullback_psiFrac_of_clear he' psiFrac hpsiFrac_frob hclear_B d0 hpsiFrac_d0
  exact ⟨e', ell, hell, psi, hpsi_frob, hpsi_d0⟩

/-- Lemma 3.1(2) (`lem:delta`): tight-closure membership with arbitrary nonzero multiplier `d0`
reduces to a power of `deltaR`. -/
theorem delta_multiplier_reduction
    (I : Ideal R) (w d0 : R) (hd0 : d0 ≠ 0)
    (hevent : ∀ᶠ e : ℕ in Filter.atTop,
      d0 * w ^ (2 ^ e) ∈ Ideal.span ((fun a : R => a ^ (2 ^ e)) '' (I : Set R))) :
    ∃ (ell E : ℕ), 1 ≤ ell ∧ ∀ e : ℕ, E ≤ e →
      deltaR ^ ell * w ^ (2 ^ e) ∈ Ideal.span ((fun a : R => a ^ (2 ^ e)) '' (I : Set R)) := by
  obtain ⟨e', ell, hell, psi, hpsi_frob, hpsi_d0⟩ := exists_psi_deltaR_pow d0 hd0
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨ell, E, hell, fun e he => ?_⟩
  have hmem : d0 * w ^ (2 ^ (e + e')) ∈
      Ideal.span ((fun a : R => a ^ (2 ^ (e + e'))) '' (I : Set R)) :=
    hE (e + e') (le_trans he (Nat.le_add_right e e'))
  rw [show Ideal.span ((fun a : R => a ^ (2 ^ (e + e'))) '' (I : Set R)) =
      Submodule.span R ((fun a : R => a ^ (2 ^ (e + e'))) '' (I : Set R)) from rfl,
    Finsupp.mem_span_image_iff_linearCombination] at hmem
  rcases hmem with ⟨l, hl_supp, hl_eq⟩
  have hcomb : d0 * (w ^ (2 ^ e)) ^ (2 ^ e') =
      ∑ a ∈ l.support, (a ^ (2 ^ e)) ^ (2 ^ e') * l a := by
    have hpow_w : w ^ (2 ^ (e + e')) = (w ^ (2 ^ e)) ^ (2 ^ e') := by
      rw [pow_add, pow_mul]
    rw [← hpow_w, ← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_eq_mul, mul_comm, pow_add, pow_mul]
  have hpsi_eq := congrArg psi hcomb
  have hlhs : psi (d0 * (w ^ (2 ^ e)) ^ (2 ^ e')) = deltaR ^ ell * w ^ (2 ^ e) := by
    rw [mul_comm, hpsi_frob, hpsi_d0, mul_comm]
  have hrhs : psi (∑ a ∈ l.support, (a ^ (2 ^ e)) ^ (2 ^ e') * l a) =
      ∑ a ∈ l.support, a ^ (2 ^ e) * psi (l a) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hpsi_frob (a ^ (2 ^ e)) (l a)
  rw [hlhs, hrhs] at hpsi_eq
  rw [hpsi_eq]
  refine Ideal.sum_mem _ fun a ha => ?_
  have haI : a ∈ (I : Set R) := hl_supp ha
  have ha_pow : a ^ (2 ^ e) ∈ Ideal.span ((fun x : R => x ^ (2 ^ e)) '' (I : Set R)) :=
    Ideal.subset_span ⟨a, haI, rfl⟩
  exact Ideal.mul_mem_right (psi (l a)) _ ha_pow

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
