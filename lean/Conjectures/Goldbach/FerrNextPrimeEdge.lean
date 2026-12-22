import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.FerrNextLevelInversion

open scoped BigOperators

theorem Conjectures.Goldbach.FerrNextPrimeEdge : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ N → ∀ u : (ZMod N)ˣ, p * B (p^k) u ≠ B (p^(k-1)) u → 1 < k → ∃ χ ∈ X, χ.conductor = p^k ∧ χ (-1) = 1 ∧ S χ ≠ 0)) := by
  classical
  intro N hN h4 hEven
  let P := (Finset.univ : Finset (ZMod N)ˣ).filter
    (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
  let S : DirichletCharacter ℂ N → ℂ := fun χ => ∑ a ∈ P, χ (a : ZMod N)
  let D : ℕ → Finset (DirichletCharacter ℂ N) :=
    fun d => Finset.univ.filter (fun χ => χ.conductor ∣ d)
  let B : ℕ → (ZMod N)ˣ → ℕ :=
    fun d u => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
  change ∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ N → ∀ u : (ZMod N)ˣ,
    p * B (p^k) u ≠ B (p^(k-1)) u → 1 < k →
    ∃ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      χ.conductor = p^k ∧ χ (-1) = 1 ∧ S χ ≠ 0
  intro p k hp hk hd u hdiff hk'
  have hpow (i : ℕ) (hi : 0 < i) : p ^ (i - 1) * p = p ^ i := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
  have hpowdvd : p^(k-1) ∣ p^k := ⟨p, (hpow k hk).symm⟩
  have hd' : p^(k-1) ∣ N := hpowdvd.trans hd
  have hc : ∀ a ∈ P, -a ∈ P := by
    intro a ha
    simp [P, Units.val_neg, and_comm] at ha ⊢
    exact ha
  have hvanish (χ : DirichletCharacter ℂ N) (hχ : χ (-1) ≠ 1) : S χ = 0 := by
    apply eq_zero_of_mul_eq_self_left hχ
    unfold S
    calc
      χ (-1) * (∑ a ∈ P, χ (a : ZMod N)) =
          ∑ a ∈ P, χ ((-a : (ZMod N)ˣ) : ZMod N) := by
        simp [Finset.mul_sum, Units.val_neg, ← map_mul]
      _ = ∑ a ∈ P, χ (a : ZMod N) :=
        Finset.sum_nbij' (fun a => -a) (fun a => -a) hc hc
          (fun a _ => neg_neg a) (fun a _ => neg_neg a) (fun _ _ => rfl)
  have hlarge : (∑ χ ∈ D (p^k), star (χ (u : ZMod N)) * S χ) =
      ((p^k).totient : ℂ) * (B (p^k) u : ℂ) :=
    Conjectures.Goldbach.FerrNextLevelInversion N h4 hEven (p^k) hd u
  have hsmall : (∑ χ ∈ D (p^(k-1)), star (χ (u : ZMod N)) * S χ) =
      ((p^(k-1)).totient : ℂ) * (B (p^(k-1)) u : ℂ) :=
    Conjectures.Goldbach.FerrNextLevelInversion N h4 hEven (p^(k-1)) hd' u
  by_contra hnone
  have hsub : D (p^(k-1)) ⊆ D (p^k) := by
    intro χ hχ
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    exact hχ.trans hpowdvd
  have hsame : (∑ χ ∈ D (p^(k-1)), star (χ (u : ZMod N)) * S χ) =
      ∑ χ ∈ D (p^k), star (χ (u : ZMod N)) * S χ := by
    apply Finset.sum_subset hsub
    intro χ hχ hχ'
    have hdiv : χ.conductor ∣ p^k := by simpa [D] using hχ
    have hndiv : ¬χ.conductor ∣ p^(k-1) := by simpa [D] using hχ'
    obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).mp hdiv
    have hjk : j = k := by
      by_contra hne
      apply hndiv
      rw [he]
      exact pow_dvd_pow p (by omega)
    have heq : χ.conductor = p^k := by simpa [hjk] using he
    have hz : S χ = 0 := by
      by_cases hpar : χ (-1) = 1
      · by_contra hS
        exact hnone ⟨χ, Finset.mem_univ _, heq, hpar, hS⟩
      · exact hvanish χ hpar
    simp [hz]
  rw [hsmall, hlarge] at hsame
  have hphi : (p^k).totient = p * (p^(k-1)).totient := by
    rw [Nat.totient_prime_pow hp hk, Nat.totient_prime_pow hp (by omega : 0 < k-1),
      ← hpow (k-1) (by omega)]
    ac_rfl
  rw [hphi, Nat.cast_mul] at hsame
  have hphi_ne : ((p^(k-1)).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  apply hdiff
  have hcancel : (B (p^(k-1)) u : ℂ) = (p : ℂ) * (B (p^k) u : ℂ) := by
    apply mul_left_cancel₀ hphi_ne
    rw [mul_comm (p : ℂ) ((p^(k-1)).totient : ℂ), mul_assoc] at hsame
    exact hsame
  exact_mod_cast hcancel.symm
