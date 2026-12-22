import Mathlib

namespace Conjectures.Goldbach.FerrNextLogDiagonalCorrectionAux

private lemma star_dirichlet_unit {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : (ZMod N)ˣ) :
    star (χ (a : ZMod N)) = χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have h1 : ‖χ (a : ZMod N)‖ = 1 := χ.unit_norm_eq_one a
  have hne : χ (a : ZMod N) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hmul : star (χ (a : ZMod N)) * χ (a : ZMod N) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', h1]
    norm_num
  have hinv : χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (a : ZMod N) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  exact mul_right_cancel₀ hne (hmul.trans hinv.symm)

private lemma T_one_eq {N : ℕ} [NeZero N] (w : (ZMod N)ˣ → ℝ) :
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * 1)) =
      (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, ((w a * w (-a) : ℝ) : ℂ) := by
  intro F
  have h1 : ∀ χ : DirichletCharacter ℂ N,
      χ (-1) * star (F χ) * F (χ * 1) =
      ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
        ((w a * w b : ℝ) : ℂ) * χ (((-a⁻¹ * b : (ZMod N)ˣ) : ZMod N)) := by
    intro χ
    rw [mul_one]
    dsimp only [F]
    rw [star_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      star_dirichlet_unit χ a]
    have hchar : χ (-1) * χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (b : ZMod N) =
        χ (((-a⁻¹ * b : (ZMod N)ˣ) : ZMod N)) := by
      rw [← map_mul, ← map_mul]
      congr 1
      simp
    push_cast
    linear_combination (w a : ℂ) * (w b : ℂ) * hchar
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : (∑ a : (ZMod N)ˣ, ∑ χ : DirichletCharacter ℂ N, ∑ b : (ZMod N)ˣ,
        ((w a * w b : ℝ) : ℂ) * χ (((-a⁻¹ * b : (ZMod N)ˣ) : ZMod N))) =
      ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ, ((w a * w b : ℝ) : ℂ) *
        ∑ χ : DirichletCharacter ℂ N, χ (((-a⁻¹ * b : (ZMod N)ˣ) : ZMod N)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinner : ∀ b : (ZMod N)ˣ,
      ((w a * w b : ℝ) : ℂ) * ∑ χ : DirichletCharacter ℂ N, χ (((-a⁻¹ * b : (ZMod N)ˣ) : ZMod N)) =
      if b = -a then (N.totient : ℂ) * ((w a * w b : ℝ) : ℂ) else 0 := by
    intro b
    rw [DirichletCharacter.sum_characters_eq ℂ]
    have hiff : (((-a⁻¹ * b : (ZMod N)ˣ) : ZMod N) = 1) ↔ b = -a := by
      rw [← Units.val_one, Units.ext_iff.symm]
      constructor
      · intro h
        have h2 : (-a : (ZMod N)ˣ) * (-a⁻¹ * b) = (-a : (ZMod N)ˣ) * 1 := congrArg _ h
        have h3 : b = -a := by
          have : -a = b := by simpa [mul_assoc] using h2.symm
          exact this.symm
        exact h3
      · intro h
        subst h
        simp
    by_cases hb : b = -a
    · subst hb
      have heq : ((-a⁻¹ * -a : (ZMod N)ˣ) : ZMod N) = 1 := by simp
      rw [if_pos heq, if_pos rfl]
      ring
    · have hne : ((-a⁻¹ * b : (ZMod N)ˣ) : ZMod N) ≠ 1 := fun h => hb (hiff.mp h)
      rw [if_neg hne, if_neg hb, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (-a)]
  simp

private lemma val_neg_unit {N : ℕ} [NeZero N] (hN : 4 ≤ N) (a : (ZMod N)ˣ) :
    ((-a : (ZMod N)ˣ) : ZMod N).val = N - (a : ZMod N).val := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hne : (a : ZMod N) ≠ 0 := a.isUnit.ne_zero
  haveI : NeZero (a : ZMod N) := ⟨hne⟩
  simpa using ZMod.val_neg_of_ne_zero (a : ZMod N)

end Conjectures.Goldbach.FerrNextLogDiagonalCorrectionAux

open Conjectures.Goldbach.FerrNextLogDiagonalCorrectionAux

theorem Conjectures.Goldbach.FerrNextLogDiagonalCorrection : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    let h := fun a : (ZMod N)ˣ => w a * w (-a)
    let v := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
    (T 1).re + d * (v (N / 2))^2 = d * ∑ p ∈ Finset.range (N+1), v p * v (N-p)) := by
  classical
  intro N _ hN hEven
  dsimp only
  set w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
  set F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
  set T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
  set d := (N.totient : ℝ)
  set v := fun p : ℕ => if p.Prime then Real.log (p : ℝ) else 0
  have hT1 : (T 1).re = d * ∑ a : (ZMod N)ˣ, w a * w (-a) := by
    have hC := T_one_eq w
    have hC' : T 1 = ((d * ∑ a : (ZMod N)ˣ, w a * w (-a) : ℝ) : ℂ) := by
      simpa [T, F, d, Complex.ofReal_sum] using hC
    rw [hC', Complex.ofReal_re]
  have hcop : (∑ a : (ZMod N)ˣ, w a * w (-a)) =
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p => Nat.Coprime p N), v p * v (N - p) := by
    refine Finset.sum_bij (fun (a : (ZMod N)ˣ) _ => (a : ZMod N).val) ?_ ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_trans (ZMod.val_lt (a : ZMod N)) (Nat.lt_succ_self N), ZMod.val_coe_unit_coprime a⟩
    · intro a _ b _ hab
      apply Units.ext
      exact (ZMod.val_injective N) hab
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨hp_lt, hpcop⟩
      have hpN : p < N := by
        by_contra hge
        have heq : p = N := by omega
        rw [heq] at hpcop
        have : Nat.gcd N N = 1 := hpcop
        rw [Nat.gcd_self] at this
        omega
      refine ⟨ZMod.unitOfCoprime p hpcop, Finset.mem_univ _, ?_⟩
      simpa [ZMod.coe_unitOfCoprime] using ZMod.val_natCast_of_lt hpN
    · intro a _
      simp only [w, v, val_neg_unit hN a]
  have hnoncop : (∑ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ Nat.Coprime p N), v p * v (N - p)) =
      (v (N / 2)) ^ 2 := by
    obtain ⟨k, hk⟩ := hEven
    have hhalf : N / 2 = k := by omega
    have hmem : N / 2 ∈ (Finset.range (N + 1)).filter (fun p => ¬ Nat.Coprime p N) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      intro hcop2
      have hdvd : N / 2 ∣ N := ⟨2, by omega⟩
      have hgcd : Nat.gcd (N / 2) N = N / 2 := Nat.gcd_eq_left hdvd
      have : Nat.gcd (N / 2) N = 1 := hcop2
      omega
    rw [Finset.sum_eq_single_of_mem (N / 2) hmem]
    · have : N - N / 2 = N / 2 := by omega
      rw [this, sq]
    · intro p hp hne
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      by_cases hpP : p.Prime
      · by_cases hqP : (N - p).Prime
        · exfalso
          have hpdvdN : p ∣ N := by
            by_contra hnd
            exact hp.2 (hpP.coprime_iff_not_dvd.mpr hnd)
          have hpdvdQ : p ∣ N - p := Nat.dvd_sub hpdvdN dvd_rfl
          have heq : p = N - p := ((Nat.dvd_prime hqP).mp hpdvdQ).resolve_left hpP.ne_one
          omega
        · simp [v, hpP, hqP]
      · simp [v, hpP]
  have hsplit : (∑ p ∈ Finset.range (N + 1), v p * v (N - p)) =
      (∑ p ∈ (Finset.range (N + 1)).filter (fun p => Nat.Coprime p N), v p * v (N - p)) +
      (∑ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ Nat.Coprime p N), v p * v (N - p)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun p => Nat.Coprime p N) _).symm
  rw [hT1, hsplit, ← hcop, hnoncop]
  ring
