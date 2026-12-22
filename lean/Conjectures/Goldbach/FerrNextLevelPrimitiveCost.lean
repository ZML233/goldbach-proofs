import Mathlib

open Finset
open scoped Classical

namespace FerrNextLevelPrimitiveCostAux

lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  change ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma sum_level_energy {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N)
    (P : Finset (ZMod N)ˣ) :
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun u : (ZMod N)ˣ => (P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∑ χ ∈ D, ‖S χ‖ ^ 2) = (d.totient : ℝ) * ∑ u ∈ P, (B u : ℝ) := by
  intro X S D B
  have hbij : (∑ χ ∈ D, ‖S χ‖ ^ 2) = ∑ ψ : DirichletCharacter ℂ d, ‖S (DirichletCharacter.changeLevel hd ψ)‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hd ψ) ?_ ?_ ?_ ?_
    · intro ψ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ψ.conductor_changeLevel hd]
      exact DirichletCharacter.conductor_dvd_level ψ
    · intro ψ₁ _ ψ₂ _ h
      exact DirichletCharacter.changeLevel_injective hd h
    · intro χ hχ
      have hdvd : χ.conductor ∣ d := (Finset.mem_filter.mp hχ).2
      have hfac : χ.FactorsThrough d :=
        (χ.mem_conductorSet_iff_conductor_dvd hd).mpr hdvd
      exact ⟨hfac.χ₀, Finset.mem_univ _, hfac.eq_changeLevel.symm⟩
    · intro _ _; rfl
  rw [hbij]
  have hcomplex :
      (∑ ψ : DirichletCharacter ℂ d, star (S (DirichletCharacter.changeLevel hd ψ)) *
          S (DirichletCharacter.changeLevel hd ψ)) =
      ((d.totient : ℂ) * ∑ u ∈ P, (B u : ℂ)) := by
    have hval : ∀ (ψ : DirichletCharacter ℂ d) (a : (ZMod N)ˣ),
        DirichletCharacter.changeLevel hd ψ (a : ZMod N) = ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) := by
      intro ψ a
      exact ψ.changeLevel_eq_cast_of_dvd hd a
    have hmod : ∀ a u : (ZMod N)ˣ,
        (ZMod.castHom hd (ZMod d) (u : ZMod N) = ZMod.castHom hd (ZMod d) (a : ZMod N)) ↔
        (a : ZMod N).val % d = (u : ZMod N).val % d := by
      intro a u
      have h1 : ∀ x : (ZMod N)ˣ, ZMod.castHom hd (ZMod d) (x : ZMod N) = ((x : ZMod N).val : ZMod d) := by
        intro x
        rw [← map_natCast (ZMod.castHom hd (ZMod d)), ZMod.natCast_zmod_val]
      rw [h1 u, h1 a, ZMod.natCast_eq_natCast_iff']
      exact eq_comm
    calc ∑ ψ : DirichletCharacter ℂ d, star (S (DirichletCharacter.changeLevel hd ψ)) *
            S (DirichletCharacter.changeLevel hd ψ)
        = ∑ ψ : DirichletCharacter ℂ d, ∑ u ∈ P, ∑ a ∈ P,
            star (ψ (ZMod.castHom hd (ZMod d) (u : ZMod N))) *
              ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          simp only [S, star_sum, sum_mul, mul_sum, hval]
          exact Finset.sum_comm
      _ = ∑ u ∈ P, ∑ a ∈ P, ∑ ψ : DirichletCharacter ℂ d,
            star (ψ (ZMod.castHom hd (ZMod d) (u : ZMod N))) *
              ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u ∈ P, ∑ a ∈ P,
            if (a : ZMod N).val % d = (u : ZMod N).val % d then (d.totient : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
          have hu : IsUnit (ZMod.castHom hd (ZMod d) (u : ZMod N)) :=
            u.isUnit.map (ZMod.castHom hd (ZMod d))
          have hterm : ∀ ψ : DirichletCharacter ℂ d,
              star (ψ (ZMod.castHom hd (ZMod d) (u : ZMod N))) *
                ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) =
              ψ (ZMod.castHom hd (ZMod d) (u : ZMod N))⁻¹ *
                ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) := by
            intro ψ
            rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply]
            have hinv : Ring.inverse (ZMod.castHom hd (ZMod d) (u : ZMod N)) =
                (ZMod.castHom hd (ZMod d) (u : ZMod N))⁻¹ := by
              obtain ⟨v, hv⟩ := hu
              rw [← hv, Ring.inverse_unit, ZMod.inv_coe_unit]
            rw [hinv]
          simp_rw [hterm]
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
          simp only [hmod a u]
      _ = (d.totient : ℂ) * ∑ u ∈ P, (B u : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ ψ : DirichletCharacter ℂ d, ‖S (DirichletCharacter.changeLevel hd ψ)‖ ^ 2
      = ∑ ψ : DirichletCharacter ℂ d,
          (star (S (DirichletCharacter.changeLevel hd ψ)) *
            S (DirichletCharacter.changeLevel hd ψ)).re := by
        refine Finset.sum_congr rfl fun ψ _ => norm_sq_eq_re_mul_star _
    _ = (∑ ψ : DirichletCharacter ℂ d,
          star (S (DirichletCharacter.changeLevel hd ψ)) *
            S (DirichletCharacter.changeLevel hd ψ)).re := by
        rw [Complex.re_sum]
    _ = ((d.totient : ℂ) * ∑ u ∈ P, (B u : ℂ)).re := by rw [hcomplex]
    _ = (d.totient : ℝ) * ∑ u ∈ P, (B u : ℝ) := by
        norm_cast

end FerrNextLevelPrimitiveCostAux

theorem Conjectures.Goldbach.FerrNextLevelPrimitiveCost : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    ((∀ χ ∈ X, χ.IsPrimitive → S χ = 0) → (N.totient * P.card) ≤ ∑ p ∈ N.primeFactors, (N/p).totient * ∑ u ∈ P, B (N/p) u)) := by
  classical
  intro N _ hN4 _ P X S D B hprim
  have hNpos : 0 < N := by omega
  have hDN : D N = X := by
    ext χ
    simp [D, DirichletCharacter.conductor_dvd_level]
  have hBeq : ∀ d u, B d u = (P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % d = (u : ZMod N).val % d)).card := by
    intro d u
    symm
    refine Finset.card_bij (fun a _ => (a : ZMod N)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨by simp; exact ⟨a, ha.1, rfl⟩, ha.2⟩
    · intro a₁ _ a₂ _ h
      exact Units.ext h
    · intro b hb
      simp only [Finset.mem_filter] at hb
      obtain ⟨a, haP, rfl⟩ : ∃ a ∈ P, (a : ZMod N) = b := by
        simpa using hb.1
      exact ⟨a, Finset.mem_filter.mpr ⟨haP, hb.2⟩, rfl⟩
  have hBN : ∀ u ∈ P, B N u = 1 := by
    intro u hu
    rw [hBeq N u]
    have hfilt : P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % N = (u : ZMod N).val % N) = {u} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hmod⟩
        rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
        exact Units.ext (ZMod.val_injective N hmod)
      · rintro rfl
        exact ⟨hu, rfl⟩
    rw [hfilt, Finset.card_singleton]
  have hfull : (∑ χ ∈ X, ‖S χ‖ ^ 2) = ((N.totient * P.card : ℕ) : ℝ) := by
    have h1 := FerrNextLevelPrimitiveCostAux.sum_level_energy (dvd_refl N) P
    dsimp only at h1
    change (∑ χ ∈ D N, ‖S χ‖ ^ 2) = (N.totient : ℝ) * ∑ u ∈ P,
      ((P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % N = (u : ZMod N).val % N)).card : ℝ) at h1
    rw [hDN] at h1
    rw [h1]
    have hsumB : (∑ u ∈ P, ((P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % N = (u : ZMod N).val % N)).card : ℝ)) = (P.card : ℝ) := by
      calc ∑ u ∈ P, ((P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % N = (u : ZMod N).val % N)).card : ℝ)
          = ∑ u ∈ P, ((B N u : ℕ) : ℝ) := Finset.sum_congr rfl fun u _ => by rw [hBeq N u]
        _ = ∑ _u ∈ P, (1 : ℝ) := Finset.sum_congr rfl fun u hu => by simp [hBN u hu]
        _ = (P.card : ℝ) := by simp
    rw [hsumB, Nat.cast_mul]
  have hcover : (∑ χ ∈ X, ‖S χ‖ ^ 2) ≤ ∑ p ∈ N.primeFactors, ∑ χ ∈ D (N / p), ‖S χ‖ ^ 2 := by
    have hle_ind : ∀ χ ∈ X, ‖S χ‖ ^ 2 ≤ ∑ p ∈ N.primeFactors, if χ ∈ D (N / p) then ‖S χ‖ ^ 2 else 0 := by
      intro χ hχ
      by_cases hp : χ.IsPrimitive
      · rw [hprim χ hχ hp, norm_zero, zero_pow (by norm_num)]
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
      · have hdvd : χ.conductor ∣ N := DirichletCharacter.conductor_dvd_level χ
        have hne : χ.conductor ≠ N := hp
        obtain ⟨k, hk⟩ := hdvd
        have hk1 : 1 < k := by
          have hcpos : 0 < χ.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · omega
          · by_contra hle
            have hk_eq : k = 1 := by omega
            rw [hk_eq, mul_one] at hk
            exact hne hk.symm
        let p := k.minFac
        have hp_prime : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd_k : p ∣ k := Nat.minFac_dvd k
        have hp_dvd_N : p ∣ N := dvd_trans hp_dvd_k ⟨χ.conductor, by rw [mul_comm]; exact hk⟩
        have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, hNpos.ne'⟩
        have hcdvd : χ.conductor ∣ N / p := by
          obtain ⟨m, hm⟩ := hp_dvd_k
          refine ⟨m, ?_⟩
          have hNp : N = p * (χ.conductor * m) := by
            calc N = χ.conductor * k := hk
              _ = χ.conductor * (p * m) := by rw [hm]
              _ = p * (χ.conductor * m) := by ring
          exact Nat.div_eq_of_eq_mul_right hp_prime.pos hNp
        have hχD : χ ∈ D (N / p) := Finset.mem_filter.mpr ⟨hχ, hcdvd⟩
        calc ‖S χ‖ ^ 2 = (if χ ∈ D (N / p) then ‖S χ‖ ^ 2 else 0) := by rw [ite_eq_left hχD]
          _ ≤ ∑ q ∈ N.primeFactors, if χ ∈ D (N / q) then ‖S χ‖ ^ 2 else 0 :=
            Finset.single_le_sum (f := fun q => if χ ∈ D (N / q) then ‖S χ‖ ^ 2 else 0)
              (fun q _ => by split_ifs <;> positivity) hp_mem
    calc ∑ χ ∈ X, ‖S χ‖ ^ 2
        ≤ ∑ χ ∈ X, ∑ p ∈ N.primeFactors, if χ ∈ D (N / p) then ‖S χ‖ ^ 2 else 0 :=
          Finset.sum_le_sum hle_ind
      _ = ∑ p ∈ N.primeFactors, ∑ χ ∈ X, if χ ∈ D (N / p) then ‖S χ‖ ^ 2 else 0 := Finset.sum_comm
      _ = ∑ p ∈ N.primeFactors, ∑ χ ∈ D (N / p), ‖S χ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext χ
          simp [D]
  have hrhs : (∑ p ∈ N.primeFactors, ∑ χ ∈ D (N / p), ‖S χ‖ ^ 2) =
      ((∑ p ∈ N.primeFactors, (N / p).totient * ∑ u ∈ P, B (N / p) u : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ N := (Nat.mem_primeFactors.mp hp).2.1
    have hdiv_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hNpos hp_dvd) hp_prime.pos
    have : NeZero (N / p) := ⟨hdiv_pos.ne'⟩
    have hd : N / p ∣ N := Nat.div_dvd_of_dvd hp_dvd
    have h1 := FerrNextLevelPrimitiveCostAux.sum_level_energy hd P
    dsimp only at h1
    change (∑ χ ∈ D (N / p), ‖S χ‖ ^ 2) = ((N / p).totient : ℝ) * ∑ u ∈ P,
      ((P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % (N / p) = (u : ZMod N).val % (N / p))).card : ℝ) at h1
    rw [h1, Nat.cast_mul, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => by rw [hBeq (N / p) u]
  have hreal : ((N.totient * P.card : ℕ) : ℝ) ≤
      ((∑ p ∈ N.primeFactors, (N / p).totient * ∑ u ∈ P, B (N / p) u : ℕ) : ℝ) := by
    rw [← hfull, ← hrhs]
    exact hcover
  exact Nat.cast_le.mp hreal
