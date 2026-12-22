import Mathlib

open Finset
open scoped Classical

namespace FerrNextLogWitnessAux

private lemma char_neg_one_cases {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  have h0 : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h0 with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

private lemma delta_neg {N : ℕ} [NeZero N] (a b : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ (b : ZMod N)) * χ (a : ZMod N)) =
      if b = -a then (N.totient : ℂ) else 0 := by
  have he : ∀ χ : DirichletCharacter ℂ N,
      χ (-1) * star (χ (b : ZMod N)) * χ (a : ZMod N) =
      χ (b : ZMod N)⁻¹ * χ ((-a : (ZMod N)ˣ) : ZMod N) := by
    intro χ
    rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply,
      Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_neg, ← neg_one_mul (a : ZMod N), map_mul]
    ring
  simp_rw [he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit]
  simp only [Units.ext_iff]

private lemma delta_eq {N : ℕ} [NeZero N] (a u : (ZMod N)ˣ) :
    (∑ η : DirichletCharacter ℂ N, η (a : ZMod N) * star (η (u : ZMod N))) =
      if u = a then (N.totient : ℂ) else 0 := by
  have he : ∀ η : DirichletCharacter ℂ N,
      η (a : ZMod N) * star (η (u : ZMod N)) =
      η (u : ZMod N)⁻¹ * η (a : ZMod N) := by
    intro η
    rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply,
      Ring.inverse_unit, ZMod.inv_coe_unit]
    ring
  simp_rw [he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.ext_iff]

lemma trace_eq {N : ℕ} [NeZero N] (w : (ZMod N)ˣ → ℝ) (η : DirichletCharacter ℂ N) :
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)) =
      (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, ((w a * w (-a) : ℝ) : ℂ) * η (a : ZMod N) := by
  intro F
  have h1 : (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)) =
      ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ, (w a : ℂ) * (w b : ℂ) * η (a : ZMod N) *
        (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ (b : ZMod N)) * χ (a : ZMod N)) := by
    have hexp : ∀ χ : DirichletCharacter ℂ N,
        χ (-1) * star (F χ) * F (χ * η) =
        ∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
          (w a : ℂ) * (w b : ℂ) * η (a : ZMod N) *
            (χ (-1) * star (χ (b : ZMod N)) * χ (a : ZMod N)) := by
      intro χ
      dsimp only [F]
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, MulChar.mul_apply]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  simp_rw [delta_neg]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hite : (∑ b : (ZMod N)ˣ, (w a : ℂ) * (w b : ℂ) * η (a : ZMod N) *
        (if b = -a then (N.totient : ℂ) else 0)) =
      (N.totient : ℂ) * (((w a * w (-a) : ℝ) : ℂ) * η (a : ZMod N)) := by
    have hrewrite : ∀ b : (ZMod N)ˣ,
        (w a : ℂ) * (w b : ℂ) * η (a : ZMod N) * (if b = -a then (N.totient : ℂ) else 0) =
        if b = -a then (N.totient : ℂ) * ((w a : ℂ) * (w b : ℂ) * η (a : ZMod N)) else 0 := by
      intro b; split_ifs <;> ring
    simp_rw [hrewrite]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Complex.ofReal_mul, mul_assoc]
  exact hite

end FerrNextLogWitnessAux

theorem Conjectures.Goldbach.FerrNextLogWitness : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    let h := fun a : (ZMod N)ˣ => w a * w (-a)
    ((∃ η ∈ E, T η ≠ 0) ↔ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = N))) := by
  classical
  intro N _ hN4 _ w F T _d E h
  have hT_eq : ∀ η : DirichletCharacter ℂ N,
      T η = (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, (h a : ℂ) * η (a : ZMod N) :=
    fun η => FerrNextLogWitnessAux.trace_eq w η
  constructor
  · rintro ⟨η, _, hTne⟩
    rw [hT_eq η] at hTne
    have hsum_ne : (∑ a : (ZMod N)ˣ, (h a : ℂ) * η (a : ZMod N)) ≠ 0 := by
      intro h0
      exact hTne (by rw [h0, mul_zero])
    have hex : ∃ a : (ZMod N)ˣ, h a ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hsum_ne
      refine Finset.sum_eq_zero fun a _ => by rw [hall a, Complex.ofReal_zero, zero_mul]
    obtain ⟨a, ha⟩ := hex
    have hwa : w a ≠ 0 := fun h0 => ha (by simp [h, h0])
    have hwma : w (-a) ≠ 0 := fun h0 => ha (by simp [h, h0])
    have hp : (a : ZMod N).val.Prime := by
      by_contra hnp
      exact hwa (by dsimp only [w]; rw [ite_eq_right hnp])
    have hq : ((-a : (ZMod N)ˣ) : ZMod N).val.Prime := by
      by_contra hnq
      exact hwma (by dsimp only [w]; rw [ite_eq_right hnq])
    have ha_ne0 : (a : ZMod N) ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero] at hp
      exact Nat.not_prime_zero hp
    have ha_lt : (a : ZMod N).val < N := ZMod.val_lt _
    have hneg_val : ((-a : (ZMod N)ˣ) : ZMod N).val = N - (a : ZMod N).val := by
      rw [Units.val_neg, ZMod.neg_val, ite_eq_right ha_ne0]
    have hsumN : (a : ZMod N).val + ((-a : (ZMod N)ˣ) : ZMod N).val = N := by omega
    have hne : (a : ZMod N).val ≠ ((-a : (ZMod N)ˣ) : ZMod N).val := by
      intro heq
      have h2p : 2 * (a : ZMod N).val = N := by omega
      have hdvd : (a : ZMod N).val ∣ N := ⟨2, by omega⟩
      have hcop : Nat.Coprime (a : ZMod N).val N := (ZMod.isUnit_iff_coprime _ _).mp (by
        rw [ZMod.natCast_zmod_val]; exact a.isUnit)
      have h1 : (a : ZMod N).val ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl _) hdvd
        rwa [hcop.gcd_eq_one] at this
      exact hp.ne_one (Nat.dvd_one.mp h1)
    exact ⟨(a : ZMod N).val, ((-a : (ZMod N)ˣ) : ZMod N).val, hp, hq, hne, hsumN⟩
  · rintro ⟨p, q, hp, hq, hpq, hsumN⟩
    have hcop : Nat.Coprime p N := by
      by_contra hnc
      have hdvdN : p ∣ N := by
        have := (hp.coprime_iff_not_dvd).not.mp hnc
        push Not at this
        exact this
      have hdvdq : p ∣ q := by
        have h1 : q = N - p := by omega
        rw [h1]
        exact Nat.dvd_sub hdvdN (dvd_refl p)
      rcases hq.eq_one_or_self_of_dvd p hdvdq with h1 | hself
      · exact hp.ne_one h1
      · exact hpq hself
    let a : (ZMod N)ˣ := ZMod.unitOfCoprime p hcop
    have hp_lt : p < N := by have := hq.two_le; omega
    have ha_val : (a : ZMod N).val = p := by
      change ((p : ZMod N)).val = p
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp_lt]
    have ha_ne0 : (a : ZMod N) ≠ 0 := by
      intro h0
      have := hp.ne_zero
      rw [← ha_val, h0, ZMod.val_zero] at this
      exact this rfl
    have hma_val : ((-a : (ZMod N)ˣ) : ZMod N).val = q := by
      rw [Units.val_neg, ZMod.neg_val, ite_eq_right ha_ne0, ha_val]
      omega
    have hha_pos : 0 < h a := by
      dsimp only [h, w]
      rw [ha_val, hma_val, ite_eq_left hp, ite_eq_left hq]
      exact mul_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
        (Real.log_pos (by exact_mod_cast hq.one_lt))
    have hh1 : h 1 = 0 := by
      have h1val : ((1 : (ZMod N)ˣ) : ZMod N).val = 1 := by
        rw [Units.val_one, ZMod.val_one'']
        omega
      dsimp only [h, w]
      rw [h1val, ite_eq_right Nat.not_prime_one, zero_mul]
    by_contra hno
    push Not at hno
    have hT0 : ∀ η : DirichletCharacter ℂ N, η ≠ 1 → T η = 0 := by
      intro η hηne1
      rcases FerrNextLogWitnessAux.char_neg_one_cases η with h1 | hm1
      · exact hno η (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hηne1, h1⟩)
      · have hnegT : η (-1) * T η = T η := by
          rw [hT_eq η, mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_bij (fun b _ => -b) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro b₁ _ b₂ _ hb; exact neg_injective hb
          · intro b _; exact ⟨-b, Finset.mem_univ _, neg_neg b⟩
          · intro b _
            have hhb : h (-b) = h b := by
              dsimp only [h]
              rw [neg_neg, mul_comm]
            rw [hhb, Units.val_neg, ← neg_one_mul (b : ZMod N), map_mul]
            ring
        rw [hm1] at hnegT
        have h2 : (2 : ℂ) * T η = 0 := by linear_combination -hnegT
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hinv : ∀ u : (ZMod N)ˣ,
        (N.totient : ℂ) ^ 2 * (h u : ℂ) = T 1 := by
      intro u
      have hL : (∑ η : DirichletCharacter ℂ N, T η * star (η (u : ZMod N))) = T 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ N))]
        have her : ∑ η ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
            T η * star (η (u : ZMod N)) = 0 := by
          refine Finset.sum_eq_zero fun η hη => ?_
          rw [hT0 η (Finset.mem_erase.mp hη).1, zero_mul]
        rw [her, add_zero, MulChar.one_apply u.isUnit, star_one, mul_one]
      have hR : (∑ η : DirichletCharacter ℂ N, T η * star (η (u : ZMod N))) =
          (N.totient : ℂ) ^ 2 * (h u : ℂ) := by
        simp_rw [hT_eq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ b : (ZMod N)ˣ,
            (∑ η : DirichletCharacter ℂ N, (N.totient : ℂ) * ((h b : ℂ) * η (b : ZMod N)) *
              star (η (u : ZMod N))) =
            if u = b then (N.totient : ℂ) ^ 2 * (h b : ℂ) else 0 := by
          intro b
          have hpull : (∑ η : DirichletCharacter ℂ N, (N.totient : ℂ) * ((h b : ℂ) * η (b : ZMod N)) *
                star (η (u : ZMod N))) =
              ((N.totient : ℂ) * (h b : ℂ)) *
                ∑ η : DirichletCharacter ℂ N, η (b : ZMod N) * star (η (u : ZMod N)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun η _ => by ring
          rw [hpull, FerrNextLogWitnessAux.delta_eq b u]
          split_ifs <;> ring
        simp_rw [hinner]
        rw [Finset.sum_ite_eq]
        simp
      exact hR.symm.trans hL
    have heq : (N.totient : ℂ) ^ 2 * (h a : ℂ) = (N.totient : ℂ) ^ 2 * (h 1 : ℂ) := by
      rw [hinv a, hinv 1]
    rw [hh1, Complex.ofReal_zero, mul_zero] at heq
    have hphi : (N.totient : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne')
    have hha0C : (h a : ℂ) = 0 := (mul_eq_zero.mp heq).resolve_left hphi
    have hha0 : h a = 0 := Complex.ofReal_eq_zero.mp hha0C
    linarith
