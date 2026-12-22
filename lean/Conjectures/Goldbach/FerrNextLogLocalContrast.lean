import Conjectures.Goldbach.FerrUnitShiftTwistedPrimeTrace

open Finset

theorem Conjectures.Goldbach.FerrNextLogLocalContrast : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    let h := fun a : (ZMod N)ˣ => w a * w (-a)
    ∀ a : (ZMod N)ˣ, (∑ η ∈ E, ((star (η (a : ZMod N)) - 1) * T η).re) = d^2 * h a) := by
  classical
  intro N _ h4 hEven
  dsimp only
  intro a
  let w : (ZMod N)ˣ → ℝ := fun b => if (b : ZMod N).val.Prime then Real.log ((b : ZMod N).val : ℝ) else 0
  let h : (ZMod N)ˣ → ℝ := fun b => w b * w (-b)
  let F : DirichletCharacter ℂ N → ℂ := fun χ => ∑ b : (ZMod N)ˣ, (w b : ℂ) * χ (b : ZMod N)
  let T : DirichletCharacter ℂ N → ℂ := fun η => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
  let E : Finset (DirichletCharacter ℂ N) := Finset.univ.filter (fun η => η ≠ 1 ∧ η (-1) = 1)
  change (∑ η ∈ E, ((star (η (a : ZMod N)) - 1) * T η).re) = (N.totient : ℝ)^2 * h a
  have Tval (η : DirichletCharacter ℂ N) :
      T η = (N.totient : ℂ) * ∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N) := by
    change (∑ χ : DirichletCharacter ℂ N,
      χ (-1) * star (∑ b : (ZMod N)ˣ, (w b : ℂ) * χ (b : ZMod N)) *
      ∑ b : (ZMod N)ˣ, (w b : ℂ) * (χ * η) (b : ZMod N)) = _
    rw [TwistPair.trace (fun b : (ZMod N)ˣ => (w b : ℂ)) η]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    have hst : star ((w (-b) : ℝ) : ℂ) = ((w (-b) : ℝ) : ℂ) := by simp
    rw [hst, ← Complex.ofReal_mul]
  have hodd (η : DirichletCharacter ℂ N) (hη : η (-1) = -1) : T η = 0 := by
    rw [Tval η]
    have hzero : (∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N)) = 0 := by
      have h1 : (∑ b : (ZMod N)ˣ, (h b : ℂ) * η ((-b : (ZMod N)ˣ) : ZMod N)) =
          -(∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro b _
        have hv : ((-b : (ZMod N)ˣ) : ZMod N) = (-1 : ZMod N) * (b : ZMod N) := by
          rw [show ((-b : (ZMod N)ˣ) : ZMod N) = -(b : ZMod N) by simp]
          ring
        rw [hv, map_mul, hη]
        ring
      have h2 : (∑ b : (ZMod N)ˣ, (h b : ℂ) * η ((-b : (ZMod N)ˣ) : ZMod N)) =
          (∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N)) := by
        refine Finset.sum_bij (fun b (_ : b ∈ Finset.univ) => -b) ?_ ?_ ?_ ?_
        · intro b _; exact Finset.mem_univ _
        · intro b1 _ b2 _ hb; simpa using congrArg Neg.neg hb
        · intro b _; exact ⟨-b, Finset.mem_univ _, by simp⟩
        · intro b _
          have hh : h (-b) = h b := by
            unfold h
            rw [show -(-b) = b by simp]
            ring
          rw [hh]
      rw [h2] at h1
      have htwo : (2 : ℂ) * (∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N)) = 0 := by
        have : (∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N)) +
            (∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N)) = 0 := by
          nth_rewrite 1 [h1]
          ring
        rw [two_mul]
        exact this
      exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    rw [hzero, mul_zero]
  have hsumT : (∑ η : DirichletCharacter ℂ N, T η) = 0 := by
    calc (∑ η : DirichletCharacter ℂ N, T η)
        = ∑ η : DirichletCharacter ℂ N, (N.totient : ℂ) * ∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N) := by
          apply Finset.sum_congr rfl
          intro η _
          exact Tval η
      _ = (N.totient : ℂ) * ∑ η : DirichletCharacter ℂ N, ∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N) := by
          rw [Finset.mul_sum]
      _ = (N.totient : ℂ) * ∑ b : (ZMod N)ˣ, (h b : ℂ) * ∑ η : DirichletCharacter ℂ N, η (b : ZMod N) := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
      _ = 0 := by
          have hchar : ∀ b : (ZMod N)ˣ, (∑ η : DirichletCharacter ℂ N, η (b : ZMod N)) =
              if (b : ZMod N) = 1 then (N.totient : ℂ) else 0 := by
            intro b
            exact DirichletCharacter.sum_characters_eq (R := ℂ) (n := N) (b : ZMod N)
          simp_rw [hchar]
          have hz : (∑ b : (ZMod N)ˣ, (h b : ℂ) * (if (b : ZMod N) = 1 then (N.totient : ℂ) else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro b _
            by_cases hb : (b : ZMod N) = 1
            · have hb1 : b = 1 := Units.ext hb
              subst hb1
              have hw1 : w 1 = 0 := by
                unfold w
                haveI : Fact (1 < N) := ⟨by omega⟩
                have hval : ((1 : (ZMod N)ˣ) : ZMod N).val = 1 := by
                  rw [Units.val_one, ZMod.val_one]
                rw [hval]
                simp
              simp [h, hw1]
            · rw [if_neg hb]
              ring
          rw [hz, mul_zero]
  have hstar (η : DirichletCharacter ℂ N) :
      star (η (a : ZMod N)) = η ((a : ZMod N)⁻¹) := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    exact inv_eq_of_mul_eq_one_right (by
      have hmul : (a : ZMod N) * (a : ZMod N)⁻¹ = 1 := by
        rw [mul_comm]
        exact (ZMod.inv_mul_eq_one_of_isUnit a.isUnit (a : ZMod N)).mpr rfl
      rw [← map_mul, hmul, map_one])
  have horth (b : (ZMod N)ˣ) :
      (∑ η : DirichletCharacter ℂ N, star (η (a : ZMod N)) * η (b : ZMod N)) =
        if a = b then (N.totient : ℂ) else 0 := by
    have he : (∑ η : DirichletCharacter ℂ N, star (η (a : ZMod N)) * η (b : ZMod N)) =
        ∑ η : DirichletCharacter ℂ N, η ((a : ZMod N)⁻¹) * η (b : ZMod N) := by
      apply Finset.sum_congr rfl
      intro η _
      rw [hstar η]
    rw [he]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (a := (a : ZMod N)) a.isUnit (b : ZMod N)]
    by_cases hab : a = b
    · rw [if_pos hab]
      have hv : ((a : ZMod N) = (b : ZMod N)) := by rw [hab]
      rw [if_pos hv]
    · have hv : ¬ ((a : ZMod N) = (b : ZMod N)) := by
        intro h; exact hab (Units.ext h)
      rw [if_neg hab, if_neg hv]
  have hsumA : (∑ η : DirichletCharacter ℂ N, star (η (a : ZMod N)) * T η)
      = (N.totient : ℂ)^2 * (h a : ℂ) := by
    have hstep : (∑ η : DirichletCharacter ℂ N, star (η (a : ZMod N)) * T η)
        = (N.totient : ℂ) * ∑ b : (ZMod N)ˣ, (h b : ℂ) *
            (∑ η : DirichletCharacter ℂ N, star (η (a : ZMod N)) * η (b : ZMod N)) := by
      have h1 : ∀ η : DirichletCharacter ℂ N,
          star (η (a : ZMod N)) * T η =
          star (η (a : ZMod N)) * ((N.totient : ℂ) * ∑ b : (ZMod N)ˣ, (h b : ℂ) * η (b : ZMod N)) := by
        intro η; rw [Tval η]
      simp_rw [h1]
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro η _
      ring
    rw [hstep]
    simp_rw [horth]
    rw [Finset.sum_eq_single a]
    · simp
      ring
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
      ring
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hsumE : (∑ η ∈ E, (star (η (a : ZMod N)) - 1) * T η) = (N.totient : ℂ)^2 * (h a : ℂ) := by
    have hzero : ∀ η, η ∉ E → (star (η (a : ZMod N)) - 1) * T η = 0 := by
      intro η hη
      have hmem : ¬ (η ≠ 1 ∧ η (-1) = 1) := by
        intro hcon
        exact hη (Finset.mem_filter.mpr ⟨Finset.mem_univ η, hcon⟩)
      have hcases : η = 1 ∨ η (-1) = -1 := by
        by_cases h1 : η = 1
        · exact Or.inl h1
        · right
          have hne : η (-1) ≠ 1 := by
            intro h
            exact hmem ⟨h1, h⟩
          have hsq : (η (-1))^2 = 1 := by
            rw [sq, ← map_mul, show (-1 : ZMod N) * (-1) = 1 by ring, map_one]
          rcases sq_eq_one_iff.mp hsq with h | h
          · exact absurd h hne
          · exact h
      rcases hcases with h1 | hoddval
      · subst h1
        simp
      · rw [hodd η hoddval]
        ring
    have hsumsub : (∑ η ∈ E, (star (η (a : ZMod N)) - 1) * T η) =
        ∑ η : DirichletCharacter ℂ N, (star (η (a : ZMod N)) - 1) * T η :=
      Finset.sum_subset (Finset.subset_univ E) (fun η _ hη => hzero η hη)
    rw [hsumsub]
    have hexp : (∑ η : DirichletCharacter ℂ N, (star (η (a : ZMod N)) - 1) * T η) =
        (∑ η : DirichletCharacter ℂ N, star (η (a : ZMod N)) * T η) -
          (∑ η : DirichletCharacter ℂ N, T η) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro η _
      ring
    rw [hexp, hsumA, hsumT]
    ring
  rw [← Complex.re_sum]
  rw [hsumE]
  have hcast : ((N.totient : ℂ)^2 * (h a : ℂ)) = (((N.totient : ℝ)^2 * h a : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
