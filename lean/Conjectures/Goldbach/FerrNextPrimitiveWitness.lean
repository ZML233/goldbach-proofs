import Mathlib

open Finset
open scoped Classical

namespace FerrNextPrimitiveWitnessAux

private lemma exists_ker_witness {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) :
    ∃ t : (ZMod N)ˣ, (t : ZMod N).val % (N / p) = 1 % (N / p) ∧ χ (t : ZMod N) ≠ 1 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hd : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have hd_lt : N / p < N := Nat.div_lt_self hNpos hp.one_lt
  have hnot_fac : ¬ χ.FactorsThrough (N / p) := by
    intro hfac
    have hdvd : χ.conductor ∣ N / p := (χ.mem_conductorSet_iff_conductor_dvd hd).mp hfac
    have hdiv_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hNpos hpN) hp.pos
    have hle : χ.conductor ≤ N / p := Nat.le_of_dvd hdiv_pos hdvd
    have hcond : χ.conductor = N := hprim
    omega
  rw [χ.factorsThrough_iff_ker_unitsMap hd] at hnot_fac
  have hex : ∃ t : (ZMod N)ˣ,
      t ∈ (Units.map (ZMod.castHom hd (ZMod (N / p))).toMonoidHom).ker ∧
      t ∉ χ.toUnitHom.ker := by
    by_contra hall
    push Not at hall
    exact hnot_fac fun t ht => hall t ht
  obtain ⟨t, htker, htnot⟩ := hex
  refine ⟨t, ?_, ?_⟩
  · have hcast1 : ZMod.castHom hd (ZMod (N / p)) (t : ZMod N) = 1 := by
      have h1 : Units.map (ZMod.castHom hd (ZMod (N / p))).toMonoidHom t = 1 := htker
      exact congrArg Units.val h1
    have hval : ZMod.castHom hd (ZMod (N / p)) (t : ZMod N) = ((t : ZMod N).val : ZMod (N / p)) := by
      rw [← map_natCast (ZMod.castHom hd (ZMod (N / p))), ZMod.natCast_zmod_val]
    rw [hval] at hcast1
    have h1cast : (1 : ZMod (N / p)) = ((1 : ℕ) : ZMod (N / p)) := by simp
    rw [h1cast] at hcast1
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast1
  · intro h1
    apply htnot
    change χ.toUnitHom t = 1
    ext
    simpa [MulChar.toUnitHom_eq] using h1

private lemma prod_one_sub {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∏ a ∈ s, (1 - f a)) = ∑ J ∈ s.powerset, (-1 : ℂ) ^ J.card * ∏ a ∈ J, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun J hJ1 hJ2 => by
        obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hJ2
        exact ha (Finset.mem_powerset.mp hJ1 (Finset.mem_insert_self a K))
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj]
    rw [sub_mul, one_mul, Finset.mul_sum]
    have h2 : (∑ J ∈ s.powerset.image (insert a), (-1 : ℂ) ^ J.card * ∏ x ∈ J, f x) =
        -(f a * ∑ J ∈ s.powerset, (-1 : ℂ) ^ J.card * ∏ x ∈ J, f x) := by
      rw [Finset.sum_image]
      · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have haJ : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
        rw [Finset.card_insert_of_notMem haJ, Finset.prod_insert haJ, pow_succ]
        ring
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have ha1 : a ∉ J₁ := fun h => ha (Finset.mem_powerset.mp hJ₁ h)
        have ha2 : a ∉ J₂ := fun h => ha (Finset.mem_powerset.mp hJ₂ h)
        have h := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h
    rw [h2, sub_eq_add_neg, Finset.mul_sum]

end FerrNextPrimitiveWitnessAux

theorem Conjectures.Goldbach.FerrNextPrimitiveWitness : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    (∀ χ ∈ X, χ.IsPrimitive → S χ ≠ 0 → ∃ t : ℕ → (ZMod N)ˣ, (∀ p ∈ N.primeFactors, (t p : ZMod N).val % (N/p) = 1 % (N/p)) ∧ ∃ u : (ZMod N)ˣ, (∑ J ∈ N.primeFactors.powerset, (-1:ℤ)^J.card * (if u * (∏ p ∈ J, t p) ∈ P then 1 else 0)) ≠ 0)) := by
  classical
  intro N _ _ _ P X S χ _ hprim hS
  have hex : ∀ p : ℕ, ∃ t : (ZMod N)ˣ,
      p ∈ N.primeFactors → (t : ZMod N).val % (N / p) = 1 % (N / p) ∧ χ (t : ZMod N) ≠ 1 := by
    intro p
    by_cases hp : p ∈ N.primeFactors
    · obtain ⟨t, hmod, hne⟩ := FerrNextPrimitiveWitnessAux.exists_ker_witness
        (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1 χ hprim
      exact ⟨t, fun _ => ⟨hmod, hne⟩⟩
    · exact ⟨1, fun h => (hp h).elim⟩
  choose t ht using hex
  refine ⟨t, fun p hp => (ht p hp).1, ?_⟩
  by_contra hall
  push Not at hall
  have hsum0 : (∑ u : (ZMod N)ˣ,
      ((∑ J ∈ N.primeFactors.powerset, (-1 : ℤ) ^ J.card *
        (if u * (∏ p ∈ J, t p) ∈ P then (1 : ℤ) else 0) : ℤ) : ℂ) * χ (u : ZMod N)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => by rw [hall u, Int.cast_zero, zero_mul]
  have hcalc : (∑ u : (ZMod N)ˣ,
      ((∑ J ∈ N.primeFactors.powerset, (-1 : ℤ) ^ J.card *
        (if u * (∏ p ∈ J, t p) ∈ P then (1 : ℤ) else 0) : ℤ) : ℂ) * χ (u : ZMod N)) =
      (∏ p ∈ N.primeFactors, (1 - (χ (t p : ZMod N))⁻¹)) * S χ := by
    have hcast : ∀ u : (ZMod N)ˣ,
        ((∑ J ∈ N.primeFactors.powerset, (-1 : ℤ) ^ J.card *
          (if u * (∏ p ∈ J, t p) ∈ P then (1 : ℤ) else 0) : ℤ) : ℂ) * χ (u : ZMod N) =
        ∑ J ∈ N.primeFactors.powerset, (-1 : ℂ) ^ J.card *
          (if u * (∏ p ∈ J, t p) ∈ P then χ (u : ZMod N) else 0) := by
      intro u
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      split_ifs <;> simp [mul_assoc]
    simp_rw [hcast]
    rw [Finset.sum_comm]
    have hinner : ∀ J ∈ N.primeFactors.powerset,
        (∑ u : (ZMod N)ˣ, (-1 : ℂ) ^ J.card *
          (if u * (∏ p ∈ J, t p) ∈ P then χ (u : ZMod N) else 0)) =
        (-1 : ℂ) ^ J.card * (∏ p ∈ J, (χ (t p : ZMod N))⁻¹) * S χ := by
      intro J _
      let g : (ZMod N)ˣ := ∏ p ∈ J, t p
      rw [← Finset.mul_sum, ← Finset.sum_filter]
      have hbij : (∑ u ∈ (Finset.univ : Finset (ZMod N)ˣ).filter (fun u => u * g ∈ P), χ (u : ZMod N)) =
          (χ (g : ZMod N))⁻¹ * S χ := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun u _ => u * g) ?_ ?_ ?_ ?_
        · intro u hu; exact (Finset.mem_filter.mp hu).2
        · intro u₁ _ u₂ _ h; exact mul_right_cancel h
        · intro v hv
          refine ⟨v * g⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inv_mul_cancel_right] using hv⟩,
            inv_mul_cancel_right v g⟩
        · intro u _
          have hmul : χ (g : ZMod N) * χ (u : ZMod N) = χ ((u * g : (ZMod N)ˣ) : ZMod N) := by
            rw [Units.val_mul, map_mul, mul_comm]
          have hgne : χ (g : ZMod N) ≠ 0 := by
            have h1 : χ (g : ZMod N) * χ ((g⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
              rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
            exact left_ne_zero_of_mul_eq_one h1
          rw [← hmul, inv_mul_cancel_left₀ hgne]
      have hprod : (χ (g : ZMod N))⁻¹ = ∏ p ∈ J, (χ (t p : ZMod N))⁻¹ := by
        have h1 : χ (g : ZMod N) = ∏ p ∈ J, χ (t p : ZMod N) := by
          have hgval : (g : ZMod N) = ∏ p ∈ J, (t p : ZMod N) :=
            map_prod (Units.coeHom (ZMod N)) t J
          rw [hgval, map_prod]
        rw [h1, Finset.prod_inv_distrib]
      rw [hbij, hprod]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
      FerrNextPrimitiveWitnessAux.prod_one_sub]
  have hprod0 : (∏ p ∈ N.primeFactors, (1 - (χ (t p : ZMod N))⁻¹)) * S χ = 0 :=
    hcalc.symm.trans hsum0
  have hprod_ne : (∏ p ∈ N.primeFactors, (1 - (χ (t p : ZMod N))⁻¹)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hne1 : χ (t p : ZMod N) ≠ 1 := (ht p hp).2
    have hne0 : χ (t p : ZMod N) ≠ 0 := by
      have h1 : χ (t p : ZMod N) * χ (((t p)⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      exact left_ne_zero_of_mul_eq_one h1
    intro h0
    have hinv1 : (χ (t p : ZMod N))⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    exact hne1 (by simpa using congrArg Inv.inv hinv1)
  exact hS ((mul_eq_zero.mp hprod0).resolve_left hprod_ne)
