import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem Conjectures.TwinPrimes.Fqkl3CompletedDegenerateAndFlat : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
    Odd (Fintype.card F) → ψ ≠ 1 →
    let Q : ℂ := (Fintype.card F : ℂ)
    let K2 : F → ℂ := fun t => ∑ u : Fˣ, ψ ((u : F) + t * ((u⁻¹ : Fˣ) : F))
    let Kl3w : F → F → F → ℂ := fun A B C =>
      ∑ u : Fˣ, ∑ v : Fˣ, ψ (A * (u : F) + B * (v : F) + C / ((u : F) * (v : F)))
    let S1 : F → F → F → ℂ := fun a b k =>
      ∑ y : F, ψ (k * y) *
        (∑ x1 : Fˣ, ∑ x2 : Fˣ, ψ ((x1 : F) + (x2 : F) + a * y / ((x1 : F) * (x2 : F)))) *
        starRingEnd ℂ (∑ y1 : Fˣ, ∑ y2 : Fˣ, ψ ((y1 : F) + (y2 : F) + b * y / ((y1 : F) * (y2 : F))))
    (∀ a b k : F, a ≠ 0 → b ≠ 0 →
      S1 a b k = Q * ∑ s ∈ (Finset.univ : Finset F).filter (fun s => s ≠ 0 ∧ k * s + a ≠ 0),
        K2 s * K2 (b * s / (k * s + a))) ∧
    (∀ A B C : F, C ≠ 0 →
      (∑ y : F, Kl3w A B (C * y)) = 0) ∧
    (∀ A B C : F, C ≠ 0 → (A = 0) ≠ (B = 0) →
      (∀ y : F, y ≠ 0 → Kl3w A B (C * y) = 1) ∧ Kl3w A B 0 = -(Q - 1)) ∧
    (∀ C : F, C ≠ 0 →
      (∀ y : F, y ≠ 0 → Kl3w 0 0 (C * y) = -(Q - 1)) ∧ Kl3w 0 0 0 = (Q - 1) ^ 2) ∧
    (∀ C C' k : F, C ≠ 0 → C' ≠ 0 → k ≠ 0 →
      (∑ y : F, ψ (k * y) * Kl3w 0 0 (C * y) * Kl3w 0 0 (C' * y)) =
        (Q - 1) ^ 4 - (Q - 1) ^ 2)) := by
  classical
  intro F _ _ ψ _ hψ
  dsimp only
  set Q : ℂ := (Fintype.card F : ℂ)
  set K2 : F → ℂ := fun t => ∑ u : Fˣ, ψ ((u : F) + t * ((u⁻¹ : Fˣ) : F))
  set Kl3w : F → F → F → ℂ := fun A B C =>
    ∑ u : Fˣ, ∑ v : Fˣ, ψ (A * (u : F) + B * (v : F) + C / ((u : F) * (v : F)))
  set S1 : F → F → F → ℂ := fun a b k =>
    ∑ y : F, ψ (k * y) *
      (∑ x1 : Fˣ, ∑ x2 : Fˣ, ψ ((x1 : F) + (x2 : F) + a * y / ((x1 : F) * (x2 : F)))) *
      starRingEnd ℂ (∑ y1 : Fˣ, ∑ y2 : Fˣ, ψ ((y1 : F) + (y2 : F) + b * y / ((y1 : F) * (y2 : F))))
  have hsum_ψ : ∀ c : F, (∑ s : F, ψ (s * c)) = if c = 0 then Q else 0 := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp [Q]
    · simp only [hc, ↓reduceIte]
      have hex : ∃ x : F, ψ x ≠ 1 := by
        by_contra h
        push Not at h
        apply hψ
        ext x
        exact h x
      obtain ⟨x, hx⟩ := hex
      set t : F := x / c
      have htc : t * c = x := div_mul_cancel₀ x hc
      have hne : ψ (t * c) ≠ 1 := by rwa [htc]
      have hshift : ψ (t * c) * (∑ s : F, ψ (s * c)) = ∑ s : F, ψ (s * c) := by
        rw [Finset.mul_sum]
        have h1 : ∀ s : F, ψ (t * c) * ψ (s * c) = ψ ((t + s) * c) := by
          intro s
          rw [add_mul, AddChar.map_add_eq_mul]
        simp_rw [h1]
        exact Equiv.sum_comp (Equiv.addLeft t) (fun s : F => ψ (s * c))
      have hzero : (ψ (t * c) - 1) * (∑ s : F, ψ (s * c)) = 0 := by
        calc
          (ψ (t * c) - 1) * (∑ s : F, ψ (s * c))
              = ψ (t * c) * (∑ s : F, ψ (s * c)) - ∑ s : F, ψ (s * c) := by ring
          _ = 0 := sub_eq_zero.mpr hshift
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  have hsum_units_eq : ∀ g : F → ℂ, (∑ u : Fˣ, g (u : F)) = ∑ s ∈ (Finset.univ : Finset F).erase 0, g s := by
    intro g
    refine Finset.sum_bij (fun u _ => (u : F)) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      exact ⟨Units.mk0 s hs0, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  have hcard_units : (Fintype.card Fˣ : ℂ) = Q - 1 := by
    have h1 : (∑ _u : Fˣ, (1 : ℂ)) = ∑ _s ∈ (Finset.univ : Finset F).erase 0, (1 : ℂ) :=
      hsum_units_eq (fun _ => 1)
    have h2 := Finset.add_sum_erase (Finset.univ : Finset F) (fun _ : F => (1 : ℂ)) (Finset.mem_univ (0 : F))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1 h2
    rw [← h1] at h2
    linear_combination h2
  have hsum_ψ_units : ∀ c : F, (∑ u : Fˣ, ψ (c * (u : F))) = if c = 0 then Q - 1 else -1 := by
    intro c
    have hsplit : ψ 0 + ∑ s ∈ (Finset.univ : Finset F).erase 0, ψ (s * c) = ∑ s : F, ψ (s * c) := by
      have h := Finset.add_sum_erase (Finset.univ : Finset F) (fun s : F => ψ (s * c)) (Finset.mem_univ (0 : F))
      simp only [zero_mul] at h
      exact h
    have hmul_comm : (∑ u : Fˣ, ψ (c * (u : F))) = ∑ s ∈ (Finset.univ : Finset F).erase 0, ψ (s * c) := by
      rw [← hsum_units_eq (fun s => ψ (s * c))]
      refine Finset.sum_congr rfl fun u _ => by rw [mul_comm]
    rw [hmul_comm]
    rw [AddChar.map_zero_eq_one, hsum_ψ c] at hsplit
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte] at hsplit ⊢
      linear_combination hsplit
    · simp only [hc, ↓reduceIte] at hsplit ⊢
      linear_combination hsplit
  have hsum_ψ_inv_units : ∀ c : F, (∑ u : Fˣ, ψ (c / (u : F))) = if c = 0 then Q - 1 else -1 := by
    intro c
    have hbij : (∑ u : Fˣ, ψ (c / (u : F))) = ∑ u : Fˣ, ψ (c * (u : F)) := by
      refine (Finset.sum_congr rfl fun u _ => ?_).trans
        (Equiv.sum_comp (Equiv.inv Fˣ) (fun u : Fˣ => ψ (c * (u : F))))
      simp [div_eq_mul_inv]
    rw [hbij, hsum_ψ_units c]
  have hconj_ψ : ∀ x : F, starRingEnd ℂ (ψ x) = ψ (-x) := by
    intro x
    have hpow : ψ x ^ Fintype.card F = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
    have hns_pow : (Complex.normSq (ψ x)) ^ Fintype.card F = 1 := by
      rw [← map_pow, hpow, map_one]
    have hns_one : Complex.normSq (ψ x) = 1 := by
      have hnn : 0 ≤ Complex.normSq (ψ x) := Complex.normSq_nonneg (ψ x)
      have hpos : Fintype.card F ≠ 0 := Fintype.card_ne_zero
      exact (pow_eq_one_iff_of_nonneg hnn hpos).mp hns_pow
    have hmul_conj : ψ x * starRingEnd ℂ (ψ x) = 1 := by
      rw [Complex.mul_conj, hns_one, Complex.ofReal_one]
    have hmul_neg : ψ x * ψ (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hne : ψ x ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hmul_neg
      exact zero_ne_one hmul_neg
    exact mul_left_cancel₀ hne (hmul_conj.trans hmul_neg.symm)
  have hpart1 : ∀ a b k : F, a ≠ 0 → b ≠ 0 →
      S1 a b k = Q * ∑ s ∈ (Finset.univ : Finset F).filter (fun s => s ≠ 0 ∧ k * s + a ≠ 0),
        K2 s * K2 (b * s / (k * s + a)) := by
    intro a b k ha hb
    have hK2_pair : ∀ (s : Fˣ),
        (∑ x1 : Fˣ, ψ ((x1 : F) + ((s * x1⁻¹ : Fˣ) : F))) = K2 (s : F) := by
      intro s
      refine Finset.sum_congr rfl fun x1 _ => ?_
      simp
    have hK2_neg_pair : ∀ (t : Fˣ),
        (∑ y1 : Fˣ, ψ (-((y1 : F) + ((t * y1⁻¹ : Fˣ) : F)))) = K2 (t : F) := by
      intro t
      have hbij :
          (∑ y1 : Fˣ, ψ (-((y1 : F) + ((t * y1⁻¹ : Fˣ) : F)))) =
            ∑ u : Fˣ, ψ ((u : F) + (t : F) * ((u⁻¹ : Fˣ) : F)) := by
        refine (Finset.sum_congr rfl fun y1 _ => ?_).trans
          (Equiv.sum_comp (Equiv.neg Fˣ) (fun u : Fˣ => ψ ((u : F) + (t : F) * ((u⁻¹ : Fˣ) : F))))
        congr 1
        simp only [Equiv.neg_apply, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val,
          inv_neg]
        ring
      exact hbij
    have hS1_reparam :
        S1 a b k = ∑ y : F,
          (∑ s : Fˣ, ∑ t : Fˣ,
            K2 (s : F) * K2 (t : F) * ψ (y * (k + a / (s : F) - b / (t : F)))) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hfac1 :
          (∑ x1 : Fˣ, ∑ x2 : Fˣ, ψ ((x1 : F) + (x2 : F) + a * y / ((x1 : F) * (x2 : F)))) =
            ∑ s : Fˣ, K2 (s : F) * ψ (a * y / (s : F)) := by
        have hsub :
            (∑ x1 : Fˣ, ∑ x2 : Fˣ, ψ ((x1 : F) + (x2 : F) + a * y / ((x1 : F) * (x2 : F)))) =
              ∑ x1 : Fˣ, ∑ s : Fˣ, ψ ((x1 : F) + ((s * x1⁻¹ : Fˣ) : F) + a * y / (s : F)) := by
          refine Finset.sum_congr rfl fun x1 _ => ?_
          refine (Equiv.sum_comp (Equiv.mulRight x1⁻¹)
            (fun x2 : Fˣ => ψ ((x1 : F) + (x2 : F) + a * y / ((x1 : F) * (x2 : F))))).symm.trans ?_
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 2
          change a * y / ((x1 : F) * ((s * x1⁻¹ : Fˣ) : F)) = a * y / (s : F)
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          have hx1 : (x1 : F) ≠ 0 := x1.ne_zero
          field_simp [hx1]
        rw [hsub, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hsplit : ∀ x1 : Fˣ,
            ψ ((x1 : F) + ((s * x1⁻¹ : Fˣ) : F) + a * y / (s : F)) =
              ψ ((x1 : F) + ((s * x1⁻¹ : Fˣ) : F)) * ψ (a * y / (s : F)) :=
          fun x1 => AddChar.map_add_eq_mul ψ _ _
        simp_rw [hsplit]
        rw [← Finset.sum_mul, hK2_pair s]
      have hfac2 :
          starRingEnd ℂ (∑ y1 : Fˣ, ∑ y2 : Fˣ, ψ ((y1 : F) + (y2 : F) + b * y / ((y1 : F) * (y2 : F)))) =
            ∑ t : Fˣ, K2 (t : F) * ψ (-(b * y / (t : F))) := by
        rw [map_sum]
        simp_rw [map_sum, hconj_ψ]
        have hsub :
            (∑ y1 : Fˣ, ∑ y2 : Fˣ, ψ (-((y1 : F) + (y2 : F) + b * y / ((y1 : F) * (y2 : F))))) =
              ∑ y1 : Fˣ, ∑ t : Fˣ, ψ (-((y1 : F) + ((t * y1⁻¹ : Fˣ) : F)) + -(b * y / (t : F))) := by
          refine Finset.sum_congr rfl fun y1 _ => ?_
          refine (Equiv.sum_comp (Equiv.mulRight y1⁻¹)
            (fun y2 : Fˣ => ψ (-((y1 : F) + (y2 : F) + b * y / ((y1 : F) * (y2 : F)))))).symm.trans ?_
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          change -((y1 : F) + ((t * y1⁻¹ : Fˣ) : F) + b * y / ((y1 : F) * ((t * y1⁻¹ : Fˣ) : F))) =
            -((y1 : F) + ((t * y1⁻¹ : Fˣ) : F)) + -(b * y / (t : F))
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          have hy1 : (y1 : F) ≠ 0 := y1.ne_zero
          field_simp [hy1]
          ring
        rw [hsub, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hsplit : ∀ y1 : Fˣ,
            ψ (-((y1 : F) + ((t * y1⁻¹ : Fˣ) : F)) + -(b * y / (t : F))) =
              ψ (-((y1 : F) + ((t * y1⁻¹ : Fˣ) : F))) * ψ (-(b * y / (t : F))) :=
          fun y1 => AddChar.map_add_eq_mul ψ _ _
        simp_rw [hsplit]
        rw [← Finset.sum_mul, hK2_neg_pair t]
      rw [hfac1, hfac2, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hexp : ψ (k * y) * ψ (a * y / (s : F)) * ψ (-(b * y / (t : F))) =
          ψ (y * (k + a / (s : F) - b / (t : F))) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        ψ (k * y) * (K2 (s : F) * ψ (a * y / (s : F)) * (K2 (t : F) * ψ (-(b * y / (t : F)))))
            = K2 (s : F) * K2 (t : F) * (ψ (k * y) * ψ (a * y / (s : F)) * ψ (-(b * y / (t : F)))) := by ring
        _ = K2 (s : F) * K2 (t : F) * ψ (y * (k + a / (s : F) - b / (t : F))) := by rw [hexp]
    rw [hS1_reparam, Finset.sum_comm]
    have hswap2 :
        (∑ s : Fˣ, ∑ y : F, ∑ t : Fˣ, K2 (s : F) * K2 (t : F) * ψ (y * (k + a / (s : F) - b / (t : F)))) =
          ∑ s : Fˣ, ∑ t : Fˣ, K2 (s : F) * K2 (t : F) * (if k + a / (s : F) - b / (t : F) = 0 then Q else 0) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, hsum_ψ]
    rw [hswap2]
    have hinner_t : ∀ s : Fˣ,
        (∑ t : Fˣ, K2 (s : F) * K2 (t : F) * (if k + a / (s : F) - b / (t : F) = 0 then Q else 0)) =
          if k * (s : F) + a ≠ 0 then Q * (K2 (s : F) * K2 (b * (s : F) / (k * (s : F) + a))) else 0 := by
      intro s
      have hs0 : (s : F) ≠ 0 := s.ne_zero
      by_cases hksa : k * (s : F) + a = 0
      · simp only [hksa, ne_eq, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun t _ => ?_
        have hne : k + a / (s : F) - b / (t : F) ≠ 0 := by
          intro hzero
          have ht0 : (t : F) ≠ 0 := t.ne_zero
          field_simp [hs0, ht0] at hzero
          have : b * (s : F) = 0 := by linear_combination -hzero + (t : F) * hksa
          exact mul_ne_zero hb hs0 this
        simp [hne]
      · simp only [hksa, ne_eq, not_false_eq_true, ↓reduceIte]
        set tval : F := b * (s : F) / (k * (s : F) + a)
        have htval0 : tval ≠ 0 := div_ne_zero (mul_ne_zero hb hs0) hksa
        set tu : Fˣ := Units.mk0 tval htval0
        have hiff : ∀ t : Fˣ, (k + a / (s : F) - b / (t : F) = 0) ↔ t = tu := by
          intro t
          have ht0 : (t : F) ≠ 0 := t.ne_zero
          constructor
          · intro hzero
            apply Units.ext
            simp only [tu, tval, Units.val_mk0]
            field_simp [hs0, ht0, hksa] at hzero ⊢
            linear_combination hzero
          · intro heq
            have htv : (t : F) = tval := by
              have := congrArg (fun x : Fˣ => (x : F)) heq
              simpa [tu] using this
            rw [htv]
            simp only [tval]
            field_simp [hs0, hb, hksa]
            ring
        rw [Finset.sum_eq_single tu]
        · rw [ite_eq_left ((hiff tu).mpr rfl)]
          simp only [tu, tval, Units.val_mk0]
          ring
        · intro t _ hne
          rw [ite_eq_right (mt (hiff t).mp hne), mul_zero]
        · intro habs
          exact absurd (Finset.mem_univ tu) habs
    simp_rw [hinner_t]
    rw [Finset.mul_sum]
    have hbij_final :
        (∑ s : Fˣ, if k * (s : F) + a ≠ 0 then Q * (K2 (s : F) * K2 (b * (s : F) / (k * (s : F) + a))) else 0) =
          ∑ s ∈ (Finset.univ : Finset F).filter (fun s => s ≠ 0 ∧ k * s + a ≠ 0),
            Q * (K2 s * K2 (b * s / (k * s + a))) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ => (s : F)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨s.ne_zero, hs⟩
      · intro s₁ _ s₂ _ h
        exact Units.ext h
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨Units.mk0 s hs.1, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mk0]
        exact hs.2
      · intro _ _
        rfl
    exact hbij_final
  have hpart2 : ∀ A B C : F, C ≠ 0 → (∑ y : F, Kl3w A B (C * y)) = 0 := by
    intro A B C hC
    calc
      (∑ y : F, Kl3w A B (C * y))
          = ∑ u : Fˣ, ∑ y : F, ∑ v : Fˣ,
              ψ (A * (u : F) + B * (v : F) + C * y / ((u : F) * (v : F))) := Finset.sum_comm
      _ = ∑ u : Fˣ, ∑ v : Fˣ, ∑ y : F,
            ψ (A * (u : F) + B * (v : F) + C * y / ((u : F) * (v : F))) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = 0 := by
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          have hterm : ∀ y : F,
              ψ (A * (u : F) + B * (v : F) + C * y / ((u : F) * (v : F))) =
                ψ (A * (u : F) + B * (v : F)) * ψ (y * (C / ((u : F) * (v : F)))) := by
            intro y
            rw [← AddChar.map_add_eq_mul]
            congr 1
            ring
          simp_rw [hterm]
          rw [← Finset.mul_sum, hsum_ψ]
          have hne : C / ((u : F) * (v : F)) ≠ 0 :=
            div_ne_zero hC (mul_ne_zero u.ne_zero v.ne_zero)
          simp [hne]
  have hKl3w_0B : ∀ B C : F, B ≠ 0 → C ≠ 0 →
      (∀ y : F, y ≠ 0 → Kl3w 0 B (C * y) = 1) ∧ Kl3w 0 B 0 = -(Q - 1) := by
    intro B C hB hC
    constructor
    · intro y hy
      calc
        Kl3w 0 B (C * y)
            = ∑ v : Fˣ, ∑ u : Fˣ, ψ (B * (v : F) + (C * y / (v : F)) / (u : F)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
              congr 1
              have hu : (u : F) ≠ 0 := u.ne_zero
              have hv : (v : F) ≠ 0 := v.ne_zero
              field_simp [hu, hv]
              ring
        _ = ∑ v : Fˣ, ψ (B * (v : F)) * ∑ u : Fˣ, ψ ((C * y / (v : F)) / (u : F)) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => AddChar.map_add_eq_mul ψ _ _
        _ = ∑ v : Fˣ, ψ (B * (v : F)) * (-1) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [hsum_ψ_inv_units]
              have hne : C * y / (v : F) ≠ 0 := div_ne_zero (mul_ne_zero hC hy) v.ne_zero
              simp [hne]
        _ = (∑ v : Fˣ, ψ (B * (v : F))) * (-1) := (Finset.sum_mul _ _ _).symm
        _ = 1 := by
              rw [hsum_ψ_units B, ite_eq_right hB]
              ring
    · calc
        Kl3w 0 B 0 = ∑ _u : Fˣ, ∑ v : Fˣ, ψ (B * (v : F)) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              simp
        _ = ∑ _u : Fˣ, (-1 : ℂ) := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [hsum_ψ_units B, ite_eq_right hB]
        _ = -(Q - 1) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_units]
              ring
  have hKl3w_symm : ∀ A B C : F, Kl3w A B C = Kl3w B A C := by
    intro A B C
    dsimp only [Kl3w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1
    ring
  have hpart3 : ∀ A B C : F, C ≠ 0 → (A = 0) ≠ (B = 0) →
      (∀ y : F, y ≠ 0 → Kl3w A B (C * y) = 1) ∧ Kl3w A B 0 = -(Q - 1) := by
    intro A B C hC hab
    by_cases hA : A = 0
    · subst hA
      have hB : B ≠ 0 := by
        intro hB0
        apply hab
        simp [hB0]
      exact hKl3w_0B B C hB hC
    · have hB : B = 0 := by
        by_contra hBne
        apply hab
        simp [hA, hBne]
      subst hB
      simpa only [hKl3w_symm A 0] using hKl3w_0B A C hA hC
  have hpart4 : ∀ C : F, C ≠ 0 →
      (∀ y : F, y ≠ 0 → Kl3w 0 0 (C * y) = -(Q - 1)) ∧ Kl3w 0 0 0 = (Q - 1) ^ 2 := by
    intro C hC
    constructor
    · intro y hy
      calc
        Kl3w 0 0 (C * y)
            = ∑ u : Fˣ, ∑ v : Fˣ, ψ ((C * y / (u : F)) / (v : F)) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              congr 1
              have hu : (u : F) ≠ 0 := u.ne_zero
              have hv : (v : F) ≠ 0 := v.ne_zero
              field_simp [hu, hv]
              ring
        _ = ∑ _u : Fˣ, (-1 : ℂ) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [hsum_ψ_inv_units]
              have hne : C * y / (u : F) ≠ 0 := div_ne_zero (mul_ne_zero hC hy) u.ne_zero
              simp [hne]
        _ = -(Q - 1) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_units]
              ring
    · calc
        Kl3w 0 0 0 = ∑ _u : Fˣ, ∑ _v : Fˣ, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              simp [AddChar.map_zero_eq_one]
        _ = (Q - 1) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_units]
              ring
  have hpart5 : ∀ C C' k : F, C ≠ 0 → C' ≠ 0 → k ≠ 0 →
      (∑ y : F, ψ (k * y) * Kl3w 0 0 (C * y) * Kl3w 0 0 (C' * y)) =
        (Q - 1) ^ 4 - (Q - 1) ^ 2 := by
    intro C C' k hC hC' hk
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset F)
      (fun y : F => ψ (k * y) * Kl3w 0 0 (C * y) * Kl3w 0 0 (C' * y)) (Finset.mem_univ (0 : F))
    rw [← hsplit]
    have h0 : ψ (k * 0) * Kl3w 0 0 (C * 0) * Kl3w 0 0 (C' * 0) = (Q - 1) ^ 4 := by
      simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, (hpart4 C hC).2]
      ring
    have herase :
        (∑ y ∈ (Finset.univ : Finset F).erase 0, ψ (k * y) * Kl3w 0 0 (C * y) * Kl3w 0 0 (C' * y)) =
          -((Q - 1) ^ 2) := by
      have hterm :
          (∑ y ∈ (Finset.univ : Finset F).erase 0, ψ (k * y) * Kl3w 0 0 (C * y) * Kl3w 0 0 (C' * y)) =
            (∑ y ∈ (Finset.univ : Finset F).erase 0, ψ (k * y)) * ((Q - 1) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        rw [(hpart4 C hC).1 y hy0, (hpart4 C' hC').1 y hy0]
        ring
      rw [hterm, ← hsum_units_eq (fun y => ψ (k * y)), hsum_ψ_units k, ite_eq_right hk]
      ring
    rw [h0, herase]
    ring
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩
