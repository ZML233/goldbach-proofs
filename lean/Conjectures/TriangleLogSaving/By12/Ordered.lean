import Conjectures.TriangleLogSaving.By12.Layout

noncomputable section
namespace BY
open scoped Classical
open Finset

variable {r k n : ℕ} {S : Finset ℕ}

private def rowLab (Z : Quad S r) (i : S) : Lab r :=
  ((fun t => Z.1.1 t i, fun t => Z.1.2 t i), (fun t => Z.2.1 t i, fun t => Z.2.2 t i))

private def rowLabEquiv (r : ℕ) (e : Fin k ≃ ↥S) : Quad S r ≃ (Fin k → Lab r) where
  toFun Z i := rowLab Z (e i)
  invFun v := ((fun t i => (v (e.symm i)).1.1 t, fun t i => (v (e.symm i)).1.2 t),
    (fun t i => (v (e.symm i)).2.1 t, fun t i => (v (e.symm i)).2.2 t))
  left_inv Z := by simp only [rowLab, Equiv.apply_symm_apply]
  right_inv v := by simp only [rowLab, Equiv.symm_apply_apply]

private theorem row_touch (Z : Quad S r) (i j : S) :
    touch (rowLab Z i) (rowLab Z j) = link Z i j := by
  unfold touch arc link
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [rowLab]
  ring

private theorem row_coupled (Z : Quad S r) (e : Fin k ≃ ↥S) :
    coupled Z ↔ active (rowLabEquiv r e Z) := by
  have hr : active (rowLabEquiv r e Z) ↔ ∃ i j : S, link Z i j ≠ 0 := by
    apply e.exists_congr
    intro i
    apply e.exists_congr
    intro j
    change touch (rowLab Z (e i)) (rowLab Z (e j)) ≠ 0 ↔ _
    rw [row_touch]
  rw [hr]
  constructor
  · rintro ⟨i, j, _, hij⟩
    exact ⟨i, j, hij⟩
  rintro ⟨i, j, hij⟩
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact ⟨i, j, h, hij⟩
  · obtain rfl := Subtype.ext h
    have h₂ (b : Bit) : b + b = 0 := by revert b; decide
    simp [link, h₂] at hij
  · refine ⟨j, i, h, ?_⟩
    rw [← row_touch, touch, add_comm]
    rwa [← row_touch, touch] at hij

private theorem row_phase (Z : Quad S r) :
    ch (phase Z a) = word (rowLab Z) Subtype.val := by
  unfold word phase
  congr 1
  simp only [pair, Pi.add_apply, lap_apply, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold node arc
  conv_rhs =>
    rhs
    simp only [mul_sum]
    rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [rowLab, mul_add, mul_sum, sum_add_distrib]
  simp only [mul_assoc, mul_comm]
  ring

private theorem row_word (Z : Quad S r) (e : Fin k ≃ ↥S) :
    ch (phase Z a) = word (rowLabEquiv r e Z) (fun i => (e i).val) := by
  rw [row_phase]
  unfold word
  congr 1
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  exact congrArg (node (rowLab Z (e i)) + ·)
    (Fintype.sum_equiv e _ _ fun _ => rfl)

private theorem row_residual (r : ℕ) (e : Fin k ≃ ↥S) :
    residual S r =
      ∑ v : Fin k → Lab r, if active v then word v (fun i => (e i).val) else 0 := by
  unfold residual
  refine Fintype.sum_equiv (rowLabEquiv r e) _ _ fun Z => ?_
  simp only [row_coupled Z e, row_word Z e]

private def rowIndex (S : F n k) (p : Equiv.Perm (Fin k)) : Fin k ≃ ↥S.val :=
  p.trans (equivFinOfCardEq (mem_powersetCard.mp S.property).2).symm

private def rowPick (x : ↥(F n k) × Equiv.Perm (Fin k)) : Pick (Q n) k where
  toFun i := ⟨(rowIndex x.1 x.2 i).val,
    (mem_powersetCard.mp x.1.property).1 (rowIndex x.1 x.2 i).property⟩
  inj' _ _ h := (rowIndex x.1 x.2).injective (Subtype.ext (congrArg (fun z : Q n => z.val) h))

private theorem rowPick_mem (S : F n k) (p : Equiv.Perm (Fin k)) (u : ℕ) :
    u ∈ S.val ↔ ∃ i, (rowPick (S, p) i).val = u := by
  constructor
  · intro hu
    obtain ⟨i, hi⟩ := (rowIndex S p).surjective ⟨u, hu⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact (rowIndex S p i).property

private theorem rowPick_bijective (n k : ℕ) :
    Function.Bijective (rowPick (n := n) (k := k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨S, p⟩ ⟨T, q⟩ h
    have hST : S = T := by
      apply Subtype.ext
      ext u
      rw [rowPick_mem S p, rowPick_mem T q, h]
    subst T
    have hpq : p = q := by
      apply Equiv.ext
      intro i
      apply (equivFinOfCardEq (mem_powersetCard.mp S.property).2).symm.injective
      apply Subtype.ext
      exact congrArg (fun f : Pick (Q n) k => (f i).val) h
    rw [hpq]
  · rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_embedding_eq,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, F, card_powersetCard,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]

private theorem rowPick_sum (f : Pick (Q n) k → ℝ) (g : Finset ℕ → ℝ)
    (h : ∀ (S : F n k) (p : Equiv.Perm (Fin k)), f (rowPick (S, p)) = g S.val) :
    ∑ q, f q = (k.factorial : ℝ) * ∑ S ∈ F n k, g S := by
  rw [← (Equiv.ofBijective rowPick (rowPick_bijective n k)).sum_comp f,
    Fintype.sum_prod_type]
  change ∑ S : F n k, ∑ p : Equiv.Perm (Fin k), f (rowPick (S, p)) = _
  simp only [h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, sum_coe_sort]

private theorem row_average (hk : k ≤ (Q n).card) (r : ℕ) :
    (∑ S ∈ F n k, residual S r) =
      (F n k).card * (∑ v : Fin k → Lab r, if active v then corr (Q n) v else 0) := by
  have hs := rowPick_sum
    (fun q : Pick (Q n) k =>
      ∑ v : Fin k → Lab r, if active v then word v (fun i => (q i).val) else 0)
    (fun S => residual S r) (fun S p => (row_residual r (rowIndex S p)).symm)
  have hm : mass (Q n) k = (k.factorial : ℝ) * (F n k).card := by
    unfold mass
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, F, card_powersetCard,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hF : (0 : ℝ) < (F n k).card := by
    rw [F, card_powersetCard]
    exact_mod_cast Nat.choose_pos hk
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsum (v : Fin k → Lab r) :
      (if active v then corr (Q n) v else 0) =
      (∑ q : Pick (Q n) k, if active v then word v (fun i => (q i).val) else 0) /
        mass (Q n) k := by
    by_cases hv : active v <;> simp [hv, corr]
  simp_rw [hsum]
  rw [← sum_div, sum_comm, hs, hm]
  field_simp

theorem ordered_bound (hk : k ≤ (Q n).card) (r : ℕ) :
    |∑ S ∈ F n k, residual S r| ≤ (F n k).card * (∑ v : Fin k → Lab r, expense (Q n) v) := by
  rw [row_average hk r, abs_mul, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v _
  by_cases hv : active v <;> simp [hv, expense]

end BY
end
