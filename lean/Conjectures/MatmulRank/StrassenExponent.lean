import Mathlib

import Conjectures.MatmulRank.StrassenTwo

namespace SquareCost
def Cost (n r : ℕ) : Prop :=
  ∃ (U V W : Fin r → Fin n → Fin n → ℤ),
    ∀ (i i' j j' k k' : Fin n),
      ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0

theorem restrict {m n r : ℕ} (h : m ≤ n) (hc : Cost n r) : Cost m r := by
  obtain ⟨U,V,W,hc⟩ := hc
  refine ⟨fun q i j => U q (i.castLE h) (j.castLE h),
    fun q j k => V q (j.castLE h) (k.castLE h),
    fun q i k => W q (i.castLE h) (k.castLE h), ?_⟩
  intro i i' j j' k k'
  rw [hc]
  simp [Fin.ext_iff]

theorem step {m r : ℕ} (hc : Cost m r) : Cost (m*2) (r*7) := by
  obtain ⟨A,B,C,h⟩ := hc
  obtain ⟨U,V,W,h2⟩ := Conjectures.MatmulRank.StrassenTwo
  let e : Fin (m*2) ≃ Fin m × Fin 2 := finProdFinEquiv.symm
  let p : Fin (r*7) ≃ Fin r × Fin 7 := finProdFinEquiv.symm
  let mix := fun (S : Fin r → Fin m → Fin m → ℤ) (T : Fin 7 → Fin 2 → Fin 2 → ℤ) =>
    fun (q : Fin (r*7)) (i j : Fin (m*2)) =>
      S (p q).1 (e i).1 (e j).1 * T (p q).2 (e i).2 (e j).2
  refine ⟨mix A U,mix B V,mix C W,?_⟩
  intro i i' j j' k k'
  let f := fun q => A q (e i).1 (e j).1 * B q (e j').1 (e k).1 * C q (e i').1 (e k').1
  let g := fun q => U q (e i).2 (e j).2 * V q (e j').2 (e k).2 * W q (e i').2 (e k').2
  have he : ∀ a b, ((e a).1 = (e b).1 ∧ (e a).2 = (e b).2) ↔ a = b :=
    fun a b => Prod.ext_iff.symm.trans e.injective.eq_iff
  trans (∑ q, f q) * ∑ q, g q
  · rw [Finset.sum_mul_sum,← Fintype.sum_prod_type']
    apply Fintype.sum_equiv p
    intro q
    dsimp only [f,g,mix]
    ring
  · unfold f g
    rw [h,h2]
    split_ifs <;> simp_all only [one_mul,mul_one,mul_zero,zero_mul,ne_eq] <;> grind

theorem power (k : ℕ) : Cost (2^k) (7^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun _ _ _ => 1,fun _ _ _ => 1,fun _ _ _ => 1,?_⟩
    decide +kernel
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact step ih
end SquareCost


theorem Conjectures.MatmulRank.StrassenExponent : (by
  exact
    let MM : (R : Type) → [CommRing R] → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun R _ n m p r => ∃ (U : Fin r → Fin n → Fin m → R) (V : Fin r → Fin m → Fin p → R) (W : Fin r → Fin n → Fin p → R),
        ∀ (i i' : Fin n) (j j' : Fin m) (k k' : Fin p),
          ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, MM ℤ n n n r ∧ (r : ℝ) ≤ C * (n : ℝ) ^ Real.logb 2 7) := by
  classical
  dsimp only
  refine ⟨7,?_⟩
  intro n hn
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hn (by decide : (1:ℕ) < 2)
  refine ⟨7^(k+1),SquareCost.restrict hk'.le (SquareCost.power _),?_⟩
  have hl := Real.logb_pos (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) < 7)
  have he := Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
    (by norm_num : (0:ℝ) < 7)
  push_cast
  have hs : (7:ℝ)^k = ((2:ℝ)^k)^Real.logb 2 7 := by
    rw [← Real.rpow_pow_comm (by norm_num),he]
  rw [pow_succ',hs]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hk) hl.le) (by norm_num)
