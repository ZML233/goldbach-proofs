import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section

namespace RoughWeightedMonomial

open Finset

private lemma card_zmod_units_prime (t : ℕ) [Fact t.Prime] :
    Fintype.card (ZMod t)ˣ = t - 1 := by
  have hp : t.Prime := Fact.out
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]

private lemma card_pow_eq_one_le (t m : ℕ) [Fact t.Prime] (hm : 0 < m) :
    (Finset.univ.filter (fun z : (ZMod t)ˣ => z ^ m = 1)).card ≤ m.gcd (t - 1) := by
  classical
  have hp : t.Prime := Fact.out
  set g := m.gcd (t - 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (t - 1) hm
  let P : Polynomial (ZMod t) := Polynomial.X ^ g - Polynomial.C 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial (ZMod t) => q.coeff g) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      ↓reduceIte, Polynomial.coeff_zero] at hcoeff
    have hg0 : ¬ (g = 0) := hg_pos.ne'
    simp only [hg0, ↓reduceIte, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hdeg : P.natDegree ≤ g := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_C, max_eq_left (Nat.zero_le g),
      le_refl]
  let S := Finset.univ.filter (fun z : (ZMod t)ˣ => z ^ m = 1)
  let emb : (ZMod t)ˣ → ZMod t := fun z => (z : ZMod t)
  have hinj : Set.InjOn emb ↑S := fun z₁ _ z₂ _ h => Units.ext h
  have hsub : S.image emb ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hzm : z ^ m = 1 := (Finset.mem_filter.mp hz).2
    have hzt : z ^ (t - 1) = 1 := by
      rw [← card_zmod_units_prime t]
      exact pow_card_eq_one
    have hord_m : orderOf z ∣ m := orderOf_dvd_of_pow_eq_one hzm
    have hord_t : orderOf z ∣ t - 1 := orderOf_dvd_of_pow_eq_one hzt
    have hzg : z ^ g = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hord_m hord_t)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hcast : ((z : ZMod t) ^ g) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hzg, Units.val_one]
    rw [hcast, sub_self]
  calc
    S.card = (S.image emb).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ g := hdeg

private lemma card_fiber_mul_pow_le (t m : ℕ) [Fact t.Prime] (hm : 0 < m)
    (u₀ u : (ZMod t)ˣ) :
    (Finset.univ.filter (fun y : (ZMod t)ˣ => u₀ * y ^ m = u)).card ≤ m.gcd (t - 1) := by
  classical
  let T := Finset.univ.filter (fun y : (ZMod t)ˣ => u₀ * y ^ m = u)
  by_cases hne : T.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_eq : u₀ * y₀ ^ m = u := (Finset.mem_filter.mp hy₀).2
    let S := Finset.univ.filter (fun z : (ZMod t)ˣ => z ^ m = 1)
    let f : (ZMod t)ˣ → (ZMod t)ˣ := fun y => y * y₀⁻¹
    have hinj : Set.InjOn f ↑T := fun y₁ _ y₂ _ h => by
      dsimp only [f] at h
      exact mul_right_cancel h
    have hsub : T.image f ⊆ S := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      have hy_eq : u₀ * y ^ m = u := (Finset.mem_filter.mp hy).2
      have hpow_eq : y ^ m = y₀ ^ m := mul_left_cancel (hy_eq.trans hy₀_eq.symm)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [mul_pow, hpow_eq, inv_pow, mul_inv_cancel]
    calc
      T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ m.gcd (t - 1) := card_pow_eq_one_le t m hm
  · have hemp : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change T.card ≤ m.gcd (t - 1)
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

private lemma sum_mul_pow_bound (t m : ℕ) [Fact t.Prime] (hm : 0 < m)
    (u₀ : (ZMod t)ˣ) (f : (ZMod t)ˣ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ y : (ZMod t)ˣ, f (u₀ * y ^ m) ≤ ((m.gcd (t - 1) : ℕ) : ℝ) * ∑ u : (ZMod t)ˣ, f u := by
  classical
  have hpart :
      ∑ y : (ZMod t)ˣ, f (u₀ * y ^ m) =
        ∑ u : (ZMod t)ˣ, ∑ y ∈ Finset.univ.filter (fun y : (ZMod t)ˣ => u₀ * y ^ m = u),
          f (u₀ * y ^ m) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun y : (ZMod t)ˣ => u₀ * y ^ m)
      (fun _ _ => Finset.mem_univ _) (fun y => f (u₀ * y ^ m))).symm
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hconst :
      ∑ y ∈ Finset.univ.filter (fun y : (ZMod t)ˣ => u₀ * y ^ m = u), f (u₀ * y ^ m) =
        ((Finset.univ.filter (fun y : (ZMod t)ˣ => u₀ * y ^ m = u)).card : ℝ) * f u := by
    calc
      ∑ y ∈ Finset.univ.filter (fun y : (ZMod t)ˣ => u₀ * y ^ m = u), f (u₀ * y ^ m)
        = ∑ _y ∈ Finset.univ.filter (fun y : (ZMod t)ˣ => u₀ * y ^ m = u), f u :=
          Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      _ = ((Finset.univ.filter (fun y : (ZMod t)ˣ => u₀ * y ^ m = u)).card : ℝ) * f u := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_mul_pow_le t m hm u₀ u) (hf u)

private lemma single_term_bound
    (t : ℕ) [Fact t.Prime] (d : ℕ) (U : Finset (Fin d))
    (a : Fin d → (ZMod t)ˣ → ℝ) (D : Fin d → ℝ)
    (K : (ZMod t)ˣ → (ZMod t)ˣ → ℂ) (B : ℝ)
    (n : Fin d → ℕ) (j : Fin d) (r s : (ZMod t)ˣ)
    (_hB : 0 ≤ B)
    (ha : ∀ i, (∑ x, a i x) = 1 ∧ ∀ x, 0 ≤ a i x ∧ a i x ≤ D i)
    (hKrow : ∀ u, (∑ v, ‖K u v‖ ^ 2) ≤ B)
    (hKcol : ∀ v, (∑ u, ‖K u v‖ ^ 2) ≤ B)
    (hnj : 0 < n j) :
    (∑ x : Fin d → (ZMod t)ˣ, (∏ i, a i (x i)) *
      ‖K (r * ∏ i ∈ U, x i ^ n i) (s * ∏ i ∈ Uᶜ, x i ^ n i)‖ ^ 2) ≤
      B * (D j * ((n j).gcd (t - 1) : ℝ)) := by
  classical
  let e : (Fin d → (ZMod t)ˣ) ≃ (ZMod t)ˣ × ({i : Fin d // i ≠ j} → (ZMod t)ˣ) :=
    { toFun := fun x => (x j, fun i => x i.1)
      invFun := fun p i => if h : i = j then p.1 else p.2 ⟨i, h⟩
      left_inv := fun x => by
        funext i
        by_cases h : i = j
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
      right_inv := fun p => Prod.ext
        (by simp only [↓reduceDIte])
        (funext fun i => by simp only [i.2, ↓reduceDIte]) }
  have hprod_split : ∀ (p : (ZMod t)ˣ × ({i : Fin d // i ≠ j} → (ZMod t)ˣ)),
      ∏ i : Fin d, a i (e.symm p i) =
        a j p.1 * ∏ i : {i : Fin d // i ≠ j}, a i.1 (p.2 i) := by
    intro p
    rw [← Finset.mul_prod_erase Finset.univ (fun i => a i (e.symm p i)) (Finset.mem_univ j)]
    have hj : e.symm p j = p.1 := by simp [e]
    rw [hj]
    congr 1
    refine (Finset.prod_nbij (fun i : {i : Fin d // i ≠ j} => i.1)
      (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩)
      (fun i₁ _ i₂ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by simp [e, i.2])).symm
  have hDj : 0 ≤ D j := ((ha j).2 1).1.trans ((ha j).2 1).2
  have hsum_z :
      ∑ z : {i : Fin d // i ≠ j} → (ZMod t)ˣ, ∏ i : {i : Fin d // i ≠ j}, a i.1 (z i) = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i : Fin d // i ≠ j}) (y : (ZMod t)ˣ) => a i.1 y)]
    refine Finset.prod_eq_one fun i _ => (ha i.1).1
  have hinner : ∀ (z : {i : Fin d // i ≠ j} → (ZMod t)ˣ),
      ∑ y : (ZMod t)ˣ, a j y *
        ‖K (r * ∏ i ∈ U, e.symm (y, z) i ^ n i) (s * ∏ i ∈ Uᶜ, e.symm (y, z) i ^ n i)‖ ^ 2 ≤
        B * (D j * ((n j).gcd (t - 1) : ℝ)) := by
    intro z
    by_cases hjU : j ∈ U
    · let u₀ : (ZMod t)ˣ :=
        r * ∏ i ∈ U.erase j, (if h : i = j then (1 : (ZMod t)ˣ) else z ⟨i, h⟩) ^ n i
      let v₀ : (ZMod t)ˣ :=
        s * ∏ i ∈ Uᶜ, (if h : i = j then (1 : (ZMod t)ˣ) else z ⟨i, h⟩) ^ n i
      have harg1 : ∀ y : (ZMod t)ˣ, r * ∏ i ∈ U, e.symm (y, z) i ^ n i = u₀ * y ^ n j := by
        intro y
        rw [← Finset.mul_prod_erase U (fun i => e.symm (y, z) i ^ n i) hjU]
        have hj : e.symm (y, z) j = y := by simp [e]
        rw [hj]
        have hrest :
            ∏ i ∈ U.erase j, e.symm (y, z) i ^ n i =
              ∏ i ∈ U.erase j, (if h : i = j then (1 : (ZMod t)ˣ) else z ⟨i, h⟩) ^ n i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [e, hne]
        rw [hrest]
        dsimp only [u₀]
        ac_rfl
      have harg2 : ∀ y : (ZMod t)ˣ, s * ∏ i ∈ Uᶜ, e.symm (y, z) i ^ n i = v₀ := by
        intro y
        dsimp only [v₀]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ j := fun h => Finset.mem_compl.mp hi (h ▸ hjU)
        simp [e, hne]
      calc
        ∑ y : (ZMod t)ˣ, a j y *
            ‖K (r * ∏ i ∈ U, e.symm (y, z) i ^ n i) (s * ∏ i ∈ Uᶜ, e.symm (y, z) i ^ n i)‖ ^ 2
          = ∑ y : (ZMod t)ˣ, a j y * ‖K (u₀ * y ^ n j) v₀‖ ^ 2 := by
              refine Finset.sum_congr rfl fun y _ => by rw [harg1 y, harg2 y]
        _ ≤ ∑ y : (ZMod t)ˣ, D j * ‖K (u₀ * y ^ n j) v₀‖ ^ 2 :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ((ha j).2 y).2 (sq_nonneg _)
        _ = D j * ∑ y : (ZMod t)ˣ, ‖K (u₀ * y ^ n j) v₀‖ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ D j * (((n j).gcd (t - 1) : ℝ) * ∑ u : (ZMod t)ˣ, ‖K u v₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (sum_mul_pow_bound t (n j) hnj u₀ (fun u => ‖K u v₀‖ ^ 2) (fun _ => sq_nonneg _))
                hDj
        _ ≤ D j * (((n j).gcd (t - 1) : ℝ) * B) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hKcol v₀) (Nat.cast_nonneg _)) hDj
        _ = B * (D j * ((n j).gcd (t - 1) : ℝ)) := by ring
    · have hjUc : j ∈ Uᶜ := Finset.mem_compl.mpr hjU
      let u₀ : (ZMod t)ˣ :=
        r * ∏ i ∈ U, (if h : i = j then (1 : (ZMod t)ˣ) else z ⟨i, h⟩) ^ n i
      let v₀ : (ZMod t)ˣ :=
        s * ∏ i ∈ Uᶜ.erase j, (if h : i = j then (1 : (ZMod t)ˣ) else z ⟨i, h⟩) ^ n i
      have harg1 : ∀ y : (ZMod t)ˣ, r * ∏ i ∈ U, e.symm (y, z) i ^ n i = u₀ := by
        intro y
        dsimp only [u₀]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ j := fun h => hjU (h ▸ hi)
        simp [e, hne]
      have harg2 : ∀ y : (ZMod t)ˣ, s * ∏ i ∈ Uᶜ, e.symm (y, z) i ^ n i = v₀ * y ^ n j := by
        intro y
        rw [← Finset.mul_prod_erase Uᶜ (fun i => e.symm (y, z) i ^ n i) hjUc]
        have hj : e.symm (y, z) j = y := by simp [e]
        rw [hj]
        have hrest :
            ∏ i ∈ Uᶜ.erase j, e.symm (y, z) i ^ n i =
              ∏ i ∈ Uᶜ.erase j, (if h : i = j then (1 : (ZMod t)ˣ) else z ⟨i, h⟩) ^ n i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [e, hne]
        rw [hrest]
        dsimp only [v₀]
        ac_rfl
      calc
        ∑ y : (ZMod t)ˣ, a j y *
            ‖K (r * ∏ i ∈ U, e.symm (y, z) i ^ n i) (s * ∏ i ∈ Uᶜ, e.symm (y, z) i ^ n i)‖ ^ 2
          = ∑ y : (ZMod t)ˣ, a j y * ‖K u₀ (v₀ * y ^ n j)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun y _ => by rw [harg1 y, harg2 y]
        _ ≤ ∑ y : (ZMod t)ˣ, D j * ‖K u₀ (v₀ * y ^ n j)‖ ^ 2 :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ((ha j).2 y).2 (sq_nonneg _)
        _ = D j * ∑ y : (ZMod t)ˣ, ‖K u₀ (v₀ * y ^ n j)‖ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ D j * (((n j).gcd (t - 1) : ℝ) * ∑ v : (ZMod t)ˣ, ‖K u₀ v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (sum_mul_pow_bound t (n j) hnj v₀ (fun v => ‖K u₀ v‖ ^ 2) (fun _ => sq_nonneg _))
                hDj
        _ ≤ D j * (((n j).gcd (t - 1) : ℝ) * B) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hKrow u₀) (Nat.cast_nonneg _)) hDj
        _ = B * (D j * ((n j).gcd (t - 1) : ℝ)) := by ring
  calc
    (∑ x : Fin d → (ZMod t)ˣ, (∏ i, a i (x i)) *
        ‖K (r * ∏ i ∈ U, x i ^ n i) (s * ∏ i ∈ Uᶜ, x i ^ n i)‖ ^ 2)
      = ∑ p : (ZMod t)ˣ × ({i : Fin d // i ≠ j} → (ZMod t)ˣ),
          (∏ i, a i (e.symm p i)) *
            ‖K (r * ∏ i ∈ U, e.symm p i ^ n i) (s * ∏ i ∈ Uᶜ, e.symm p i ^ n i)‖ ^ 2 :=
        (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
    _ = ∑ z : {i : Fin d // i ≠ j} → (ZMod t)ˣ,
          (∏ i : {i : Fin d // i ≠ j}, a i.1 (z i)) *
            ∑ y : (ZMod t)ˣ, a j y *
              ‖K (r * ∏ i ∈ U, e.symm (y, z) i ^ n i) (s * ∏ i ∈ Uᶜ, e.symm (y, z) i ^ n i)‖ ^ 2 := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hprod_split (y, z)]
        ring
    _ ≤ ∑ z : {i : Fin d // i ≠ j} → (ZMod t)ˣ,
          (∏ i : {i : Fin d // i ≠ j}, a i.1 (z i)) * (B * (D j * ((n j).gcd (t - 1) : ℝ))) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hinner z) ?_
        exact Finset.prod_nonneg fun i _ => ((ha i.1).2 (z i)).1
    _ = B * (D j * ((n j).gcd (t - 1) : ℝ)) := by
        rw [← Finset.sum_mul, hsum_z, one_mul]

end RoughWeightedMonomial

theorem Conjectures.Goldbach.RoughWeightedMonomialAveragesOfTwoVariableKernels : (by
  classical
  exact
    ∀ (t : ℕ) [Fact t.Prime] (d : ℕ) (U : Finset (Fin d))
      (a : Fin d → (ZMod t)ˣ → ℝ) (D : Fin d → ℝ)
      (K : (ZMod t)ˣ → (ZMod t)ˣ → ℂ) (B : ℝ)
      (F : Finset ℕ) (w : ℕ → ℝ) (n : ℕ → Fin d → ℕ)
      (j : ℕ → Fin d) (r s : ℕ → (ZMod t)ˣ),
    0 ≤ B → (∀ i, (∑ x, a i x) = 1 ∧ ∀ x, 0 ≤ a i x ∧ a i x ≤ D i) →
    (∀ u, (∑ v, ‖K u v‖^2) ≤ B) → (∀ v, (∑ u, ‖K u v‖^2) ≤ B) →
    (∀ l ∈ F, 0 ≤ w l ∧ 0 < n l (j l)) →
    (∑ x : Fin d → (ZMod t)ˣ, (∏ i, a i (x i)) *
      (∑ l ∈ F, w l * ‖K (r l * ∏ i ∈ U, x i ^ n l i)
          (s l * ∏ i ∈ Uᶜ, x i ^ n l i)‖)^2) ≤
    B * (∑ l ∈ F, w l * Real.sqrt (D (j l) * ((n l (j l)).gcd (t-1) : ℝ)))^2) := by
  classical
  intro t _ d U a D K B F w n j r s hB ha hKrow hKcol hw
  let μ : (Fin d → (ZMod t)ˣ) → ℝ := fun x => ∏ i, a i (x i)
  have hμ : ∀ x, 0 ≤ μ x := fun x => Finset.prod_nonneg fun i _ => ((ha i).2 (x i)).1
  let g : ℕ → (Fin d → (ZMod t)ˣ) → ℝ := fun l x =>
    ‖K (r l * ∏ i ∈ U, x i ^ n l i) (s l * ∏ i ∈ Uᶜ, x i ^ n l i)‖
  have hg : ∀ l x, 0 ≤ g l x := fun _ _ => norm_nonneg _
  let M : ℕ → ℝ := fun l => Real.sqrt (D (j l) * ((n l (j l)).gcd (t - 1) : ℝ))
  have hM : ∀ l, 0 ≤ M l := fun _ => Real.sqrt_nonneg _
  have hD_nonneg : ∀ i, 0 ≤ D i := fun i => ((ha i).2 1).1.trans ((ha i).2 1).2
  have hcross : ∀ l₁ ∈ F, ∀ l₂ ∈ F,
      ∑ x : Fin d → (ZMod t)ˣ, μ x * g l₁ x * g l₂ x ≤ B * M l₁ * M l₂ := by
    intro l₁ hl₁ l₂ hl₂
    have h1 := RoughWeightedMonomial.single_term_bound t d U a D K B (n l₁) (j l₁) (r l₁) (s l₁)
      hB ha hKrow hKcol (hw l₁ hl₁).2
    have h2 := RoughWeightedMonomial.single_term_bound t d U a D K B (n l₂) (j l₂) (r l₂) (s l₂)
      hB ha hKrow hKcol (hw l₂ hl₂).2
    have hcs :
        (∑ x : Fin d → (ZMod t)ˣ, μ x * g l₁ x * g l₂ x) ^ 2 ≤
          (∑ x : Fin d → (ZMod t)ˣ, μ x * g l₁ x ^ 2) *
          (∑ x : Fin d → (ZMod t)ˣ, μ x * g l₂ x ^ 2) := by
      have hrew :
          ∑ x : Fin d → (ZMod t)ˣ, μ x * g l₁ x * g l₂ x =
            ∑ x : Fin d → (ZMod t)ˣ, (Real.sqrt (μ x) * g l₁ x) * (Real.sqrt (μ x) * g l₂ x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        calc
          μ x * g l₁ x * g l₂ x
            = (Real.sqrt (μ x) * Real.sqrt (μ x)) * g l₁ x * g l₂ x := by
                rw [Real.mul_self_sqrt (hμ x)]
          _ = (Real.sqrt (μ x) * g l₁ x) * (Real.sqrt (μ x) * g l₂ x) := by ring
      rw [hrew]
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x => Real.sqrt (μ x) * g l₁ x)
        (fun x => Real.sqrt (μ x) * g l₂ x)).trans_eq ?_
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt (hμ x)]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt (hμ x)]
    have hsq_le :
        (∑ x : Fin d → (ZMod t)ˣ, μ x * g l₁ x * g l₂ x) ^ 2 ≤ (B * M l₁ * M l₂) ^ 2 := by
      have hrhs :
          (B * (D (j l₁) * ((n l₁ (j l₁)).gcd (t - 1) : ℝ))) *
            (B * (D (j l₂) * ((n l₂ (j l₂)).gcd (t - 1) : ℝ))) = (B * M l₁ * M l₂) ^ 2 := by
        dsimp only [M]
        rw [mul_pow, mul_pow,
          Real.sq_sqrt (mul_nonneg (hD_nonneg (j l₁)) (Nat.cast_nonneg _)),
          Real.sq_sqrt (mul_nonneg (hD_nonneg (j l₂)) (Nat.cast_nonneg _))]
        ring
      rw [← hrhs]
      exact hcs.trans (mul_le_mul h1 h2
        (Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
        (mul_nonneg hB (mul_nonneg (hD_nonneg (j l₁)) (Nat.cast_nonneg _))))
    have hlhs0 : 0 ≤ ∑ x : Fin d → (ZMod t)ˣ, μ x * g l₁ x * g l₂ x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hμ x) (hg l₁ x)) (hg l₂ x)
    have hrhs0 : 0 ≤ B * M l₁ * M l₂ := mul_nonneg (mul_nonneg hB (hM l₁)) (hM l₂)
    by_contra hlt
    have hgt := lt_of_not_ge hlt
    nlinarith [hsq_le, hlhs0, hrhs0, hgt]
  calc
    (∑ x : Fin d → (ZMod t)ˣ, μ x * (∑ l ∈ F, w l * g l x) ^ 2)
      = ∑ x : Fin d → (ZMod t)ˣ, ∑ l₁ ∈ F, ∑ l₂ ∈ F, w l₁ * w l₂ * (μ x * g l₁ x * g l₂ x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l₂ _ => by ring
    _ = ∑ l₁ ∈ F, ∑ l₂ ∈ F, w l₁ * w l₂ * ∑ x : Fin d → (ZMod t)ˣ, μ x * g l₁ x * g l₂ x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₂ _ => ?_
          rw [Finset.mul_sum]
    _ ≤ ∑ l₁ ∈ F, ∑ l₂ ∈ F, w l₁ * w l₂ * (B * M l₁ * M l₂) := by
          refine Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun l₂ hl₂ => ?_
          exact mul_le_mul_of_nonneg_left (hcross l₁ hl₁ l₂ hl₂)
            (mul_nonneg (hw l₁ hl₁).1 (hw l₂ hl₂).1)
    _ = B * (∑ l ∈ F, w l * M l) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l₂ _ => by ring
