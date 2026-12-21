import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure03
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure04
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final09
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.AnalyticCore
import Mathlib.Tactic

/-
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
Released under the MIT License (builds on the Proposition 2.6 reflection,
Kloosterman, and Heath-Brown engine adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.AsymmetricRough
open OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open Conjectures.Goldbach.DswProp26Analytic

set_option maxHeartbeats 4000000 in
section

namespace Conjectures.Goldbach.DswProp26SignedMain

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ## Section 1: Multi-Factor Dirichlet Convolution Expansion and Divisor-Power Bound -/

/-- Monic product of a finite tuple of monic polynomials of degrees `d i` summing to `n`. -/
def monicTupleProd {m n : ℕ} {d : Fin m → ℕ} (hd : (∑ i : Fin m, d i) = n)
    (x : (i : Fin m) → M F (d i)) : M F n :=
  ⟨∏ i : Fin m, (x i).val,
    monic_prod_of_monic _ _ fun i _ => (x i).2.1,
    by rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (x i).2.1]
       simpa only [fun i => (x i).2.2] using hd⟩

/-- Expand `∑ f : M F n, dirPow g m f.val * W f.val` into a sum over degree tuples `d : Fin m → Fin (n + 1)`
summing to `n` and factor tuples `x : (i : Fin m) → M F (d i).val`. -/
theorem sum_M_dirPow_mul (g : F[X] → ℂ) :
    ∀ (m n : ℕ) (W : F[X] → ℂ),
      (∑ f : M F n, dirPow g m f.val * W f.val) =
        ∑ d ∈ (Finset.univ : Finset (Fin m → Fin (n + 1))).filter (fun d => (∑ i : Fin m, (d i).val) = n),
          ∑ x : (i : Fin m) → M F (d i).val,
            (∏ i : Fin m, g (x i).val) * W (∏ i : Fin m, (x i).val)
  | 0, n, W => by
    cases n with
    | zero =>
      have h1 : (Finset.univ : Finset (M F 0)) = {⟨1, monic_one, natDegree_one⟩} := by
        ext f; simp only [mem_univ, mem_singleton, true_iff]
        exact Subtype.ext (Polynomial.eq_one_of_monic_natDegree_zero f.2.1 f.2.2)
      have h2 : ((Finset.univ : Finset (Fin 0 → Fin 1)).filter (fun d => (∑ i : Fin 0, (d i).val) = 0)) =
          {Fin.elim0} := by
        ext d; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · intro _; simp
      rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]
      have h3 : (Finset.univ : Finset ((i : Fin 0) → M F ((Fin.elim0 i : Fin 1)).val)) =
          {fun i => Fin.elim0 i} := by
        ext x; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact Fin.elim0 i
      rw [h3, Finset.sum_singleton]
      simp [dirPow, dirDelta]
    | succ k =>
      have hL : (∑ f : M F (k + 1), dirPow g 0 f.val * W f.val) = 0 := by
        refine Finset.sum_eq_zero fun f _ => ?_
        have hne : f.val ≠ 1 := fun h1 => by
          have := f.2.2; rw [h1, natDegree_one] at this; omega
        simp [dirPow, dirDelta, hne]
      have hR : ((Finset.univ : Finset (Fin 0 → Fin (k + 2))).filter
          (fun d => (∑ i : Fin 0, (d i).val) = k + 1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro d _; simp
      rw [hL, hR, Finset.sum_empty]
  | m + 1, n, W => by
    change (∑ f : M F n, dirConv (dirPow g m) g f.val * W f.val) = _
    rw [sum_M_dirConv_mul n (dirPow g m) g W]
    -- Apply IH to the inner sum over `A : M F a` for each `a ∈ range (n + 1)` and `B : M F (n - a)`.
    have hstep :
        (∑ a ∈ range (n + 1), ∑ A : M F a, ∑ B : M F (n - a),
            dirPow g m A.val * g B.val * W (A.val * B.val)) =
          ∑ a ∈ range (n + 1),
            ∑ d0 ∈ (Finset.univ : Finset (Fin m → Fin (a + 1))).filter (fun d => (∑ i : Fin m, (d i).val) = a),
              ∑ x0 : (i : Fin m) → M F (d0 i).val, ∑ B : M F (n - a),
                ((∏ i : Fin m, g (x0 i).val) * g B.val) * W ((∏ i : Fin m, (x0 i).val) * B.val) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      have hB : ∀ B : M F (n - a),
          (∑ A : M F a, dirPow g m A.val * g B.val * W (A.val * B.val)) =
            ∑ d0 ∈ (Finset.univ : Finset (Fin m → Fin (a + 1))).filter (fun d => (∑ i : Fin m, (d i).val) = a),
              ∑ x0 : (i : Fin m) → M F (d0 i).val,
                ((∏ i : Fin m, g (x0 i).val) * g B.val) * W ((∏ i : Fin m, (x0 i).val) * B.val) := fun B => by
        have hrw : (∑ A : M F a, dirPow g m A.val * g B.val * W (A.val * B.val)) =
            ∑ A : M F a, dirPow g m A.val * (g B.val * W (A.val * B.val)) :=
          Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
        rw [hrw, sum_M_dirPow_mul g m a (fun X => g B.val * W (X * B.val))]
        refine Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun x0 _ => by ring
      rw [Finset.sum_congr rfl fun B _ => hB B, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d0 _ => Finset.sum_comm
    rw [hstep]
    trans (∑ p ∈ (range (n + 1)).sigma (fun a => (Finset.univ : Finset (Fin m → Fin (a + 1))).filter (fun d => (∑ i : Fin m, (d i).val) = a)),
        ∑ x0 : (i : Fin m) → M F (p.2 i).val, ∑ B : M F (n - p.1),
          ((∏ i : Fin m, g (x0 i).val) * g B.val) * W ((∏ i : Fin m, (x0 i).val) * B.val))
    · rw [Finset.sum_sigma]
    -- Biject `Σ a ∈ range (n + 1), {d0 : Fin m → Fin (a + 1) | ∑ d0 = a}` with `{d : Fin (m + 1) → Fin (n + 1) | ∑ d = n}`
    -- via `d = Fin.snoc (fun i => ⟨(d0 i).val, ...⟩) ⟨n - a, ...⟩`.
    refine Finset.sum_bij
      (fun p hp =>
        have ha : p.1 < n + 1 := mem_range.mp (mem_sigma.mp hp).1
        Fin.snoc (fun i : Fin m => (⟨(p.2 i).val, Nat.lt_of_lt_of_le (p.2 i).isLt (by omega)⟩ : Fin (n + 1)))
          (⟨n - p.1, by omega⟩ : Fin (n + 1)))
      ?_ ?_ ?_ ?_
    · intro ⟨a, d0⟩ hp
      have ha : a < n + 1 := mem_range.mp (mem_sigma.mp hp).1
      have hd0 : (∑ i : Fin m, (d0 i).val) = a := (mem_filter.mp (mem_sigma.mp hp).2).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hd0]; omega
    · intro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
      have ha₁ : a₁ < n + 1 := mem_range.mp (mem_sigma.mp h₁).1
      have ha₂ : a₂ < n + 1 := mem_range.mp (mem_sigma.mp h₂).1
      have hlast : n - a₁ = n - a₂ := by
        have := congrArg (fun f : Fin (m + 1) → Fin (n + 1) => (f (Fin.last m)).val) heq
        simpa only [Fin.snoc_last] using this
      have ha_eq : a₁ = a₂ := by omega
      subst ha_eq
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i
      have hval : (d₁ i).val = (d₂ i).val := by
        have := congrArg (fun f : Fin (m + 1) → Fin (n + 1) => (f i.castSucc).val) heq
        simpa only [Fin.snoc_castSucc] using this
      exact Fin.ext hval
    · intro d hd
      have hsum : (∑ i : Fin (m + 1), (d i).val) = n := (mem_filter.mp hd).2
      rw [Fin.sum_univ_castSucc] at hsum
      let a := ∑ i : Fin m, (d i.castSucc).val
      have ha : a ≤ n := by dsimp only [a]; omega
      have hdi : ∀ i : Fin m, (d i.castSucc).val < a + 1 := fun i => by
        have hle : (d i.castSucc).val ≤ a :=
          Finset.single_le_sum (f := fun j : Fin m => (d j.castSucc).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
        omega
      let d0 : Fin m → Fin (a + 1) := fun i => ⟨(d i.castSucc).val, hdi i⟩
      refine ⟨⟨a, d0⟩, mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, ?_⟩
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]; apply Fin.ext; dsimp only [a]; omega
      · intro i; simp only [Fin.snoc_castSucc]; apply Fin.ext; rfl
    · intro ⟨a, d0⟩ hp
      have ha : a < n + 1 := mem_range.mp (mem_sigma.mp hp).1
      rw [← Finset.sum_product']
      -- Biject `((i : Fin m) → M F (d0 i).val) × M F (n - a)` with `(i : Fin (m + 1)) → M F (snoc ... i).val`
      let d' : Fin (m + 1) → Fin (n + 1) :=
        Fin.snoc (fun i : Fin m => (⟨(d0 i).val, Nat.lt_of_lt_of_le (d0 i).isLt (by omega)⟩ : Fin (n + 1)))
          (⟨n - a, by omega⟩ : Fin (n + 1))
      refine Finset.sum_bij
        (fun xb _ => Fin.snoc (α := fun i : Fin (m + 1) => M F (d' i).val)
          (fun i : Fin m => (⟨(xb.1 i).val, by
            simpa only [d', Fin.snoc_castSucc] using (xb.1 i).2⟩ : M F (d' i.castSucc).val))
          (⟨xb.2.val, by simpa only [d', Fin.snoc_last] using xb.2.2⟩ : M F (d' (Fin.last m)).val))
        (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro ⟨x₁, B₁⟩ _ ⟨x₂, B₂⟩ _ heq
        have hB : B₁ = B₂ := Subtype.ext (by
          have := congrArg (fun f : (i : Fin (m + 1)) → M F (d' i).val => (f (Fin.last m)).val) heq
          simpa only [Fin.snoc_last] using this)
        have hx : x₁ = x₂ := by
          funext i
          exact Subtype.ext (by
            have := congrArg (fun f : (j : Fin (m + 1)) → M F (d' j).val => (f i.castSucc).val) heq
            simpa only [Fin.snoc_castSucc] using this)
        exact Prod.ext hx hB
      · intro y _
        let x0 : (i : Fin m) → M F (d0 i).val := fun i =>
          ⟨(y i.castSucc).val, by simpa only [d', Fin.snoc_castSucc] using (y i.castSucc).2⟩
        let B : M F (n - a) := ⟨(y (Fin.last m)).val, by simpa only [d', Fin.snoc_last] using (y (Fin.last m)).2⟩
        refine ⟨(x0, B), mem_univ _, ?_⟩
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last]; exact Subtype.ext rfl
        · intro i; simp only [Fin.snoc_castSucc]; exact Subtype.ext rfl
      · intro ⟨x0, B⟩ _
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Number of factorizations of a monic polynomial `A : M F a` into a tuple `x : (i : Fin k) → M F (d i)`
is at most `(monicDivisors A.val).card ^ k`. -/
theorem card_monic_factorizations_le {k a : ℕ} (d : Fin k → ℕ) (A : M F a) :
    ((Finset.univ : Finset ((i : Fin k) → M F (d i))).filter
        (fun x => (∏ i : Fin k, (x i).val) = A.val)).card ≤
      (monicDivisors A.val).card ^ k := by
  let S := (Finset.univ : Finset ((i : Fin k) → M F (d i))).filter (fun x => (∏ i : Fin k, (x i).val) = A.val)
  let T : Finset (Fin k → F[X]) := Fintype.piFinset (fun _ : Fin k => monicDivisors A.val)
  have hmaps : Set.MapsTo (fun (x : (i : Fin k) → M F (d i)) => fun i => (x i).val)
      (S : Set ((i : Fin k) → M F (d i))) (T : Set (Fin k → F[X])) := by
    intro x hx
    have hprod : (∏ i : Fin k, (x i).val) = A.val := (mem_filter.mp hx).2
    refine Fintype.mem_piFinset.mpr fun i => (mem_monicDivisors_iff A.2.1.ne_zero).mpr ⟨(x i).2.1, ?_⟩
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (mem_univ i)
  have hinj : Set.InjOn (fun (x : (i : Fin k) → M F (d i)) => fun i => (x i).val)
      (S : Set ((i : Fin k) → M F (d i))) := fun x₁ _ x₂ _ heq => by
    funext i; exact Subtype.ext (congrFun heq i)
  calc
    S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (monicDivisors A.val).card ^ k := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: Fixed-Degree Tuple Type-I and Type-II Bounds -/

/-- Type-I bound for a single degree tuple `d : Fin m → ℕ` summing to `c''` where some constant-weight
coordinate `i₀` has degree `k := d i₀ > c'' - L`. -/
theorem tuple_typeI_bound {R' H c'' m : ℕ}
    (hH : 0 < H) (hHR : H ≤ R')
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ} {T₁ h : F[X]}
    (hQsq : ∀ Q ∈ Q_set, Squarefree Q.val)
    (hQT : ∀ Q ∈ Q_set, IsCoprime T₁ Q.val)
    (hQh : ∀ Q ∈ Q_set, IsCoprime h Q.val)
    (hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1)
    (d : Fin m → ℕ) (hd : (∑ i : Fin m, d i) = c'')
    (wt : (i : Fin m) → F[X] → ℂ) (hwt : ∀ i f, ‖wt i f‖ ≤ 1)
    (i₀ : Fin m) (hwt_i₀ : ∀ f : M F (d i₀), wt i₀ f.val = 1)
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    ‖∑ Q ∈ Q_set, μ_wt Q *
        ∑ x : (i : Fin m) → M F (d i),
          (∏ i : Fin m, wt i (x i).val) *
            ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * (∏ i : Fin m, (x i).val) - h then (1 : ℂ) else 0) -
              ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime (∏ i : Fin m, (x i).val) Q.val then 1 else 0))‖ ≤
      Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) *
        (Fintype.card F : ℝ) ^ (R' + (c'' - d i₀)) *
          (if d i₀ < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R')
           else (Fintype.card F : ℝ) ^ (d i₀ - R')) := by
  let k := d i₀
  let Others := Finset.univ.erase i₀
  let OthType := (j : {j : Fin m // j ≠ i₀}) → M F (d j.1)
  have hother_sum : (∑ i ∈ Others, d i) = c'' - k := by
    have := Finset.add_sum_erase Finset.univ d (mem_univ i₀)
    dsimp only [Others, k]; omega
  have hOth_card : (Fintype.card OthType : ℝ) = (Fintype.card F : ℝ) ^ (c'' - k) := by
    have hnat : Fintype.card OthType = (Fintype.card F) ^ (c'' - k) := by
      rw [Fintype.card_pi]
      have h1 : (∏ j : {j : Fin m // j ≠ i₀}, Fintype.card (M F (d j.1))) =
          ∏ j ∈ Others, (Fintype.card F) ^ (d j) := by
        refine Finset.prod_bij (fun j _ => j.1)
          (fun j _ => mem_erase.mpr ⟨j.2, mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (mem_erase.mp hj).1⟩, mem_univ _, rfl⟩)
          fun j _ => by rw [card_M]
      rw [h1, Finset.prod_pow_eq_pow_sum, hother_sum]
    exact_mod_cast hnat
  -- For each `Q ∈ Q_set`, split `x` into `(x_oth : OthType, B : M F k)`.
  have hQ_bound : ∀ Q ∈ Q_set,
      ‖∑ x : (i : Fin m) → M F (d i),
          (∏ i : Fin m, wt i (x i).val) *
            ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * (∏ i : Fin m, (x i).val) - h then (1 : ℂ) else 0) -
              ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime (∏ i : Fin m, (x i).val) Q.val then 1 else 0))‖ ≤
        Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) * (Fintype.card F : ℝ) ^ (c'' - k) *
          (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R')) := by
    intro Q hQ
    -- Biject `((i : Fin m) → M F (d i))` with `OthType × M F k`.
    let splitEquiv : ((i : Fin m) → M F (d i)) ≃ OthType × M F k :=
      { toFun := fun x => (fun j => x j.1, x i₀)
        invFun := fun p i => if h : i = i₀ then h ▸ p.2 else p.1 ⟨i, h⟩
        left_inv := fun x => by
          funext i
          by_cases h : i = i₀
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨xo, B⟩ => by
          refine Prod.ext ?_ (by simp)
          funext ⟨j, hj⟩; simp [hj] }
    have hsplit :
        (∑ x : (i : Fin m) → M F (d i),
            (∏ i : Fin m, wt i (x i).val) *
              ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * (∏ i : Fin m, (x i).val) - h then (1 : ℂ) else 0) -
                ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime (∏ i : Fin m, (x i).val) Q.val then 1 else 0))) =
          ∑ xo : OthType,
            (∏ j : {j : Fin m // j ≠ i₀}, wt j.1 (xo j).val) *
              ∑ B : M F k,
                ((∑ J' : M F (R' - H),
                    if Q.val ∣ T₁ * J'.val * ((∏ j : {j : Fin m // j ≠ i₀}, (xo j).val) * B.val) - h then (1 : ℂ) else 0) -
                  ((Fintype.card F : ℂ) ^ H)⁻¹ *
                    (if IsCoprime ((∏ j : {j : Fin m // j ≠ i₀}, (xo j).val) * B.val) Q.val then 1 else 0)) := by
      rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xo _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hprod_wt : (∏ i : Fin m, wt i ((splitEquiv.symm (xo, B)) i).val) =
          ∏ j : {j : Fin m // j ≠ i₀}, wt j.1 (xo j).val := by
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i₀)]
        have hi0 : wt i₀ ((splitEquiv.symm (xo, B)) i₀).val = 1 := by
          simpa [splitEquiv] using hwt_i₀ B
        rw [hi0, one_mul]
        refine Finset.prod_bij (fun j hj => (⟨j, (mem_erase.mp hj).1⟩ : {j : Fin m // j ≠ i₀}))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, mem_erase.mpr ⟨j.2, mem_univ _⟩, Subtype.ext rfl⟩)
          fun j hj => by simp [splitEquiv, (mem_erase.mp hj).1]
      have hprod_val : (∏ i : Fin m, ((splitEquiv.symm (xo, B)) i).val) =
          (∏ j : {j : Fin m // j ≠ i₀}, (xo j).val) * B.val := by
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i₀), mul_comm]
        congr 1
        · refine Finset.prod_bij (fun j hj => (⟨j, (mem_erase.mp hj).1⟩ : {j : Fin m // j ≠ i₀}))
            (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, mem_erase.mpr ⟨j.2, mem_univ _⟩, Subtype.ext rfl⟩)
            fun j hj => by simp [splitEquiv, (mem_erase.mp hj).1]
        · simp [splitEquiv]
      rw [hprod_wt, hprod_val]
    rw [hsplit]
    have htau : ((monicDivisors Q.val).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (R' : ℝ)) := by
      simpa only [Q.2.2] using hdiv Q.val Q.2.1.ne_zero
    have h2om : (2 : ℝ) ^ (factorSet Q.val).card ≤ ((monicDivisors Q.val).card : ℝ) := by
      exact_mod_cast two_pow_card_factorSet_le_card_monicDivisors Q.2.1.ne_zero
    have htau2 : ((monicDivisors Q.val).card : ℝ) ^ 2 ≤ Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) := by
      calc
        ((monicDivisors Q.val).card : ℝ) ^ 2 ≤ (Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (R' : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) htau 2
        _ = Cdiv ^ 2 * ((Fintype.card F : ℝ) ^ (ε₁ * (R' : ℝ)) * (Fintype.card F : ℝ) ^ (ε₁ * (R' : ℝ))) := by ring
        _ = Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr Fintype.card_pos)]
            congr 2; ring
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ xo : OthType, ‖_‖
        ≤ ∑ _xo : OthType, Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) *
            (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R')) := by
          refine Finset.sum_le_sum fun xo _ => ?_
          rw [norm_mul]
          have hwt_le : ‖∏ j : {j : Fin m // j ≠ i₀}, wt j.1 (xo j).val‖ ≤ 1 := by
            rw [norm_prod]
            exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hwt j.1 _)
          let P_oth : F[X] := ∏ j : {j : Fin m // j ≠ i₀}, (xo j).val
          have hinner :
              ‖∑ B : M F k,
                  ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * (P_oth * B.val) - h then (1 : ℂ) else 0) -
                    ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime (P_oth * B.val) Q.val then 1 else 0))‖ ≤
                Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) *
                  (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R')) := by
            by_cases hcop : IsCoprime P_oth Q.val
            · let T_all := T₁ * P_oth
              have hTall : IsCoprime T_all Q.val := (hQT Q hQ).mul_left hcop
              let w : F[X] := h * polyModInv Q.val T_all
              have hwM : IsCoprime w Q.val := by
                refine (hQh Q hQ).mul_left ?_
                obtain ⟨q, hq⟩ := dvd_mul_polyModInv_sub_one hTall
                exact ⟨T_all, -q, by linear_combination hq⟩
              have heq_ap :
                  (∑ B : M F k,
                      ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * (P_oth * B.val) - h then (1 : ℂ) else 0) -
                        ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime (P_oth * B.val) Q.val then 1 else 0))) =
                    apCentered H Q w (fun _ : M F k => (1 : ℂ)) := by
                unfold apCentered
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
                refine congrArg₂ (· - ·) ?_ (congrArg _ ?_)
                · refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun J' _ => ?_
                  have hiff : Q.val ∣ T₁ * J'.val * (P_oth * B.val) - h ↔ Q.val ∣ B.val * J'.val - w := by
                    have hinv := dvd_mul_polyModInv_sub_one hTall
                    constructor
                    · intro hd
                      have h1 : Q.val ∣ T_all * (B.val * J'.val - w) := by
                        have : T_all * (B.val * J'.val - w) =
                            (T₁ * J'.val * (P_oth * B.val) - h) - h * (T_all * polyModInv Q.val T_all - 1) := by
                          dsimp only [T_all, w]; ring
                        rw [this]; exact dvd_sub hd (dvd_mul_of_dvd_right hinv h)
                      exact hTall.symm.dvd_of_dvd_mul_left h1
                    · intro hd
                      have : T₁ * J'.val * (P_oth * B.val) - h =
                          T_all * (B.val * J'.val - w) + h * (T_all * polyModInv Q.val T_all - 1) := by
                        dsimp only [T_all, w]; ring
                      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hd T_all) (dvd_mul_of_dvd_right hinv h)
                  by_cases hd : Q.val ∣ T₁ * J'.val * (P_oth * B.val) - h
                  · rw [if_pos hd, if_pos (hiff.mp hd)]
                  · rw [if_neg hd, if_neg (mt hiff.mpr hd)]
                · refine Finset.sum_congr rfl fun B _ => ?_
                  have hiff : IsCoprime (P_oth * B.val) Q.val ↔ IsCoprime B.val Q.val :=
                    ⟨fun hc => hc.of_mul_left_right, fun hc => hcop.mul_left hc⟩
                  by_cases hc : IsCoprime (P_oth * B.val) Q.val
                  · rw [if_pos hc, if_pos (hiff.mp hc)]
                  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
              rw [heq_ap]
              have hbd := apCentered_const_bound hH hHR hψ (hQsq Q hQ) hwM (k := k)
              refine hbd.trans ?_
              split_ifs
              · have h1 : (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) ≤
                    ((monicDivisors Q.val).card : ℝ) ^ 2 := by
                  rw [sq]; exact mul_le_mul_of_nonneg_right h2om (Nat.cast_nonneg _)
                exact mul_le_mul_of_nonneg_right (h1.trans htau2) (by positivity)
              · exact mul_le_mul_of_nonneg_right htau2 (by positivity)
            · -- `¬ IsCoprime P_oth Q.val`: every term in the sum over `B` is `0`!
              have hzero : (∑ B : M F k,
                  ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * (P_oth * B.val) - h then (1 : ℂ) else 0) -
                    ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime (P_oth * B.val) Q.val then 1 else 0))) = 0 := by
                refine Finset.sum_eq_zero fun B _ => ?_
                have hnc : ¬ IsCoprime (P_oth * B.val) Q.val := fun hc => hcop hc.of_mul_left_left
                rw [if_neg hnc, mul_zero, sub_zero]
                refine Finset.sum_eq_zero fun J' _ => if_neg fun hdvd => hcop ?_
                obtain ⟨u, v, huv⟩ := hQh Q hQ
                obtain ⟨q, hq⟩ := hdvd
                refine ⟨u * (T₁ * J'.val * B.val), v - u * q, ?_⟩
                linear_combination huv + u * hq
              rw [hzero, norm_zero]
              split_ifs <;> positivity
          calc
            ‖∏ j : {j : Fin m // j ≠ i₀}, wt j.1 (xo j).val‖ * ‖_‖
              ≤ 1 * (Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) *
                  (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R'))) :=
                mul_le_mul hwt_le hinner (norm_nonneg _) (by norm_num)
            _ = _ := one_mul _
      _ = (Fintype.card OthType : ℝ) * (Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) *
            (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R'))) := by
          simp
      _ = Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) * (Fintype.card F : ℝ) ^ (c'' - k) *
            (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R')) := by
          rw [hOth_card]; ring
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ Q ∈ Q_set, ‖μ_wt Q * _‖
      ≤ ∑ _Q ∈ Q_set, Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) * (Fintype.card F : ℝ) ^ (c'' - k) *
          (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R')) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        rw [norm_mul]
        exact (mul_le_mul (hμ Q hQ) (hQ_bound Q hQ) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = (Q_set.card : ℝ) * (Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) * (Fintype.card F : ℝ) ^ (c'' - k) *
          (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R'))) := by simp
    _ ≤ (Fintype.card F : ℝ) ^ R' * (Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) * (Fintype.card F : ℝ) ^ (c'' - k) *
          (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R'))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> positivity)
        have hc : Q_set.card ≤ (Fintype.card F) ^ R' := (Finset.card_le_univ Q_set).trans_eq (card_M F R')
        exact_mod_cast hc
    _ = Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) *
          (Fintype.card F : ℝ) ^ (R' + (c'' - k)) *
            (if k < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R') else (Fintype.card F : ℝ) ^ (k - R')) := by
        rw [pow_add]; ring

/-- Type-II 4th-power bound for a single degree tuple `d : Fin m → ℕ` summing to `c''` split along
a subset `I ⊆ Finset.univ` with `a := ∑ i ∈ I, d i`, `b := c'' - a < R'`, `H ≤ a`, `H ≤ R'`. -/
theorem tuple_typeII_fourth_bound {R' H c'' m : ℕ}
    (hH : 0 < H) (hHR : H ≤ R')
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ} {T₁ h : F[X]}
    (hQT : ∀ Q ∈ Q_set, IsCoprime T₁ Q.val)
    (hQh : ∀ Q ∈ Q_set, IsCoprime h Q.val)
    (hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1)
    (d : Fin m → ℕ) (hd : (∑ i : Fin m, d i) = c'')
    (wt : (i : Fin m) → F[X] → ℂ) (hwt : ∀ i f, ‖wt i f‖ ≤ 1)
    (I : Finset (Fin m)) (hHa : H ≤ ∑ i ∈ I, d i) (hbR : c'' - ∑ i ∈ I, d i < R')
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let a := ∑ i ∈ I, d i
    ∃ α : M F a → ℂ,
      (∀ A : M F a, ‖α A‖ ≤ Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (a : ℝ))) ∧
      ‖∑ Q ∈ Q_set, μ_wt Q *
          ∑ x : (i : Fin m) → M F (d i),
            (∏ i : Fin m, wt i (x i).val) *
              ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * (∏ i : Fin m, (x i).val) - h then (1 : ℂ) else 0) -
                ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime (∏ i : Fin m, (x i).val) Q.val then 1 else 0))‖ ^ 4 ≤
        (Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * ((c'' - a : ℕ) : ℝ))) ^ 4 *
          (Fintype.card F : ℝ) ^ (4 * R' + 3 * c'' + a) *
            reflectionKernelAtZero (R₀ := R') H ψ α := by
  dsimp only
  let a := ∑ i ∈ I, d i
  let b := c'' - a
  have hab : a + b = c'' := by
    have hle : a ≤ c'' := by rw [← hd]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ I)
    omega
  let IType := (j : {j : Fin m // j ∈ I}) → M F (d j.1)
  let CType := (j : {j : Fin m // j ∉ I}) → M F (d j.1)
  let α : M F a → ℂ := fun A =>
    ∑ xI ∈ (Finset.univ : Finset IType).filter (fun xI => (∏ j : {j : Fin m // j ∈ I}, (xI j).val) = A.val),
      ∏ j : {j : Fin m // j ∈ I}, wt j.1 (xI j).val
  let β' : M F b → ℂ := fun B =>
    ∑ xC ∈ (Finset.univ : Finset CType).filter (fun xC => (∏ j : {j : Fin m // j ∉ I}, (xC j).val) = B.val),
      ∏ j : {j : Fin m // j ∉ I}, wt j.1 (xC j).val
  have hα_bd : ∀ A : M F a, ‖α A‖ ≤ Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (a : ℝ)) := by
    intro A
    let eI : Fin I.card ≃ {j : Fin m // j ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    have hcard : ((Finset.univ : Finset IType).filter
        (fun xI => (∏ j : {j : Fin m // j ∈ I}, (xI j).val) = A.val)).card ≤
        (monicDivisors A.val).card ^ I.card := by
      let S := (Finset.univ : Finset IType).filter (fun xI => (∏ j : {j : Fin m // j ∈ I}, (xI j).val) = A.val)
      let T : Finset ({j : Fin m // j ∈ I} → F[X]) := Fintype.piFinset (fun _ => monicDivisors A.val)
      have hmaps : Set.MapsTo (fun (xI : IType) => fun j => (xI j).val) (S : Set IType) (T : Set _) := by
        intro xI hxI
        have hp : (∏ j : {j : Fin m // j ∈ I}, (xI j).val) = A.val := (mem_filter.mp hxI).2
        refine Fintype.mem_piFinset.mpr fun j => (mem_monicDivisors_iff A.2.1.ne_zero).mpr ⟨(xI j).2.1, ?_⟩
        rw [← hp]; exact Finset.dvd_prod_of_mem _ (mem_univ j)
      have hinj : Set.InjOn (fun (xI : IType) => fun j => (xI j).val) (S : Set IType) :=
        fun x₁ _ x₂ _ heq => by funext j; exact Subtype.ext (congrFun heq j)
      calc
        S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = (monicDivisors A.val).card ^ I.card := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hIm : I.card ≤ m := (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
    have htau : ((monicDivisors A.val).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)) := by
      simpa only [A.2.2] using hdiv A.val A.2.1.ne_zero
    have htau_ge1 : (1 : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hCdiv (Real.one_le_rpow (by exact_mod_cast Fintype.card_pos (α := F)) (by positivity))
    refine (norm_sum_le _ _).trans ?_
    let S_A := (Finset.univ : Finset IType).filter (fun xI => (∏ j : {j : Fin m // j ∈ I}, (xI j).val) = A.val)
    calc
      ∑ xI ∈ S_A, ‖∏ j : {j : Fin m // j ∈ I}, wt j.1 (xI j).val‖
        ≤ ∑ _xI ∈ S_A, (1 : ℝ) := Finset.sum_le_sum fun xI _ => by
            rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hwt j.1 _)
      _ = (S_A.card : ℝ) := by simp
      _ ≤ ((monicDivisors A.val).card : ℝ) ^ I.card := by exact_mod_cast hcard
      _ ≤ (Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ))) ^ I.card := pow_le_pow_left₀ (Nat.cast_nonneg _) htau _
      _ ≤ (Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ))) ^ m := pow_le_pow_right₀ htau_ge1 hIm
      _ = Cdiv ^ m * ((Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ))) ^ m := mul_pow _ _ m
      _ = Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (a : ℝ)) := by
          rw [← Real.rpow_natCast ((Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ))) m,
            ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; ring
  have hβ'_bd : ∀ B : M F b, ‖β' B‖ ≤ Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (b : ℝ)) := by
    intro B
    have hcard : ((Finset.univ : Finset CType).filter
        (fun xC => (∏ j : {j : Fin m // j ∉ I}, (xC j).val) = B.val)).card ≤
        (monicDivisors B.val).card ^ (Finset.univ \ I).card := by
      let S := (Finset.univ : Finset CType).filter (fun xC => (∏ j : {j : Fin m // j ∉ I}, (xC j).val) = B.val)
      let T : Finset ({j : Fin m // j ∉ I} → F[X]) := Fintype.piFinset (fun _ => monicDivisors B.val)
      have hmaps : Set.MapsTo (fun (xC : CType) => fun j => (xC j).val) (S : Set CType) (T : Set _) := by
        intro xC hxC
        have hp : (∏ j : {j : Fin m // j ∉ I}, (xC j).val) = B.val := (mem_filter.mp hxC).2
        refine Fintype.mem_piFinset.mpr fun j => (mem_monicDivisors_iff B.2.1.ne_zero).mpr ⟨(xC j).2.1, ?_⟩
        rw [← hp]; exact Finset.dvd_prod_of_mem _ (mem_univ j)
      have hinj : Set.InjOn (fun (xC : CType) => fun j => (xC j).val) (S : Set CType) :=
        fun x₁ _ x₂ _ heq => by funext j; exact Subtype.ext (congrFun heq j)
      have hcard_eq : Fintype.card {j : Fin m // j ∉ I} = (Finset.univ \ I).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun j => ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, j.2⟩⟩
            invFun := fun j => ⟨j.1, (mem_sdiff.mp j.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      calc
        S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = (monicDivisors B.val).card ^ (Finset.univ \ I).card := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_eq]
    have hCm : (Finset.univ \ I).card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have htau : ((monicDivisors B.val).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (b : ℝ)) := by
      simpa only [B.2.2] using hdiv B.val B.2.1.ne_zero
    have htau_ge1 : (1 : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (b : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hCdiv (Real.one_le_rpow (by exact_mod_cast Fintype.card_pos (α := F)) (by positivity))
    refine (norm_sum_le _ _).trans ?_
    let S_B := (Finset.univ : Finset CType).filter (fun xC => (∏ j : {j : Fin m // j ∉ I}, (xC j).val) = B.val)
    calc
      ∑ xC ∈ S_B, ‖∏ j : {j : Fin m // j ∉ I}, wt j.1 (xC j).val‖
        ≤ ∑ _xC ∈ S_B, (1 : ℝ) := Finset.sum_le_sum fun xC _ => by
            rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hwt j.1 _)
      _ = (S_B.card : ℝ) := by simp
      _ ≤ ((monicDivisors B.val).card : ℝ) ^ (Finset.univ \ I).card := by exact_mod_cast hcard
      _ ≤ (Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (b : ℝ))) ^ (Finset.univ \ I).card :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) htau _
      _ ≤ (Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (b : ℝ))) ^ m := pow_le_pow_right₀ htau_ge1 hCm
      _ = Cdiv ^ m * ((Fintype.card F : ℝ) ^ (ε₁ * (b : ℝ))) ^ m := mul_pow _ _ m
      _ = Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (b : ℝ)) := by
          rw [← Real.rpow_natCast ((Fintype.card F : ℝ) ^ (ε₁ * (b : ℝ))) m,
            ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; ring
  refine ⟨α, hα_bd, ?_⟩
  -- Rewrite the sum over `(Q, x)` as a sum over `Q ∈ Q_set, B ∈ M F b (coprime to Q)` of `μ_wt Q * β' B * apCentered H Q (w(Q, B)) α`.
  let wMap (Q : M F R') (B : M F b) : V F R' :=
    ⟨(h * polyModInv Q.val (T₁ * B.val)) %ₘ Q.val, by
      rw [Polynomial.mem_degreeLT]
      have hlt := Polynomial.degree_modByMonic_lt (h * polyModInv Q.val (T₁ * B.val)) Q.2.1
      rwa [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2] at hlt⟩
  let Dom : Finset (M F R' × M F b) :=
    (Q_set ×ˢ (Finset.univ : Finset (M F b))).filter (fun p => IsCoprime p.2.val p.1.val)
  let S : Finset (M F R' × V F R') := Dom.image (fun p => (p.1, wMap p.1 p.2))
  have hinj_w : Set.InjOn (fun p : M F R' × M F b => (p.1, wMap p.1 p.2)) (Dom : Set (M F R' × M F b)) := by
    intro ⟨Q₁, B₁⟩ h₁ ⟨Q₂, B₂⟩ h₂ heq
    have hQeq : Q₁ = Q₂ := congrArg Prod.fst heq
    subst hQeq
    have hQ1 : Q₁ ∈ Q_set := (mem_product.mp (mem_filter.mp h₁).1).1
    have hB1 : IsCoprime B₁.val Q₁.val := (mem_filter.mp h₁).2
    have hB2 : IsCoprime B₂.val Q₁.val := (mem_filter.mp h₂).2
    have hTB1 : IsCoprime (T₁ * B₁.val) Q₁.val := (hQT Q₁ hQ1).mul_left hB1
    have hTB2 : IsCoprime (T₁ * B₂.val) Q₁.val := (hQT Q₁ hQ1).mul_left hB2
    have hweq : (h * polyModInv Q₁.val (T₁ * B₁.val)) %ₘ Q₁.val =
        (h * polyModInv Q₁.val (T₁ * B₂.val)) %ₘ Q₁.val := congrArg (fun p => p.2.val) heq
    have hmod : Q₁.val ∣ h * (polyModInv Q₁.val (T₁ * B₁.val) - polyModInv Q₁.val (T₁ * B₂.val)) := by
      have e1 := Polynomial.modByMonic_add_div (h * polyModInv Q₁.val (T₁ * B₁.val)) Q₁.val
      have e2 := Polynomial.modByMonic_add_div (h * polyModInv Q₁.val (T₁ * B₂.val)) Q₁.val
      refine ⟨(h * polyModInv Q₁.val (T₁ * B₁.val)) /ₘ Q₁.val - (h * polyModInv Q₁.val (T₁ * B₂.val)) /ₘ Q₁.val, ?_⟩
      linear_combination -e1 + e2 + hweq
    have hinv_diff : Q₁.val ∣ polyModInv Q₁.val (T₁ * B₁.val) - polyModInv Q₁.val (T₁ * B₂.val) :=
      (hQh Q₁ hQ1).symm.dvd_of_dvd_mul_left hmod
    have hTB_diff : Q₁.val ∣ T₁ * (B₁.val - B₂.val) := by
      have i1 := dvd_mul_polyModInv_sub_one hTB1
      have i2 := dvd_mul_polyModInv_sub_one hTB2
      have h3 : T₁ * (B₁.val - B₂.val) =
          (T₁ * B₂.val) * ((T₁ * B₁.val) * polyModInv Q₁.val (T₁ * B₁.val) - 1) -
          (T₁ * B₁.val) * ((T₁ * B₂.val) * polyModInv Q₁.val (T₁ * B₂.val) - 1) -
          ((T₁ * B₁.val) * (T₁ * B₂.val)) * (polyModInv Q₁.val (T₁ * B₁.val) - polyModInv Q₁.val (T₁ * B₂.val)) := by ring
      rw [h3]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right i1 _) (dvd_mul_of_dvd_right i2 _))
        (dvd_mul_of_dvd_right hinv_diff _)
    have hB_diff : Q₁.val ∣ B₁.val - B₂.val := (hQT Q₁ hQ1).symm.dvd_of_dvd_mul_left hTB_diff
    have hdeg_lt : (B₁.val - B₂.val).degree < Q₁.val.degree := by
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [Polynomial.degree_eq_natDegree B₁.2.1.ne_zero, B₁.2.2,
          Polynomial.degree_eq_natDegree Q₁.2.1.ne_zero, Q₁.2.2]; exact_mod_cast hbR
      · rw [Polynomial.degree_eq_natDegree B₂.2.1.ne_zero, B₂.2.2,
          Polynomial.degree_eq_natDegree Q₁.2.1.ne_zero, Q₁.2.2]; exact_mod_cast hbR
    have hz : B₁.val - B₂.val = 0 := by
      by_contra hne; exact not_lt_of_ge (Polynomial.degree_le_of_dvd hB_diff hne) hdeg_lt
    exact Prod.ext rfl (Subtype.ext (sub_eq_zero.mp hz))
  have hS_cop : ∀ p ∈ S, IsCoprime p.2.val p.1.val := by
    intro p hp
    obtain ⟨⟨Q, B⟩, hQB, rfl⟩ := mem_image.mp hp
    have hQ : Q ∈ Q_set := (mem_product.mp (mem_filter.mp hQB).1).1
    have hTB : IsCoprime (T₁ * B.val) Q.val := (hQT Q hQ).mul_left (mem_filter.mp hQB).2
    have hhw : IsCoprime (h * polyModInv Q.val (T₁ * B.val)) Q.val := by
      refine (hQh Q hQ).mul_left ?_
      obtain ⟨q, hq⟩ := dvd_mul_polyModInv_sub_one hTB
      exact ⟨T₁ * B.val, -q, by linear_combination hq⟩
    have hdiv := Polynomial.modByMonic_add_div (h * polyModInv Q.val (T₁ * B.val)) Q.val
    obtain ⟨s, t, hst⟩ := hhw
    exact ⟨s, t + s * ((h * polyModInv Q.val (T₁ * B.val)) /ₘ Q.val), by linear_combination hst + s * hdiv⟩
  let β (Q : M F R') (w : V F R') : ℂ :=
    ∑ B ∈ (Finset.univ : Finset (M F b)).filter (fun B => Q ∈ Q_set ∧ IsCoprime B.val Q.val ∧ wMap Q B = w),
      μ_wt Q * β' B
  have hβ_eval : ∀ p ∈ Dom, β p.1 (wMap p.1 p.2) = μ_wt p.1 * β' p.2 := fun ⟨Q, B⟩ hQB => by
    have hQ : Q ∈ Q_set := (mem_product.mp (mem_filter.mp hQB).1).1
    have hBQ : IsCoprime B.val Q.val := (mem_filter.mp hQB).2
    dsimp only [β]
    rw [Finset.sum_eq_single B]
    · intro B' hB' hne
      obtain ⟨_, _, hB'Q, hwEq⟩ := mem_filter.mp hB'
      have hB'mem : (Q, B') ∈ Dom := mem_filter.mpr ⟨mem_product.mpr ⟨hQ, mem_univ _⟩, hB'Q⟩
      have hEq := hinj_w hB'mem hQB (Prod.ext rfl hwEq)
      exact absurd (congrArg Prod.snd hEq) hne
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_univ _, hQ, hBQ, rfl⟩) hnot
  have hβ_bd : ∀ p ∈ S, ‖β p.1 p.2‖ ≤ Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (b : ℝ)) := by
    intro p hp
    obtain ⟨⟨Q, B⟩, hQB, rfl⟩ := mem_image.mp hp
    rw [hβ_eval (Q, B) hQB, norm_mul]
    have hQ : Q ∈ Q_set := (mem_product.mp (mem_filter.mp hQB).1).1
    exact (mul_le_mul (hμ Q hQ) (hβ'_bd B) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  -- Rewrite the full LHS sum into `∑ p ∈ S, β p.1 p.2 * apCentered H p.1 p.2.val α`!
  have hLHS_eq :
      (∑ Q ∈ Q_set, μ_wt Q *
          ∑ x : (i : Fin m) → M F (d i),
            (∏ i : Fin m, wt i (x i).val) *
              ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * (∏ i : Fin m, (x i).val) - h then (1 : ℂ) else 0) -
                ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime (∏ i : Fin m, (x i).val) Q.val then 1 else 0))) =
        ∑ p ∈ S, β p.1 p.2 * apCentered H p.1 p.2.val α := by
    -- First rewrite each `Q`'s inner `x` sum as `∑ B : M F b, ∑ A : M F a, α A * β' B * W(A * B)`
    let splitX : ((i : Fin m) → M F (d i)) ≃ IType × CType :=
      { toFun := fun x => (fun j => x j.1, fun j => x j.1)
        invFun := fun p i => if hi : i ∈ I then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
        left_inv := fun x => by funext i; by_cases hi : i ∈ I <;> simp [hi]
        right_inv := fun ⟨xI, xC⟩ => by
          refine Prod.ext (by funext ⟨j, hj⟩; simp [hj]) (by funext ⟨j, hj⟩; simp [hj]) }
    have hQ_inner : ∀ Q ∈ Q_set,
        (∑ x : (i : Fin m) → M F (d i),
            (∏ i : Fin m, wt i (x i).val) *
              ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * (∏ i : Fin m, (x i).val) - h then (1 : ℂ) else 0) -
                ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime (∏ i : Fin m, (x i).val) Q.val then 1 else 0))) =
          ∑ B ∈ (Finset.univ : Finset (M F b)).filter (fun B => IsCoprime B.val Q.val),
            β' B * apCentered H Q (wMap Q B).val α := by
      intro Q hQ
      let W (f : F[X]) : ℂ :=
        (∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * f - h then (1 : ℂ) else 0) -
          ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime f Q.val then 1 else 0)
      have hfactor :
          (∑ x : (i : Fin m) → M F (d i), (∏ i : Fin m, wt i (x i).val) * W (∏ i : Fin m, (x i).val)) =
            ∑ B : M F b, β' B * ∑ A : M F a, α A * W (A.val * B.val) := by
        rw [← Equiv.sum_comp splitX.symm, Fintype.sum_prod_type]
        have hpt : ∀ (xI : IType) (xC : CType),
            (∏ i : Fin m, wt i ((splitX.symm (xI, xC)) i).val) * W (∏ i : Fin m, ((splitX.symm (xI, xC)) i).val) =
              ((∏ j : {j : Fin m // j ∈ I}, wt j.1 (xI j).val) * (∏ j : {j : Fin m // j ∉ I}, wt j.1 (xC j).val)) *
                W ((∏ j : {j : Fin m // j ∈ I}, (xI j).val) * (∏ j : {j : Fin m // j ∉ I}, (xC j).val)) := fun xI xC => by
          have hdisj : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
          have hunion : I ∪ (Finset.univ \ I) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
          have hsplit_prod : ∀ f : Fin m → ℂ, (∏ i : Fin m, f i) =
              (∏ j : {j : Fin m // j ∈ I}, f j.1) * (∏ j : {j : Fin m // j ∉ I}, f j.1) := fun f => by
            rw [← hunion, Finset.prod_union hdisj]
            congr 1
            · refine Finset.prod_bij (fun j hj => (⟨j, hj⟩ : {j : Fin m // j ∈ I}))
                (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun j _ => ⟨j.1, j.2, Subtype.ext rfl⟩) fun _ _ => rfl
            · refine Finset.prod_bij (fun j hj => (⟨j, (mem_sdiff.mp hj).2⟩ : {j : Fin m // j ∉ I}))
                (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun j _ => ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, j.2⟩, Subtype.ext rfl⟩) fun _ _ => rfl
          have hsplit_poly : ∀ f : Fin m → F[X], (∏ i : Fin m, f i) =
              (∏ j : {j : Fin m // j ∈ I}, f j.1) * (∏ j : {j : Fin m // j ∉ I}, f j.1) := fun f => by
            rw [← hunion, Finset.prod_union hdisj]
            congr 1
            · refine Finset.prod_bij (fun j hj => (⟨j, hj⟩ : {j : Fin m // j ∈ I}))
                (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun j _ => ⟨j.1, j.2, Subtype.ext rfl⟩) fun _ _ => rfl
            · refine Finset.prod_bij (fun j hj => (⟨j, (mem_sdiff.mp hj).2⟩ : {j : Fin m // j ∉ I}))
                (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun j _ => ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, j.2⟩, Subtype.ext rfl⟩) fun _ _ => rfl
          have h1 : (∏ j : {j : Fin m // j ∈ I}, wt j.1 ((splitX.symm (xI, xC)) j.1).val) =
              ∏ j : {j : Fin m // j ∈ I}, wt j.1 (xI j).val :=
            Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [splitX, hj]
          have h2 : (∏ j : {j : Fin m // j ∉ I}, wt j.1 ((splitX.symm (xI, xC)) j.1).val) =
              ∏ j : {j : Fin m // j ∉ I}, wt j.1 (xC j).val :=
            Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [splitX, hj]
          have h3 : (∏ j : {j : Fin m // j ∈ I}, ((splitX.symm (xI, xC)) j.1).val) =
              ∏ j : {j : Fin m // j ∈ I}, (xI j).val :=
            Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [splitX, hj]
          have h4 : (∏ j : {j : Fin m // j ∉ I}, ((splitX.symm (xI, xC)) j.1).val) =
              ∏ j : {j : Fin m // j ∉ I}, (xC j).val :=
            Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [splitX, hj]
          rw [hsplit_prod, hsplit_poly, h1, h2, h3, h4]
        simp_rw [hpt]
        let mapI : IType → M F a := fun xI =>
          ⟨∏ j : {j : Fin m // j ∈ I}, (xI j).val,
            monic_prod_of_monic _ _ fun j _ => (xI j).2.1, by
              rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => (xI j).2.1]
              refine Finset.sum_bij (fun j _ => j.1) (fun j _ => j.2)
                (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, hi⟩, mem_univ _, rfl⟩)
                fun j _ => (xI j).2.2⟩
        let mapC : CType → M F b := fun xC =>
          ⟨∏ j : {j : Fin m // j ∉ I}, (xC j).val,
            monic_prod_of_monic _ _ fun j _ => (xC j).2.1, by
              rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => (xC j).2.1]
              have hdisj : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
              have hunion : I ∪ (Finset.univ \ I) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
              have hsumC : (∑ j : {j : Fin m // j ∉ I}, (xC j).val.natDegree) = ∑ i ∈ Finset.univ \ I, d i := by
                refine Finset.sum_bij (fun j _ => j.1) (fun j _ => mem_sdiff.mpr ⟨mem_univ _, j.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, (mem_sdiff.mp hi).2⟩, mem_univ _, rfl⟩)
                  fun j _ => (xC j).2.2
              have htot : a + ∑ i ∈ Finset.univ \ I, d i = c'' := by
                dsimp only [a]; rw [← Finset.sum_union hdisj, hunion, hd]
              omega⟩
        rw [Finset.sum_comm]
        rw [← Finset.sum_fiberwise_of_maps_to (g := mapC) (fun _ _ => mem_univ _)]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hCeq : (Finset.univ : Finset CType).filter (fun xC => mapC xC = B) =
            (Finset.univ : Finset CType).filter (fun xC => (∏ j : {j : Fin m // j ∉ I}, (xC j).val) = B.val) := by
          ext xC; simp [mapC, Subtype.ext_iff]
        rw [hCeq]
        dsimp only [β', α]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun xC hxC => ?_
        have hxC_eq : (∏ j : {j : Fin m // j ∉ I}, (xC j).val) = B.val := (mem_filter.mp hxC).2
        simp_rw [hxC_eq]
        rw [← Finset.sum_fiberwise_of_maps_to (g := mapI) (fun _ _ => mem_univ _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        have hIeq : (Finset.univ : Finset IType).filter (fun xI => mapI xI = A) =
            (Finset.univ : Finset IType).filter (fun xI => (∏ j : {j : Fin m // j ∈ I}, (xI j).val) = A.val) := by
          ext xI; simp only [mem_filter, mem_univ, true_and, mapI, Subtype.ext_iff]
        rw [hIeq]
        trans (∑ xI ∈ (Finset.univ : Finset IType).filter (fun xI => (∏ j : {j : Fin m // j ∈ I}, (xI j).val) = A.val),
            (∏ j : {j : Fin m // j ∉ I}, wt j.1 (xC j).val) * ((∏ j : {j : Fin m // j ∈ I}, wt j.1 (xI j).val) * W (A.val * B.val)))
        · refine Finset.sum_congr rfl fun xI hxI => by rw [(mem_filter.mp hxI).2]; ring
        · rw [← Finset.mul_sum, ← Finset.sum_mul]
      change (∑ x : (i : Fin m) → M F (d i), (∏ i : Fin m, wt i (x i).val) * W (∏ i : Fin m, (x i).val)) = _
      rw [hfactor, Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hBQ : IsCoprime B.val Q.val
      · rw [if_pos hBQ]
        congr 1
        unfold apCentered
        have hTB : IsCoprime (T₁ * B.val) Q.val := (hQT Q hQ).mul_left hBQ
        have hinv := dvd_mul_polyModInv_sub_one hTB
        have hmod := Polynomial.modByMonic_add_div (h * polyModInv Q.val (T₁ * B.val)) Q.val
        have hW_eq : ∀ A : M F a, α A * W (A.val * B.val) =
            (∑ J' : M F (R' - H), if Q.val ∣ A.val * J'.val - (wMap Q B).val then α A else 0) -
              ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime A.val Q.val then α A else 0) := fun A => by
          dsimp only [W]
          rw [mul_sub, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun J' _ => ?_
            have hiff : Q.val ∣ T₁ * J'.val * (A.val * B.val) - h ↔ Q.val ∣ A.val * J'.val - (wMap Q B).val := by
              have hmod_dvd : Q.val ∣ (wMap Q B).val - h * polyModInv Q.val (T₁ * B.val) :=
                ⟨-((h * polyModInv Q.val (T₁ * B.val)) /ₘ Q.val), by dsimp only [wMap]; linear_combination hmod⟩
              constructor
              · intro hd
                have h1 : Q.val ∣ (T₁ * B.val) * (A.val * J'.val - (wMap Q B).val) := by
                  have h3 : (T₁ * B.val) * (A.val * J'.val - (wMap Q B).val) =
                      (T₁ * J'.val * (A.val * B.val) - h) - h * ((T₁ * B.val) * polyModInv Q.val (T₁ * B.val) - 1) -
                        (T₁ * B.val) * ((wMap Q B).val - h * polyModInv Q.val (T₁ * B.val)) := by ring
                  rw [h3]
                  exact dvd_sub (dvd_sub hd (dvd_mul_of_dvd_right hinv h)) (dvd_mul_of_dvd_right hmod_dvd _)
                exact hTB.symm.dvd_of_dvd_mul_left h1
              · intro hd
                have h3 : T₁ * J'.val * (A.val * B.val) - h =
                    (T₁ * B.val) * (A.val * J'.val - (wMap Q B).val) +
                      h * ((T₁ * B.val) * polyModInv Q.val (T₁ * B.val) - 1) +
                      (T₁ * B.val) * ((wMap Q B).val - h * polyModInv Q.val (T₁ * B.val)) := by ring
                rw [h3]
                exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hinv h))
                  (dvd_mul_of_dvd_right hmod_dvd _)
            by_cases hd : Q.val ∣ T₁ * J'.val * (A.val * B.val) - h
            · rw [if_pos hd, if_pos (hiff.mp hd), mul_one]
            · rw [if_neg hd, if_neg (mt hiff.mpr hd), mul_zero]
          · have hiff : IsCoprime (A.val * B.val) Q.val ↔ IsCoprime A.val Q.val :=
              ⟨fun hc => hc.of_mul_left_left, fun hc => hc.mul_left hBQ⟩
            by_cases hc : IsCoprime (A.val * B.val) Q.val
            · rw [if_pos hc, if_pos (hiff.mp hc)]; ring
            · rw [if_neg hc, if_neg (mt hiff.mpr hc)]; ring
        rw [Finset.sum_congr rfl fun A _ => hW_eq A, Finset.sum_sub_distrib, ← Finset.mul_sum]
      · rw [if_neg hBQ]
        have hzero : (∑ A : M F a, α A * W (A.val * B.val)) = 0 := by
          refine Finset.sum_eq_zero fun A _ => ?_
          have hnc : ¬ IsCoprime (A.val * B.val) Q.val := fun hc => hBQ hc.of_mul_left_right
          have hW0 : W (A.val * B.val) = 0 := by
            dsimp only [W]
            rw [if_neg hnc, mul_zero, sub_zero]
            refine Finset.sum_eq_zero fun J' _ => if_neg fun hdvd => hBQ ?_
            obtain ⟨u, v, huv⟩ := hQh Q hQ
            obtain ⟨q, hq⟩ := hdvd
            exact ⟨u * (T₁ * J'.val * A.val), v - u * q, by linear_combination huv + u * hq⟩
          rw [hW0, mul_zero]
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl fun Q hQ => by rw [hQ_inner Q hQ, Finset.mul_sum]]
    have hDom_sum :
        (∑ Q ∈ Q_set, ∑ B ∈ (Finset.univ : Finset (M F b)).filter (fun B => IsCoprime B.val Q.val),
            μ_wt Q * (β' B * apCentered H Q (wMap Q B).val α)) =
          ∑ p ∈ Dom, (μ_wt p.1 * β' p.2) * apCentered H p.1 (wMap p.1 p.2).val α := by
      dsimp only [Dom]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
    rw [hDom_sum, show S = Dom.image (fun p => (p.1, wMap p.1 p.2)) from rfl, Finset.sum_image hinj_w]
    exact Finset.sum_congr rfl fun p hp => by rw [hβ_eval p hp]
  rw [hLHS_eq]
  have hdisp := bilinear_apCentered_sparse_dispersion ψ hψ α β S hS_cop
    (by positivity : (0 : ℝ) ≤ Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (b : ℝ))) hβ_bd hHa hHR hH
  have hScard : (S.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (R' + b) := by
    have h1 : S.card ≤ Dom.card := Finset.card_image_le
    have h2 : Dom.card ≤ (Q_set ×ˢ (Finset.univ : Finset (M F b))).card := Finset.card_filter_le _ _
    have h3 : (Q_set ×ˢ (Finset.univ : Finset (M F b))).card ≤ (Fintype.card F) ^ (R' + b) := by
      rw [Finset.card_product, Finset.card_univ, card_M, pow_add]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_univ Q_set).trans_eq (card_M F R'))
    exact_mod_cast (h1.trans h2).trans h3
  have hK0 : 0 ≤ reflectionKernelAtZero (R₀ := R') H ψ α := by
    unfold reflectionKernelAtZero
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have hpow : ((Fintype.card F : ℝ) ^ (R' + b)) ^ 3 * (Fintype.card F : ℝ) ^ (4 * a + R') =
      (Fintype.card F : ℝ) ^ (4 * R' + 3 * c'' + a) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  refine hdisp.trans ?_
  calc
    (Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (b : ℝ))) ^ 4 * (S.card : ℝ) ^ 3 *
        (Fintype.card F : ℝ) ^ (4 * a + R') * reflectionKernelAtZero (R₀ := R') H ψ α
      ≤ (Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (b : ℝ))) ^ 4 *
          ((Fintype.card F : ℝ) ^ (R' + b)) ^ 3 *
          (Fintype.card F : ℝ) ^ (4 * a + R') * reflectionKernelAtZero (R₀ := R') H ψ α := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hScard 3) (by positivity))
          (by positivity)) hK0
    _ = (Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (b : ℝ))) ^ 4 *
          (((Fintype.card F : ℝ) ^ (R' + b)) ^ 3 * (Fintype.card F : ℝ) ^ (4 * a + R')) *
          reflectionKernelAtZero (R₀ := R') H ψ α := by ring
    _ = _ := by rw [hpow]


end

end Conjectures.Goldbach.DswProp26SignedMain


end
