import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.AiFoundations.FourierCoordinateEnergy : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : (Fin n → Bool) → ℝ,
    (∀ x, f x = 1 ∨ f x = -1) →
    let p := fun S : Finset (Fin n) =>
      ((∑ x : Fin n → Bool, f x * ∏ i ∈ S, (if x i then (-1 : ℝ) else 1)) / (2:ℝ)^n)^2
    ∀ i : Fin n,
    (∑ S : Finset (Fin n), if i ∈ S then p S else 0) =
    ((∑ x : Fin n → Bool, if f x ≠ f (Function.update x i (!(x i))) then (1:ℝ) else 0) / (2:ℝ)^n)) := by
  intro n f hf p i
  let χ : Finset (Fin n) → (Fin n → Bool) → ℝ :=
    fun S x => ∏ j ∈ S, (if x j then (-1 : ℝ) else 1)
  let flip : (Fin n → Bool) → (Fin n → Bool) :=
    fun x => Function.update x i (!(x i))
  let g : (Fin n → Bool) → ℝ :=
    fun x => f x - f (flip x)
  have hflip_flip : ∀ x : Fin n → Bool, flip (flip x) = x := by
    intro x
    funext j
    dsimp only [flip]
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, Function.update_self, Bool.not_not]
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
  have hsum_flip : ∀ h : (Fin n → Bool) → ℝ,
      ∑ x : Fin n → Bool, h (flip x) = ∑ x : Fin n → Bool, h x := by
    intro h
    refine Finset.sum_nbij' flip flip
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _)
      (fun x _ => hflip_flip x)
      (fun x _ => hflip_flip x)
      (fun _ _ => rfl)
  have hχ_flip_mem : ∀ S : Finset (Fin n), i ∈ S → ∀ x, χ S (flip x) = -χ S x := by
    intro S hi x
    dsimp only [χ]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    have hprod :
        ∏ j ∈ S.erase i, (if flip x j then (-1 : ℝ) else 1) =
        ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [flip, Function.update_of_ne hji]
    rw [hprod]
    have hi_val : (if flip x i then (-1 : ℝ) else 1) = -(if x i then (-1 : ℝ) else 1) := by
      simp only [flip, Function.update_self]
      cases x i
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, neg_neg]
    rw [hi_val]
    ring
  have hχ_flip_not_mem : ∀ S : Finset (Fin n), i ∉ S → ∀ x, χ S (flip x) = χ S x := by
    intro S hi x
    dsimp only [χ]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp only [flip, Function.update_of_ne hji]
  have hsum_g_mem : ∀ S : Finset (Fin n), i ∈ S →
      ∑ x : Fin n → Bool, g x * χ S x = 2 * ∑ x : Fin n → Bool, f x * χ S x := by
    intro S hi
    have h1 : ∑ x : Fin n → Bool, f (flip x) * χ S x = -(∑ x : Fin n → Bool, f x * χ S x) := by
      have h2 := hsum_flip (fun x => f x * χ S x)
      have h3 : ∑ x : Fin n → Bool, f (flip x) * χ S (flip x) =
          -(∑ x : Fin n → Bool, f (flip x) * χ S x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hχ_flip_mem S hi x]
        ring
      linarith
    have h4 : ∑ x : Fin n → Bool, g x * χ S x =
        (∑ x : Fin n → Bool, f x * χ S x) - (∑ x : Fin n → Bool, f (flip x) * χ S x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      ring
    linarith
  have hsum_g_not_mem : ∀ S : Finset (Fin n), i ∉ S →
      ∑ x : Fin n → Bool, g x * χ S x = 0 := by
    intro S hi
    have h1 := hsum_flip (fun x => g x * χ S x)
    have h2 : ∑ x : Fin n → Bool, g (flip x) * χ S (flip x) =
        -(∑ x : Fin n → Bool, g x * χ S x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hχ_flip_not_mem S hi x]
      dsimp only [g]
      rw [hflip_flip x]
      ring
    linarith
  have horth : ∀ x y : Fin n → Bool,
      ∑ S : Finset (Fin n), χ S x * χ S y = if x = y then (2 : ℝ) ^ n else 0 := by
    intro x y
    have hmul : ∀ S : Finset (Fin n),
        χ S x * χ S y = ∏ j ∈ S, (if x j = y j then (1 : ℝ) else -1) := by
      intro S
      dsimp only [χ]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases x j
      · cases y j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        · simp only [Bool.false_eq_true, ↓reduceIte]
          ring
      · cases y j
        · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
          ring
        · simp only [↓reduceIte]
          ring
    have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_powerset, Finset.subset_univ]
    calc
      ∑ S : Finset (Fin n), χ S x * χ S y
          = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
              ∏ j ∈ S, (if x j = y j then (1 : ℝ) else -1) := by
            rw [← hpow]
            exact Finset.sum_congr rfl fun S _ => hmul S
      _ = ∏ j : Fin n, (1 + if x j = y j then (1 : ℝ) else -1) := by
            rw [Finset.prod_one_add]
      _ = if x = y then (2 : ℝ) ^ n else 0 := by
            by_cases hxy : x = y
            · subst hxy
              simp only [↓reduceIte]
              have htwo : ∀ j : Fin n, (1 : ℝ) + 1 = 2 := fun _ => by ring
              calc
                ∏ _j : Fin n, ((1 : ℝ) + 1) = ∏ _j : Fin n, (2 : ℝ) :=
                  Finset.prod_congr rfl fun j _ => htwo j
                _ = (2 : ℝ) ^ n := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            · simp only [eq_false hxy, ↓reduceIte]
              have hex : ∃ j : Fin n, x j ≠ y j := by
                by_contra hall
                apply hxy
                funext j
                by_contra hne
                exact hall ⟨j, hne⟩
              rcases hex with ⟨j, hj⟩
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              simp only [eq_false hj, ↓reduceIte]
              ring
  have hparseval :
      ∑ S : Finset (Fin n), (∑ x : Fin n → Bool, g x * χ S x) ^ 2 =
        (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (g x) ^ 2 := by
    calc
      ∑ S : Finset (Fin n), (∑ x : Fin n → Bool, g x * χ S x) ^ 2
          = ∑ S : Finset (Fin n),
              (∑ x : Fin n → Bool, g x * χ S x) * (∑ y : Fin n → Bool, g y * χ S y) := by
            refine Finset.sum_congr rfl fun S _ => sq _
      _ = ∑ S : Finset (Fin n), ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (g x * g y) * (χ S x * χ S y) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
      _ = ∑ x : Fin n → Bool, ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
            (g x * g y) * (χ S x * χ S y) := Finset.sum_comm
      _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ S : Finset (Fin n),
            (g x * g y) * (χ S x * χ S y) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (g x * g y) * (∑ S : Finset (Fin n), χ S x * χ S y) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            if x = y then (g x * g y) * (2 : ℝ) ^ n else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [horth x y, mul_ite, mul_zero]
      _ = ∑ x : Fin n → Bool, (2 : ℝ) ^ n * (g x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_ite_eq Finset.univ x (fun y => (g x * g y) * (2 : ℝ) ^ n)]
            simp only [Finset.mem_univ, ↓reduceIte]
            ring
      _ = (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (g x) ^ 2 := by
            rw [Finset.mul_sum]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have h4c : (4 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero 2 h2n)
    linarith
  have hlhs :
      (4 : ℝ) * ((2 : ℝ) ^ n) ^ 2 * (∑ S : Finset (Fin n), if i ∈ S then p S else 0) =
        ∑ S : Finset (Fin n), (∑ x : Fin n → Bool, g x * χ S x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S
    · simp only [eq_true hi, ↓reduceIte]
      rw [hsum_g_mem S hi]
      dsimp only [p, χ]
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 h2n)]
      ring
    · simp only [eq_false hi, ↓reduceIte, mul_zero]
      rw [hsum_g_not_mem S hi]
      ring
  have hg_sq : ∀ x : Fin n → Bool,
      (g x) ^ 2 = 4 * (if f x ≠ f (flip x) then (1 : ℝ) else 0) := by
    intro x
    dsimp only [g]
    rcases hf x with hx | hx
    · rcases hf (flip x) with hfx | hfx
      · rw [hx, hfx]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        ring
      · rw [hx, hfx]
        have hne : (1 : ℝ) ≠ -1 := by linarith
        simp only [eq_true hne, ↓reduceIte]
        ring
    · rcases hf (flip x) with hfx | hfx
      · rw [hx, hfx]
        have hne : (-1 : ℝ) ≠ 1 := by linarith
        simp only [eq_true hne, ↓reduceIte]
        ring
      · rw [hx, hfx]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        ring
  have hrhs :
      (4 : ℝ) * ((2 : ℝ) ^ n) ^ 2 *
        ((∑ x : Fin n → Bool, if f x ≠ f (flip x) then (1 : ℝ) else 0) / (2 : ℝ) ^ n) =
        (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (g x) ^ 2 := by
    have hsum_g :
        ∑ x : Fin n → Bool, (g x) ^ 2 =
          4 * ∑ x : Fin n → Bool, (if f x ≠ f (flip x) then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => hg_sq x
    rw [hsum_g, sq, ← mul_assoc, mul_assoc ((4 : ℝ) * (2 : ℝ) ^ n), mul_div_cancel₀ _ h2n]
    ring
  exact mul_left_cancel₀ h4c (hlhs.trans (hparseval.trans hrhs.symm))
