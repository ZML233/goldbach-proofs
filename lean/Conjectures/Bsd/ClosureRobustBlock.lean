import Mathlib
namespace BlockCut
open Finset
lemma truncate {I J X : Type} [Fintype I] [Fintype J] (z : I → J → X → ℂ) (a : I → ℝ)
    (d : J → ℤ) (p : ℕ) (b : ℝ)
    (hz : ∀ i x, ‖∑ j, z i j x‖ ≤ (2 : ℝ) ^ (-a i))
    (hd : ∀ i j x, ∃ e : ℤ, z i j x = (2 : ℂ) ^ (d j) * e)
    (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    ∃ s : Finset (I × J), (∀ t ∈ s, a t.1 ≤ (p : ℝ) + b ∧ d t.2 ≤ (p : ℤ)) ∧
    ∀ x, ∃ e : ℤ, ‖(∑ i, ∑ j, z i j x) - (∑ t ∈ s, z t.1 t.2 x) -
        (2 : ℂ) ^ p * e‖ ≤ ((2 : ℝ) ^ p)⁻¹ := by
  classical
  let A := univ.filter (fun i => a i ≤ (p:ℝ) + b)
  let D := univ.filter (fun j => d j ≤ (p:ℤ))
  refine ⟨A ×ˢ D, ?_, ?_⟩
  · intro t ht
    simpa [A, D] using ht
  intro x
  let C := univ.filter (fun j => ¬ d j ≤ (p:ℤ))
  let B := univ.filter (fun i => ¬ a i ≤ (p:ℝ) + b)
  choose f hf using hd
  let e (i : I) (j : J) := 2 ^ (d j - p).toNat * f i j x
  refine ⟨∑ i ∈ A, ∑ j ∈ C, e i j, ?_⟩
  have hsub (i : I) :
      (∑ j, z i j x) = (∑ j ∈ D, z i j x) + (2 : ℂ)^p * (↑(∑ j ∈ C, e i j) : ℂ) := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => d j ≤ (p:ℤ)), Int.cast_sum, mul_sum]
    refine congrArg ((∑ j ∈ D, z i j x) + ·) (sum_congr rfl ?_)
    intro j hj
    have hh := (mem_filter.mp hj).2
    dsimp [e]
    rw [hf, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc, ← pow_add,
        ← zpow_natCast, show ((p + (d j - p).toNat : ℕ) : ℤ) = d j by omega]
  have tot : (∑ i, ∑ j, z i j x) = (∑ t ∈ A ×ˢ D, z t.1 t.2 x) +
      (2 : ℂ)^p * (↑(∑ i ∈ A, ∑ j ∈ C, e i j) : ℂ) + ∑ i ∈ B, ∑ j, z i j x := by
    rw [← sum_filter_add_sum_filter_not univ (fun i => a i ≤ (p:ℝ) + b),
        sum_product, Int.cast_sum, mul_sum, ← sum_add_distrib]
    exact congrArg (· + ∑ i ∈ B, ∑ j, z i j x) (sum_congr rfl fun i _ => hsub i)
  rw [tot, show ∀ a b c : ℂ, a + b + c - a - b = c by intros; ring]
  calc
    _ ≤ ∑ i ∈ B, ‖∑ j, z i j x‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ B, (2 : ℝ)^(-((p:ℝ) + b)) := sum_le_sum fun i hi =>
      (hz i x).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (le_of_not_ge (mem_filter.mp hi).2)))
    _ ≤ (2 : ℝ)^b * (2 : ℝ)^(-((p:ℝ) + b)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (le_trans (by exact_mod_cast (card_le_univ B)) hb) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num), show b + -((p:ℝ) + b) = -(p:ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
end BlockCut

theorem Conjectures.Bsd.ClosureRobustBlock : (by
  classical
  exact
    ∀ {H I J : Type} [Fintype H] [Nonempty H] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
        (Idx : Type) (tensor : Idx → ℂ) (cost : ℝ)
        (TP : ((H → Idx) → ℂ) → ℝ → Prop)
        (z : I → J → (H → Idx) → ℂ) (a : I → ℝ) (d : J → ℤ)
        (p : ℕ) (b η c α β δ : ℝ),
        (∀ i x, ‖∑ j, z i j x‖ ≤ (2 : ℝ) ^ (-a i)) →
        (∀ i j x, ∃ e : ℤ, z i j x = (2 : ℂ) ^ (d j) * e) →
        (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b →
        (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ (η * (Fintype.card H : ℝ)) →
        (∀ x, ∑ i, ∑ j, z i j x = ∏ h : H, tensor (x h)) →
        (∀ i j, TP (z i j) (c + α * a i + β * d j)) →
        0 ≤ α → 0 ≤ β →
        c + (α * ((p : ℝ) + η) + β * (p : ℝ)) * (Fintype.card H : ℝ) ≤
          (cost - δ) * (Fintype.card H : ℝ) →
        ((∃ s : Finset (I × J), (∀ t ∈ s, a t.1 ≤ (p : ℝ) + b ∧ d t.2 ≤ (p : ℤ)) ∧
            ∀ x, ∃ e : ℤ, ‖(∑ i, ∑ j, z i j x) - (∑ t ∈ s, z t.1 t.2 x) - (2 : ℂ) ^ p * e‖ ≤ ((2 : ℝ) ^ p)⁻¹) ∧
         (∃ (I' : Type) (_ : Fintype I') (_ : Nonempty I') (z' : I' → (H → Idx) → ℂ) (pr' : I' → ℝ),
            (Fintype.card I' : ℝ) ≤ (2 : ℝ) ^ (η * (Fintype.card H : ℝ)) ∧
            (∀ i, TP (z' i) (pr' i)) ∧
            ∀ k : ℕ, ∃ J' : Finset (Fin k → I'),
              (∀ f ∈ J', ∑ i, pr' (f i) ≤ (cost - δ) * (k : ℝ) * (Fintype.card H : ℝ)) ∧
              ∀ x : Fin k → H → Idx, ∃ e : ℤ,
                ‖(∏ i : Fin k, ∏ h : H, tensor (x i h)) - (∑ f ∈ J', ∏ i : Fin k, z' (f i) (x i)) -
                    (2 : ℂ) ^ (p * k * Fintype.card H) * e‖ ≤
                  ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹))) := by
  classical
  intro H I J _ _ _ _ _ _ Idx tensor cost TP z a d p b η c α β δ hz hd hb hη he htp hα hβ hcost
  refine ⟨BlockCut.truncate z a d p b hz hd hb, I × J, inferInstance, inferInstance,
    fun u => z u.1 u.2, fun u => c + α * a u.1 + β * d u.2, hη,
    fun u => htp u.1 u.2, ?_⟩
  intro k
  let Z (u : Fin k → I) (v : Fin k → J) (x : Fin k → H → Idx) :=
    ∏ i, z (u i) (v i) (x i)
  let A (u : Fin k → I) := ∑ i, a (u i)
  let D (v : Fin k → J) := ∑ i, d (v i)
  have hz' (u : Fin k → I) (x : Fin k → H → Idx) :
      ‖∑ v, Z u v x‖ ≤ (2:ℝ)^(-A u) := by
    dsimp [A,Z]
    rw [← Fintype.prod_sum (fun i j => z (u i) j (x i)), norm_prod, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num)]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hz _ _)
  have hd' (u : Fin k → I) (v : Fin k → J) (x : Fin k → H → Idx) :
      ∃ e : ℤ, Z u v x = (2:ℂ)^(D v) * e := by
    choose f hf using hd
    refine ⟨∏ i, f (u i) (v i) (x i), ?_⟩
    have aux (s : Finset (Fin k)) :
        (∏ i ∈ s, (2:ℂ)^(d (v i))) = (2:ℂ)^(∑ i ∈ s, d (v i)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [Finset.prod_insert hi, ih, Finset.sum_insert hi,
          zpow_add₀ (by norm_num)]
    simp only [Z, D, hf, Finset.prod_mul_distrib, aux, Int.cast_prod]
  have hb' : (Fintype.card (Fin k → I) : ℝ) ≤ 2^(η * (Fintype.card H : ℝ) * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.rpow_mul_natCast (by norm_num)]
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ hη
    exact_mod_cast Fintype.card_le_of_injective (f := fun i : I => (i, Classical.arbitrary J))
      (by intro i j h; exact congrArg Prod.fst h)
  obtain ⟨s, hs, happrox⟩ := BlockCut.truncate Z A D (p * k * Fintype.card H)
    (η * (Fintype.card H : ℝ) * k) hz' hd' hb'
  let e : ((Fin k → I) × (Fin k → J)) ≃ (Fin k → I × J) :=
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => I) (fun _ => J)).symm
  refine ⟨s.image e, ?_, ?_⟩
  · intro f hf
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨ha,hD⟩ := hs u hu
    have hdR : (∑ i, (d (u.2 i) : ℝ)) ≤ (p:ℝ) * k * Fintype.card H := by
      dsimp [D] at hD
      exact_mod_cast hD
    dsimp [A] at ha
    push_cast at ha
    change (∑ i, (c + α * a (u.1 i) + β * d (u.2 i))) ≤ _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ha hα, mul_le_mul_of_nonneg_left hdR hβ,
        mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) k)]
  · intro x
    obtain ⟨w, hw⟩ := happrox x
    refine ⟨w, ?_⟩
    have hx : (∏ i : Fin k, ∏ h : H, tensor (x i h)) = ∑ u, ∑ v, Z u v x := by
      simp_rw [← he, Fintype.prod_sum, Z]
    rw [hx, Finset.sum_image e.injective.injOn]
    exact hw
