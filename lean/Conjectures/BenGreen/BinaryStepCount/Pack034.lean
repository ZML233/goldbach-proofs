import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.BenGreen.BinaryStepCount.Pack019
import Conjectures.BenGreen.BinaryStepCount.Pack023
import Conjectures.BenGreen.BinaryStepCount.Pack030

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/OneSidedSchmidt.lean
section
open scoped BigOperators
namespace Green17

theorem schmidt_pair_projector_both {I J S K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J]
    (f : (I ⊕ J → S) → ℂ) (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)))
    (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    swapAverage (fun q => f q.1 * f q.2) p =
      swapAverage (fun q => ∑ k : K × K, schmidtPairCoeff b lam (sumWordPairs I J S p).2 k *
        (a k.1 q.1 * a k.2 q.2)) (sumWordPairs I J S p).1 := by
  let G (q : (I → S) × (I → S)) (r : (J → S) × (J → S)) :=
    (∑ k, (lam k : ℂ) * a k q.1 * b k r.1) * ∑ k, (lam k : ℂ) * a k q.2 * b k r.2
  have hfun : (fun q : ((I ⊕ J) → S) × ((I ⊕ J) → S) => f q.1 * f q.2) =
      fun q => G (sumWordPairs I J S q).1 (sumWordPairs I J S q).2 := by
    funext q
    rw [hf q.1,hf q.2]
    rfl
  rw [hfun, swapAverage_sum_coordinates]
  have hright (q : (I → S) × (I → S)) (r : (J → S) × (J → S)) :
      swapAverage (G q) r =
          ∑ k : K × K, schmidtPairCoeff b lam r k * (a k.1 q.1 * a k.2 q.2) := by
    have he : G q = fun r =>
        ∑ k : K × K, ((lam k.1 : ℂ) * (lam k.2 : ℂ) * (a k.1 q.1 * a k.2 q.2)) *
          (b k.1 r.1 * b k.2 r.2) := by
      funext r
      dsimp only [G]
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he, swapAverage_sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold schmidtPairCoeff
    ring
  simp_rw [hright]

theorem wordSwapEnergy_le_one_sided_schmidt {I J S K : Type*} [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j))) :
    wordSwapEnergy w f f ≤
      ∑ i : K, ∑ j : K, lam i ^ 2 * lam j ^ 2 *
        wordSwapEnergy (fun k => w (Sum.inr k)) (b i) (b j) := by
  let W := coordinatePairMass (fun i : I => w (Sum.inl i))
  let V := coordinatePairMass (fun j : J => w (Sum.inr j))
  let C := schmidtPairCoeff b lam
  let A (k : K × K) (q : (I → S) × (I → S)) := a k.1 q.1 * a k.2 q.2
  have hA : ∀ i j, finiteWeightedInner W (A i) (A j) = if i = j then 1 else 0 :=
    weighted_orthonormal_pair (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) a ha
  rw [wordSwapEnergy_eq_gram_sq]
  simp_rw [schmidt_pair_projector_both f a b lam hf]
  calc
    _ = ∑ r, V r * ∑ q, W q * ‖swapAverage (fun t => ∑ k : K × K, C r k * A k t) q‖^2 := by
      let H (p : (((I → S) × (I → S)) × ((J → S) × (J → S)))) :=
        W p.1 * V p.2 * ‖swapAverage (fun t => ∑ k : K × K, C p.2 k * A k t) p.1‖^2
      calc
        _ = ∑ p, H p := by
          apply Fintype.sum_equiv (sumWordPairs I J S)
          intro p
          change coordinatePairMass w p * _ = _
          rw [sumWordPairs_product_weight]
        _ = _ := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          dsimp only [H]
          ring
    _ ≤ ∑ r, V r * ∑ k : K × K, ‖C r k‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro r _
      have hv : 0 ≤ V r := mul_nonneg
        (Finset.prod_nonneg fun j _ => hw (Sum.inr j) _)
        (Finset.prod_nonneg fun j _ => hw (Sum.inr j) _)
      apply mul_le_mul_of_nonneg_left _ hv
      have H := swapAverage_contracts_sq W (fun t => ∑ k : K × K, C r k * A k t)
        (coordinatePairMass_exchange _)
        (fun q => mul_nonneg (Finset.prod_nonneg fun i _ => hw (Sum.inl i) _)
          (Finset.prod_nonneg fun i _ => hw (Sum.inl i) _))
      exact H.trans_eq (weighted_orthonormal_sum_norm_sq W A (C r) hA)
    _ = ∑ k : K × K, (lam k.1 ^ 2 * lam k.2 ^ 2) *
          ∑ r, V r * ‖swapAverage (fun q => b k.1 q.1 * b k.2 q.2) r‖ ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      simp only [C, schmidtPairCoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [wordSwapEnergy_eq_gram_sq]
      rfl

end Green17
end

-- Green17/ProductSwapFactor.lean
section
open scoped BigOperators
namespace Green17

theorem swapAverage_const_mul {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (c : ℂ) (p : (I → S) × (I → S)) :
    swapAverage (fun q => c*f q) p = c*swapAverage f p := by
  unfold swapAverage
  rw [← Finset.mul_sum]
  ring

 
theorem swapAverage_tensor_word {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : (I → S) → ℂ) (g : (J → S) → ℂ)
    (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    let H (x : I ⊕ J → S) := f (fun i => x (Sum.inl i)) * g (fun j => x (Sum.inr j))
    swapAverage (fun q => H q.1 * H q.2) p =
      swapAverage (fun q => f q.1*f q.2) (sumWordPairs I J S p).1 *
      swapAverage (fun q => g q.1*g q.2) (sumWordPairs I J S p).2 := by
  dsimp only
  let F (q : (I → S) × (I → S)) := f q.1*f q.2
  let G (q : (J → S) × (J → S)) := g q.1*g q.2
  have hfun : (fun q : ((I ⊕ J) → S) × ((I ⊕ J) → S) =>
      (f (fun i => q.1 (Sum.inl i)) * g (fun j => q.1 (Sum.inr j))) *
      (f (fun i => q.2 (Sum.inl i)) * g (fun j => q.2 (Sum.inr j)))) =
      fun q => F (sumWordPairs I J S q).1 * G (sumWordPairs I J S q).2 := by
    funext q
    simp only [F,G,sumWordPairs,rectPairEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,
      Prod.map_fst,Prod.map_snd,Equiv.coe_fn_mk]
    have h₁ (x : I ⊕ J → S) : (Equiv.sumArrowEquivProdArrow I J S x).1 =
      (fun i => x (Sum.inl i)) := rfl
    have h₂ (x : I ⊕ J → S) : (Equiv.sumArrowEquivProdArrow I J S x).2 =
      (fun j => x (Sum.inr j)) := rfl
    simp only [h₁,h₂]
    ring
  rw [hfun, swapAverage_sum_coordinates (fun q r => F q*G r) p]
  simp_rw [swapAverage_const_mul]
  have haux :
      (fun q => F q * swapAverage G (sumWordPairs I J S p).2) =
      fun q => swapAverage G (sumWordPairs I J S p).2 * F q := by
    funext q
    ring
  rw [haux, swapAverage_const_mul]
  change _ = swapAverage F (sumWordPairs I J S p).1 * swapAverage G (sumWordPairs I J S p).2
  ring

theorem wordSwapEnergy_tensor_word {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ)
    (f : (I → S) → ℂ) (g : (J → S) → ℂ) :
    let H (x : I ⊕ J → S) := f (fun i => x (Sum.inl i)) * g (fun j => x (Sum.inr j))
    wordSwapEnergy w H H =
      wordSwapEnergy (fun i => w (Sum.inl i)) f f * wordSwapEnergy (fun j => w (Sum.inr j)) g g := by
  dsimp only
  rw [wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq, Finset.sum_mul_sum]
  let U := coordinatePairMass (fun i : I => w (Sum.inl i))
  let V := coordinatePairMass (fun j : J => w (Sum.inr j))
  let F (q : (I → S) × (I → S)) := f q.1*f q.2
  let G (q : (J → S) × (J → S)) := g q.1*g q.2
  change _ = ∑ p, ∑ r, (U p * ‖swapAverage F p‖^2) * (V r * ‖swapAverage G r‖^2)
  rw [← Fintype.sum_prod_type
    (fun pr : (((I → S) × (I → S)) × ((J → S) × (J → S))) =>
      (U pr.1 * ‖swapAverage F pr.1‖ ^ 2) * (V pr.2 * ‖swapAverage G pr.2‖ ^ 2))]
  apply Fintype.sum_equiv (sumWordPairs I J S)
  intro p
  simp_rw [swapAverage_tensor_word]
  change coordinatePairMass w p * ‖swapAverage F (sumWordPairs I J S p).1 *
    swapAverage G (sumWordPairs I J S p).2‖^2 = _
  rw [sumWordPairs_product_weight, norm_mul, mul_pow]
  dsimp only [U,V]
  ring

end Green17
end

-- Green17/SwapFourthNorm.lean
section
open scoped BigOperators
namespace Green17

noncomputable def wordSwapFourthNorm {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  √(√(wordSwapEnergy w f f))

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable (w : I → S → ℝ) (f g f₁ f₂ f₃ f₄ : (I → S) → ℂ)

theorem wordSwapFourthNorm_nonneg : 0 ≤ wordSwapFourthNorm w f := Real.sqrt_nonneg _

theorem wordSwapFourthNorm_pow_four (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w f ^ 4 = wordSwapEnergy w f f := by
  calc
    _ = ((wordSwapFourthNorm w f)^2)^2 := by ring
    _ = (√(wordSwapEnergy w f f))^2 := by
      rw [wordSwapFourthNorm, Real.sq_sqrt (Real.sqrt_nonneg _)]
    _ = _ := Real.sq_sqrt (wordSwapEnergy_nonneg w f f hw)

theorem wordSwapFour_le_fourthNorm (hw : ∀ i a, 0 ≤ w i a) :
    ‖wordSwapFour w f₁ f₂ f₃ f₄‖ ≤
      wordSwapFourthNorm w f₁ * wordSwapFourthNorm w f₂ *
      (wordSwapFourthNorm w f₃ * wordSwapFourthNorm w f₄) := by
  apply le_of_pow_le_pow_left₀ (by positivity : (4 : ℕ) ≠ 0) (mul_nonneg (mul_nonneg (wordSwapFourthNorm_nonneg w f₁) (wordSwapFourthNorm_nonneg w f₂))
    (mul_nonneg (wordSwapFourthNorm_nonneg w f₃) (wordSwapFourthNorm_nonneg w f₄)))
  simp only [mul_pow, wordSwapFourthNorm_pow_four _ _ hw]
  exact wordSwapFour_fourth_le _ _ _ _ _ hw

theorem wordSwapFour_add_first :
    wordSwapFour w (f + g) f₂ f₃ f₄ =
      wordSwapFour w f f₂ f₃ f₄ + wordSwapFour w g f₂ f₃ f₄ := by
  simp only [wordSwapFour, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem wordSwapFour_add_second :
    wordSwapFour w f₁ (f + g) f₃ f₄ =
      wordSwapFour w f₁ f f₃ f₄ + wordSwapFour w f₁ g f₃ f₄ := by
  simp only [wordSwapFour, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem wordSwapFour_add_third :
    wordSwapFour w f₁ f₂ (f + g) f₄ =
      wordSwapFour w f₁ f₂ f f₄ + wordSwapFour w f₁ f₂ g f₄ := by
  simp only [wordSwapFour, swapAverage, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, add_div, star_add]

theorem wordSwapFour_add_fourth :
    wordSwapFour w f₁ f₂ f₃ (f + g) =
      wordSwapFour w f₁ f₂ f₃ f + wordSwapFour w f₁ f₂ f₃ g := by
  simp only [wordSwapFour, swapAverage, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div, star_add]

 
theorem wordSwapFourthNorm_add (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w (f + g) ≤ wordSwapFourthNorm w f + wordSwapFourthNorm w g := by
  let N := wordSwapFourthNorm w f + wordSwapFourthNorm w g
  have h₁ (a b c : (I → S) → ℂ) :
      ‖wordSwapFour w (f + g) a b c‖ ≤
        N * wordSwapFourthNorm w a * (wordSwapFourthNorm w b * wordSwapFourthNorm w c) := by
    rw [wordSwapFour_add_first]
    refine (norm_add_le _ _).trans ?_
    dsimp [N]
    rw [add_mul, add_mul]
    exact add_le_add (wordSwapFour_le_fourthNorm _ _ _ _ _ hw)
      (wordSwapFour_le_fourthNorm _ _ _ _ _ hw)
  have h₂ (b c : (I → S) → ℂ) :
      ‖wordSwapFour w (f + g) (f + g) b c‖ ≤
        N * N * (wordSwapFourthNorm w b * wordSwapFourthNorm w c) := by
    rw [wordSwapFour_add_second]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (h₁ f b c) (h₁ g b c)).trans_eq (by dsimp [N]; ring)
  have h₃ (c : (I → S) → ℂ) :
      ‖wordSwapFour w (f + g) (f + g) (f + g) c‖ ≤ N * N * (N * wordSwapFourthNorm w c) := by
    rw [wordSwapFour_add_third]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (h₂ f c) (h₂ g c)).trans_eq (by dsimp [N]; ring)
  have h₄ :
      ‖wordSwapFour w (f + g) (f + g) (f + g) (f + g)‖ ≤ N * N * (N * N) := by
    rw [wordSwapFour_add_fourth]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (h₃ f) (h₃ g)).trans_eq (by dsimp [N]; ring)
  rw [wordSwapFour_repeated, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wordSwapEnergy_nonneg _ _ _ hw)] at h₄
  apply le_of_pow_le_pow_left₀ (by positivity : (4 : ℕ) ≠ 0) (add_nonneg (wordSwapFourthNorm_nonneg w f) (wordSwapFourthNorm_nonneg w g))
  rw [wordSwapFourthNorm_pow_four _ _ hw]
  exact h₄.trans_eq (by change N * N * (N * N) = N^4; ring)

theorem wordSwapFourthNorm_zero : wordSwapFourthNorm w (0 : (I → S) → ℂ) = 0 := by
  suffices wordSwapEnergy w (0 : (I → S) → ℂ) 0 = 0 by simp [wordSwapFourthNorm,this]
  rw [← Complex.ofReal_inj, ← wordSwapFour_repeated]
  simp [wordSwapFour]

theorem wordSwapFourthNorm_sum_le {J : Type*} (s : Finset J) (F : J → (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w (∑ j ∈ s, F j) ≤ ∑ j ∈ s, wordSwapFourthNorm w (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wordSwapFourthNorm_zero]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (wordSwapFourthNorm_add w (F j) (∑ k ∈ s, F k) hw).trans
      (add_le_add (le_refl (wordSwapFourthNorm w (F j))) ih)

 
theorem wordSwapFourthNorm_le_L2 (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w f ≤ √(wordL2Energy w f) := by
  have he : 0 ≤ wordL2Energy w f := by
    unfold wordL2Energy
    exact Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw i (x i)) (sq_nonneg _)
  have h := wordSwapEnergy_le_norm_products w f f hw
  change wordSwapEnergy w f f ≤ wordL2Energy w f * wordL2Energy w f at h
  apply le_of_pow_le_pow_left₀ (by positivity : (4 : ℕ) ≠ 0) (Real.sqrt_nonneg (wordL2Energy w f))
  rw [wordSwapFourthNorm_pow_four _ _ hw]
  convert h using 1
  calc
    (√(wordL2Energy w f))^4 = ((√(wordL2Energy w f))^2)^2 := by ring
    _ = wordL2Energy w f * wordL2Energy w f := by rw [Real.sq_sqrt he, pow_two]

 
theorem wordSwapEnergy_smul_same (c : ℂ) :
    wordSwapEnergy w (c • f) (c • f) = ‖c‖^4 * wordSwapEnergy w f f := by
  rw [wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h (q : (I → S) × (I → S)) :
      (c • f) q.1 * (c • f) q.2 = c^2 * (f q.1 * f q.2) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hs :
      swapAverage (fun q => (c • f) q.1 * (c • f) q.2) p =
        c^2 * swapAverage (fun q => f q.1 * f q.2) p := by
    simp_rw [h]
    unfold swapAverage
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hs, norm_mul, Complex.norm_pow]
  ring

 
theorem wordSwapFourthNorm_smul (c : ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w (c • f) = ‖c‖ * wordSwapFourthNorm w f := by
  have h : wordSwapFourthNorm w (c • f)^4 = (‖c‖ * wordSwapFourthNorm w f)^4 := by
    rw [mul_pow, wordSwapFourthNorm_pow_four _ _ hw, wordSwapFourthNorm_pow_four _ _ hw,
      wordSwapEnergy_smul_same]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
      (mul_nonneg (norm_nonneg _) (wordSwapFourthNorm_nonneg _ _)) h.le
  · exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
      (wordSwapFourthNorm_nonneg _ _) h.ge

end Green17
end

-- Green17/SwapTrim.lean
section
open scoped BigOperators
namespace Green17

def splitProductTest {I J S : Type*}
    (a : (I → S) → ℂ) (b : (J → S) → ℂ) (x : (I ⊕ J) → S) : ℂ :=
  a (fun i => x (Sum.inl i)) * b (fun j => x (Sum.inr j))

theorem wordL2Energy_splitProduct {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ)
    (a : (I → S) → ℂ) (b : (J → S) → ℂ) :
    wordL2Energy w (splitProductTest a b) =
      wordL2Energy (fun i => w (Sum.inl i)) a * wordL2Energy (fun j => w (Sum.inr j)) b := by
  rw [wordL2Energy_split]
  unfold wordL2Energy
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [splitProductTest,Sum.elim_inl,Sum.elim_inr,norm_mul,mul_pow]
  ring

theorem one_rank_term_fourthNorm_le {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ)
    (a : (I → S) → ℂ) (b : (J → S) → ℂ) (c : ℝ)
    (hw : ∀ i s, 0 ≤ w i s) (hc : 0 ≤ c)
    (ha : wordL2Energy (fun i => w (Sum.inl i)) a = 1)
    (hb : wordL2Energy (fun j => w (Sum.inr j)) b = 1) :
    wordSwapFourthNorm w ((c:ℂ) • splitProductTest a b) ≤ c := by
  have h := wordSwapFourthNorm_le_L2 w (splitProductTest a b) hw
  rw [wordL2Energy_splitProduct, ha, hb, mul_one, Real.sqrt_one] at h
  rw [wordSwapFourthNorm_smul _ _ _ hw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  exact mul_le_of_le_one_right hc h

 
theorem trim_small_schmidt_coefficients {I J S K : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ) (T : Finset K) (η : ℝ)
    (hw : ∀ i s, 0 ≤ w i s) (hc : ∀ k ∈ T, 0 ≤ c k) (hη : 0 ≤ η)
    (ha : ∀ k ∈ T, wordL2Energy (fun i => w (Sum.inl i)) (a k) = 1)
    (hb : ∀ k ∈ T, wordL2Energy (fun j => w (Sum.inr j)) (b k) = 1) :
    let big := T.filter (fun k => η < c k)
    let P (k : K) := (c k : ℂ) • splitProductTest (a k) (b k)
    wordSwapFourthNorm w (f-(∑ k ∈ big,P k)) ≤
      wordSwapFourthNorm w (f-(∑ k ∈ T,P k)) + (T.card:ℝ)*η := by
  classical
  dsimp only
  let P (k : K) := (c k : ℂ) • splitProductTest (a k) (b k)
  let U := T.filter (fun k => ¬η < c k)
  let V := T.filter (fun k => η < c k)
  have hpart : (∑ k ∈ V,P k) + (∑ k ∈ U,P k) = ∑ k ∈ T,P k :=
    Finset.sum_filter_add_sum_filter_not T (fun k => η < c k) P
  have hsplit : f-(∑ k ∈ V,P k) =
      (f-(∑ k ∈ T,P k)) + (∑ k ∈ U,P k) := by
    rw [← hpart]
    abel
  have hterms : ∑ k ∈ U, wordSwapFourthNorm w (P k) ≤ (T.card:ℝ)*η := by
    calc
      _ ≤ ∑ k ∈ U, η := by
        apply Finset.sum_le_sum
        intro k hk
        have hkt : k ∈ T := (Finset.mem_filter.mp hk).1
        exact (one_rank_term_fourthNorm_le w _ _ _ hw (hc k hkt) (ha k hkt) (hb k hkt)).trans
          (le_of_not_gt (Finset.mem_filter.mp hk).2)
      _ = (U.card:ℝ)*η := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le T _) hη
  change wordSwapFourthNorm w (f-(∑ k ∈ V,P k)) ≤ _
  rw [hsplit]
  exact (wordSwapFourthNorm_add w _ _ hw).trans
    (add_le_add (le_refl _) ((wordSwapFourthNorm_sum_le w U P hw).trans hterms))

end Green17
end

-- Green17/SchmidtFactorBound.lean
section
open scoped BigOperators
namespace Green17

theorem weightedInner_take_component {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : K → A → ℂ) (c : K → ℂ)
    (h : ∀ i j, finiteWeightedInner u (v i) (v j) = if i = j then 1 else 0) (j : K) :
    finiteWeightedInner u (fun x => ∑ i, c i * v i x) (v j) = c j := by
  rw [finiteWeightedInner_sum_left]
  simp_rw [h]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem norm_finiteWeightedInner_le_of_bounded_of_unit {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) (B : ℝ)
    (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (hB : 0 ≤ B)
    (hf : ∀ a, ‖f a‖ ≤ B) (hg : ∑ a, w a * ‖g a‖^2 = 1) :
    ‖finiteWeightedInner w f g‖ ≤ B := by
  have hF : ∑ a, w a * ‖f a‖^2 ≤ B^2 := by
    calc
      _ ≤ ∑ a, w a * B^2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf a) 2) (hw a)
      _ = _ := by rw [← Finset.sum_mul,h1,one_mul]
  have H := norm_square_weighted_gram_le Finset.univ w f g (fun a _ => hw a)
  rw [hg,mul_one] at H
  exact le_of_pow_le_pow_left₀ two_ne_zero hB (H.trans hF)

theorem schmidt_exact_row_component {A B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (j : K) (x : A) :
    finiteWeightedInner v (F x) (b j) = (c j : ℂ) * a j x := by
  have h : F x = fun y => ∑ i, ((c i : ℂ)*a i x)*b i y := by
    funext y
    simpa only [mul_assoc] using hF x y
  rw [h]
  exact weightedInner_take_component v b _ hb j

theorem schmidt_exact_column_component {A B K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (j : K) (y : B) :
    finiteWeightedInner u (fun x => F x y) (a j) = (c j : ℂ) * b j y := by
  have h : (fun x => F x y) = fun x => ∑ i, ((c i : ℂ)*b i y)*a i x := by
    funext x
    rw [hF]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  exact weightedInner_take_component u a _ ha j

 
theorem schmidt_factor_sup_bound {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (hu₁ : ∑ x, u x = 1) (hv₁ : ∑ y, v y = 1)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (j : K) (hc : 0 < c j) (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x y, ‖F x y‖ ≤ M) :
    (∀ x, ‖a j x‖ ≤ M/c j) ∧ ∀ y, ‖b j y‖ ≤ M/c j := by
  have hnormA : (∑ x, u x * ‖a j x‖^2) = 1 := by
    have h := ha j j
    simp only [ite_true,finiteWeightedInner_self] at h
    exact_mod_cast h
  have hnormB : (∑ y, v y * ‖b j y‖^2) = 1 := by
    have h := hb j j
    simp only [ite_true,finiteWeightedInner_self] at h
    exact_mod_cast h
  constructor
  · intro x
    have H := norm_finiteWeightedInner_le_of_bounded_of_unit v (F x) (b j) M hv hv₁ hM (fun y => hBound x y) hnormB
    rw [schmidt_exact_row_component v F a b c hb hF j x, norm_mul, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hc.le] at H
    apply (le_div_iff₀ hc).2
    simpa only [mul_comm (‖a j x‖)] using H
  · intro y
    have H := norm_finiteWeightedInner_le_of_bounded_of_unit u (fun x => F x y) (a j)
      M hu hu₁ hM (fun x => hBound x y) hnormA
    rw [schmidt_exact_column_component u F a b c ha hF j y, norm_mul, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hc.le] at H
    apply (le_div_iff₀ hc).2
    simpa only [mul_comm (‖b j y‖)] using H

end Green17
end

-- Green17/LowResidualArithmetic.lean
section
open scoped BigOperators
namespace Green17

 
theorem small_off_diagonal_select {K : Type*} [Fintype K]
    (p A : K → ℝ) (q δ : ℝ) (hq : 0 < q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1-δ) (hp₁ : ∑ i, p i ≤ 1)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 1)
    (hdiag : (1-δ/3)*q ≤ ∑ i, p i^2 * A i) :
    ∃ i, δ*q/10 < p i ∧ (1+δ/2)*q ≤ A i := by
  by_contra! hn
  let U := δ*q/10 + (1-δ)*(1+δ/2)*q
  have hsmall : 0 ≤ δ*q/10 := by positivity
  have hlarge : 0 ≤ (1-δ)*(1+δ/2)*q := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁) (by linarith)) hq.le
  have hU : 0 ≤ U := add_nonneg hsmall hlarge
  have hloc (i : K) : p i ^ 2 * A i ≤ U*p i := by
    by_cases h : δ*q/10 < p i
    · have hA' : A i ≤ (1+δ/2)*q := (hn i h).le
      have hh := mul_le_mul (hp i).2 hA' (hA i).1 (sub_nonneg.mpr hδ₁)
      have ht : p i*A i ≤ U := by
        linarith [show U = δ*q/10 + (1-δ)*((1+δ/2)*q) by dsimp [U]; ring]
      calc
        _ = (p i*A i)*p i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (hp i).1
    · have hp' : p i ≤ δ*q/10 := le_of_not_gt h
      have hh := mul_le_mul hp' (hA i).2 (hA i).1 hsmall
      have ht : p i*A i ≤ U := by
        dsimp only [U]
        linarith
      calc
        _ = (p i*A i)*p i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (hp i).1
  have hsum : (∑ i, p i^2*A i) ≤ U := by
    calc
      _ ≤ ∑ i, U*p i := Finset.sum_le_sum fun i _ => hloc i
      _ = U*(∑ i,p i) := by rw [Finset.mul_sum]
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₁ hU
  have hex : (1-δ/3)*q - U = (δ/15+δ^2/2)*q := by dsimp only [U]; ring
  have hpos : 0 < (δ/15+δ^2/2)*q := by positivity
  linarith

 
theorem low_residual_diagonal_bound {q δ d m : ℝ}
    (hm : m ≤ δ*q/4) (h : (1-δ/12)*q ≤ d+m) :
    (1-δ/3)*q ≤ d := by nlinarith

 
theorem low_residual_phase_bound {q δ d m : ℝ}
    (hm : δ*q/4 ≤ m) (h : (1-δ/12)*q ≤ d+m) :
    (1+δ/6)*q ≤ d+2*m := by nlinarith

 
theorem dominant_product_gain {q a b : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 981/1000) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hprod : (99:ℝ)/100*q ≤ a*b) :
    (1001:ℝ)/1000*q ≤ a ∨ (1001:ℝ)/1000*q ≤ b := by
  by_contra! hn
  have H := mul_le_mul hn.1.le hn.2.le hb (by positivity)
  have hqSq := mul_le_mul_of_nonneg_left hq₁ hq.le
  have H' : ((1001:ℝ)/1000*q)*((1001:ℝ)/1000*q) < (99:ℝ)/100*q := by
    nlinarith
  exact H'.not_ge (hprod.trans H)

end Green17
end

-- Green17/DominantSchmidtGain.lean
section
namespace Green17

theorem wordSwapFourthNorm_sub_lower {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w f - wordSwapFourthNorm w (f-g) ≤ wordSwapFourthNorm w g := by
  have h := wordSwapFourthNorm_add w g (f-g) hw
  have H : g+(f-g) = f := by abel
  rw [H] at h
  linarith

 
theorem dominant_rank_component_swap_gain {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : (I → S) → ℂ) (b : (J → S) → ℂ) (c : ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hc : c^2 ≤ 1) (hq : 0 < wordSwapEnergy w f f) (hq₁ : wordSwapEnergy w f f ≤ 981/1000)
    (herr : wordL2Energy w (f-(c:ℂ) • splitProductTest a b) ≤ (wordSwapFourthNorm w f/1000)^2) :
    (1001:ℝ)/1000*wordSwapEnergy w f f ≤ wordSwapEnergy (fun i => w (Sum.inl i)) a a ∨
      (1001:ℝ)/1000*wordSwapEnergy w f f ≤ wordSwapEnergy (fun j => w (Sum.inr j)) b b := by
  let F := (c:ℂ) • splitProductTest a b
  let q := wordSwapEnergy w f f
  let A := wordSwapEnergy (fun i => w (Sum.inl i)) a a
  let B := wordSwapEnergy (fun j => w (Sum.inr j)) b b
  let n := wordSwapFourthNorm w f
  have hn : 0 ≤ n := wordSwapFourthNorm_nonneg _ _
  have hroot : wordSwapFourthNorm w (f-F) ≤ n/1000 := by
    refine (wordSwapFourthNorm_le_L2 w (f-F) hw).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨div_nonneg hn (by norm_num),herr⟩
  have hterm : (999:ℝ)/1000*n ≤ wordSwapFourthNorm w F := by
    have h := wordSwapFourthNorm_sub_lower w f F hw
    change n - wordSwapFourthNorm w (f-F) ≤ _ at h
    linarith
  have hterm4 := pow_le_pow_left₀ (mul_nonneg (by norm_num : 0 ≤ (999:ℝ)/1000) hn) hterm 4
  rw [wordSwapFourthNorm_pow_four _ _ hw,mul_pow,wordSwapFourthNorm_pow_four _ _ hw] at hterm4
  have hF : wordSwapEnergy w F F = c^4*(A*B) := by
    have hfun : F = fun x => (c:ℂ) * splitProductTest a b x := rfl
    rw [hfun,wordSwapEnergy_scale]
    congr 1
    exact wordSwapEnergy_tensor_word w a b
  rw [hF] at hterm4
  have hA : 0 ≤ A := wordSwapEnergy_nonneg _ _ _ (fun i x => hw (Sum.inl i) x)
  have hB : 0 ≤ B := wordSwapEnergy_nonneg _ _ _ (fun j x => hw (Sum.inr j) x)
  have hc₄ : c^4 ≤ 1 := by
    have h := pow_le_pow_left₀ (sq_nonneg c) hc 2
    simpa only [← pow_mul,one_pow] using h
  have hmain : (99:ℝ)/100*q ≤ A*B := by
    calc
      _ ≤ ((999:ℝ)/1000)^4*q := mul_le_mul_of_nonneg_right (by norm_num) hq.le
      _ ≤ c^4*(A*B) := hterm4
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₄ (mul_nonneg hA hB)
  exact dominant_product_gain hq hq₁ hA hB hmain

end Green17
end

-- Green17/LowResidualSpectrum.lean
section
open scoped BigOperators
namespace Green17

theorem approx_swap_lower {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f F : (I → S) → ℂ) (δ : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (_hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : wordSwapFourthNorm w (f-F) ≤ (δ/48)*wordSwapFourthNorm w f) :
    (1-δ/12)*wordSwapEnergy w f f ≤ wordSwapEnergy w F F := by
  let t := δ/48
  let n := wordSwapFourthNorm w f
  have ht : 0 ≤ 1-t := by dsimp [t]; linarith
  have h := wordSwapFourthNorm_sub_lower w f F hw
  have hN : (1-t)*n ≤ wordSwapFourthNorm w F := by
    change n - wordSwapFourthNorm w (f-F) ≤ _ at h
    change wordSwapFourthNorm w (f-F) ≤ t*n at hsmall
    nlinarith
  have hh := pow_le_pow_left₀ (mul_nonneg ht (wordSwapFourthNorm_nonneg w f)) hN 4
  change ((1-t)*wordSwapFourthNorm w f)^4 ≤ _ at hh
  rw [mul_pow, wordSwapFourthNorm_pow_four _ _ hw, wordSwapFourthNorm_pow_four _ _ hw] at hh
  have h4 : 1-δ/12 ≤ (1-t)^4 := by
    have hpos : 0 ≤ t^2*((t-2)^2+2) := mul_nonneg (sq_nonneg t) (by positivity)
    have hid : (1-t)^4-(1-4*t) = t^2*((t-2)^2+2) := by ring
    have ht' : 4*t = δ/12 := by dsimp [t]; ring
    nlinarith
  exact (mul_le_mul_of_nonneg_right h4 (wordSwapEnergy_nonneg w f f hw)).trans hh

noncomputable def spectralDiagonal {K : Type*} [Fintype K]
    (p : K → ℝ) (A : K → K → ℝ) : ℝ :=
  ∑ i, p i^2*A i i

noncomputable def spectralOffDiagonal {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (A : K → K → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else p i*p j*A i j

theorem spectral_sum_split {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (A : K → K → ℝ) :
    (∑ i, ∑ j, p i*p j*A i j) = spectralDiagonal p A+spectralOffDiagonal p A := by
  unfold spectralDiagonal spectralOffDiagonal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j, ((if i = j then p i^2*A i i else 0) +
          (if i = j then 0 else p i*p j*A i j)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp [pow_two]
      · simp [h]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

 
theorem low_residual_spectral_alternatives {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (A : K → K → ℝ) (q δ : ℝ)
    (hq : 0 < q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1-δ) (hp₁ : ∑ i, p i ≤ 1)
    (hA : ∀ i, 0 ≤ A i i ∧ A i i ≤ 1)
    (ht : (1-δ/12)*q ≤ ∑ i, ∑ j, p i*p j*A i j) :
    (∃ i, δ*q/10 < p i ∧ (1+δ/2)*q ≤ A i i) ∨
      (1+δ/6)*q ≤ spectralDiagonal p A+2*spectralOffDiagonal p A := by
  rw [spectral_sum_split] at ht
  by_cases h : spectralOffDiagonal p A ≤ δ*q/4
  · left
    exact small_off_diagonal_select p (fun i => A i i) q δ hq hδ hδ₁ hp hp₁ hA
      (low_residual_diagonal_bound h ht)
  · right
    exact low_residual_phase_bound (le_of_lt (lt_of_not_ge h)) ht

 
theorem low_residual_word_spectrum {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f F : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ) (δ : ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ j, wordL2Energy (fun i => w (Sum.inr i)) (b j) = 1)
    (hF : ∀ x, F x = ∑ k, (c k : ℂ) * a k (fun i => x (Sum.inl i)) * b k (fun j => x (Sum.inr j)))
    (hd : 0 < δ) (hd₁ : δ ≤ 1) (hq : 0 < wordSwapEnergy w f f)
    (hc : ∀ j, c j^2 ≤ 1-δ) (hc₁ : ∑ j, c j^2 ≤ 1)
    (hsmall : wordSwapFourthNorm w (f-F) ≤ (δ/48)*wordSwapFourthNorm w f) :
    let p (i : K) := c i^2
    let E (i j : K) := wordSwapEnergy (fun t => w (Sum.inr t)) (b i) (b j)
    let q := wordSwapEnergy w f f
    (∃ i, δ*q/10 < p i ∧ (1+δ/2)*q ≤ E i i) ∨
      (1+δ/6)*q ≤ spectralDiagonal p E+2*spectralOffDiagonal p E := by
  dsimp only
  let w' (j : J) := w (Sum.inr j)
  have h0 (j x) : 0 ≤ w' j x := hw (Sum.inr j) x
  have hl (j : K) : 0 ≤ wordSwapEnergy w' (b j) (b j) ∧ wordSwapEnergy w' (b j) (b j) ≤ 1 := by
    refine ⟨wordSwapEnergy_nonneg _ _ _ h0,?_⟩
    have H := wordSwapEnergy_le_norm_products w' (b j) (b j) h0
    change wordSwapEnergy w' (b j) (b j) ≤ wordL2Energy w' (b j)*wordL2Energy w' (b j) at H
    have hnorm : wordL2Energy w' (b j) = 1 := hb j
    simpa only [hnorm,mul_one] using H
  apply low_residual_spectral_alternatives (fun i => c i^2)
    (fun i j => wordSwapEnergy w' (b i) (b j)) (wordSwapEnergy w f f) δ hq hd hd₁
    (fun j => ⟨sq_nonneg _,hc j⟩) hc₁ hl
  exact (approx_swap_lower w f F δ hw hd.le hd₁ hsmall).trans
    (wordSwapEnergy_le_one_sided_schmidt w F a b c hw ha hF)

end Green17
end

-- Green17/SchmidtCombinedProbe.lean
section
open scoped BigOperators
namespace Green17

theorem finiteWeightedInner_sum_right {A K : Type*} [Fintype A] [Fintype K]
    (w : A → ℝ) (f : A → ℂ) (g : K → A → ℂ) (c : K → ℂ) :
    finiteWeightedInner w f (fun x => ∑ k, c k * g k x) =
      ∑ k, star (c k) * finiteWeightedInner w f (g k) := by
  unfold finiteWeightedInner
  simp only [star_sum,star_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

 
theorem schmidt_combined_column_probe {A B K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ)
    (c : K → ℝ) (d : K → ℂ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hf : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (y : B) :
    finiteWeightedInner u (fun x => F x y) (fun x => ∑ i, d i*a i x) =
      ∑ i, (star (d i)*(c i:ℂ)) * b i y := by
  rw [finiteWeightedInner_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [schmidt_exact_column_component u F a b c ha hf i y]
  ring

 
theorem schmidt_combined_restriction_probe {A B K Z : Type*}
    [Fintype A] [Fintype K] [DecidableEq K] [Fintype Z]
    (u : A → ℝ) (v : Z → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ)
    (c : K → ℝ) (d : K → ℂ) (κ : Z → B) (P : Z → ℂ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hf : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) :
    finiteWeightedInner (fun p : A × Z => u p.1 * v p.2)
      (fun p => F p.1 (κ p.2)) (fun p => (∑ i, d i*a i p.1)*P p.2) =
      finiteWeightedInner v (fun z => ∑ i, (star (d i)*(c i:ℂ))*b i (κ z)) P := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  rw [← schmidt_combined_column_probe u F a b c d ha hf (κ z)]
  unfold finiteWeightedInner
  conv_rhs => rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Complex.ofReal_mul,star_mul]
  ring

end Green17
end

-- Green17/PhaseProbeBounds.lean
section
open scoped BigOperators
namespace Green17

theorem weighted_linear_combination_bound {A K : Type*} [Fintype K]
    (a : K → A → ℂ) (c : K → ℂ) (M : ℝ) (hM : ∀ k x, ‖c k‖*‖a k x‖ ≤ M)
    (x : A) :
    ‖∑ i, c i*a i x‖ ≤ (Fintype.card K : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖c i*a i x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : K, M := Finset.sum_le_sum fun i _ => by
      simpa only [norm_mul] using hM i x
    _ = _ := by simp [nsmul_eq_mul]

 
theorem retained_phase_right_bounds {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (w : A → ℝ) (b : K → A → ℂ) (c : K → ℝ) (β : K → ℂ) (M : ℝ)
    (hb : ∀ i j, finiteWeightedInner w (b i) (b j) = if i=j then 1 else 0)
    (hc : ∀ i, 0 < c i) (hβ : ∀ i, ‖β i‖ = 1) (hc₁ : ∑ i, c i^2 ≤ 1)
    (hM : ∀ i x, ‖b i x‖ ≤ M/c i) :
    let H (x : A) := ∑ i, ((c i:ℂ)*β i)*b i x
    (∑ x, w x * ‖H x‖^2) ≤ 1 ∧ ∀ x, ‖H x‖ ≤ (Fintype.card K:ℝ)*M := by
  dsimp only
  constructor
  · rw [weighted_orthonormal_sum_norm_sq _ _ _ hb]
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hβ,mul_one,sq_abs] using hc₁
  · intro x
    apply weighted_linear_combination_bound _ _ M _ x
    intro i y
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc i).le,hβ,mul_one]
    exact (mul_le_mul_of_nonneg_left (hM i y) (hc i).le).trans_eq
      (mul_div_cancel₀ M (hc i).ne')

 
theorem retained_phase_left_bounds {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    [Nonempty K] (w : A → ℝ) (a : K → A → ℂ) (β : K → ℂ) (L : ℝ)
    (ha : ∀ i j, finiteWeightedInner w (a i) (a j) = if i=j then 1 else 0)
    (hβ : ∀ i, ‖β i‖ = 1) (_hL : 0 ≤ L) (hBound : ∀ i x, ‖a i x‖ ≤ L) :
    let n := (Fintype.card K : ℝ)
    let G (x : A) := ∑ i, (((√n)⁻¹ : ℝ):ℂ)*star (β i)*a i x
    (∑ x, w x*‖G x‖^2) = 1 ∧ ∀ x, ‖G x‖ ≤ (Fintype.card K:ℝ)*L := by
  dsimp only
  let n := (Fintype.card K : ℝ)
  let d (i : K) := (((√n)⁻¹ : ℝ):ℂ)*star (β i)
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hn₁ : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
  have hs : 0 < √n := Real.sqrt_pos.mpr hn
  have hd (i : K) : ‖d i‖ = (√n)⁻¹ := by
    simp only [d,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le),norm_star,hβ,mul_one]
  constructor
  · change (∑ x, w x * ‖∑ i, d i*a i x‖^2) = _
    rw [weighted_orthonormal_sum_norm_sq _ _ _ ha]
    simp only [hd,inv_pow,Real.sq_sqrt hn.le,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,mul_inv_cancel₀ hn.ne']
  · intro x
    change ‖∑ i, d i*a i x‖ ≤ _
    apply weighted_linear_combination_bound _ _ L _ x
    intro i y
    rw [hd]
    have H : 1 ≤ √n := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn₁
    exact (mul_le_mul (inv_le_one_of_one_le₀ H) (hBound i y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Green17
end
