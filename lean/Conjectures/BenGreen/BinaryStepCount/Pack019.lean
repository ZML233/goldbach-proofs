import Mathlib.Data.Finset.Sum
import Conjectures.BenGreen.BinaryStepCount.Pack010

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/MaskRectangle.lean
section
open scoped BigOperators
namespace Green17

 
def maskWords {I S : Type*} [DecidableEq I] (m : Finset I) :
    (I → S) ≃ (({i : I // i ∈ m} → S) × ({i : I // i ∉ m} → S)) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun ab i := if h : i ∈ m then ab.1 ⟨i,h⟩ else ab.2 ⟨i,h⟩
  left_inv x := by funext i; by_cases h : i ∈ m <;> simp [h]
  right_inv ab := by apply Prod.ext <;> funext i <;> simp [i.2]

theorem maskWords_exchange {I S : Type*} [DecidableEq I] (m : Finset I) (x y : I → S) :
    maskWords m (exchange m x y) = ((maskWords m y).1, (maskWords m x).2) := by
  apply Prod.ext <;> funext i <;> simp [maskWords, exchange, i.2]

theorem maskWords_product_weight {I S : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (x : I → S) :
    (∏ i : {i : I // i ∈ m}, w i.1 ((maskWords m x).1 i)) *
      (∏ i : {i : I // i ∉ m}, w i.1 ((maskWords m x).2 i)) = ∏ i, w i (x i) := by
  simp only [maskWords, Equiv.coe_fn_mk]
  convert Fintype.prod_subtype_mul_prod_subtype (· ∈ m) (fun i => w i (x i)) using 2;
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)

 
def rectPairEquiv (X Y : Type*) : ((X × Y) × (X × Y)) ≃
    ((X × X) × (Y × Y)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

 
theorem rectBox_eq_pairs {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f₁ f₂ f₃ f₄ : X → Y → ℂ) :
    rectBox u v f₁ f₂ f₃ f₄ =
      ∑ p : (X × X) × (Y × Y),
        ((u p.1.1 * u p.1.2 * v p.2.1 * v p.2.2 : ℝ) : ℂ) *
          (f₁ p.1.1 p.2.1 * f₂ p.1.2 p.2.2 *
            star (f₃ p.1.2 p.2.1 * f₄ p.1.1 p.2.2)) := by
  classical
  have hs (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  rw [Fintype.sum_prod_type]
  unfold rectBox
  apply Finset.sum_congr rfl
  intro p _
  simp only [Fintype.sum_prod_type, rectGram, star_sum, star_mul, star_star, hs,
    Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro y' _
  ring

 
noncomputable def maskWeight {I S : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (x : {i : I // i ∈ m} → S) : ℝ :=
  ∏ i, w i.1 (x i)

 
noncomputable def outsideWeight {I S : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (x : {i : I // i ∉ m} → S) : ℝ :=
  ∏ i, w i.1 (x i)

def splitFn {I S : Type*} [DecidableEq I] (m : Finset I)
    (f : (I → S) → ℂ) (x : {i : I // i ∈ m} → S) (y : {i : I // i ∉ m} → S) : ℂ :=
  f ((maskWords m).symm (x,y))

 
theorem fixedMask_eq_rectBox {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) :
    (∑ p : (I → S) × (I → S), (((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ) : ℂ) *
      (f₁ p.1 * f₂ p.2 * star (f₃ (exchange m p.1 p.2) * f₄ (exchange m p.2 p.1)))) =
      rectBox (maskWeight m w) (outsideWeight m w)
        (splitFn m f₁) (splitFn m f₂) (splitFn m f₃) (splitFn m f₄) := by
  rw [rectBox_eq_pairs]
  let e := ((maskWords (S := S) m).prodCongr (maskWords (S := S) m)).trans (rectPairEquiv _ _)
  apply Fintype.sum_equiv e
  intro p
  simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, rectPairEquiv, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd]
  have h (x y : I → S) :
      (maskWords m).symm ((maskWords m y).1,(maskWords m x).2) = exchange m x y := by
    rw [← maskWords_exchange, Equiv.symm_apply_apply]
  have hs (x : I → S) : exchange m x x = x := by funext i; simp [exchange]
  simp only [splitFn, Prod.mk.eta, h, hs]
  congr 1
  congr 1
  calc
    _ = (maskWeight m w (maskWords m p.1).1 * outsideWeight m w (maskWords m p.1).2) *
        (maskWeight m w (maskWords m p.2).1 * outsideWeight m w (maskWords m p.2).2) := by
          rw [maskWeight, outsideWeight, maskWords_product_weight,
            maskWeight, outsideWeight, maskWords_product_weight]
    _ = _ := by ring

theorem rectBox_repeated_eq_energy {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ) :
    rectBox u v f g f g =
      (rectEnergy v u (Function.swap f) (Function.swap g) : ℂ) := by
  rw [rectEnergy_cast_eq_column, rectBox, Fintype.sum_prod_type]

 
noncomputable def maskEnergy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) : ℝ :=
  rectEnergy (outsideWeight m w) (maskWeight m w)
    (Function.swap (splitFn m f)) (Function.swap (splitFn m g))

theorem maskEnergy_nonneg {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) :
    0 ≤ maskEnergy m w f g :=
  rectEnergy_nonneg _ _ _ _ fun _ => Finset.prod_nonneg fun i _ => hw i.1 _

theorem maskEnergy_mixed_sq_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) :
    maskEnergy m w f g ^ 2 ≤ maskEnergy m w f f * maskEnergy m w g g :=
  rectEnergy_mixed_sq_le _ _ _ _
    (fun _ => Finset.prod_nonneg fun i _ => hw i.1 _)
    (fun _ => Finset.prod_nonneg fun i _ => hw i.1 _)

theorem fixedMask_repeated_eq_energy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    (∑ p : (I → S) × (I → S), (((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ) : ℂ) *
      (f p.1 * g p.2 * star (f (exchange m p.1 p.2) * g (exchange m p.2 p.1)))) =
      (maskEnergy m w f g : ℂ) := by
  rw [fixedMask_eq_rectBox, rectBox_repeated_eq_energy, maskEnergy]

 
theorem maskEnergy_average_mixed_sq_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (M : Finset (Finset I)) (a : Finset I → ℝ)
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (ha : ∀ m ∈ M, 0 ≤ a m)
    (hw : ∀ i x, 0 ≤ w i x) :
    (∑ m ∈ M, a m * maskEnergy m w f g) ^ 2 ≤
      (∑ m ∈ M, a m * maskEnergy m w f f) *
      (∑ m ∈ M, a m * maskEnergy m w g g) :=
  sum_sq_le_sum_mul_sum_of_pointwise M a _ _ _ ha
    (fun m _ => maskEnergy_nonneg m w f g hw)
    (fun m _ => maskEnergy_nonneg m w f f hw)
    (fun m _ => maskEnergy_nonneg m w g g hw)
    (fun m _ => maskEnergy_mixed_sq_le m w f g hw)

 
noncomputable def wordSwapEnergy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) : ℝ :=
  (∑ m : Finset I, maskEnergy m w f g) / (Fintype.card (Finset I) : ℝ)

theorem swapRank_gram_eq_energy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    (∑ p : (I → S) × (I → S),
      (((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ) : ℂ) *
        (f p.1 * g p.2 * star (swapAverage (fun q => f q.1 * g q.2) p))) =
      (wordSwapEnergy w f g : ℂ) := by
  let W (p : (I → S) × (I → S)) : ℂ :=
    ((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ)
  let N : ℂ := Fintype.card (Finset I)
  let K (p : (I → S) × (I → S)) (m : Finset I) :=
    W p * (f p.1 * g p.2 * star (f (exchange m p.1 p.2) * g (exchange m p.2 p.1)))
  calc
    _ = (∑ p, ∑ m, K p m) / N := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [swapAverage, star_div₀, star_natCast, star_sum, exchangePair, W, N, K,
        ← Finset.mul_sum]
      ring
    _ = (∑ m : Finset I, (maskEnergy m w f g : ℂ)) / N := by
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun m _ => fixedMask_repeated_eq_energy m w f g
    _ = _ := by
      simp only [wordSwapEnergy, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, N]

 
theorem wordSwapEnergy_mixed_sq_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x) :
    wordSwapEnergy w f g ^ 2 ≤ wordSwapEnergy w f f * wordSwapEnergy w g g := by
  have h := maskEnergy_average_mixed_sq_le Finset.univ (fun _ => 1) w f g
    (fun _ _ => zero_le_one) hw
  simp only [one_mul] at h
  unfold wordSwapEnergy
  rw [div_pow, div_mul_div_comm, ← pow_two (Fintype.card (Finset I) : ℝ)]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

 
theorem wordSwapEnergy_eq_gram_sq {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    wordSwapEnergy w f g =
      ∑ p : (I → S) × (I → S),
        ((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i))) *
          ‖swapAverage (fun q => f q.1 * g q.2) p‖ ^ 2 := by
  let W (p : (I → S) × (I → S)) := (∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i))
  let F (p : (I → S) × (I → S)) := f p.1 * g p.2
  have hw (m : Finset I) (p : (I → S) × (I → S)) : W (exchangePair m p) = W p := by
    simp only [W, ← Finset.prod_mul_distrib]
    exact prod_pair_weight_exchange_invariant w m p
  apply Complex.ofReal_injective
  rw [← swapRank_gram_eq_energy]
  change (∑ p, (W p : ℂ) * (F p * star (swapAverage F p))) =
    ((∑ p, W p * ‖swapAverage F p‖ ^ 2 : ℝ) : ℂ)
  rw [swap_inner_eq_gram W F F hw]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ring

end Green17
end

-- Green17/SwapFour.lean
section
open scoped BigOperators
namespace Green17

 
noncomputable def wordSwapFour {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) : ℂ :=
  ∑ p : (I → S) × (I → S), (((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ) : ℂ) *
    (f₁ p.1 * f₂ p.2 * star (swapAverage (fun q => f₃ q.1 * f₄ q.2) p))

theorem wordSwapEnergy_nonneg {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    0 ≤ wordSwapEnergy w f g := by
  unfold wordSwapEnergy
  exact div_nonneg (Finset.sum_nonneg fun m _ => maskEnergy_nonneg m w f g hw) (Nat.cast_nonneg _)

theorem wordSwapFour_repeated {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    wordSwapFour w f g f g = (wordSwapEnergy w f g : ℂ) :=
  swapRank_gram_eq_energy w f g

 
theorem wordSwapFour_sq_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    ‖wordSwapFour w f₁ f₂ f₃ f₄‖ ^ 2 ≤
      wordSwapEnergy w f₁ f₂ * wordSwapEnergy w f₃ f₄ := by
  let W (p : (I → S) × (I → S)) := (∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i))
  have hi (s : Finset I) (p : (I → S) × (I → S)) : W (exchangePair s p) = W p := by
    simp only [W, ← Finset.prod_mul_distrib]
    exact prod_pair_weight_exchange_invariant w s p
  have hn (p : (I → S) × (I → S)) : 0 ≤ W p :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i (p.1 i))
      (Finset.prod_nonneg fun i _ => hw i (p.2 i))
  rw [wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq]
  exact swap_inner_cauchy_schwarz W (fun p => f₁ p.1 * f₂ p.2) (fun p => f₃ p.1 * f₄ p.2) hi hn

 
theorem wordSwapFour_fourth_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    ‖wordSwapFour w f₁ f₂ f₃ f₄‖ ^ 4 ≤
      wordSwapEnergy w f₁ f₁ * wordSwapEnergy w f₂ f₂ *
        (wordSwapEnergy w f₃ f₃ * wordSwapEnergy w f₄ f₄) := by
  calc
    _ = (‖wordSwapFour w f₁ f₂ f₃ f₄‖ ^ 2) ^ 2 := by ring
    _ ≤ (wordSwapEnergy w f₁ f₂ * wordSwapEnergy w f₃ f₄) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (wordSwapFour_sq_le w f₁ f₂ f₃ f₄ hw) 2
    _ = wordSwapEnergy w f₁ f₂ ^ 2 * wordSwapEnergy w f₃ f₄ ^ 2 := by rw [mul_pow]
    _ ≤ _ := mul_le_mul (wordSwapEnergy_mixed_sq_le w f₁ f₂ hw)
      (wordSwapEnergy_mixed_sq_le w f₃ f₄ hw) (sq_nonneg _)
      (mul_nonneg (wordSwapEnergy_nonneg w f₁ f₁ hw) (wordSwapEnergy_nonneg w f₂ f₂ hw))

end Green17
end

-- Green17/SwapRestrictionBound.lean
section
open scoped BigOperators
namespace Green17

 
theorem wordSwapFour_restriction_sum_le {I S Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [Fintype Y] (w : I → S → ℝ) (μ : ((Y × Y) × (Y × Y)) → ℝ)
    (v : Y → ℝ) (f : Y → (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x)
    (hμ : ∀ p, 0 ≤ μ p)
    (h₁ : ∀ H : Y × Y → ℝ, (∑ p, μ p * H p.1) =
      ∑ p : Y × Y, v p.1 * v p.2 * H p)
    (h₂ : ∀ H : Y × Y → ℝ, (∑ p, μ p * H p.2) =
      ∑ p : Y × Y, v p.1 * v p.2 * H p) :
    ‖∑ p, (μ p : ℂ) * wordSwapFour w (f p.1.1) (f p.1.2) (f p.2.1) (f p.2.2)‖ ≤
      (∑ y, v y * √(wordSwapEnergy w (f y) (f y))) ^ 2 := by
  let E (y : Y) := wordSwapEnergy w (f y) (f y)
  let R (p : Y × Y) := √(E p.1) * √(E p.2)
  let A (p : (Y × Y) × (Y × Y)) :=
    ‖wordSwapFour w (f p.1.1) (f p.1.2) (f p.2.1) (f p.2.2)‖
  have hr (p : Y × Y) : 0 ≤ R p := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hra (p : (Y × Y) × (Y × Y)) : A p ^ 2 ≤ R p.1 * R p.2 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (hr p.1) (hr p.2))
    change (A p ^ 2) ^ 2 ≤ (R p.1 * R p.2) ^ 2
    calc
      _ = A p ^ 4 := by ring
      _ ≤ E p.1.1 * E p.1.2 * (E p.2.1 * E p.2.2) :=
        wordSwapFour_fourth_le w _ _ _ _ hw
      _ = _ := by
        have hsq (y : Y) : √(E y) ^ 2 = E y := Real.sq_sqrt (wordSwapEnergy_nonneg w _ _ hw)
        simp only [R, mul_pow, hsq]
  have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ μ A
    (fun p => R p.1) (fun p => R p.2) (fun p _ => hμ p) (fun p _ => norm_nonneg _)
    (fun p _ => hr p.1) (fun p _ => hr p.2) (fun p _ => hra p)
  have hprod : (∑ p : Y × Y, v p.1 * v p.2 * R p) =
      (∑ y, v y * √(E y)) ^ 2 := by
    rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [R]
    ring
  rw [h₁ R, h₂ R, hprod] at hcs
  have hb : ∑ p, μ p * A p ≤ (∑ y, v y * √(E y)) ^ 2 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg _)
    simpa only [pow_two] using hcs
  refine (norm_sum_le _ _).trans ?_
  convert hb using 1
  apply Finset.sum_congr rfl
  intro p _
  simp [A, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ p)]

end Green17
end

-- Green17/SwapJoint.lean
section
open scoped BigOperators
namespace Green17

noncomputable def coordinatePairMass {I S : Type*} [Fintype I]
    (w : I → S → ℝ) (p : (I → S) × (I → S)) : ℝ :=
  (∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i))

 
noncomputable def swapJointMean {I S A : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Field A] (w : ((I → S) × (I → S)) → A)
    (h : ((I → S) × (I → S)) → ((I → S) × (I → S)) → A) : A :=
  (∑ m : Finset I, ∑ p, w p * h p (exchangePair m p)) / (Fintype.card (Finset I) : A)

theorem swapJointMean_first {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : ((I → S) × (I → S)) → ℝ) (H : ((I → S) × (I → S)) → ℝ) :
    swapJointMean w (fun p _ => H p) = ∑ p, w p * H p := by
  unfold swapJointMean
  have hN : (Fintype.card (Finset I) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hN

theorem coordinatePairMass_exchange {I S : Type*} [Fintype I] [DecidableEq I]
    (w : I → S → ℝ) (m : Finset I) (p : (I → S) × (I → S)) :
    coordinatePairMass w (exchangePair m p) = coordinatePairMass w p := by
  simp only [coordinatePairMass, ← Finset.prod_mul_distrib]
  exact prod_pair_weight_exchange_invariant w m p

theorem swapJointMean_second {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (H : ((I → S) × (I → S)) → ℝ) :
    swapJointMean (coordinatePairMass w) (fun _ p => H p) =
      ∑ p, coordinatePairMass w p * H p := by
  have h (m : Finset I) :
      (∑ p, coordinatePairMass w p * H (exchangePair m p)) =
      ∑ p, coordinatePairMass w p * H p := by
    apply Fintype.sum_equiv ((exchangePair_involutive (S := S) m).toPerm _)
    intro p
    change coordinatePairMass w p * H (exchangePair m p) =
      coordinatePairMass w (exchangePair m p) * H (exchangePair m p)
    rw [coordinatePairMass_exchange]
  have hfirst := swapJointMean_first (coordinatePairMass w) H
  unfold swapJointMean at hfirst ⊢
  simp_rw [h]
  exact hfirst

 
noncomputable def swapJointWeight {I S A : Type*} [Fintype I] [DecidableEq I]
    [Field A] (w : ((I → S) × (I → S)) → A)
    (p : ((I → S) × (I → S)) × ((I → S) × (I → S))) : A := by
  classical
  exact (∑ m : Finset I, if p.2 = exchangePair m p.1 then w p.1 else 0) /
    (Fintype.card (Finset I) : A)

theorem swapJointWeight_nonneg {I S : Type*} [Fintype I] [DecidableEq I]
    (w : ((I → S) × (I → S)) → ℝ) (hw : ∀ p, 0 ≤ w p) (p) :
    0 ≤ swapJointWeight w p := by
  classical
  unfold swapJointWeight
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun m _ => by split <;> simp [hw]

theorem swapJointMean_eq_mass_sum {I S A : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [Field A] (w : ((I → S) × (I → S)) → A)
    (H : ((I → S) × (I → S)) → ((I → S) × (I → S)) → A) :
    swapJointMean w H = ∑ p, swapJointWeight w p * H p.1 p.2 := by
  classical
  let N : A := Fintype.card (Finset I)
  calc
    _ = (∑ m : Finset I, ∑ p, ∑ q,
        (if q = exchangePair m p then w p else 0) * H p q) / N := by
      unfold swapJointMean
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p _
      simp [ite_mul]
    _ = (∑ p, ∑ q, ∑ m : Finset I,
        (if q = exchangePair m p then w p else 0) * H p q) / N := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := by
      unfold swapJointWeight
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [← Finset.sum_mul, div_eq_mul_inv]
      ring

theorem swapJointWeight_complex {I S : Type*} [Fintype I] [DecidableEq I]
    (w : ((I → S) × (I → S)) → ℝ) (p) :
    swapJointWeight (fun x => (w x : ℂ)) p = ((swapJointWeight (A := ℝ) w p : ℝ) : ℂ) := by
  classical
  simp only [swapJointWeight, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by split <;> simp_all

end Green17
end

-- Green17/SwapCoordinates.lean
section
open scoped BigOperators
namespace Green17

 
def sumWordPairs (I J S : Type*) :
    (((I ⊕ J) → S) × ((I ⊕ J) → S)) ≃
      (((I → S) × (I → S)) × ((J → S) × (J → S))) :=
  ((Equiv.sumArrowEquivProdArrow I J S).prodCongr
    (Equiv.sumArrowEquivProdArrow I J S)).trans (rectPairEquiv _ _)

theorem sumWordPairs_exchange {I J S : Type*} [DecidableEq I] [DecidableEq J]
    (m : Finset (I ⊕ J)) (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    sumWordPairs I J S (exchangePair m p) =
      (exchangePair m.toLeft (sumWordPairs I J S p).1,
       exchangePair m.toRight (sumWordPairs I J S p).2) := by
  apply Prod.ext <;> apply Prod.ext <;> funext i <;>
    simp [sumWordPairs, rectPairEquiv, exchangePair, exchange]

theorem sumWordPairs_product_weight {I J S : Type*} [Fintype I] [Fintype J]
    (w : I ⊕ J → S → ℝ) (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    coordinatePairMass w p =
      coordinatePairMass (fun i => w (Sum.inl i)) (sumWordPairs I J S p).1 *
      coordinatePairMass (fun j => w (Sum.inr j)) (sumWordPairs I J S p).2 := by
  simp only [coordinatePairMass, Fintype.prod_sum_type, sumWordPairs,
    Equiv.trans_apply, Equiv.prodCongr_apply, rectPairEquiv, Equiv.coe_fn_mk,
    Prod.map_fst, Prod.map_snd, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd]
  ring

theorem card_sum_masks {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    Fintype.card (Finset (I ⊕ J)) = Fintype.card (Finset I) * Fintype.card (Finset J) := by
  rw [Fintype.card_congr (Finset.sumEquiv (α := I) (β := J)).toEquiv, Fintype.card_prod]

 
theorem swapJointMean_sum_coordinates {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (w : I ⊕ J → S → ℝ)
    (H : ((I → S) × (I → S)) → ((I → S) × (I → S)) →
        ((J → S) × (J → S)) → ((J → S) × (J → S)) → ℂ) :
    swapJointMean (fun p => (coordinatePairMass w p : ℂ))
      (fun p q => H (sumWordPairs I J S p).1 (sumWordPairs I J S q).1
        (sumWordPairs I J S p).2 (sumWordPairs I J S q).2) =
      swapJointMean (fun p => (coordinatePairMass (fun i => w (Sum.inl i)) p : ℂ))
        (fun p q => swapJointMean (fun r => (coordinatePairMass (fun j => w (Sum.inr j)) r : ℂ))
          (fun r s => H p q r s)) := by
  classical
  let W (p : (I → S) × (I → S)) : ℂ := coordinatePairMass (fun i => w (Sum.inl i)) p
  let V (r : (J → S) × (J → S)) : ℂ := coordinatePairMass (fun j => w (Sum.inr j)) r
  let K (m : Finset I) (p : (I → S) × (I → S)) (n : Finset J) (r : (J → S) × (J → S)) :=
    W p * V r * H p (exchangePair m p) r (exchangePair n r)
  let a : ℂ := Fintype.card (Finset I)
  let b : ℂ := Fintype.card (Finset J)
  calc
    _ = (∑ m, ∑ n, ∑ p, ∑ r, K m p n r) / (a * b) := by
      unfold swapJointMean
      rw [card_sum_masks, Nat.cast_mul]
      congr 1
      rw [← Fintype.sum_prod_type (fun mn : Finset I × Finset J => ∑ p, ∑ r, K mn.1 p mn.2 r)]
      apply Fintype.sum_equiv Finset.sumEquiv.toEquiv
      intro m
      change _ = ∑ p, ∑ r, K m.toLeft p m.toRight r
      rw [← Fintype.sum_prod_type (fun pr : ((I → S) × (I → S)) × ((J → S) × (J → S)) =>
        K m.toLeft pr.1 m.toRight pr.2)]
      apply Fintype.sum_equiv (sumWordPairs I J S)
      intro p
      dsimp only
      rw [sumWordPairs_exchange, sumWordPairs_product_weight, Complex.ofReal_mul]
    _ = (∑ m, ∑ p, ∑ n, ∑ r, K m p n r) / (a * b) := by
      congr 1
      exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = _ := by
      unfold swapJointMean
      change _ = (∑ m : Finset I, ∑ p, W p *
        ((∑ n : Finset J, ∑ r, V r * H p (exchangePair m p) r (exchangePair n r)) / b)) / a
      rw [mul_comm a b, ← div_div]
      congr 1
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.mul_sum, K, mul_assoc]

theorem wordSwapFour_eq_swapJointMean {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) :
    wordSwapFour w f₁ f₂ f₃ f₄ = swapJointMean
      (fun p => (coordinatePairMass w p : ℂ))
      (fun p q => f₁ p.1 * f₂ p.2 * star (f₃ q.1 * f₄ q.2)) := by
  unfold wordSwapFour swapJointMean
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [swapAverage, star_div₀, star_natCast, star_sum, coordinatePairMass,
    ← Finset.mul_sum]
  ring

 
def restrictSumLeft {I J S : Type*} (f : (I ⊕ J → S) → ℂ)
    (z : I → S) (x : J → S) : ℂ :=
  f (Sum.elim z x)

theorem wordSwapFour_sum_restrictions {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) :
    wordSwapFour w f f f f =
      swapJointMean (fun p => (coordinatePairMass (fun i => w (Sum.inl i)) p : ℂ)) (fun p q =>
        wordSwapFour (fun j => w (Sum.inr j)) (restrictSumLeft f p.1) (restrictSumLeft f p.2)
          (restrictSumLeft f q.1) (restrictSumLeft f q.2)) := by
  let H (p q : (I → S) × (I → S)) (r s : (J → S) × (J → S)) :=
    restrictSumLeft f p.1 r.1 * restrictSumLeft f p.2 r.2 *
      star (restrictSumLeft f q.1 s.1 * restrictSumLeft f q.2 s.2)
  rw [wordSwapFour_eq_swapJointMean]
  simp_rw [wordSwapFour_eq_swapJointMean]
  convert swapJointMean_sum_coordinates w H using 1
  congr 1
  funext p q
  have ht (x : I ⊕ J → S) :
      Sum.elim ((Equiv.sumArrowEquivProdArrow I J S x).1)
        ((Equiv.sumArrowEquivProdArrow I J S x).2) = x := by
    funext i; cases i <;> rfl
  simp only [H, sumWordPairs, Equiv.trans_apply, Equiv.prodCongr_apply, rectPairEquiv,
    Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd, restrictSumLeft, ht]

 
theorem wordSwapEnergy_sum_restriction_mono {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (hw : ∀ i x, 0 ≤ w i x) :
    √(wordSwapEnergy w f f) ≤ ∑ y : I → S, (∏ i, w (Sum.inl i) (y i)) *
      √(wordSwapEnergy (fun j => w (Sum.inr j)) (restrictSumLeft f y) (restrictSumLeft f y)) := by
  let v (y : I → S) := ∏ i, w (Sum.inl i) (y i)
  let W := coordinatePairMass (fun (i : I) => w (Sum.inl i))
  let μ := swapJointWeight W
  have hμ : ∀ p, 0 ≤ μ p := swapJointWeight_nonneg W
    (fun p => mul_nonneg (Finset.prod_nonneg fun i _ => hw _ _)
      (Finset.prod_nonneg fun i _ => hw _ _))
  have h₁ (H : (I → S) × (I → S) → ℝ) :
      (∑ p, μ p * H p.1) = ∑ p : (I → S) × (I → S), v p.1 * v p.2 * H p := by
    change (∑ p, swapJointWeight W p * (fun a _ => H a) p.1 p.2) = _
    rw [← swapJointMean_eq_mass_sum W (fun a _ => H a), swapJointMean_first]
    rfl
  have h₂ (H : (I → S) × (I → S) → ℝ) :
      (∑ p, μ p * H p.2) = ∑ p : (I → S) × (I → S), v p.1 * v p.2 * H p := by
    change (∑ p, swapJointWeight W p * (fun _ b => H b) p.1 p.2) = _
    rw [← swapJointMean_eq_mass_sum W (fun _ b => H b)]
    exact swapJointMean_second _ H
  have h := wordSwapFour_restriction_sum_le (fun (j : J) => w (Sum.inr j)) μ v
    (restrictSumLeft f) (fun j x => hw _ _) hμ h₁ h₂
  let C (a b : (I → S) × (I → S)) :=
    wordSwapFour (fun (j : J) => w (Sum.inr j)) (restrictSumLeft f a.1)
      (restrictSumLeft f a.2) (restrictSumLeft f b.1) (restrictSumLeft f b.2)
  change ‖∑ p, ((swapJointWeight (A := ℝ) W p : ℝ) : ℂ) * C p.1 p.2‖ ≤ _ at h
  simp_rw [← swapJointWeight_complex] at h
  rw [← swapJointMean_eq_mass_sum (fun p => (W p : ℂ)) C] at h
  change ‖swapJointMean _ (fun p q => C p q)‖ ≤ _ at h
  rw [← wordSwapFour_sum_restrictions, wordSwapFour_repeated,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wordSwapEnergy_nonneg w f f hw)] at h
  apply Real.sqrt_le_iff.mpr
  exact ⟨Finset.sum_nonneg (fun y _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw _ _) (Real.sqrt_nonneg _)), h⟩

end Green17
end

-- Green17/SwapProjection.lean
section
open scoped BigOperators
namespace Green17

theorem swapAverage_contracts_sq {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : ((I → S) × (I → S)) → ℝ) (f : ((I → S) × (I → S)) → ℂ)
    (hw : ∀ m p, w (exchangePair m p) = w p) (hw₀ : ∀ p, 0 ≤ w p) :
    (∑ p, w p * ‖swapAverage f p‖ ^ 2) ≤ ∑ p, w p * ‖f p‖ ^ 2 := by
  let P := ∑ p, w p * ‖swapAverage f p‖ ^ 2
  let Q := ∑ p, w p * ‖f p‖ ^ 2
  have hp : 0 ≤ P :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw₀ p) (sq_nonneg _)
  have hq : 0 ≤ Q :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw₀ p) (sq_nonneg _)
  have h := norm_square_weighted_gram_le Finset.univ w f (swapAverage f) (fun p _ => hw₀ p)
  rw [swap_inner_eq_gram w f f hw] at h
  have hr : (∑ p, (w p : ℂ) * (swapAverage f p * star (swapAverage f p))) = (P : ℂ) := by
    simp only [P, Complex.ofReal_sum, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    ring
  rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at h
  change P ^ 2 ≤ Q * P at h
  change P ≤ Q
  rcases hp.eq_or_lt with hzero | hpos
  · exact hzero.symm.trans_le hq
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hpos

theorem exchangePair_univ {I S : Type*} [Fintype I] [DecidableEq I]
    (p : (I → S) × (I → S)) : exchangePair Finset.univ p = p.swap := by
  apply Prod.ext <;> funext i <;> simp [exchangePair, exchange]

theorem swapAverage_precompose_exchangePair {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (s : Finset I) (p : (I → S) × (I → S)) :
    swapAverage (fun q => f (exchangePair s q)) p = swapAverage f p := by
  rw [← swapAverage_exchangePair f s p]
  unfold swapAverage
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg f
  apply Prod.ext <;> funext i <;> by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [exchangePair, exchange, hs, ht]

theorem swapAverage_half_symmetrize {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (p : (I → S) × (I → S)) :
    swapAverage (fun q => (f q + f q.swap) / 2) p = swapAverage f p := by
  have h := swapAverage_precompose_exchangePair f Finset.univ p
  simp only [exchangePair_univ] at h
  have hs : (∑ t : Finset I, f ((exchangePair t p).swap)) =
      ∑ t : Finset I, f (exchangePair t p) := by
    unfold swapAverage at h
    have hn : (Fintype.card (Finset I) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
    exact (div_left_inj' hn).mp h
  unfold swapAverage
  simp_rw [div_eq_mul_inv _ (2 : ℂ)]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, hs]
  ring

end Green17
end

-- Green17/OrthogonalSwap.lean
section
open scoped BigOperators
namespace Green17

noncomputable def finiteWeightedInner {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) : ℂ :=
  ∑ a, (w a : ℂ) * (f a * star (g a))

theorem finiteWeightedInner_self {A : Type*} [Fintype A]
    (w : A → ℝ) (f : A → ℂ) :
    finiteWeightedInner w f f = ((∑ a, w a * ‖f a‖ ^ 2 : ℝ) : ℂ) := by
  unfold finiteWeightedInner
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ring

theorem finiteWeightedInner_prod {A : Type*} [Fintype A]
    (w : A → ℝ) (f₁ f₂ g₁ g₂ : A → ℂ) :
    finiteWeightedInner (fun p : A × A => w p.1 * w p.2)
      (fun p => f₁ p.1 * f₂ p.2) (fun p => g₁ p.1 * g₂ p.2) =
      finiteWeightedInner w f₁ g₁ * finiteWeightedInner w f₂ g₂ := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul, star_mul]
  ring

 
theorem pair_half_symmetrized_norm_sq {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ)
    (hf : ∑ a, w a * ‖f a‖ ^ 2 = 1)
    (hg : ∑ a, w a * ‖g a‖ ^ 2 = 1)
    (hfg : finiteWeightedInner w f g = 0) :
    (∑ p : A × A, (w p.1 * w p.2) * ‖(f p.1 * g p.2 + g p.1 * f p.2) / 2‖ ^ 2) = 1/2 := by
  let W (p : A × A) := w p.1 * w p.2
  let F (p : A × A) := f p.1 * g p.2
  let G (p : A × A) := g p.1 * f p.2
  have hFF : finiteWeightedInner W F F = 1 := by
    rw [finiteWeightedInner_prod, finiteWeightedInner_self, finiteWeightedInner_self, hf, hg]
    norm_num
  have hGG : finiteWeightedInner W G G = 1 := by
    rw [finiteWeightedInner_prod, finiteWeightedInner_self, finiteWeightedInner_self, hf, hg]
    norm_num
  have hFG : finiteWeightedInner W F G = 0 := by
    rw [finiteWeightedInner_prod, hfg, zero_mul]
  have hGF : finiteWeightedInner W G F = 0 := by
    rw [finiteWeightedInner_prod, hfg, mul_zero]
  apply Complex.ofReal_injective
  change ((∑ p, W p * ‖(F p + G p) / 2‖ ^ 2 : ℝ) : ℂ) = _
  rw [← finiteWeightedInner_self]
  calc
    _ = (finiteWeightedInner W F F + finiteWeightedInner W F G +
        (finiteWeightedInner W G F + finiteWeightedInner W G G)) / 4 := by
      unfold finiteWeightedInner
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [star_div₀, star_add, show star (2 : ℂ) = 2 by norm_num]
      ring
    _ = _ := by norm_num [hFF,hFG,hGF,hGG]

 
theorem wordSwapEnergy_orthogonal_le_half {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a)
    (hf : ∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖ ^ 2 = 1)
    (hg : ∑ x : I → S, (∏ i, w i (x i)) * ‖g x‖ ^ 2 = 1)
    (hfg : finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f g = 0) :
    wordSwapEnergy w f g ≤ 1/2 := by
  let F (p : (I → S) × (I → S)) := f p.1 * g p.2
  let H (p : (I → S) × (I → S)) := (F p + F p.swap) / 2
  have h₀ (p : (I → S) × (I → S)) : 0 ≤ coordinatePairMass w p :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (Finset.prod_nonneg fun i _ => hw i _)
  have h := swapAverage_contracts_sq (coordinatePairMass w) H (coordinatePairMass_exchange w) h₀
  have hswap (p) : swapAverage H p = swapAverage F p := swapAverage_half_symmetrize F p
  simp_rw [hswap] at h
  rw [wordSwapEnergy_eq_gram_sq]
  change (∑ p, coordinatePairMass w p * ‖swapAverage F p‖ ^ 2) ≤ _
  have hs (p : (I → S) × (I → S)) :
      H p = (f p.1 * g p.2 + g p.1 * f p.2) / 2 := by
    simp only [H, F, Prod.fst_swap, Prod.snd_swap]
    ring
  simp_rw [hs, coordinatePairMass] at h
  exact h.trans_eq (pair_half_symmetrized_norm_sq (fun x : I → S => ∏ i, w i (x i)) f g hf hg hfg)

 
theorem wordSwapEnergy_le_norm_products {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapEnergy w f g ≤
      (∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖ ^ 2) *
      (∑ y : I → S, (∏ i, w i (y i)) * ‖g y‖ ^ 2) := by
  rw [wordSwapEnergy_eq_gram_sq]
  let F (p : (I → S) × (I → S)) := f p.1 * g p.2
  have h := swapAverage_contracts_sq (coordinatePairMass w) F (coordinatePairMass_exchange w)
    (fun p => mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (Finset.prod_nonneg fun i _ => hw i _))
  change (∑ p, coordinatePairMass w p * ‖swapAverage F p‖ ^ 2) ≤ _
  refine h.trans_eq ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [coordinatePairMass, F, norm_mul, mul_pow]
  ring

end Green17
end

-- Green17/WeightedOrthogonality.lean
section
open scoped BigOperators
namespace Green17

 
theorem finiteWeightedInner_sum_mul {A J K : Type*} [Fintype A] [Fintype J] [Fintype K]
    (w : A → ℝ) (f : J → A → ℂ) (g : K → A → ℂ) (c : J → ℂ) (d : K → ℂ) :
    finiteWeightedInner w (fun a => ∑ j, c j * f j a) (fun a => ∑ k, d k * g k a) =
      ∑ j, ∑ k, c j * star (d k) * finiteWeightedInner w (f j) (g k) := by
  let H (a : A) (j : J) (k : K) :=
    (w a : ℂ) * ((c j * f j a) * star (d k * g k a))
  calc
    _ = ∑ a, ∑ j, ∑ k, H a j k := by
      unfold finiteWeightedInner
      apply Finset.sum_congr rfl
      intro a _
      rw [star_sum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum, H]
    _ = ∑ j, ∑ a, ∑ k, H a j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ a, H a j k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      unfold finiteWeightedInner
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [H, star_mul]
      ring

 
theorem weighted_orthonormal_sum_norm_sq {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (w : A → ℝ) (f : J → A → ℂ) (c : J → ℂ)
    (hf : ∀ j k, finiteWeightedInner w (f j) (f k) = if j = k then 1 else 0) :
    (∑ a, w a * ‖∑ j, c j * f j a‖ ^ 2) = ∑ j, ‖c j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← finiteWeightedInner_self, finiteWeightedInner_sum_mul]
  simp_rw [hf]
  simp only [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, mul_one, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    ring
  · intro k _ h
    simp [Ne.symm h]
  · simp

 
theorem weighted_orthonormal_pair {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (w : A → ℝ) (f : J → A → ℂ)
    (hf : ∀ j k, finiteWeightedInner w (f j) (f k) = if j = k then 1 else 0)
    (j k : J × J) :
    finiteWeightedInner (fun p : A × A => w p.1 * w p.2)
      (fun p => f j.1 p.1 * f j.2 p.2) (fun p => f k.1 p.1 * f k.2 p.2) =
        if j = k then 1 else 0 := by
  rw [finiteWeightedInner_prod, hf, hf]
  by_cases h₁ : j.1 = k.1 <;> by_cases h₂ : j.2 = k.2 <;>
    simp [h₁,h₂,Prod.ext_iff]

end Green17
end

-- Green17/SwapAverageFactor.lean
section
open scoped BigOperators
namespace Green17

theorem swapAverage_sum_coordinates {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (G : ((I → S) × (I → S)) → ((J → S) × (J → S)) → ℂ)
    (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    swapAverage (fun q => G (sumWordPairs I J S q).1 (sumWordPairs I J S q).2) p =
      swapAverage (fun q => swapAverage (G q) (sumWordPairs I J S p).2) (sumWordPairs I J S p).1 := by
  let a : ℂ := Fintype.card (Finset I)
  let b : ℂ := Fintype.card (Finset J)
  let H (m : Finset I) (n : Finset J) :=
    G (exchangePair m (sumWordPairs I J S p).1) (exchangePair n (sumWordPairs I J S p).2)
  calc
    _ = (∑ m : Finset I, ∑ n : Finset J, H m n) / (a*b) := by
      unfold swapAverage
      rw [card_sum_masks, Nat.cast_mul]
      congr 1
      rw [← Fintype.sum_prod_type (fun mn : Finset I × Finset J => H mn.1 mn.2)]
      apply Fintype.sum_equiv Finset.sumEquiv.toEquiv
      intro m
      dsimp only
      rw [sumWordPairs_exchange]
      rfl
    _ = _ := by
      unfold swapAverage
      change _ = (∑ m : Finset I, (∑ n : Finset J, H m n) / b) / a
      rw [mul_comm a b, ← div_div]
      simp only [div_eq_mul_inv, Finset.sum_mul]

 
theorem swapAverage_singleton_of_symmetric {I S : Type*} [Fintype I] [DecidableEq I]
    [Subsingleton I]
    (G : ((I → S) × (I → S)) → ℂ) (hG : ∀ p, G p.swap = G p)
    (p : (I → S) × (I → S)) :
    swapAverage G p = G p := by
  unfold swapAverage
  have hm (m : Finset I) : G (exchangePair m p) = G p := by
    rcases m.eq_empty_or_nonempty with he | hn
    · subst m
      apply congrArg G
      apply Prod.ext <;> funext i <;> simp [exchangePair, exchange]
    · obtain ⟨i,hi⟩ := hn
      have hu : m = Finset.univ := by
        ext j
        have hj : j = i := Subsingleton.elim _ _
        simp [hj, hi]
      rw [hu, exchangePair_univ, hG]
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card (Finset I) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  exact mul_div_cancel_left₀ _ hN

theorem swapAverage_sum_mul {I S K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (c : K → ℂ) (G : K → ((I → S) × (I → S)) → ℂ) (p : (I → S) × (I → S)) :
    swapAverage (fun q => ∑ k, c k * G k q) p = ∑ k, c k * swapAverage (G k) p := by
  unfold swapAverage
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  simp only [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

theorem swapAverage_rank_flip {I S : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → S) → ℂ) (p : (I → S) × (I → S)) :
    swapAverage (fun q => g q.1 * f q.2) p = swapAverage (fun q => f q.1 * g q.2) p := by
  have h := swapAverage_precompose_exchangePair (fun q => f q.1 * g q.2) Finset.univ p
  simp only [exchangePair_univ, Prod.fst_swap, Prod.snd_swap, mul_comm] at h ⊢
  exact h

 
theorem singleton_spectral_average {I S K : Type*} [Fintype I] [DecidableEq I]
    [Subsingleton I] [Fintype K]
    (a : K → (I → S) → ℂ) (c : K × K → ℂ)
    (hc : ∀ k, c k.swap = c k) (p : (I → S) × (I → S)) :
    swapAverage (fun q => ∑ k : K × K, c k * (a k.1 q.1 * a k.2 q.2)) p =
      ∑ k : K × K, c k * (a k.1 p.1 * a k.2 p.2) := by
  apply swapAverage_singleton_of_symmetric
  intro q
  apply Fintype.sum_equiv (Equiv.prodComm K K)
  intro k
  have h := hc k
  simp only [Prod.fst_swap, Prod.snd_swap, Equiv.prodComm_apply] at h ⊢
  rw [h]
  ring

end Green17
end

-- Green17/SchmidtSwapKernel.lean
section
open scoped BigOperators
namespace Green17

 
noncomputable def schmidtPairCoeff {J S K : Type*} [Fintype J] [DecidableEq J]
    (b : K → (J → S) → ℂ) (lam : K → ℝ) (r : (J → S) × (J → S)) (k : K × K) : ℂ :=
  ((lam k.1 : ℂ) * (lam k.2 : ℂ)) * swapAverage (fun t => b k.1 t.1 * b k.2 t.2) r

theorem schmidtPairCoeff_symm {J S K : Type*} [Fintype J] [DecidableEq J]
    (b : K → (J → S) → ℂ) (lam : K → ℝ) (r : (J → S) × (J → S)) (k : K × K) :
    schmidtPairCoeff b lam r k.swap = schmidtPairCoeff b lam r k := by
  simp only [schmidtPairCoeff, Prod.fst_swap, Prod.snd_swap]
  rw [swapAverage_rank_flip (b k.1) (b k.2), mul_comm (lam k.2 : ℂ)]

 
theorem schmidt_pair_projector {I J S K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [Subsingleton I]
    (f : (I ⊕ J → S) → ℂ) (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)))
    (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    swapAverage (fun q => f q.1 * f q.2) p =
      ∑ k : K × K, schmidtPairCoeff b lam (sumWordPairs I J S p).2 k *
        (a k.1 (sumWordPairs I J S p).1.1 * a k.2 (sumWordPairs I J S p).1.2) := by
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
  apply singleton_spectral_average
  exact schmidtPairCoeff_symm b lam _

 
theorem wordSwapEnergy_schmidt {I J S K : Type*} [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Subsingleton I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j))) :
    wordSwapEnergy w f f =
      ∑ i : K, ∑ j : K, lam i ^ 2 * lam j ^ 2 *
        wordSwapEnergy (fun k => w (Sum.inr k)) (b i) (b j) := by
  let W := coordinatePairMass (fun i : I => w (Sum.inl i))
  let V := coordinatePairMass (fun j : J => w (Sum.inr j))
  let C := schmidtPairCoeff b lam
  let A (k : K × K) (q : (I → S) × (I → S)) := a k.1 q.1 * a k.2 q.2
  have hA : ∀ i j, finiteWeightedInner W (A i) (A j) = if i = j then 1 else 0 :=
    weighted_orthonormal_pair (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) a ha
  rw [wordSwapEnergy_eq_gram_sq]
  simp_rw [schmidt_pair_projector f a b lam hf]
  calc
    _ = ∑ p : (((I → S) × (I → S)) × ((J → S) × (J → S))),
          W p.1 * V p.2 * ‖∑ k : K × K, C p.2 k * A k p.1‖ ^ 2 := by
      apply Fintype.sum_equiv (sumWordPairs I J S)
      intro p
      change coordinatePairMass w p * ‖∑ k, C (sumWordPairs I J S p).2 k *
        A k (sumWordPairs I J S p).1‖ ^ 2 = _
      rw [sumWordPairs_product_weight]
    _ = ∑ r, V r * ∑ k : K × K, ‖C r k‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← weighted_orthonormal_sum_norm_sq W A (C r) hA, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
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
