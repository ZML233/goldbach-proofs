import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Conjectures.BenGreen.BinaryStepCount.Pack019
import Conjectures.BenGreen.BinaryStepCount.Pack023

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/SchmidtOverlap.lean
section
open scoped BigOperators
namespace Green17

theorem finiteWeightedInner_sum_left {A K : Type*} [Fintype A] [Fintype K]
    (w : A → ℝ) (F : K → A → ℂ) (c : K → ℂ) (g : A → ℂ) :
    finiteWeightedInner w (fun a => ∑ k, c k * F k a) g =
      ∑ k, c k * finiteWeightedInner w (F k) g := by
  unfold finiteWeightedInner
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem finiteWeightedInner_rect_prod {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (f g : A → ℂ) (h k : B → ℂ) :
    finiteWeightedInner (fun p : A × B => u p.1 * v p.2)
      (fun p => f p.1 * h p.2) (fun p => g p.1 * k p.2) =
      finiteWeightedInner u f g * finiteWeightedInner v h k := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul, star_mul]
  ring

 
theorem wordInner_sum_blocks {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J]
    (w : I ⊕ J → S → ℝ) (f g : (I ⊕ J → S) → ℂ) :
    finiteWeightedInner (fun z : I ⊕ J → S => ∏ i, w i (z i)) f g =
      finiteWeightedInner
        (fun p : (I → S) × (J → S) => (∏ i, w (Sum.inl i) (p.1 i)) * (∏ j, w (Sum.inr j) (p.2 j)))
        (fun p => f (Sum.elim p.1 p.2)) (fun p => g (Sum.elim p.1 p.2)) := by
  unfold finiteWeightedInner
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J S)
  intro z
  have hs : Sum.elim ((Equiv.sumArrowEquivProdArrow I J S z).1)
      ((Equiv.sumArrowEquivProdArrow I J S z).2) = z := by
    funext i
    cases i <;> rfl
  dsimp only
  rw [Fintype.prod_sum_type, hs]
  rfl

 
theorem weighted_schmidt_component_inner {A B K : Type*}
    [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ)
    (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hf : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (j : K) (P : B → ℂ) :
    finiteWeightedInner (fun p : A × B => u p.1 * v p.2) (fun p => F p.1 p.2)
      (fun p => a j p.1 * P p.2) = (c j : ℂ) * finiteWeightedInner v (b j) P := by
  simp_rw [hf]
  rw [finiteWeightedInner_sum_left]
  simp_rw [finiteWeightedInner_rect_prod, ha]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

 
theorem high_swap_leading_overlap {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [Subsingleton I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    ∃ (c : ℝ) (a : (I → S) → ℂ) (b : (J → S) → ℂ),
      0 < c ∧ wordL2Energy (fun i => w (Sum.inl i)) a = 1 ∧
      wordL2Energy (fun j => w (Sum.inr j)) b = 1 ∧
      1 - 2*(1-wordSwapEnergy w f f) ≤ c^2 ∧ c^2 ≤ 1 ∧
      wordSwapEnergy w f f + (1-c^2)/2 ≤
        wordSwapEnergy (fun j => w (Sum.inr j)) b b ∧
      ∀ P : (J → S) → ℂ,
        finiteWeightedInner (fun z : I ⊕ J → S => ∏ i, w i (z i)) f
          (fun z => a (fun i => z (Sum.inl i)) * P (fun j => z (Sum.inr j))) =
        (c : ℂ) * finiteWeightedInner (fun y : J → S => ∏ j, w (Sum.inr j) (y j)) b P := by
  classical
  let u (x : I → S) := ∏ i, w (Sum.inl i) (x i)
  let v (y : J → S) := ∏ j, w (Sum.inr j) (y j)
  let F (x : I → S) (y : J → S) := f (Sum.elim x y)
  obtain ⟨eig,c,a,b,hc,ha,hb,hF,hcsq⟩ :=
    weightedSchmidt u v (fun x => Finset.prod_pos fun i _ => hw _ _)
      (fun y => Finset.prod_pos fun j _ => hw _ _) F
  have hf (z : I ⊕ J → S) : f z =
      ∑ k, (c k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)) := by
    have hz : Sum.elim (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) = z := by
      funext i
      cases i <;> rfl
    have H := hF (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j))
    simpa only [F, hz, mul_assoc] using H
  have hr : ∑ k, c k ^ 2 = 1 := by
    rw [wordL2Energy_split] at hn
    exact hcsq.trans hn
  have hA (i j : {k : (I → S) // 0 < eig k}) :
      finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0 := by
    by_cases he : i = j <;> simpa [he] using ha i j
  have hB (i j : {k : (I → S) // 0 < eig k}) :
      finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0 := by
    by_cases he : i = j <;> simpa [he] using hb i j
  obtain ⟨j,hj,hj',hg⟩ := schmidt_select_for_near_unit_swap w f a b c
    (fun i x => (hw i x).le) hA hB hf hr hnear
  have hu : wordL2Energy (fun i => w (Sum.inl i)) (a j) = 1 := by
    have H := hA j j
    simp only [ite_true, finiteWeightedInner_self] at H
    exact_mod_cast H
  have hv : wordL2Energy (fun k => w (Sum.inr k)) (b j) = 1 := by
    have H := hB j j
    simp only [ite_true, finiteWeightedInner_self] at H
    exact_mod_cast H
  refine ⟨c j,a j,b j,hc j,hu,hv,hj,hj',hg,?_⟩
  intro P
  rw [wordInner_sum_blocks]
  exact weighted_schmidt_component_inner u v F a b c hA hF j P

end Green17
end

-- Green17/NearSwapProduct.lean
section
open scoped BigOperators
namespace Green17

noncomputable def wordProductTest {I S : Type*} [Fintype I]
    (p : I → S → ℂ) (z : I → S) : ℂ :=
  ∏ i, p i (z i)

def unitCoordinateFactors {I S : Type*} [Fintype S]
    (w : I → S → ℝ) (p : I → S → ℂ) : Prop :=
  ∀ i, ∑ s, w i s * ‖p i s‖ ^ 2 = 1

def hasWordProductOverlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (r : ℝ) : Prop :=
  ∃ p : I → S → ℂ, unitCoordinateFactors w p ∧
    r ≤ ‖finiteWeightedInner (fun z : I → S => ∏ i, w i (z i)) f (wordProductTest p)‖

theorem hasWordProductOverlap_mono {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) {a b : ℝ} (hab : a ≤ b) :
    hasWordProductOverlap w f b → hasWordProductOverlap w f a := by
  rintro ⟨p,hp,hb⟩
  exact ⟨p,hp,hab.trans hb⟩

theorem wordProductTest_sum {I J S : Type*} [Fintype I] [Fintype J]
    (p : I → S → ℂ) (q : J → S → ℂ) (z : I ⊕ J → S) :
    wordProductTest (Sum.elim p q) z =
      wordProductTest p (fun i => z (Sum.inl i)) * wordProductTest q (fun j => z (Sum.inr j)) := by
  unfold wordProductTest
  rw [Fintype.prod_sum_type]
  rfl

theorem singleton_word_factors {I S : Type*} [Fintype I] [DecidableEq I] [Unique I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hn : wordL2Energy w f = 1) :
    ∃ p : I → S → ℂ, unitCoordinateFactors w p ∧ wordProductTest p = f := by
  let p : I → S → ℂ := fun _ s => f (fun _ => s)
  have he (z : I → S) : (fun _ : I => z default) = z := by
    funext i
    rw [Unique.eq_default i]
  have hsum : wordL2Energy w f = ∑ s, w default s * ‖f (fun _ => s)‖ ^ 2 := by
    unfold wordL2Energy
    apply Fintype.sum_equiv (Equiv.funUnique I S)
    intro z
    rw [Fintype.prod_unique]
    change w default (z default) * ‖f z‖ ^ 2 = w default (z default) * ‖f (fun _ => z default)‖ ^ 2
    rw [he]
  refine ⟨p,?_,?_⟩
  · intro i
    rw [Unique.eq_default i]
    exact hsum.symm.trans hn
  · funext z
    unfold wordProductTest
    rw [Fintype.prod_unique]
    exact congrArg f (he z)

 
theorem high_swap_product_overlap_sum {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [Unique I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f)
    (ih : ∀ b : (J → S) → ℂ, wordL2Energy (fun j => w (Sum.inr j)) b = 1 →
      (19:ℝ)/20 ≤ wordSwapEnergy (fun j => w (Sum.inr j)) b b →
      hasWordProductOverlap (fun j => w (Sum.inr j)) b
        (1-2*(1-wordSwapEnergy (fun j => w (Sum.inr j)) b b))) :
    hasWordProductOverlap w f (1-2*(1-wordSwapEnergy w f f)) := by
  obtain ⟨c,a,b,hc,ha,hb,hc₂,hc₁,hgain,hoverlap⟩ := high_swap_leading_overlap w f hw hn hnear
  have hbnear : (19:ℝ)/20 ≤ wordSwapEnergy (fun j => w (Sum.inr j)) b b := by linarith
  obtain ⟨q,hq,hQ⟩ := ih b hb hbnear
  obtain ⟨p,hp,hP⟩ := singleton_word_factors (fun i => w (Sum.inl i)) a ha
  refine ⟨Sum.elim p q,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact hp i
    | inr i => exact hq i
  · have H : wordProductTest (Sum.elim p q) = fun z =>
        a (fun i => z (Sum.inl i)) * wordProductTest q (fun j => z (Sum.inr j)) := by
      funext z
      rw [wordProductTest_sum, hP]
    rw [H, hoverlap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.le]
    apply near_swap_overlap_induction_step (show 1-wordSwapEnergy w f f ≤ 1/20 by linarith)
      hc.le hc₁ hc₂
    linarith

 
theorem hasWordProductOverlap_reindex {I J S : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) (r : ℝ)
    (h : hasWordProductOverlap w f r) :
    hasWordProductOverlap (fun j => w (e.symm j)) (fun y => f ((wordReindex e).symm y)) r := by
  obtain ⟨p,hp,hr⟩ := h
  refine ⟨fun j => p (e.symm j),fun j => hp (e.symm j),?_⟩
  have hP : wordProductTest (fun j => p (e.symm j)) =
      fun y => wordProductTest p ((wordReindex e).symm y) := by
    funext y
    have H := wordReindex_prod e p ((wordReindex e).symm y)
    simpa only [wordProductTest, Equiv.apply_symm_apply] using H
  rw [hP, finiteWeightedInner_wordReindex]
  exact hr

 
theorem nearMaximalSwap_inverse_unit {S : Type*} [Fintype S] (n : ℕ)
    (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    hasWordProductOverlap w f (1-2*(1-wordSwapEnergy w f f)) := by
  induction n with
  | zero =>
      let _ : Unique (Fin 0 → S) := ⟨⟨fun i => Fin.elim0 i⟩, fun x => funext fun i => Fin.elim0 i⟩
      let x₀ : Fin 0 → S := default
      have H : ‖f x₀‖ ^ 2 = 1 := by
        simpa only [wordL2Energy, Fintype.sum_unique, Fintype.prod_empty, one_mul] using hn
      have H' : ‖f x₀‖ = 1 := by
        nlinarith [norm_nonneg (f x₀)]
      have hE : wordSwapEnergy w f f ≤ 1 := by
        have hh := wordSwapEnergy_le_norm_products w f f (fun i a => (hw i a).le)
        change wordSwapEnergy w f f ≤ wordL2Energy w f * wordL2Energy w f at hh
        simpa only [hn, mul_one] using hh
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,?_⟩
      simp only [finiteWeightedInner, Fintype.sum_unique, Fintype.prod_empty,
        wordProductTest, Complex.ofReal_one, star_one, mul_one, one_mul]
      change 1-2*(1-wordSwapEnergy w f f) ≤ ‖f x₀‖
      rw [H']
      linarith
  | succ n ih =>
      let e := finOneSumSucc n
      let v (i : Fin 1 ⊕ Fin n) := w (e i)
      let F (x : Fin 1 ⊕ Fin n → S) := f (wordReindex e x)
      have hRI (x : (Fin 1 ⊕ Fin n) → S) : (wordReindex e.symm).symm x = wordReindex e x := by
        funext i
        rfl
      have hL : wordL2Energy v F = wordL2Energy w f := by
        simpa only [v, F, hRI, Equiv.symm_symm] using (wordL2Energy_reindex e.symm w f)
      have hE : wordSwapEnergy v F F = wordSwapEnergy w f f := by
        simpa only [v, F, hRI, Equiv.symm_symm] using (wordSwapEnergy_reindex e.symm w f f)
      have H := high_swap_product_overlap_sum v F (fun i x => hw (e i) x)
        (hL.trans hn) (hE.symm ▸ hnear)
        (fun b hb hnear' => ih (fun j => v (Sum.inr j)) b
          (fun j x => hw (e (Sum.inr j)) x) hb hnear')
      rw [hE] at H
      have HH := hasWordProductOverlap_reindex e v F _ H
      have hback (x : Fin (n+1) → S) : F ((wordReindex e).symm x) = f x := by
        simp only [F, Equiv.apply_symm_apply]
      simpa only [v, hback, Equiv.apply_symm_apply] using HH

end Green17
end

-- Green17/NearSwapNormalize.lean
section
open scoped BigOperators
namespace Green17

theorem wordL2Energy_scale {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c : ℝ) :
    wordL2Energy w (fun x => (c : ℂ) * f x) = c^2 * wordL2Energy w f := by
  unfold wordL2Energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem wordSwapEnergy_scale {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c : ℝ) :
    wordSwapEnergy w (fun x => (c : ℂ) * f x) (fun x => (c : ℂ) * f x) =
      c^4 * wordSwapEnergy w f f := by
  rw [wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hs :
      swapAverage (fun q => ((c : ℂ) * f q.1) * ((c : ℂ) * f q.2)) p =
        (c : ℂ)^2 * swapAverage (fun q => f q.1 * f q.2) p := by
    have hp (q : (I → S) × (I → S)) : ((c : ℂ) * f q.1) * ((c : ℂ) * f q.2) =
        (c : ℂ)^2 * (f q.1 * f q.2) := by ring
    unfold swapAverage
    simp_rw [hp]
    rw [← Finset.mul_sum]
    ring
  rw [hs]
  simp only [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
  rw [show |c| ^ (2*2) = c^4 by calc
    _ = (|c| ^ 2)^2 := by rw [pow_mul]
    _ = _ := by rw [sq_abs, ← pow_mul]]
  ring

theorem finiteWeightedInner_scale_left {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) (c : ℂ) :
    finiteWeightedInner w (fun x => c*f x) g = c*finiteWeightedInner w f g := by
  unfold finiteWeightedInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

 
theorem near_swap_scaleback {e q : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (hq : (19:ℝ)/20 ≤ q) :
    1-2*(1-q) ≤ √e * (1-2*(1-q/e^2)) := by
  have hsq := Real.sq_sqrt he.le
  have hs : e ≤ √e := by
    have hx : √e ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using he₁⟩)
    nlinarith [mul_nonneg (Real.sqrt_nonneg e) (sub_nonneg.mpr hx)]
  have hq0 : 0 ≤ q := by linarith
  have hE : e^2 ≤ 1 := by nlinarith
  have hq' : q ≤ q/e^2 := by
    have hp : 0 < e^2 := sq_pos_of_pos he
    apply (le_div_iff₀ hp).2
    simpa using mul_le_mul_of_nonneg_left hE hq0
  have hcut : 0 ≤ 1-2*(1-q/e^2) := by linarith
  have hmul : q ≤ q/e := by
    apply (le_div_iff₀ he).2
    simpa using mul_le_mul_of_nonneg_left he₁ hq0
  calc
    _ ≤ 2*(q/e)-e := by linarith
    _ = e*(1-2*(1-q/e^2)) := by field_simp [he.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hcut

set_option maxHeartbeats 600000 in
 
theorem nearMaximalSwap_inverse {S : Type*} [Fintype S] (n : ℕ)
    (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f ≤ 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    hasWordProductOverlap w f (1-2*(1-wordSwapEnergy w f f)) := by
  let e := wordL2Energy w f
  let q := wordSwapEnergy w f f
  have hE : q ≤ e^2 := by
    simpa only [pow_two, e, q, wordL2Energy] using
      wordSwapEnergy_le_norm_products w f f (fun i a => (hw i a).le)
  have he₀ : 0 ≤ e := Finset.sum_nonneg fun x _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => (hw i _).le) (sq_nonneg _)
  have he : 0 < e := by
    rcases he₀.eq_or_lt with hzero | hpos
    · have h := hE
      rw [← hzero] at h
      change (19:ℝ)/20 ≤ q at hnear
      linarith
    · exact hpos
  let c := √e
  let F (x : Fin n → S) := ((c⁻¹ : ℝ) : ℂ) * f x
  have hc : 0 < c := Real.sqrt_pos.mpr he
  have hcq : c^2 = e := Real.sq_sqrt he.le
  have hF : F = fun x => ((c⁻¹ : ℝ) : ℂ) * f x := by funext x; simp [F]
  have hunit : wordL2Energy w F = 1 := by
    rw [hF, wordL2Energy_scale, inv_pow, hcq]
    change e⁻¹ * e = 1
    exact inv_mul_cancel₀ he.ne'
  have hswap : wordSwapEnergy w F F = q/e^2 := by
    rw [hF, wordSwapEnergy_scale, inv_pow]
    have h : c^4 = e^2 := by rw [show 4 = 2*2 by decide, pow_mul, hcq]
    rw [h]
    change (e^2)⁻¹*q = q/e^2
    ring
  have hnear' : (19:ℝ)/20 ≤ wordSwapEnergy w F F := by
    rw [hswap]
    apply (le_div_iff₀ (sq_pos_of_pos he)).2
    calc
      _ ≤ (19:ℝ)/20 * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)
      _ ≤ q := by simpa [q] using hnear
  obtain ⟨p,hp,hp'⟩ := nearMaximalSwap_inverse_unit n w F hw hunit hnear'
  refine ⟨p,hp,?_⟩
  have hrec : f = fun x => (c:ℂ) * F x := by
    funext x
    rw [hF]
    push_cast
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
  have hinner : finiteWeightedInner (fun z : Fin n → S => ∏ i, w i (z i)) f (wordProductTest p) =
      (c:ℂ) * finiteWeightedInner (fun z : Fin n → S => ∏ i, w i (z i)) F (wordProductTest p) :=
    (congrArg (fun G => finiteWeightedInner (fun z : Fin n → S => ∏ i, w i (z i)) G (wordProductTest p)) hrec).trans
      (finiteWeightedInner_scale_left _ F _ c)
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.le]
  rw [hswap] at hp'
  exact (near_swap_scaleback he hn hnear).trans (mul_le_mul_of_nonneg_left hp' hc.le)

end Green17
end

-- Green17/RestrictionEnergy.lean
section
open scoped BigOperators
namespace Green17

theorem wordL2Energy_nonneg {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    0 ≤ wordL2Energy w f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (sq_nonneg _)

theorem wordProductMass_total {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (h : ∀ i, ∑ a, w i a = 1) :
    (∑ x : I → S, ∏ i, w i (x i)) = 1 := by
  rw [← Fintype.prod_sum (fun i a => w i a)]
  simp [h]

theorem wordL2Energy_bound {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    wordL2Energy w f ≤ B^2 := by
  unfold wordL2Energy
  calc
    _ ≤ ∑ x : I → S, (∏ i, w i (x i)) * B^2 :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (Finset.prod_nonneg fun i _ => hw i _)
    _ = _ := by rw [← Finset.sum_mul, wordProductMass_total w h1, one_mul]

theorem sqrt_wordSwapEnergy_le_L2 {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    √(wordSwapEnergy w f f) ≤ wordL2Energy w f := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨wordL2Energy_nonneg w f hw,?_⟩
  rw [pow_two]
  exact wordSwapEnergy_le_norm_products w f f hw

theorem wordL2Energy_restriction_mean {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) :
    (∑ x : I → S, (∏ i, w (Sum.inl i) (x i)) *
      wordL2Energy (fun j => w (Sum.inr j)) (restrictSumLeft f x)) = wordL2Energy w f := by
  rw [wordL2Energy_split]
  simp only [wordL2Energy, restrictSumLeft, Finset.mul_sum, mul_assoc]

theorem wordL2Energy_productTest {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (p : I → S → ℂ) (hp : unitCoordinateFactors w p) :
    wordL2Energy w (wordProductTest p) = 1 := by
  unfold wordL2Energy
  simp only [wordProductTest, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact wordProductMass_total (fun i a => w i a * ‖p i a‖^2) hp

end Green17
end

-- Green17/ProductOverlapRestriction.lean
section
open scoped BigOperators
namespace Green17

theorem finiteWeightedInner_rect_right {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (f : A → B → ℂ) (p : A → ℂ) (q : B → ℂ) :
    finiteWeightedInner (fun x : A × B => u x.1 * v x.2)
      (fun x => f x.1 x.2) (fun x => p x.1 * q x.2) =
    finiteWeightedInner u (fun a => finiteWeightedInner v (f a) q) p := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul, star_mul]
  ring

theorem finiteWeightedInner_norm_sq_le_weightedSq {A : Type*} [Fintype A]
    (u : A → ℝ) (f p : A → ℂ) (hu : ∀ a, 0 ≤ u a) :
    ‖finiteWeightedInner u f p‖^2 ≤
      (∑ a, u a * ‖f a‖^2) * (∑ a, u a * ‖p a‖^2) := by
  have htri : ‖finiteWeightedInner u f p‖ ≤ ∑ a, u a * (‖f a‖ * ‖p a‖) := by
    unfold finiteWeightedInner
    refine (norm_sum_le _ _).trans ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu a)]
  have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ u
    (fun a => ‖f a‖ * ‖p a‖) (fun a => ‖f a‖^2) (fun a => ‖p a‖^2)
    (fun a _ => hu a) (fun a _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun a _ => sq_nonneg _) (fun a _ => sq_nonneg _)
    (fun a _ => by rw [mul_pow])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

theorem wordProduct_overlap_sq_le_freeze_left {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (p : I → S → ℂ) (q : J → S → ℂ)
    (hw : ∀ i a, 0 ≤ w i a)
    (hp : unitCoordinateFactors (fun i => w (Sum.inl i)) p) :
    ‖finiteWeightedInner (fun x : I ⊕ J → S => ∏ i, w i (x i))
      f (wordProductTest (Sum.elim p q))‖^2 ≤
    ∑ x : I → S, (∏ i, w (Sum.inl i) (x i)) *
      ‖finiteWeightedInner (fun y : J → S => ∏ j, w (Sum.inr j) (y j))
        (restrictSumLeft f x) (wordProductTest q)‖^2 := by
  rw [wordInner_sum_blocks]
  simp only [wordProductTest_sum, Sum.elim_inl, Sum.elim_inr]
  rw [finiteWeightedInner_rect_right
    (fun x : I → S => ∏ i, w (Sum.inl i) (x i))
    (fun y : J → S => ∏ j, w (Sum.inr j) (y j))
    (fun x y => f (Sum.elim x y)) (wordProductTest p) (wordProductTest q)]
  have hs := finiteWeightedInner_norm_sq_le_weightedSq
    (fun x : I → S => ∏ i, w (Sum.inl i) (x i))
    (fun x => finiteWeightedInner (fun y : J → S => ∏ j, w (Sum.inr j) (y j))
      (restrictSumLeft f x) (wordProductTest q)) (wordProductTest p)
    (fun x => Finset.prod_nonneg fun i _ => hw _ _)
  have hE := wordL2Energy_productTest (fun i : I => w (Sum.inl i)) p hp
  unfold wordL2Energy at hE
  rw [hE, mul_one] at hs
  exact hs

 
noncomputable def wordProductOverlapSq {I S : Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  sSup {r | ∃ p : I → S → ℂ, unitCoordinateFactors w p ∧
    r = ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i))
      f (wordProductTest p)‖^2}

theorem wordProductOverlapSq_test_bdd {I S : Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) :
    BddAbove {r | ∃ p : I → S → ℂ, unitCoordinateFactors w p ∧
      r = ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i))
        f (wordProductTest p)‖^2} := by
  refine ⟨wordL2Energy w f, ?_⟩
  rintro r ⟨p,hp,rfl⟩
  have h := finiteWeightedInner_norm_sq_le_weightedSq (fun x : I → S => ∏ i, w i (x i))
    f (wordProductTest p) (fun x => Finset.prod_nonneg fun i _ => hw _ _)
  change _ ≤ wordL2Energy w f * wordL2Energy w (wordProductTest p) at h
  rw [wordL2Energy_productTest w p hp, mul_one] at h
  exact h

theorem wordProductOverlapSq_test_le {I S : Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (p : I → S → ℂ) (hp : unitCoordinateFactors w p) :
    ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest p)‖^2
      ≤ wordProductOverlapSq w f :=
  le_csSup (wordProductOverlapSq_test_bdd w f hw) ⟨p,hp,rfl⟩

theorem wordProductOverlapSq_factor_one {I S : Type*} [Fintype S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) :
    unitCoordinateFactors w (fun _ _ => 1) := by
  intro i
  simpa using h1 i

theorem wordProductOverlapSq_nonneg {I S : Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    0 ≤ wordProductOverlapSq w f :=
  (sq_nonneg _).trans (wordProductOverlapSq_test_le w f hw _ (wordProductOverlapSq_factor_one w h1))

theorem wordProductOverlapSq_le_freeze_left {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    wordProductOverlapSq w f ≤
      ∑ x : I → S, (∏ i, w (Sum.inl i) (x i)) *
        wordProductOverlapSq (fun j => w (Sum.inr j)) (restrictSumLeft f x) := by
  unfold wordProductOverlapSq at ⊢
  apply csSup_le
  · exact ⟨_, fun _ _ => 1, wordProductOverlapSq_factor_one w h1, rfl⟩
  · rintro r ⟨p,hp,rfl⟩
    let pL (i : I) := p (Sum.inl i)
    let pR (j : J) := p (Sum.inr j)
    have he : Sum.elim pL pR = p := by funext i; cases i <;> rfl
    rw [← he]
    refine (wordProduct_overlap_sq_le_freeze_left w f pL pR hw (fun i => hp (Sum.inl i))).trans ?_
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left
      (wordProductOverlapSq_test_le _ _ (fun j a => hw (Sum.inr j) a) pR
        (fun j => hp (Sum.inr j)))
      (Finset.prod_nonneg fun i _ => hw (Sum.inl i) _)

end Green17
end

-- Green17/PhaseShortList.lean
section
open scoped BigOperators
namespace Green17

 
theorem weightedCorrelatedPacking_card {A J : Type*} [Fintype A] [Fintype J]
    (w : A → ℝ) (f : A → ℂ) (v : J → A → ℂ) (ε δ : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hf : (∑ a, w a * ‖f a‖^2) ≤ 1)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hgap : δ < ε^2)
    (hunit : ∀ j, finiteWeightedInner w (v j) (v j) = 1)
    (hcor : ∀ j, ε ≤ ‖finiteWeightedInner w f (v j)‖)
    (hpair : ∀ i j, i ≠ j → ‖finiteWeightedInner w (v i) (v j)‖ ≤ δ) :
    (Fintype.card J : ℝ) ≤ 1/(ε^2 - δ) := by
  classical
  let N : ℝ := Fintype.card J
  by_cases hN : N = 0
  · change N ≤ _
    rw [hN]
    positivity
  have hNp : 0 < N := lt_of_le_of_ne (by positivity) (Ne.symm hN)
  let z (j : J) := finiteWeightedInner w f (v j)
  let c (j : J) := z j / (‖z j‖ : ℂ)
  let G (x : A) := ∑ j, c j * v j x
  have hzn (j : J) : 0 < ‖z j‖ := hε.trans_le (hcor j)
  have hco (j : J) : ‖c j‖ = 1 := by
    dsimp [c]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hzn j)]
    exact div_self (hzn j).ne'
  have halign (j : J) : star (c j) * z j = (‖z j‖ : ℂ) := by
    have hn : (‖z j‖ : ℂ) ≠ 0 := by exact_mod_cast (hzn j).ne'
    dsimp [c]
    rw [map_div₀, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hn).2
    rw [← Complex.ofReal_mul, ← pow_two, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have hlin : finiteWeightedInner w f G = ∑ j, (‖z j‖ : ℂ) := by
    unfold finiteWeightedInner G
    simp only [star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← halign]
    unfold z finiteWeightedInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [star_mul]
    ring
  have hlow : N*ε ≤ ‖finiteWeightedInner w f G‖ := by
    rw [hlin, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (z j))]
    simpa [N] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcor j))
  have hnG : 0 ≤ ∑ a, w a * ‖G a‖^2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  have hupper : (∑ a, w a * ‖G a‖^2) ≤ N*(1+N*δ) := by
    have heq : (∑ a, w a * ‖G a‖^2) = ‖finiteWeightedInner w G G‖ := by
      rw [finiteWeightedInner_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnG]
    rw [heq]
    change ‖finiteWeightedInner w (fun a => ∑ j, c j * v j a) (fun a => ∑ j, c j * v j a)‖ ≤ _
    rw [finiteWeightedInner_sum_mul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ∑ j, ‖c i * star (c j) * finiteWeightedInner w (v i) (v j)‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : J, ∑ j : J, ((if i = j then (1:ℝ) else 0) + δ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simp only [norm_mul, norm_star, hco, one_mul]
        by_cases hij : i = j
        · subst j
          rw [hunit]
          simp [hδ]
        · simpa [hij] using hpair i j hij
      _ = _ := by simp [Finset.sum_add_distrib,N]; ring
  have hcs := finiteWeightedInner_norm_sq_le_weightedSq w f G hw
  have hs : (N*ε)^2 ≤ N*(1+N*δ) := (pow_le_pow_left₀ (mul_nonneg hNp.le hε.le) hlow 2).trans
    (hcs.trans ((mul_le_of_le_one_left hnG hf).trans hupper))
  have hs' : N*(ε^2-δ) ≤ 1 := by
    by_contra bad
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge bad) hNp
    nlinarith only [hh, hs]
  exact (le_div_iff₀ (sub_pos.mpr hgap)).2 hs'

private theorem weightedOverlap_symm {A : Type*} [Fintype A] (w : A → ℝ) (f g : A → ℂ) :
    ‖finiteWeightedInner w f g‖ = ‖finiteWeightedInner w g f‖ := by
  have h : star (finiteWeightedInner w f g) = finiteWeightedInner w g f := by
    unfold finiteWeightedInner
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [star_mul, star_star, show ∀ r : ℝ, star (r : ℂ) = r from Complex.conj_ofReal]
    ring
  rw [← h, norm_star]

 
theorem weightedCorrelatedShortList {A T : Type*} [Fintype A]
    (w : A → ℝ) (f : A → ℂ) (v : T → A → ℂ) (ε δ : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hf : (∑ a, w a * ‖f a‖^2) ≤ 1)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hgap : δ < ε^2)
    (hunit : ∀ j, finiteWeightedInner w (v j) (v j) = 1) :
    ∃ s : Finset T, (s.card : ℝ) ≤ 1/(ε^2-δ) ∧
      (∀ j ∈ s, ε ≤ ‖finiteWeightedInner w f (v j)‖) ∧
      ∀ j, ε ≤ ‖finiteWeightedInner w f (v j)‖ →
        ∃ i ∈ s, δ ≤ ‖finiteWeightedInner w (v j) (v i)‖ := by
  classical
  let Good (s : Finset T) : Prop :=
    (∀ j ∈ s, ε ≤ ‖finiteWeightedInner w f (v j)‖) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖finiteWeightedInner w (v i) (v j)‖ ≤ δ)
  let B := 1/(ε^2-δ)
  have hcap (s : Finset T) (hs : Good s) : (s.card : ℝ) ≤ B := by
    have h := weightedCorrelatedPacking_card w f (fun j : s => v j) ε δ hw hf hε hδ hgap
      (fun j => hunit j) (fun j => hs.1 j j.property)
      (fun i j hne => hs.2 i i.property j j.property (fun h => hne (Subtype.ext h)))
    rwa [Fintype.card_coe] at h
  let feasible (n : ℕ) : Prop := ∃ s : Finset T, Good s ∧ s.card = n
  have hzero : feasible 0 := ⟨∅, by simp [Good], rfl⟩
  let m := Nat.findGreatest feasible ⌊B⌋₊
  obtain ⟨s,hs,hsm⟩ : feasible m := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s,hcap s hs,hs.1,?_⟩
  intro j hj
  by_cases hjs : j ∈ s
  · refine ⟨j,hjs,?_⟩
    rw [hunit,norm_one]
    apply hgap.le.trans
    have hx := finiteWeightedInner_norm_sq_le_weightedSq w f (v j) hw
    have hy : (∑ a, w a * ‖v j a‖^2) = 1 := by
      apply Complex.ofReal_injective
      rw [← finiteWeightedInner_self, hunit, Complex.ofReal_one]
    rw [hy,mul_one] at hx
    exact (pow_le_pow_left₀ hε.le hj 2).trans (hx.trans hf)
  · by_contra hbad
    have hsep (i : T) (hi : i ∈ s) : ‖finiteWeightedInner w (v j) (v i)‖ ≤ δ :=
      le_of_lt (lt_of_not_ge fun h => hbad ⟨i,hi,h⟩)
    have hinsert : Good (insert j s) := by
      constructor
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hj
        · exact hs.1 i hi
      · intro i hi k hk hne
        rcases Finset.mem_insert.mp hi with hij | his
        · subst i
          rcases Finset.mem_insert.mp hk with hkj | hks
          · exact (hne hkj.symm).elim
          · exact hsep _ hks
        · rcases Finset.mem_insert.mp hk with hkj | hks
          · subst k
            rw [weightedOverlap_symm w (v i) (v j)]
            exact hsep _ his
          · exact hs.2 i his k hks hne
    have hn : (insert j s).card = m+1 := by rw [Finset.card_insert_of_notMem hjs,hsm]
    have hlimit := Nat.le_floor (hcap _ hinsert)
    rw [hn] at hlimit
    have hcontra : m+1 ≤ m := Nat.le_findGreatest (P := feasible) hlimit ⟨insert j s,hinsert,hn⟩
    omega

end Green17
end

-- Green17/ProductOverlapMask.lean
section
open scoped BigOperators
namespace Green17

theorem wordProductOverlapSq_reindex {I J S : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype S] (e : I ≃ J)
    (w : I → S → ℝ) (f : (I → S) → ℂ) :
    wordProductOverlapSq (fun j => w (e.symm j)) (fun y => f ((wordReindex e).symm y)) =
      wordProductOverlapSq w f := by
  unfold wordProductOverlapSq
  congr 1
  ext r
  constructor
  · rintro ⟨q,hq,hr⟩
    let p (i : I) := q (e i)
    have hP : wordProductTest q = fun y => wordProductTest p ((wordReindex e).symm y) := by
      funext y
      unfold wordProductTest
      apply Fintype.prod_equiv e.symm
      intro j
      simp [p]
    rw [hP, finiteWeightedInner_wordReindex] at hr
    exact ⟨p, fun i => by simpa [p] using hq (e i), hr⟩
  · rintro ⟨p,hp,hr⟩
    let q (j : J) := p (e.symm j)
    have hP : wordProductTest q = fun y => wordProductTest p ((wordReindex e).symm y) := by
      funext y
      unfold wordProductTest
      apply Fintype.prod_equiv e.symm
      intro j
      simp [q]
    refine ⟨q, fun j => hp (e.symm j), ?_⟩
    rw [hP, finiteWeightedInner_wordReindex]
    exact hr

 
def maskSlice {I S : Type*} (p : I → Prop) [DecidablePred p]
    (f : (I → S) → ℂ) (z : {i : I // ¬p i} → S) (x : {i : I // p i} → S) : ℂ :=
  f fun i => if h : p i then x ⟨i,h⟩ else z ⟨i,h⟩

theorem wordProductOverlapSq_le_maskSlice {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    wordProductOverlapSq w f ≤
      ∑ z : {i : I // ¬p i} → S, (∏ i, w i.1 (z i)) *
        wordProductOverlapSq (fun i : {i : I // p i} => w i.1) (maskSlice p f z) := by
  let e := Equiv.sumCompl (fun i : I => ¬p i)
  let d : {i : I // ¬¬p i} ≃ {i : I // p i} :=
    Equiv.subtypeEquivRight (fun i => not_not)
  let E : {i : I // ¬p i} ⊕ {i : I // p i} ≃ I :=
    (Equiv.sumCongr (Equiv.refl _) d.symm).trans e
  let W (i : {i : I // ¬p i} ⊕ {i : I // p i}) := w (E i)
  let F (y : ({i : I // ¬p i} ⊕ {i : I // p i}) → S) := f (wordReindex E y)
  have H := wordProductOverlapSq_le_freeze_left W F
    (fun i a => hw (E i) a) (fun i => h1 (E i))
  have hR : wordProductOverlapSq W F = wordProductOverlapSq w f := by
    have hRI (y : ({i : I // ¬p i} ⊕ {i : I // p i}) → S) :
        (wordReindex E.symm).symm y = wordReindex E y := by
      funext i
      rfl
    simpa only [W, F, hRI, Equiv.symm_symm] using wordProductOverlapSq_reindex E.symm w f
  rw [hR] at H
  have hL (i : {i : I // ¬p i}) : E (Sum.inl i) = i.1 := by simp [E, e]
  have hP (i : {i : I // p i}) : E (Sum.inr i) = i.1 := by simp [E, e, d]
  have hslice (z : {i : I // ¬p i} → S) : restrictSumLeft F z = maskSlice p f z := by
    funext x
    unfold maskSlice restrictSumLeft F
    congr 1
    funext i
    by_cases hi : p i
    · have h : E.symm i = Sum.inr ⟨i,hi⟩ := by
        apply E.injective
        rw [Equiv.apply_symm_apply, hP]
      simp [h, hi]
    · have h : E.symm i = Sum.inl ⟨i,hi⟩ := by
        apply E.injective
        rw [Equiv.apply_symm_apply, hL]
      simp [h, hi]
  simpa only [W,hL,hP,hslice] using H

end Green17
end

-- Green17/ProductOverlapNested.lean
section
open scoped BigOperators
namespace Green17

def maskKeepEquiv {I : Type*} (p q : I → Prop)
    (hpq : ∀ i, q i → p i) : {i : {j // p j} // q i.val} ≃ {i // q i} where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,hpq i.val i.property⟩,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

 
def maskComposeOutside {I S : Type*} (p q : I → Prop) [DecidablePred p]
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S) :
    {i : I // ¬q i} → S :=
  fun i => if h : p i.val then b ⟨⟨i.val,h⟩,i.property⟩ else a ⟨i.val,h⟩

theorem maskSlice_nested {I S : Type*} (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i) (f : (I → S) → ℂ)
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S)
    (x : {i : I // q i} → S) :
    maskSlice (fun i : {j // p j} => q i.val) (maskSlice p f a) b
      ((wordReindex (maskKeepEquiv p q hpq)).symm x) =
    maskSlice q f (maskComposeOutside p q a b) x := by
  unfold maskSlice
  congr 1
  funext i
  by_cases hp : p i
  · by_cases hq : q i
    · simp [hp,hq,maskKeepEquiv]
    · simp [hp,hq,maskComposeOutside]
  · have hq : ¬q i := fun h => hp (hpq i h)
    simp [hp,hq,maskComposeOutside]

theorem wordProductOverlapSq_le_nestedMaskSlice {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (a : {i : I // ¬p i} → S) :
    wordProductOverlapSq (fun i : {i : I // p i} => w i.val) (maskSlice p f a) ≤
      ∑ b : {i : {j // p j} // ¬q i.val} → S,
        (∏ i, w i.val.val (b i)) *
          wordProductOverlapSq (fun i : {i : I // q i} => w i.val)
            (maskSlice q f (maskComposeOutside p q a b)) := by
  let p' : {i : I // p i} → Prop := fun i => q i.val
  have H := wordProductOverlapSq_le_maskSlice p'
    (fun i => w i.val) (maskSlice p f a) (fun i => hw i.val) (fun i => h1 i.val)
  refine H.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  let E := maskKeepEquiv p q hpq
  symm
  have he (i : {i : I // q i}) : (E.symm i).val.val = i.val := rfl
  have hs := maskSlice_nested p q hpq f a b
  simpa only [p', E, he, hs] using
    (wordProductOverlapSq_reindex E (fun i => w i.val.val)
      (maskSlice (fun i : {i : I // p i} => q i.val) (maskSlice p f a) b))

end Green17
end

-- Green17/ProductOverlapMonotone.lean
section
open scoped BigOperators
namespace Green17

def maskOutsideIndexEquiv {I : Type*}
    (p q : I → Prop) [DecidablePred p] (hpq : ∀ i, q i → p i) :
    {i : I // ¬p i} ⊕ {i : {j // p j} // ¬q i.val} ≃ {i : I // ¬q i} where
  toFun := Sum.elim (fun i => ⟨i.val, fun h => i.property (hpq i.val h)⟩)
    (fun i => ⟨i.val.val,i.property⟩)
  invFun i := if h : p i.val then Sum.inr ⟨⟨i.val,h⟩,i.property⟩
    else Sum.inl ⟨i.val,h⟩
  left_inv i := by
    cases i with
    | inl i => simp [i.property]
    | inr i => simp [i.val.property]
  right_inv i := by
    by_cases h : p i.val <;> simp [h]

def maskOutsideWordEquiv {I S : Type*}
    (p q : I → Prop) [DecidablePred p] (hpq : ∀ i, q i → p i) :
    (({i : I // ¬p i} → S) × ({i : {j // p j} // ¬q i.val} → S)) ≃
      ({i : I // ¬q i} → S) :=
  (Equiv.sumArrowEquivProdArrow _ _ S).symm.trans (wordReindex (maskOutsideIndexEquiv p q hpq))

theorem maskOutsideWordEquiv_apply {I S : Type*}
    (p q : I → Prop) [DecidablePred p] (hpq : ∀ i, q i → p i)
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S) :
    maskOutsideWordEquiv p q hpq (a,b) = maskComposeOutside p q a b := by
  funext i
  by_cases h : p i.val <;>
    simp [maskOutsideWordEquiv, maskOutsideIndexEquiv, maskComposeOutside, h]

 
theorem maskOutside_sum_compose {I S R : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [CommSemiring R] (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i) (w : I → S → R) (F : ({i : I // ¬q i} → S) → R) :
    (∑ a : {i : I // ¬p i} → S, (∏ i, w i.val (a i)) *
      (∑ b : {i : {j // p j} // ¬q i.val} → S, (∏ i, w i.val.val (b i)) *
        F (maskComposeOutside p q a b))) =
      ∑ z : {i : I // ¬q i} → S, (∏ i, w i.val (z i)) * F z := by
  let E := maskOutsideIndexEquiv p q hpq
  let T : (({i : I // ¬p i} → S) × ({i : {j // p j} // ¬q i.val} → S)) → R := fun ab =>
    ((∏ i, w i.val (ab.1 i)) * (∏ i, w i.val.val (ab.2 i))) *
      F (maskComposeOutside p q ab.1 ab.2)
  have ht : (∑ a : {i : I // ¬p i} → S, (∏ i, w i.val (a i)) *
      (∑ b : {i : {j // p j} // ¬q i.val} → S, (∏ i, w i.val.val (b i)) *
        F (maskComposeOutside p q a b))) = ∑ ab, T ab := by
    rw [Fintype.sum_prod_type]
    simp only [T, Finset.mul_sum, mul_assoc]
  rw [ht]
  apply Fintype.sum_equiv (maskOutsideWordEquiv p q hpq)
  rintro ⟨a,b⟩
  rw [maskOutsideWordEquiv_apply]
  dsimp only [T]
  congr 1
  symm
  calc
    _ = ∏ j, w (E j).val (maskComposeOutside p q a b (E j)) := by
      apply Fintype.prod_equiv E.symm
      intro j
      simp
    _ = _ := by
      rw [Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        simp [E,maskOutsideIndexEquiv,maskComposeOutside,i.property]
      · apply Finset.prod_congr rfl
        intro i _
        simp [E,maskOutsideIndexEquiv,maskComposeOutside,i.val.property]

noncomputable def maskExpectedOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  ∑ a : {i : I // ¬p i} → S, (∏ i, w i.val (a i)) *
    wordProductOverlapSq (fun i : {i : I // p i} => w i.val) (maskSlice p f a)

theorem maskExpectedOverlapSq_anti {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (p q : I → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ i, q i → p i)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    maskExpectedOverlapSq p w f ≤ maskExpectedOverlapSq q w f := by
  unfold maskExpectedOverlapSq
  rw [← maskOutside_sum_compose p q hpq w]
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left
    (wordProductOverlapSq_le_nestedMaskSlice p q hpq w f hw h1 a)
    (Finset.prod_nonneg fun i _ => hw i.val _)

 
theorem maskExpectedOverlapSq_anti_coupled {I S Z : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [Fintype Z]
    (p q : Z → I → Prop) [∀ z, DecidablePred (p z)] [∀ z, DecidablePred (q z)]
    (m : Z → ℝ) (hm : ∀ z, 0 ≤ m z)
    (hpq : ∀ z, 0 < m z → ∀ i, q z i → p z i)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    (∑ z, m z * maskExpectedOverlapSq (p z) w f) ≤
      ∑ z, m z * maskExpectedOverlapSq (q z) w f := by
  apply Finset.sum_le_sum
  intro z _
  rcases (hm z).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left
      (maskExpectedOverlapSq_anti (p z) (q z) (hpq z h) w f hw h1) (hm z)

end Green17
end

-- Green17/BernoulliOverlapMonotone.lean
section
open scoped BigOperators
namespace Green17
open Classical

theorem productWord_sum_pushforward {I A B R : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [DecidableEq B]
    [CommSemiring R] (g : I → A → B) (u : I → A → R) (F : (I → B) → R) :
    (∑ a : I → A, (∏ i, u i (a i)) * F (fun i => g i (a i))) =
      ∑ b : I → B, (∏ i, ∑ a : A, if g i a = b i then u i a else 0) * F b := by
  classical
  let T (a : I → A) (b : I → B) : R :=
    (if (fun i => g i (a i)) = b then ∏ i, u i (a i) else 0) * F b
  have h₁ (a : I → A) : (∏ i, u i (a i)) * F (fun i => g i (a i)) = ∑ b, T a b := by
    simp only [T, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [h₁]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [T, ← Finset.sum_mul]
  congr 1
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (fun i => g i (a i)) = b
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    rw [ite_eq_left (congrFun h i)]
  · rw [ite_eq_right h]
    symm
    have H : ∃ i, g i (a i) ≠ b i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := H
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

noncomputable def bernoulliMaskOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (k : ℝ) (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  ∑ b : I → Bool, (∏ i, if b i then k else 1-k) *
    maskExpectedOverlapSq (fun i => b i = true) w f

 
noncomputable def maskCouplingWeight (l h : ℝ) : Fin 3 → ℝ :=
  fun a => if a = 0 then l else if a = 1 then h-l else 1-h

def maskCouplingSmall (a : Fin 3) : Bool := decide (a = 0)
def maskCouplingLarge (a : Fin 3) : Bool := decide (a ≠ 2)

theorem maskCouplingWeight_small (l h : ℝ) (b : Bool) :
    (∑ a : Fin 3, if maskCouplingSmall a = b then maskCouplingWeight l h a else 0) =
    if b then l else 1-l := by
  cases b <;> rw [Fin.sum_univ_three] <;>
    norm_num [maskCouplingSmall, maskCouplingWeight]

theorem maskCouplingWeight_large (l h : ℝ) (b : Bool) :
    (∑ a : Fin 3, if maskCouplingLarge a = b then maskCouplingWeight l h a else 0) =
    if b then h else 1-h := by
  cases b <;> rw [Fin.sum_univ_three] <;>
    norm_num [maskCouplingLarge, maskCouplingWeight]

theorem bernoulliMaskOverlapSq_anti {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (l h : ℝ) (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    bernoulliMaskOverlapSq h w f ≤ bernoulliMaskOverlapSq l w f := by
  let F (b : I → Bool) := maskExpectedOverlapSq (fun i => b i = true) w f
  have H := maskExpectedOverlapSq_anti_coupled
    (Z := I → Fin 3)
    (fun a i => maskCouplingLarge (a i) = true)
    (fun a i => maskCouplingSmall (a i) = true)
    (fun a => ∏ i, maskCouplingWeight l h (a i))
    (fun a => Finset.prod_nonneg fun i _ => by
      unfold maskCouplingWeight
      split
      · exact hl
      · split
        · exact sub_nonneg.mpr hlh
        · exact sub_nonneg.mpr hh)
    (fun a _ i hi => by
      have s : a i = 0 := of_decide_eq_true hi
      simp [maskCouplingLarge, s])
    w f hw h1
  have Hh := productWord_sum_pushforward (fun _ : I => maskCouplingLarge)
    (fun _ => maskCouplingWeight l h) F
  have Hl := productWord_sum_pushforward (fun _ : I => maskCouplingSmall)
    (fun _ => maskCouplingWeight l h) F
  simp only [maskCouplingWeight_large] at Hh
  simp only [maskCouplingWeight_small] at Hl
  unfold bernoulliMaskOverlapSq
  rw [← Hh, ← Hl]
  exact H

end Green17
end

-- Green17/BernoulliOverlapEvent.lean
section
open scoped BigOperators
namespace Green17
open Classical

theorem wordProductOverlapSq_le_energy {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    wordProductOverlapSq w f ≤ wordL2Energy w f := by
  unfold wordProductOverlapSq
  apply csSup_le
  · exact ⟨_, fun _ _ => 1, wordProductOverlapSq_factor_one w h1, rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    have h := finiteWeightedInner_norm_sq_le_weightedSq (fun x : I → S => ∏ i, w i (x i))
        f (wordProductTest p) (fun x => Finset.prod_nonneg fun i _ => hw _ _)
    change _ ≤ wordL2Energy w f * wordL2Energy w (wordProductTest p) at h
    rw [wordL2Energy_productTest w p hp, mul_one] at h
    exact h

theorem wordProductOverlapSq_hasOverlap {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (h1 : ∀ i, ∑ a, w i a = 1) (d : ℝ)
    (h : d^2 < wordProductOverlapSq w f) :
    hasWordProductOverlap w f d := by
  by_contra hn
  apply (not_le_of_gt h)
  unfold wordProductOverlapSq
  apply csSup_le
  · exact ⟨_, fun _ _ => 1, wordProductOverlapSq_factor_one w h1, rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    have hb : ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i))
        f (wordProductTest p)‖ ≤ d := by
      by_contra! hc
      exact hn ⟨p,hp,hc.le⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem finite_mass_of_large_score {X : Type*} [Fintype X]
    (μ P : X → ℝ) (U L : ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1)
    (hP : ∀ x, P x ≤ U) (hU : 0 < U) (hL : 0 ≤ L)
    (hm : L ≤ ∑ x, μ x * P x) :
    L / (2*U) ≤ ∑ x, if L/2 ≤ P x then μ x else 0 := by
  have H : (∑ x, μ x * P x) ≤
      L/2 + U * (∑ x, if L/2 ≤ P x then μ x else 0) := by
    calc
      _ ≤ ∑ x, (μ x * (L/2) + U * (if L/2 ≤ P x then μ x else 0)) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases h : L/2 ≤ P x
        · simp only [h, ite_true]
          have hh := mul_le_mul_of_nonneg_left (hP x) (hμ x)
          linarith [mul_nonneg (hμ x) (show 0 ≤ L/2 by positivity)]
        · simp only [h, ite_false, mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hμ x)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ₁,
        one_mul, Finset.mul_sum]
  apply (div_le_iff₀ (show 0 < 2*U by positivity)).2
  linarith only [H, hm, show
    (∑ x, if L/2 ≤ P x then μ x else 0) * (2*U) =
      2*(U * ∑ x, if L/2 ≤ P x then μ x else 0) by ring]

 
abbrev BernoulliRestriction (I S : Type*) :=
  Σ k : I → Bool, {i : I // ¬k i = true} → S

noncomputable def bernoulliRestrictionMass {I S : Type*}
    [Fintype I] [DecidableEq I] (k : ℝ) (w : I → S → ℝ)
    (a : BernoulliRestriction I S) : ℝ :=
  (∏ i, if a.1 i then k else 1-k) * (∏ i, w i.val (a.2 i))

theorem bernoulliRestrictionMass_nonneg {I S : Type*}
    [Fintype I] [DecidableEq I] (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (w : I → S → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (a : BernoulliRestriction I S) : 0 ≤ bernoulliRestrictionMass k w a := by
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ => by split; exact hk; exact sub_nonneg.mpr hk')
    (Finset.prod_nonneg fun i _ => hw i.val _)

theorem bernoulliRestrictionMass_total {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k : ℝ) (w : I → S → ℝ)
    (h1 : ∀ i, ∑ a, w i a = 1) :
    ∑ a : BernoulliRestriction I S, bernoulliRestrictionMass k w a = 1 := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ b : I → Bool, (∏ i, if b i then k else 1-k) *
        ∑ a : {i : I // ¬b i = true} → S, ∏ i, w i.val (a i) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      rfl
    _ = ∑ b : I → Bool, ∏ i, if b i then k else 1-k := by
      apply Finset.sum_congr rfl
      intro b _
      rw [wordProductMass_total (fun i : {i : I // ¬b i = true} => w i.val)
        (fun i => h1 i.val), mul_one]
    _ = 1 := wordProductMass_total (fun (_ : I) (b : Bool) => if b then k else 1-k)
      (fun _ => by simp)

theorem bernoulliMaskOverlapSq_eq_restrictionSum {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k : ℝ) (w : I → S → ℝ)
    (f : (I → S) → ℂ) :
    bernoulliMaskOverlapSq k w f =
      ∑ a : BernoulliRestriction I S, bernoulliRestrictionMass k w a *
        wordProductOverlapSq (fun i : {i : I // a.1 i = true} => w i.val)
          (maskSlice (fun i => a.1 i = true) f a.2) := by
  rw [Fintype.sum_sigma]
  simp only [bernoulliMaskOverlapSq, maskExpectedOverlapSq, bernoulliRestrictionMass,
    Finset.mul_sum, mul_assoc]

 
theorem bernoulliOverlap_witness_mass_of_le_density {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (l h B L : ℝ) (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B) (hL : 0 < L)
    (hmean : L ≤ bernoulliMaskOverlapSq h w f) :
    L / (2*B^2) ≤ ∑ a : BernoulliRestriction I S,
      if hasWordProductOverlap (fun i : {i : I // a.1 i = true} => w i.val)
          (maskSlice (fun i => a.1 i = true) f a.2) (√(L/4))
      then bernoulliRestrictionMass l w a else 0 := by
  let μ := bernoulliRestrictionMass l w
  let P (a : BernoulliRestriction I S) := wordProductOverlapSq
    (fun i : {i : I // a.1 i = true} => w i.val) (maskSlice (fun i => a.1 i = true) f a.2)
  have hμ := bernoulliRestrictionMass_nonneg l hl (hlh.trans hh) w hw
  have hP (a : BernoulliRestriction I S) : P a ≤ B^2 := by
    let v (i : {i : I // a.1 i = true}) := w i.val
    let g := maskSlice (fun i => a.1 i = true) f a.2
    exact (wordProductOverlapSq_le_energy v g (fun i => hw i.val) (fun i => h1 i.val)).trans
      (wordL2Energy_bound v g (fun i => hw i.val) (fun i => h1 i.val) B (fun _ => hf _))
  have H := hmean.trans (bernoulliMaskOverlapSq_anti l h hl hlh hh w f hw h1)
  rw [bernoulliMaskOverlapSq_eq_restrictionSum] at H
  refine (finite_mass_of_large_score μ P (B^2) L hμ
    (bernoulliRestrictionMass_total l w h1) hP (by positivity) hL.le H).trans ?_
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : L/2 ≤ P a
  · have he : (√(L/4))^2 < P a := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have hg := wordProductOverlapSq_hasOverlap
      (fun i : {i : I // a.1 i = true} => w i.val)
      (maskSlice (fun i => a.1 i = true) f a.2) (fun i => h1 i.val)
      (√(L/4)) he
    simp only [ha, hg, ite_true, μ, le_refl]
  · simp only [ha, ite_false]
    split
    · exact hμ a
    · rfl

end Green17
end
