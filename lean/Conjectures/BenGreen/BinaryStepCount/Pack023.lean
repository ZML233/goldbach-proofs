import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Conjectures.BenGreen.BinaryStepCount.Pack019

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/SchmidtSwapArithmetic.lean
section
open scoped BigOperators
namespace Green17

 
theorem normalized_swap_spectral_mixture_le {J : Type*} [Fintype J] [DecidableEq J]
    (w : J → ℝ) (E : J → J → ℝ) (c : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1) (hc : ∀ j, w j ≤ c)
    (hd : ∀ j, E j j ≤ 1) (ho : ∀ j k, j ≠ k → E j k ≤ 1/2) :
    (∑ j, ∑ k, w j * w k * E j k) ≤ (1+c)/2 := by
  have hl (j k : J) : w j * w k * E j k ≤
      w j * w k / 2 + if j = k then w j ^ 2 / 2 else 0 := by
    by_cases h : j = k
    · subst k
      simp only [ite_true]
      have H := mul_le_mul_of_nonneg_left (hd j) (mul_nonneg (hw j) (hw j))
      linarith
    · simp only [h, ite_false, add_zero]
      have H := mul_le_mul_of_nonneg_left (ho j k h) (mul_nonneg (hw j) (hw k))
      linarith
  calc
    _ ≤ ∑ j, ∑ k, (w j * w k / 2 + if j = k then w j ^ 2 / 2 else 0) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hl j k
    _ = ∑ j, (w j / 2 + w j ^ 2 / 2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_add_distrib]
      have H : (∑ k, w j * w k / 2) = w j / 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hn, mul_one]
      rw [H]
      simp
    _ ≤ ∑ j, (w j / 2 + c * w j / 2) := by
      apply Finset.sum_le_sum
      intro j _
      have H : w j ^ 2 ≤ c * w j := by
        simpa only [pow_two] using (mul_le_mul_of_nonneg_right (hc j) (hw j))
      linarith
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hn, mul_one]
      ring

 
theorem normalized_swap_spectral_leading_weight {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (w : J → ℝ) (E : J → J → ℝ) (ε : ℝ) (hw : ∀ j, 0 ≤ w j)
    (hn : ∑ j, w j = 1) (hd : ∀ j, E j j ≤ 1) (ho : ∀ j k, j ≠ k → E j k ≤ 1/2)
    (h : 1-ε ≤ ∑ j, ∑ k, w j * w k * E j k) :
    ∃ j, 1-2*ε ≤ w j := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have H := normalized_swap_spectral_mixture_le w E (w j) hw hn
    (fun k => hj k (Finset.mem_univ k)) hd ho
  exact ⟨j, by linarith⟩

 
theorem spectral_mixture_single_le {J : Type*} [Fintype J] [DecidableEq J]
    (w : J → ℝ) (E : J → J → ℝ) (r : J)
    (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1) (he : ∀ j k, E j k ≤ 1)
    (ho : ∀ j k, j ≠ k → E j k ≤ 1/2) :
    (∑ j, ∑ k, w j * w k * E j k) ≤ w r ^ 2 * E r r + (1 - w r) := by
  let U (j : J) := if j = r then w j else 0
  let V (j : J) := if j = r then 0 else w j
  have hU : (∑ j, U j) = w r := by simp [U]
  have hV : (∑ j, V j) = 1 - w r := by
    have hv (j : J) : U j + V j = w j := by by_cases h : j = r <;> simp [U,V,h]
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset J) = Finset.univ) (fun j _ => hv j)
    rw [Finset.sum_add_distrib, hU, hn] at h
    linarith
  let B (j k : J) := U j * U k * E r r + (U j * V k + V j * U k)/2 + V j * V k
  have hpoint (j k : J) : w j * w k * E j k ≤ B j k := by
    by_cases hj : j = r <;> by_cases hk : k = r
    · simp [B,U,V,hj,hk]
    · have H := mul_le_mul_of_nonneg_left (ho j k (by intro h; exact hk (h ▸ hj)))
        (mul_nonneg (hw j) (hw k))
      simp only [B,U,V,hj,hk,ite_true,ite_false,zero_mul,mul_zero,zero_add,add_zero] at *
      linarith
    · have H := mul_le_mul_of_nonneg_left (ho j k (by intro h; exact hj (h.symm ▸ hk)))
        (mul_nonneg (hw j) (hw k))
      simp only [B,U,V,hj,hk,ite_true,ite_false,zero_mul,mul_zero,zero_add,add_zero] at *
      linarith
    · simpa [B,U,V,hj,hk] using mul_le_mul_of_nonneg_left (he j k) (mul_nonneg (hw j) (hw k))
  have hsum : (∑ j, ∑ k, B j k) = w r ^ 2 * E r r + (1-w r) := by
    have H (j : J) : (∑ k, B j k) =
        U j * w r * E r r + (U j * (1-w r) + V j * w r)/2 + V j * (1-w r) := by
      simp only [B, div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hU, hV]
    simp_rw [H]
    simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul, hU, hV]
    ring
  exact (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpoint j k).trans_eq hsum

 
theorem leading_swap_gain {q p q₁ : ℝ}
    (hq : (19:ℝ)/20 ≤ q) (hp : 9/10 ≤ p) (hp₁ : p ≤ 1)
    (h : q ≤ p^2*q₁ + (1-p)) : q + (1-p)/2 ≤ q₁ := by
  have hp0 : 0 ≤ p := by linarith
  have hpSq : p^2 ≤ 1 := by nlinarith
  have hδ : 0 ≤ 1-p := sub_nonneg.mpr hp₁
  have hmul : (1/2 : ℝ) ≤ (1+p)*q-1 := by
    have H := mul_le_mul (show (19:ℝ)/10 ≤ 1+p by linarith) hq (by norm_num) (by linarith)
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hmul hδ
  have ha : (1-p)/2 ≤ p^2*(q₁-q) := by nlinarith
  have hdiff : 0 ≤ q₁-q := by
    by_contra! hh
    have H := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) hh.le
    have H' : 0 < p^2 := sq_pos_of_pos (by linarith)
    have H'' := mul_neg_of_pos_of_neg H' hh
    linarith
  have hb := mul_le_mul_of_nonneg_right hpSq hdiff
  nlinarith

end Green17
end

-- Green17/WeightedSchmidt.lean
section
open scoped BigOperators Matrix ComplexConjugate

namespace Green17

open Classical

private theorem weighted_schmidt_inner_unscale {A : Type*} [Fintype A]
    (w : A → ℝ) (hw : ∀ a, 0 < w a) (f g : A → ℂ) :
    finiteWeightedInner w (fun a => f a / (Real.sqrt (w a) : ℂ))
      (fun a => g a / (Real.sqrt (w a) : ℂ)) = ∑ a, f a * star (g a) := by
  unfold finiteWeightedInner
  apply Finset.sum_congr rfl
  intro a _
  have hn : (Real.sqrt (w a) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (hw a)).ne'
  have hs : ((Real.sqrt (w a) : ℂ)) ^ 2 = (w a : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (hw a).le)
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← hs]
  field_simp

private theorem finiteWeightedInner_rect {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (f₁ g₁ : A → ℂ) (f₂ g₂ : B → ℂ) :
    finiteWeightedInner (fun p : A × B => u p.1 * v p.2)
      (fun p => f₁ p.1 * f₂ p.2) (fun p => g₁ p.1 * g₂ p.2) =
      finiteWeightedInner u f₁ g₁ * finiteWeightedInner v f₂ g₂ := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul, star_mul]
  ring

private theorem weighted_schmidt_energy {A B J : Type*}
    [Fintype A] [Fintype B] [Fintype J] [DecidableEq J]
    (u : A → ℝ) (v : B → ℝ)
    (L : J → A → ℂ) (R : J → B → ℂ) (c : J → ℝ)
    (hL : ∀ i j, finiteWeightedInner u (L i) (L j) = if i = j then 1 else 0)
    (hR : ∀ i j, finiteWeightedInner v (R i) (R j) = if i = j then 1 else 0) :
    (∑ a, ∑ b, u a * v b * ‖∑ j, (c j : ℂ) * (L j a * R j b)‖ ^ 2) =
      ∑ j, (c j)^2 := by
  rw [← Fintype.sum_prod_type (fun x : A × B =>
    u x.1 * v x.2 * ‖∑ j, (c j : ℂ) * (L j x.1 * R j x.2)‖ ^ 2)]
  rw [weighted_orthonormal_sum_norm_sq
    (fun x : A × B => u x.1 * v x.2) (fun j x => L j x.1 * R j x.2)]
  · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro j k
    rw [finiteWeightedInner_rect, hL, hR]
    split <;> simp_all

 
theorem weightedSchmidt {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ a, 0 < u a) (hv : ∀ b, 0 < v b)
    (F : A → B → ℂ) :
    ∃ (eig : A → ℝ)
      (c : {j // 0 < eig j} → ℝ) (L : {j // 0 < eig j} → A → ℂ)
      (R : {j // 0 < eig j} → B → ℂ),
      (∀ j, 0 < c j) ∧
      (∀ i j, finiteWeightedInner u (L i) (L j) = if i = j then 1 else 0) ∧
      (∀ i j, finiteWeightedInner v (R i) (R j) = if i = j then 1 else 0) ∧
      (∀ a b, F a b = ∑ j, (c j : ℂ) * (L j a * R j b)) ∧
      (∑ j, (c j)^2) = ∑ a, ∑ b, u a * v b * ‖F a b‖ ^ 2 := by
  classical
  let M : Matrix A B ℂ := fun a b => (Real.sqrt (u a) : ℂ) * (Real.sqrt (v b) : ℂ) * F a b
  let G := M * Mᴴ
  let hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  let P : Matrix A A ℂ := hG.eigenvectorUnitary
  let T : Matrix A B ℂ := Pᴴ * M
  let eig : A → ℝ := hG.eigenvalues
  have hcol : Pᴴ * P = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hrow : P * Pᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hdiag : Pᴴ * G * P = Matrix.diagonal (fun i => (eig i : ℂ)) := by
    have he := hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at he
    exact he
  have hT : T * Tᴴ = Matrix.diagonal (fun i => (eig i : ℂ)) := by
    simpa only [T, G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using hdiag
  have hTD (i j : A) : (∑ b, T i b * star (T j b)) = if i = j then (eig i : ℂ) else 0 := by
    have he := congrArg (fun N : Matrix A A ℂ => N i j) hT
    rw [Matrix.diagonal_apply] at he
    exact he
  have hnonpos (i : A) (hi : ¬ 0 < eig i) (b : B) : T i b = 0 := by
    have hs := congrArg Complex.re (hTD i i)
    simp only [ite_true, Complex.re_sum, Complex.ofReal_re] at hs
    have re (b : B) : (T i b * star (T i b)).re = ‖T i b‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    simp_rw [re] at hs
    have hb : ‖T i b‖ ^ 2 ≤ ∑ b, ‖T i b‖ ^ 2 :=
      Finset.single_le_sum (f := fun b => ‖T i b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have hz : ‖T i b‖ = 0 := by nlinarith [le_of_not_gt hi, norm_nonneg (T i b)]
    exact norm_eq_zero.mp hz
  have hPM : P * T = M := by
    dsimp only [T]
    rw [← Matrix.mul_assoc, hrow, Matrix.one_mul]
  let J := {j // 0 < eig j}
  let c (j : J) := Real.sqrt (eig j)
  let L (j : J) (a : A) := P a j / (Real.sqrt (u a) : ℂ)
  let R (j : J) (b : B) := (T j b / (c j : ℂ)) / (Real.sqrt (v b) : ℂ)
  have hc (i : J) : 0 < c i := Real.sqrt_pos.2 i.property
  have hcne (i : J) : (c i : ℂ) ≠ 0 := by exact_mod_cast (hc i).ne'
  have hL (i j : J) : finiteWeightedInner u (L i) (L j) = if i = j then 1 else 0 := by
    dsimp only [L]
    rw [weighted_schmidt_inner_unscale u hu]
    have he := congrArg (fun N : Matrix A A ℂ => N (j : A) (i : A)) hcol
    change (∑ a, star (P a j) * P a i) = _ at he
    simp_rw [mul_comm (star (P _ j)) (P _ i)] at he
    rw [Matrix.one_apply] at he
    by_cases hij : i = j
    · subst j
      simpa using he
    · have hji : (j : A) ≠ (i : A) := fun h => hij (Subtype.ext h.symm)
      simpa [hij, hji] using he
  have hR (i j : J) : finiteWeightedInner v (R i) (R j) = if i = j then 1 else 0 := by
    dsimp only [R]
    rw [weighted_schmidt_inner_unscale v hv]
    calc
      _ = (∑ b, T i b * star (T j b)) / ((c i : ℂ) * (c j : ℂ)) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b _
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm]
      _ = _ := by
        rw [hTD]
        by_cases hij : i = j
        · subst j
          have hs : (c i : ℂ) * (c i : ℂ) = (eig i : ℂ) := by
            exact_mod_cast (Real.mul_self_sqrt (le_of_lt i.property))
          simp only [ite_true, hs, div_self (show (eig i : ℂ) ≠ 0 by exact_mod_cast i.property.ne')]
        · have hn : (i : A) ≠ (j : A) := fun h => hij (Subtype.ext h)
          simp [hn, hij]
  have hExpansion (a : A) (b : B) : F a b = ∑ j, (c j : ℂ) * (L j a * R j b) := by
    have hs : (∑ j : J, P a j * T j b) = ∑ j : A, P a j * T j b := by
      let S := Finset.univ.filter (fun j : A => 0 < eig j)
      calc
        _ = ∑ j ∈ S, P a j * T j b :=
          (Finset.sum_subtype S (by simp [S]) (fun j => P a j * T j b)).symm
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ S)
          intro j _ hj
          have hn : ¬ 0 < eig j := by simpa [S] using hj
          simp [hnonpos j hn b]
    have hm := congrArg (fun N : Matrix A B ℂ => N a b) hPM
    change (∑ j : A, P a j * T j b) = _ at hm
    have hua : (Real.sqrt (u a) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hu a)).ne'
    have hvb : (Real.sqrt (v b) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hv b)).ne'
    calc
      _ = M a b / ((Real.sqrt (u a) : ℂ) * (Real.sqrt (v b) : ℂ)) := by
        change _ = ((Real.sqrt (u a) : ℂ) * (Real.sqrt (v b) : ℂ) * F a b) / _
        field_simp
      _ = (∑ j : J, P a j * T j b) / ((Real.sqrt (u a) : ℂ) * (Real.sqrt (v b) : ℂ)) := by
        rw [hs, hm]
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [L,R]
        field_simp [hcne j]
  refine ⟨eig,c,L,R,hc,hL,hR,hExpansion,?_⟩
  simpa only [← hExpansion] using (weighted_schmidt_energy u v L R c hL hR).symm

end Green17
end

-- Green17/SchmidtSwapSelect.lean
section
open scoped BigOperators
namespace Green17

theorem schmidt_select_for_near_unit_swap {I J S K : Type*} [Fintype I] [Fintype J]
    [Fintype S] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] [Subsingleton I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)))
    (hn : ∑ k, lam k ^ 2 = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    ∃ j, 1 - 2*(1 - wordSwapEnergy w f f) ≤ lam j ^ 2 ∧ lam j ^ 2 ≤ 1 ∧
      wordSwapEnergy w f f + (1-lam j^2)/2 ≤
        wordSwapEnergy (fun k => w (Sum.inr k)) (b j) (b j) := by
  let P (j : K) := lam j ^ 2
  let E (j k : K) := wordSwapEnergy (fun i => w (Sum.inr i)) (b j) (b k)
  let q := wordSwapEnergy w f f
  have hdec : q = ∑ j, ∑ k, P j * P k * E j k := wordSwapEnergy_schmidt w f a b lam ha hf
  have hnorm (j : K) : (∑ y : J → S, (∏ k, w (Sum.inr k) (y k)) * ‖b j y‖ ^ 2) = 1 := by
    have h := hb j j
    simp only [ite_true, finiteWeightedInner_self] at h
    exact_mod_cast h
  have hE (j k : K) : E j k ≤ 1 := by
    unfold E
    refine (wordSwapEnergy_le_norm_products _ _ _ (fun i x => hw (Sum.inr i) x)).trans_eq ?_
    rw [hnorm, hnorm, mul_one]
  have ho (j k : K) (hjk : j ≠ k) : E j k ≤ 1/2 := by
    apply wordSwapEnergy_orthogonal_le_half _ _ _ (fun i x => hw (Sum.inr i) x) (hnorm j) (hnorm k)
    simpa [hjk] using hb j k
  have : Nonempty K := by
    rcases isEmpty_or_nonempty K with h | h
    · let _ := h
      simp at hn
    · exact h
  obtain ⟨j,hj⟩ := normalized_swap_spectral_leading_weight P E (1-q)
    (fun k => sq_nonneg (lam k)) hn (fun j => hE j j) ho (by rw [← hdec]; ring_nf; rfl)
  have hP : P j ≤ 1 := by
    rw [← hn]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (lam k)) (Finset.mem_univ j)
  have hHi : (9:ℝ)/10 ≤ P j := by
    change (19:ℝ)/20 ≤ q at hnear
    linarith
  have hGain := spectral_mixture_single_le P E j (fun k => sq_nonneg (lam k)) hn hE ho
  rw [← hdec] at hGain
  exact ⟨j,hj,hP,leading_swap_gain hnear hHi hP hGain⟩

end Green17
end

-- Green17/NearSwapStep.lean
section
open scoped BigOperators
namespace Green17

noncomputable def wordL2Energy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  ∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖ ^ 2

theorem wordL2Energy_split {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) :
    wordL2Energy w f =
      ∑ x : I → S, ∑ y : J → S,
        (∏ i, w (Sum.inl i) (x i)) * (∏ j, w (Sum.inr j) (y j)) *
          ‖f (Sum.elim x y)‖ ^ 2 := by
  unfold wordL2Energy
  rw [← Fintype.sum_prod_type (fun p : (I → S) × (J → S) =>
      (∏ i, w (Sum.inl i) (p.1 i)) * (∏ j, w (Sum.inr j) (p.2 j)) * ‖f (Sum.elim p.1 p.2)‖ ^ 2)]
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J S)
  intro z
  have hs : Sum.elim (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) = z := by
    funext i
    cases i <;> rfl
  rw [Fintype.prod_sum_type]
  have hs' : Sum.elim ((Equiv.sumArrowEquivProdArrow I J S z).1)
      ((Equiv.sumArrowEquivProdArrow I J S z).2) = z := hs
  rw [hs']
  rfl

 
theorem high_swap_leading_factor {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [Subsingleton I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    ∃ c : ℝ, ∃ b : (J → S) → ℂ,
      0 < c ∧ wordL2Energy (fun j => w (Sum.inr j)) b = 1 ∧
      1 - 2*(1-wordSwapEnergy w f f) ≤ c^2 ∧ c^2 ≤ 1 ∧
      wordSwapEnergy w f f + (1-c^2)/2 ≤
        wordSwapEnergy (fun j => w (Sum.inr j)) b b := by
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
  have hsel := schmidt_select_for_near_unit_swap w f a b c
    (fun i x => (hw i x).le) hA hB hf hr hnear
  obtain ⟨j,hj,hj',hg⟩ := hsel
  refine ⟨c j,b j,hc j,?_,hj,hj',hg⟩
  have H := hb j j
  simp only [ite_true, finiteWeightedInner_self] at H
  exact_mod_cast H

 
theorem near_swap_overlap_induction_step {ε c m : ℝ}
    (hε : ε ≤ 1/20) (hc : 0 ≤ c) (hc₁ : c^2 ≤ 1)
    (hc₂ : 1-2*ε ≤ c^2) (hm : 1-2*ε+(1-c^2) ≤ m) :
    1-2*ε ≤ c*m := by
  let δ := 1-c^2
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ' : δ ≤ 2*ε := by dsimp [δ]; linarith
  have ha : 0 ≤ 1-2*ε+δ := by linarith
  have hc' : c^2 ≤ c := by
    have h₁ : c ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa using hc₁)
    nlinarith [mul_nonneg hc (sub_nonneg.mpr h₁)]
  change 1-2*ε+δ ≤ m at hm
  calc
    _ ≤ c^2*(1-2*ε+δ) := by
      have h : 0 ≤ δ*(2*ε-δ) := mul_nonneg hδ (sub_nonneg.mpr hδ')
      have E : c^2 = 1-δ := by dsimp [δ]; ring
      rw [E]
      nlinarith
    _ ≤ c*(1-2*ε+δ) := mul_le_mul_of_nonneg_right hc' ha
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hc

end Green17
end

-- Green17/SwapReindex.lean
section
open scoped BigOperators
namespace Green17

 
def wordReindex {I J S : Type*} (e : I ≃ J) : (I → S) ≃ (J → S) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := funext fun i => congrArg x (e.symm_apply_apply i)
  right_inv y := funext fun j => congrArg y (e.apply_symm_apply j)

@[simp] theorem wordReindex_apply {I J S : Type*} (e : I ≃ J) (x : I → S) (j : J) :
    wordReindex e x j = x (e.symm j) := rfl

@[simp] theorem wordReindex_symm_apply {I J S : Type*} (e : I ≃ J) (y : J → S) (i : I) :
    (wordReindex e).symm y i = y (e i) := rfl

 
theorem wordReindex_prod {I J S M : Type*} [Fintype I] [Fintype J] [CommMonoid M]
    (e : I ≃ J) (w : I → S → M) (x : I → S) :
    (∏ j, w (e.symm j) (wordReindex e x j)) = ∏ i, w i (x i) := by
  symm
  apply Fintype.prod_equiv e
  intro i
  simp

theorem exchange_wordReindex {I J S : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (m : Finset I) (x y : I → S) :
    exchange (e.finsetCongr m) (wordReindex e x) (wordReindex e y) =
      wordReindex e (exchange m x y) := by
  funext j
  have hm : j ∈ e.finsetCongr m ↔ e.symm j ∈ m := by
    rw [Equiv.finsetCongr_apply, Finset.mem_map]
    constructor
    · rintro ⟨i, hi, he⟩
      simpa [← he] using hi
    · intro hj
      exact ⟨e.symm j, hj, e.apply_symm_apply j⟩
  simp only [exchange, wordReindex_apply, hm]

theorem finiteWeightedInner_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (w : A → ℝ) (f g : A → ℂ) :
    finiteWeightedInner (fun b => w (e.symm b)) (fun b => f (e.symm b)) (fun b => g (e.symm b)) =
      finiteWeightedInner w f g := by
  symm
  unfold finiteWeightedInner
  apply Fintype.sum_equiv e
  intro a
  simp

theorem finiteWeightedInner_wordReindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    finiteWeightedInner (fun y : J → S => ∏ j, w (e.symm j) (y j))
      (fun y => f ((wordReindex e).symm y)) (fun y => g ((wordReindex e).symm y)) =
    finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f g := by
  symm
  unfold finiteWeightedInner
  apply Fintype.sum_equiv (wordReindex e)
  intro x
  simp only [Equiv.symm_apply_apply, wordReindex_prod]

 
theorem finiteWeightedInner_depWordReindex {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (S : J → Type*) [∀ j, Fintype (S j)]
    (w : (j : J) → S j → ℝ) (f g : ((j : J) → S j) → ℂ) :
    finiteWeightedInner (fun x : (i : I) → S (e i) => ∏ i, w (e i) (x i))
      (fun x => f (Equiv.piCongrLeft S e x)) (fun x => g (Equiv.piCongrLeft S e x)) =
    finiteWeightedInner (fun y : (j : J) → S j => ∏ j, w j (y j)) f g := by
  unfold finiteWeightedInner
  apply Fintype.sum_equiv (Equiv.piCongrLeft S e)
  intro x
  have hw : (∏ i, w (e i) (x i)) = ∏ j, w j (Equiv.piCongrLeft S e x j) := by
    apply Fintype.prod_equiv e
    intro i
    rw [Equiv.piCongrLeft_apply_apply]
  simp only [hw]

theorem wordL2Energy_reindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) :
    wordL2Energy (fun j => w (e.symm j)) (fun y => f ((wordReindex e).symm y)) =
      wordL2Energy w f := by
  symm
  unfold wordL2Energy
  apply Fintype.sum_equiv (wordReindex e)
  intro x
  simp only [Equiv.symm_apply_apply, wordReindex_prod]

 
theorem maskEnergy_reindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    maskEnergy (e.finsetCongr m) (fun j => w (e.symm j))
      (fun y => f ((wordReindex e).symm y)) (fun y => g ((wordReindex e).symm y)) =
        maskEnergy m w f g := by
  apply Complex.ofReal_injective
  rw [← fixedMask_repeated_eq_energy, ← fixedMask_repeated_eq_energy]
  symm
  apply Fintype.sum_equiv (Equiv.prodCongr (wordReindex e) (wordReindex e))
  intro p
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply, wordReindex_prod, exchange_wordReindex]

 
theorem wordSwapEnergy_reindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    wordSwapEnergy (fun j => w (e.symm j))
      (fun y => f ((wordReindex e).symm y)) (fun y => g ((wordReindex e).symm y)) =
        wordSwapEnergy w f g := by
  unfold wordSwapEnergy
  rw [← Fintype.card_congr e.finsetCongr]
  congr 1
  symm
  apply Fintype.sum_equiv e.finsetCongr
  intro m
  exact (maskEnergy_reindex e m w f g).symm

 
def finOneSumSucc (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

@[simp] theorem finOneSumSucc_inl (n : ℕ) (i : Fin 1) :
    finOneSumSucc n (Sum.inl i) = 0 := by
  apply Fin.ext
  simp [finOneSumSucc, finSumFinEquiv_apply_left, finCongr_apply]

@[simp] theorem finOneSumSucc_inr (n : ℕ) (i : Fin n) :
    finOneSumSucc n (Sum.inr i) = i.succ := by
  apply Fin.ext
  simp [finOneSumSucc, finSumFinEquiv_apply_right, finCongr_apply]

end Green17
end
