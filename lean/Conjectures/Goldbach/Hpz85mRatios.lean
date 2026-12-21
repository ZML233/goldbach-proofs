import Mathlib

namespace HpzRatios
open Finset

noncomputable def back (x : ℝ) := (1+x^2)/2

lemma back_le (n : ℕ) (x : ℝ) : x ≤ back^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (show back^[n] x ≤ (1+(back^[n] x)^2)/2 from by nlinarith [sq_nonneg (back^[n] x - 1)])

lemma back_one (n : ℕ) : back^[n] 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    norm_num [back]

lemma ratios (k : ℕ) (Z : ℝ) (hk : 0 < k) (hZ : 1 < Z) :
    ∃ r : ℕ → ℝ, (∀ i, 1 < r i) ∧ (∏ i ∈ range k, r i) = Z ∧
      ∀ i < k, 2 * r i = 1 + (r (i+1))^2 := by
  let f := fun x : ℝ => ∏ i ∈ range k, back^[k-i] x
  have hb : Continuous back := by unfold back; fun_prop
  have hf : Continuous f := continuous_finsetProd (range k) (fun i _ => hb.iterate (k-i))
  have h1 : f 1 = 1 := by simp [f,back_one]
  have h2 : Z ≤ f Z := by
    have aux (j : ℕ) : 1 ≤ ∏ i ∈ range j, back^[k-i] Z := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [prod_range_succ]
        exact one_le_mul_of_one_le_of_one_le ih (hZ.le.trans (back_le _ _))
    unfold f
    conv_rhs => arg 1; rw [show k = k-1+1 by omega]
    rw [prod_range_succ]
    exact le_trans (back_le (k-(k-1)) Z) (le_mul_of_one_le_left
      (by linarith [back_le (k-(k-1)) Z]) (aux _))
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hZ.le hf.continuousOn
    (show Z ∈ Set.Icc (f 1) (f Z) from ⟨by rw [h1]; exact hZ.le,h2⟩)
  have hx' : 1 < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact hZ.ne (h1.symm.trans he))
  refine ⟨fun i => back^[k-i] x,fun i => hx'.trans_le (back_le _ _),he,?_⟩
  intro i hi
  dsimp only
  rw [show k-i = (k-(i+1))+1 by omega,Function.iterate_succ_apply']
  unfold back
  ring

lemma cost (k : ℕ) (s r : ℕ → ℝ) (hs : ∀ i < k, 0 < s i)
    (h : ∀ i < k, 2 * r i = 1 + (r (i+1))^2) :
    (∑ i ∈ range k, ((s (i+1))^2 - (s i)^2) / s i) -
      (∑ i ∈ range k, (s (i+1) - s i * r i)^2 / s i) =
      (1 + (r k)^2) * s k - (1 + (r 0)^2) * s 0 := by
  rw [← sum_sub_distrib,← sum_range_sub (fun i => (1 + (r i)^2) * s i)]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  have hsi := hs i hi'
  rw [← h i hi']
  field_simp
  ring
end HpzRatios

theorem hpzRatio :
  ∀ (k : ℕ) (Z : ℝ), 0 < k → 1 < Z →
      let ok := fun t : ℕ → ℝ => t 0 = 1 ∧ t k = Z ∧ ∀ i < k, t i < t (i+1)
      let C := fun t : ℕ → ℝ => 1 + ∑ i ∈ Finset.range k, ((t (i+1))^2 - (t i)^2) / t i
      ∃ t, ok t ∧
        (∀ i : ℕ, i+1 < k → 2 * (t (i+1) / t i) = 1 + (t (i+2) / t (i+1))^2) ∧
        ∀ s, ok s → C s - C t =
          ∑ i ∈ Finset.range k, (s (i+1) - s i * (t (i+1) / t i))^2 / s i := by
  intro k Z hk hZ
  dsimp only
  obtain ⟨r,hr,hkZ,he⟩ := HpzRatios.ratios k Z hk hZ
  let t := fun j => ∏ i ∈ Finset.range j, r i
  have t0 : t 0 = 1 := by simp [t]
  have tk : t k = Z := hkZ
  have tp (i : ℕ) : 0 < t i := Finset.prod_pos (fun j _ => lt_trans zero_lt_one (hr j))
  have step (i : ℕ) : t (i+1) = t i * r i := Finset.prod_range_succ r i
  have ratio (i : ℕ) : t (i+1) / t i = r i := by
    rw [step,mul_div_cancel_left₀ _ (tp i).ne']
  refine ⟨t,⟨t0,tk,fun i _ => ?_⟩,?_,?_⟩
  · rw [step]
    exact lt_mul_of_one_lt_right (tp i) (hr i)
  · intro i hi
    rw [ratio,ratio]
    exact he i (by omega)
  intro s hs
  obtain ⟨s0,sk,si⟩ := hs
  have sp (i : ℕ) (hi : i < k) : 0 < s i := by
    induction i with
    | zero => rw [s0]; norm_num
    | succ i ih => exact (ih (by omega)).trans (si i (by omega))
  have cs := HpzRatios.cost k s r sp he
  have ct := HpzRatios.cost k t r (fun i _ => tp i) he
  have err : (∑ i ∈ Finset.range k, (t (i+1) - t i * r i)^2 / t i) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [step]; simp)
  rw [err,tk,t0] at ct
  rw [sk,s0] at cs
  simp only [ratio]
  linarith

theorem Conjectures.Goldbach.Hpz85mRatios : (
by
  classical
  exact
    ∀ (k : ℕ) (Z : ℝ), 0 < k → 1 < Z →
      let ok := fun t : ℕ → ℝ => t 0 = 1 ∧ t k = Z ∧ ∀ i < k, t i < t (i+1)
      let C := fun t : ℕ → ℝ => 1 + ∑ i ∈ Finset.range k, ((t (i+1))^2 - (t i)^2) / t i
      ∃ t, ok t ∧
        (∀ i : ℕ, i+1 < k → 2 * (t (i+1) / t i) = 1 + (t (i+2) / t (i+1))^2) ∧
        ∀ s, ok s → C s - C t =
          ∑ i ∈ Finset.range k, (s (i+1) - s i * (t (i+1) / t i))^2 / s i
) :=
  hpzRatio
