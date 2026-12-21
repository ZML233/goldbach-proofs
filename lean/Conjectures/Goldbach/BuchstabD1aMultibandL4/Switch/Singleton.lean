import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Volume

/- SPDX-License-Identifier: Apache-2.0
The summation argument is adapted from the accepted L2c Switch.Volume.
The new upper line acts directly on fee(t)/t. After clearing its positive
denominators the difference is a quartic. It is a nonnegative combination
of p, q, p²q, pq² and p²q², where p and q are the endpoint distances.
-/
open Finset
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star.L4
open EXBrick.SW613.High

variable {ν a A : ℝ} {P s : Finset ℕ} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ}

private theorem sum_linear {I : Finset ℕ} {m : ℕ → ℝ} {b : ℝ}
    (hn : ∀ i ∈ I, 0 ≤ m i)
    (hm : ∀ i ∈ I, (∑ j ∈ I with x j ≤ x i, m j) ≤ x i - a) :
    (∑ i ∈ I, m i * (b-x i)) ≤ (b-a)^2/2 := by
  let M := ∑ i ∈ I, m i
  let A (i j : ℕ) := if x j ≤ x i then m i*m j else 0
  have h₀ : M^2 ≤ ∑ i ∈ I, ∑ j ∈ I, (A i j + A j i) := by
    rw [sq]
    unfold M
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have h : 0 ≤ m i*m j := mul_nonneg (hn i hi) (hn j hj)
    unfold A
    rw [mul_comm (m j)]
    split_ifs <;> linarith
  have h₁ : ∑ i ∈ I, ∑ j ∈ I, A i j ≤ ∑ i ∈ I, m i * (x i - a) := by
    apply sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hm i hi) (hn i hi)
    rw [sum_filter,mul_sum] at h
    simpa only [A,mul_ite,mul_zero] using h
  simp only [sum_add_distrib] at h₀
  rw [sum_comm (f := fun i j => A j i)] at h₀
  have h₂ : (∑ i ∈ I, m i * (b-x i)) + (∑ i ∈ I, m i * (x i-a)) = M*(b-a) := by
    rw [← sum_add_distrib]
    unfold M
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  nlinarith only [h₀,h₁,h₂,sq_nonneg (M-(b-a))]


def rate (a A : ℝ) : Prop :=
  ∀ t : ℝ, a ≤ t → t ≤ 0.204318 →
  fee t (0.613-t-2*t) ≤ t * (A * (0.204318-t) + 0.11861)

private theorem central_rate : rate 0.1934 712.1 := by
  intro t ht hb
  have hd : 0 < t + (0.613-t-2*t) := by linarith
  rw [fee, ite_eq_left (by linarith : 0.613-t-2*t ≤ 0.99*t)]
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 2*t), ← mul_div_assoc,
      ← le_sub_iff_add_le, div_le_iff₀ hd]
  have hu := sub_nonneg.mpr ht
  have hv := sub_nonneg.mpr hb
  have hu' := sq_nonneg (t-0.1934)
  have hv' := sq_nonneg (0.204318-t)
  linarith only [hu,hv,mul_nonneg hu' hv,mul_nonneg hu hv',mul_nonneg hu' hv']

private theorem outer_rate : rate 0.200997 706.7 := by
  intro t ht hb
  have hd : 0 < t + (0.613-t-2*t) := by linarith
  rw [fee, ite_eq_left (by linarith : 0.613-t-2*t ≤ 0.99*t)]
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 2*t), ← mul_div_assoc,
      ← le_sub_iff_add_le, div_le_iff₀ hd]
  have hu := sub_nonneg.mpr ht
  have hv := sub_nonneg.mpr hb
  have hu' := sq_nonneg (t-0.200997)
  have hv' := sq_nonneg (0.204318-t)
  linarith only [hu,hv,mul_nonneg hu' hv,mul_nonneg hu hv',mul_nonneg hu' hv']

private theorem interval_estimate (Fs : Finset (Finset ℕ)) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hm : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
      (∑ i ∈ P with a ≤ x i ∧ x i ≤ b, w i * x i) ≤ b-a+1/10^10)
    (hs : ∀ s ∈ Fs, Bad ν P x w f s) (hc : ∀ s ∈ Fs, s.card = 1)
    (ha : 0.1934 ≤ a) (ha' : a ≤ min 0.200997 (firstCap ν)) (hA : 0 ≤ A) (hr : rate a A) :
    (∑ s ∈ Fs, f s) ≤ A * ((0.204318-(a-1/10^10))^2/2) + 0.11861 * (0.204318-(a-1/10^10)) := by
  let I := P.filter (fun i => a ≤ x i ∧ x i ≤ 0.204318)
  let m := fun i => w i * x i
  let g := fun i => m i * (A * (0.204318-x i) + 0.11861)
  have ha₀ : 0 < a := by linarith
  have ha₁ : a ≤ 0.204318 := by linarith [ha'.trans (min_le_left _ _)]
  have hn (i : ℕ) (hi : i ∈ I) : 0 ≤ m i := mul_nonneg
    (hw _ (mem_filter.mp hi).1) (ha₀.le.trans (mem_filter.mp hi).2.1)
  have hC : (0:ℝ) ≤ 0.11861 := by norm_num
  have hD : 0 ≤ A := hA
  have hg (i : ℕ) (hi : i ∈ I) : 0 ≤ g i := mul_nonneg (hn i hi)
    (add_nonneg (mul_nonneg hD (sub_nonneg.mpr (mem_filter.mp hi).2.2)) hC)
  have he (s : Finset ℕ) (h : s ∈ Fs) : s = {s.min' (hs s h).ne} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (min'_mem _ _))
      (by rw [hc _ h,card_singleton])).symm
  let p := fun s : Finset ℕ => if h : s.Nonempty then s.min' h else 0
  have hp (s : Finset ℕ) (h : s ∈ Fs) : p s = s.min' (hs s h).ne :=
    dite_eq_left (hs s h).ne
  have hmem (s : Finset ℕ) (h : s ∈ Fs) : p s ∈ I := by
    rw [hp s h]
    have hh := (hs s h).sub (min'_mem _ (hs s h).ne)
    exact mem_filter.mpr ⟨hh,ha'.trans ((hs s h).single (hc _ h)),hu _ hh⟩
  have hinj : Set.InjOn p Fs := by
    intro s h t h' he'
    have hs' : s = {p s} := by rw [hp s h]; exact he _ h
    have ht' : t = {p t} := by rw [hp t h']; exact he _ h'
    exact hs'.trans ((congrArg (fun i => ({i} : Finset ℕ)) he').trans ht'.symm)
  have hcost (s : Finset ℕ) (h : s ∈ Fs) : f s ≤ g (p s) := by
    have hp' := hmem s h
    have ht := (mem_filter.mp hp').2.1
    have ht' := (mem_filter.mp hp').2.2
    have hx := ha₀.trans_le ht
    have hw' := hw _ (mem_filter.mp hp').1
    have he' : s = {p s} := by rw [hp s h]; exact he _ h
    have h₁ : f s ≤ w (p s) * fee (x (p s)) (0.613-x (p s)-2*x (p s)) := by
      refine (hs s h).cost.trans_eq ?_
      rw [← hp s h,gap]
      have hf (v : ℕ → ℝ) : ∑ i ∈ s, v i = v (p s) := by
        conv_lhs => rw [he',sum_singleton]
      have hf' : ∏ i ∈ s, w i = w (p s) := by
        conv_lhs => rw [he',prod_singleton]
      rw [hf,hf']
    refine h₁.trans ((mul_le_mul_of_nonneg_left (hr _ ht ht') hw').trans_eq ?_)
    unfold g m
    ring
  have hi : Fs.image p ⊆ I := by
    intro i h
    obtain ⟨s,h',rfl⟩ := mem_image.mp h
    exact hmem s h'
  have hlin : ∑ i ∈ I, m i * (0.204318-x i) ≤ (0.204318-(a-1/10^10))^2/2 := by
    apply sum_linear hn
    intro i hi
    obtain ⟨_,ha',hb⟩ := mem_filter.mp hi
    have hI : I.filter (fun j => x j ≤ x i) = P.filter (fun j => a ≤ x j ∧ x j ≤ x i) := by
      ext j
      simp only [I,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.trans hb⟩,h.2.2⟩⟩
    rw [hI,sub_sub_eq_add_sub]
    exact (hm _ _ (by linarith) ha' (by linarith)).trans_eq (by ring)
  have hmass : ∑ i ∈ I, m i ≤ 0.204318-(a-1/10^10) :=
    (hm a 0.204318 (by linarith) ha₁ (by norm_num)).trans_eq (by ring)
  refine (sum_le_sum hcost).trans ?_
  rw [← sum_image hinj]
  refine (sum_le_sum_of_subset_of_nonneg hi (fun i h _ => hg i h)).trans ?_
  have hform : (∑ i ∈ I, g i) = A * (∑ i ∈ I, m i * (0.204318-x i)) +
      0.11861 * ∑ i ∈ I, m i := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold g; ring
  rw [hform]
  exact add_le_add (mul_le_mul_of_nonneg_left hlin hD) (mul_le_mul_of_nonneg_left hmass hC)

def priceOne (ν : ℝ) : ℝ := if middle ν then 0.04374 else 0.0043

theorem one_pay (Fs : Finset (Finset ℕ)) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hm : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
      (∑ i ∈ P with a ≤ x i ∧ x i ≤ b, w i * x i) ≤ b-a+1/10^10)
    (hs : ∀ s ∈ Fs, Bad ν P x w f s) (hc : ∀ s ∈ Fs, s.card = 1) :
    (∑ s ∈ Fs, f s) ≤ priceOne ν := by
  unfold priceOne
  split
  · have h₀ : 0.1934 ≤ firstCap ν := by
      unfold firstCap
      rw [le_max_iff]
      by_cases h : 0.1934 ≤ ν-0.00002
      · exact .inl h
      exact .inr (by linarith)
    refine (interval_estimate Fs hw hu hm hs hc le_rfl (le_min (by norm_num) h₀) (by norm_num : (0:ℝ) ≤ 712.1) central_rate).trans ?_
    norm_num
  next h =>
    have h₀ : 0.200997 ≤ firstCap ν := by
      unfold firstCap
      rw [le_max_iff]
      by_cases h' : 0.1858 ≤ ν-0.00002
      · have : ¬ν-0.00002 ≤ 0.201 := fun h'' => h ⟨h',h''⟩
        exact .inl (by linarith)
      exact .inr (by linarith)
    refine (interval_estimate Fs hw hu hm hs hc (by norm_num) (le_min le_rfl h₀) (by norm_num : (0:ℝ) ≤ 706.7) outer_rate).trans ?_
    norm_num

end EXBrick.SW613.Star.L4
end
