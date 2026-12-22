import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Cuts

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace Lay

private lemma divIn {A B u v c M d r : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v)
    (hm : |B| ≤ M) (hd : |A-B| ≤ d) (hr : |u-v| ≤ r) :
    |A/u - B/v| ≤ d/c + M*r/(c*c) := by
  have up := hc.trans_le hu
  have vp := hc.trans_le hv
  rw [show A/u - B/v = (A-B)/u + B*(v-u)/(u*v) by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos up]
    exact div_le_div₀ (le_trans (abs_nonneg _) hd) hd hc hu
  · rw [abs_div, abs_mul, abs_sub_comm v, abs_of_pos (mul_pos up vp)]
    exact div_le_div₀ (mul_nonneg ((abs_nonneg _).trans hm) ((abs_nonneg _).trans hr))
      (mul_le_mul hm hr (abs_nonneg _) ((abs_nonneg _).trans hm))
      (mul_pos hc hc) (mul_le_mul hu hv hc.le up.le)

private lemma div4In {A B u v K r : ℝ} (hu : 1/4 ≤ u) (hv : 1/4 ≤ v)
    (hm : |B| ≤ 1) (hd : |A-B| ≤ K*r) (hr : |u-v| ≤ r) (hk : 0 ≤ K) (hr' : 0 ≤ r) :
    |A/u - B/v| ≤ 16*((1+K)*r) := by
  apply (divIn (by norm_num) hu hv hm hd hr).trans
  norm_num [div_eq_mul_inv]
  nlinarith [mul_nonneg hk hr']

private lemma smallIn {A u : ℝ} (hu : 1/4 ≤ u) (hm : |A| ≤ 1) : |A/u| ≤ 4 := by
  rw [abs_div, abs_of_pos (show 0 < u by linarith), div_le_iff₀ (by linarith : 0 < u)]
  linarith


private lemma fracIn (A y d : ℝ) : A/(y*d) = A/d/y := by
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

private lemma inner_reg {η K x : ℝ} {W a b : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (he : 0 < η) (he' : η ≤ 1/2) (hk : 0 ≤ K) (hw : Good K W a b R)
    (hx : η ≤ x ∧ x ≤ 1/2) :
    let l := max x (a x)
    let r := min ((1-x)/2) (b x)
    let f := fun y => R x y / (y*(1-x-y))
    peak l r f (4/η) ∧ ls l r f (100*(1+K)/η^2) := by
  have hxI : x ∈ I := ⟨he.le.trans hx.1, hx.2.trans (by norm_num)⟩
  have prop (y : ℝ) (hy : y ∈ Set.Icc (max x (a x)) (min ((1-x)/2) (b x))) :
      η ≤ y ∧ y ∈ I ∧ 1/4 ≤ 1-x-y := by
    have h1 : x ≤ y := (le_max_left _ _).trans hy.1
    have h2 : y ≤ (1-x)/2 := hy.2.trans (min_le_left _ _)
    exact ⟨hx.1.trans h1, ⟨hxI.1.trans h1, by linarith [hx.1]⟩, by linarith [hx.2]⟩
  constructor
  · intro y hy
    obtain ⟨h1,h2,h3⟩ := prop y hy
    change |R x y / (y*(1-x-y))| ≤ _
    rw [fracIn, abs_div, abs_of_pos (he.trans_le h1)]
    exact div_le_div₀ (by norm_num) (smallIn h3 ((hw x hxI).2.2.2.1 y h2)) he h1
  intro y hy z hz
  obtain ⟨hy1,hy2,hy3⟩ := prop y hy
  obtain ⟨hz1,hz2,hz3⟩ := prop z hz
  have hr : |1-x-y-(1-x-z)| ≤ |y-z| := by
    rw [show 1-x-y-(1-x-z) = z-y by ring, abs_sub_comm]
  have hR := (hw x hxI).2.2.2.1 z hz2
  have hd := div4In hy3 hz3 hR ((hw x hxI).2.2.2.2 y hy2 z hz2) hr hk (abs_nonneg _)
  change |R x y / (y*(1-x-y)) - R x z / (z*(1-x-z))| ≤ _
  rw [fracIn, fracIn]
  apply (divIn he hy1 hz1 (smallIn hz3 hR) hd (le_refl |y-z|)).trans
  have h0 : 0 ≤ (1+K)*|y-z| := by positivity
  field_simp
  linarith [mul_le_mul_of_nonneg_right he' h0, abs_nonneg (y-z),
    mul_nonneg hk (abs_nonneg (y-z))]

theorem inner_error {N p : ℕ} {η K C : ℝ} {W a b : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (h : large N) (hc : 1 ≤ C) (hq : QD N C) (he : 0 < η) (he' : η ≤ 1/2)
    (hp : p ∈ P N η) (hk : 0 ≤ K) (hw : Good K W a b R) :
    |(∑ q ∈ bigger N p a b, R (X N p) (X N q) / (q * (1-X N p-X N q))) -
       J a b R (X N p)| ≤ 500*C * (1+K) / (η^2 * L N) := by
  let x := X N p
  let f := fun y => R x y / (y*(1-x-y))
  let g := fun q : ℕ => R x (X N q) / (q * (1-x-X N q))
  have hl := h.lp
  have hc' : 0 < C := by linarith
  have hx : η ≤ x ∧ x ≤ 1/2 := pX h hp
  have hxI : x ∈ I := pI h he hp
  obtain ⟨hm,hd⟩ := inner_reg he he' hk hw hx
  have hmain := hq (max x (a x)) (min ((1-x)/2) (b x)) (4/η) (100*(1+K)/η^2) f
    (hxI.1.trans (le_max_left _ _)) ((min_le_right _ _).trans (hw x hxI).2.2.1.2)
    (by positivity) (by positivity) hm hd
  have eq : (∑ q ∈ box N (max x (a x)) (min ((1-x)/2) (b x)), X N q / q * f (X N q)) =
      ∑ q ∈ mid N p a b, g q := by
    refine sum_congr rfl fun q hq' => ?_
    have hy : 0 < X N q :=
      (he.trans_le hx.1).trans_le ((le_max_left _ _).trans (mem_filter.mp hq').2.1)
    unfold f g
    rw [fracIn, fracIn, div_mul_eq_mul_div, mul_div_cancel₀ _ hy.ne']
  rw [eq] at hmain
  have hsub : bigger N p a b ⊆ mid N p a b := filter_subset _ _
  have hcut : |(∑ q ∈ bigger N p a b, g q) - ∑ q ∈ mid N p a b, g q| ≤ 4/(η*L N) := by
    rw [abs_sub_comm, ← sum_sdiff hsub, add_sub_cancel_right]
    rcases (mid N p a b \ bigger N p a b).eq_empty_or_nonempty with h0 | ⟨q,hq'⟩
    · rw [h0, sum_empty, abs_zero]
      positivity
    have uni (r : ℕ) (hr : r ∈ mid N p a b \ bigger N p a b) : r = p := by
      obtain ⟨hrm,hrb⟩ := Finset.mem_sdiff.mp hr
      have pr := ((mid_iff h (prime_p hp).pos).mp hrm).2.1
      exact le_antisymm (le_of_not_gt fun hpr => hrb (mem_filter.mpr ⟨hrm,hpr⟩)) pr
    have hqp := uni q hq'
    subst q
    rw [sum_eq_single_of_mem p hq' (fun r hr hne => (hne (uni r hr)).elim)]
    have hu : x ≤ (1-x)/2 :=
      (mem_filter.mp (Finset.mem_sdiff.mp hq').1).2.2.trans (min_le_left _ _)
    have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (prime_p hp).pos
    change |R x x / ((p:ℝ)*(1-x-x))| ≤ _
    rw [fracIn, abs_div, abs_of_pos hp0]
    exact div_le_div₀ (by norm_num)
      (smallIn (by linarith [hx.2]) ((hw x hxI).2.2.2.1 x hxI))
      (by positivity) (prime_lower h hx.1)
  refine (abs_sub_le _ (∑ q ∈ mid N p a b, g q) _).trans ((add_le_add hcut hmain).trans ?_)
  field_simp
  linarith [mul_le_mul_of_nonneg_left he' hc'.le, mul_nonneg hc'.le hk]

end Lay
