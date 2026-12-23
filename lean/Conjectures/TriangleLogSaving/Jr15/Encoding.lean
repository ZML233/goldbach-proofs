import Conjectures.TriangleLogSaving.Jr15.Relabel
import Conjectures.TriangleLogSaving.Jr15.SceneBase

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

variable {L : Layout} {f : Pos → ℕ} {D : Finset ℕ}

def Recovers (L : Layout) :=
  ∀ e ∈ readers L, ∀ m d : Pos → ℝ, Scene L e m d → ∀ z ∈ pts L, d z = 0

lemma live_large (hD : (pts L).image f = D) (w : ℕ → ℝ)
    (hc : 3 ≤ (D.filter fun x => 0 < w x).card) : 3 ≤ (live L (w ∘ f)).card := by
  have hs : (D.filter fun x => 0 < w x) ⊆ (live L (w ∘ f)).image f := by
    intro x hx
    obtain ⟨h,hw⟩ := mem_filter.mp hx
    rw [← hD] at h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,hw⟩)
  exact hc.trans ((card_le_card hs).trans card_image_le)

lemma readout (hf : Set.InjOn f (pts L : Set Pos)) (hD : (pts L).image f = D)
    (w : ℕ → ℝ) (a : Pos) :
    (∑ x ∈ D, if x ∈ code L f a then -w x else w x) = score L (w ∘ f) a := by
  have eq (z : Pos) (hz : z ∈ pts L) :
      (if f z ∈ code L f a then -w (f z) else w (f z)) =
      (w ∘ f) z - 2 * (if z ∈ region L a then (w ∘ f) z else 0) := by
    simp only [mapped hf hz,Function.comp_apply]
    split <;> ring
  rw [← hD,sum_image hf,sum_congr rfl eq,sum_sub_distrib,← mul_sum,sum_ite_mem,
    inter_eq_right.mpr (region_sub L a)]
  rfl

lemma polarize {w v : Pos → ℝ} {e : Pos}
    (hw : ∀ x ∈ pts L, 0 ≤ w x) (hv : ∀ x ∈ pts L, 0 ≤ v x)
    (hc : 3 ≤ (live L w).card)
    (he : ∀ i ∈ readers L, i ≠ e → score L w i ^ 2 = score L v i ^ 2) :
    Scene L e (w+v) (w-v) := by
  constructor
  · exact fun x hx => add_nonneg (hw _ hx) (hv _ hx)
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    change 0 < w x + v x
    change w x - v x ≠ 0 at hd
    rcases hd.lt_or_gt with a|a <;> linarith [hw x hx,hv x hx]
  · apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi ne)
    simp only [score,total,Half,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib] at eq hn ⊢
    rcases eq with eq|eq
    · exact (hn (by linarith only [eq])).elim
    · linarith only [eq]

lemma reconstruct (recovery : Recovers L) (hf : Set.InjOn f (pts L : Set Pos))
    (hD : (pts L).image f = D) {E : Finset ℕ} (hE : E ∈ (readers L).image (code L f))
    (w v : ℕ → ℝ) (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (D.filter fun x => 0 < w x).card)
    (hs : ∀ U ∈ ((readers L).image (code L f)).erase E,
      (∑ x ∈ D, if x ∈ U then -w x else w x)^2 =
      (∑ x ∈ D, if x ∈ U then -v x else v x)^2) :
    ∀ x ∈ D, w x = v x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have hp (z) (hz : z ∈ pts L) : f z ∈ D := by rw [← hD]; exact mem_image_of_mem _ hz
  have heq (i) (hi : i ∈ readers L) (hne : i ≠ e) :
      score L (w ∘ f) i ^ 2 = score L (v ∘ f) i ^ 2 := by
    rw [← readout hf hD,← readout hf hD]
    exact hs _ (mem_erase.mpr ⟨fun h => hne (code_inj hf hi he h),mem_image_of_mem _ hi⟩)
  have sc := polarize (w := w ∘ f) (v := v ∘ f)
    (fun _ hz => hw _ (hp _ hz)) (fun _ hz => hv _ (hp _ hz)) (live_large hD w hc) heq
  intro x hx
  rw [← hD] at hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact sub_eq_zero.mp (recovery e he _ _ sc z hz)

end TLS09.J15
