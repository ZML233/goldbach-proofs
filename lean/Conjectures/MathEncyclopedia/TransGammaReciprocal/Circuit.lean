import Conjectures.MathEncyclopedia.TransGammaReciprocal.Loops

-- SPDX-License-Identifier: Apache-2.0
/-!
# A four-edge circuit

Move from sheet (1,1) to (ζ,1), then (ζ,ζ), (1,ζ) and back to (1,1).
At the four corners, only the transition constants survive.
-/

noncomputable section
namespace GammaReciprocal
open Complex Set
open OAI.NumberTheory.Transcendence Curves

variable {n a b : ℕ} {K : IntermediateField ℚ ℂ}
  {A : Type} [CommRing A] [Algebra K A]

namespace Model
variable (m : Model n K A)

theorem basepoint (hn : 0 < n) (hr : root n (1/2) ∈ K) :
    ∃ x : Sol (RingHom.id K) A,
      x.extend (algebraMap K ℂ) ∈ m.patch 1 ∧
      x.extend (algebraMap K ℂ) ∈ m.swap.patch 1 := by
  let r : K := ⟨_,hr⟩
  have hr' : (r:ℂ) ^ n = 1/2 := root_pow hn _
  have hr0 : (r:ℂ) ≠ 0 := root_ne hn (by norm_num)
  have h0 : r ≠ 0 := fun e => hr0 (congrArg K.val e)
  have he : r^n + r^n = 1 := by
    apply K.val.injective
    rw [map_add, map_pow, map_one]
    change (r:ℂ)^n + (r:ℂ)^n = 1
    rw [hr']; norm_num
  obtain ⟨x,hx,hy⟩ := m.lift (RingHom.id K) r r h0 h0 he
  let p := x.extend (algebraMap K ℂ)
  have hx' : p m.x = (r:ℂ) := by rw [show p = _ from rfl, Sol.extend_apply, hx]; rfl
  have hy' : p m.y = (r:ℂ) := by rw [show p = _ from rfl, Sol.extend_apply, hy]; rfl
  have hrp : (r:ℂ) ∈ region n := by rw [region, mem_ofPred_eq, hr']; norm_num
  have hrt : (r:ℂ) / root n ((r:ℂ)^n) = 1 := by rw [hr']; exact div_self hr0
  refine ⟨x,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · change p m.x ∈ region n
    rwa [hx']
  · change p m.y / root n (p m.y ^ n) = 1
    rwa [hy']
  · change p m.y ∈ region n
    rwa [hy']
  · change p m.x / root n (p m.x ^ n) = 1
    rwa [hx']

variable [IsAnalyticCurve (Points K A)]

set_option maxHeartbeats 600000 in
theorem circuit (hn : 0 < n) {ζ : ℂ} (hζ : ζ^n = 1)
    {x : Points K A} (hx : x ∈ m.patch 1) (hx' : x ∈ m.swap.patch 1) :
    ∃ γ : πpath x x, ∀ a b : ℕ, 0 < a → 0 < b →
      regularWord γ [m.form a b] = factor ζ a b * beta n a b := by
  obtain ⟨y,hy,hy'⟩ := m.corner hn hζ (one_pow _)
  obtain ⟨z,hz,hz'⟩ := m.corner hn hζ hζ
  obtain ⟨w,hw,hw'⟩ := m.corner hn (one_pow _) hζ
  obtain ⟨u₁,h₁⟩ := m.join_patch hn hx hy
  obtain ⟨u₂,h₂⟩ := m.swap.join_patch hn hy' hz'
  obtain ⟨u₃,h₃⟩ := m.join_patch hn hz hw
  obtain ⟨u₄,h₄⟩ := m.swap.join_patch hn hw' hx'
  refine ⟨(((Path.Homotopic.Quotient.mk u₁).trans (.mk u₂)).trans
    (.mk u₃)).trans (.mk u₄), ?_⟩
  intro a b ha hb
  rw [regularWord.single_trans, regularWord.single_trans, regularWord.single_trans,
    m.on_patch hn ha b u₁ h₁, m.on_other hn a hb u₂ h₂, m.on_patch hn ha b u₃ h₃,
    m.on_other hn a hb u₄ h₄, factor]
  have ex := m.transition hn ha hb hx hx'
  have ey := m.transition hn ha hb hy hy'
  have ez := m.transition hn ha hb hz hz'
  have ew := m.transition hn ha hb hw hw'
  simp only [one_pow] at ex ey ew
  linear_combination ey - ez + ew - ex

end Model
end GammaReciprocal
