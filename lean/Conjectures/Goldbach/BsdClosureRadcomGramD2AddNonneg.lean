import Mathlib

/- Goldbach BSD closure, OpenAI math family 386. Statement from
   OAI/NumberTheory/BSD/RADCOM/C11/Gram/Differences.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

namespace SecondAlong
variable {G : Type*} [AddCommGroup G]

def curvature (f : G → ℝ) (z a : G) := f (a + z) + f (a - z) - 2 * f a

/-- Constancy in one direction suffices for translation invariance of the mixed part. -/
lemma shift {f : G → ℝ} {x : G} (h : ∀ a b, curvature f x a = curvature f x b)
    (y a : G) :
    curvature f (x + y) (a + x) - curvature f y (a + x) =
    curvature f (x + y) a - curvature f y a := by
  have h₁ := h (a+x+y) (a-y)
  unfold curvature at h₁ ⊢
  rw [show a + x + (x+y) = a+x+y+x by abel, show a+x-(x+y) = a-y by abel,
    show a+(x+y) = a+x+y by abel, show a-(x+y) = a-y-x by abel,
    show a+x-y = a-y+x by abel]
  rw [show a+x+y-x = a+y by abel] at h₁
  linear_combination h₁

end SecondAlong

namespace SecondAlong
variable {G : Type*} [AddCommGroup G]

/-- A lower bound on the values prevents negative constant curvature on any orbit. -/
theorem nonneg {f : G → ℝ} {z : G} {L : ℝ} (hf : ∀ a, L ≤ f a)
    (step : ∀ b, curvature f z (b+z) = curvature f z b) (a : G) :
    0 ≤ curvature f z a := by
  let S := {r : ℝ | ∃ b, f b = r ∧ curvature f z b = curvature f z a}
  have hne : S.Nonempty := ⟨f a, a, rfl, rfl⟩
  have hl : BddBelow S := ⟨L, by rintro _ ⟨b,rfl,_⟩; exact hf b⟩
  by_contra! h
  have ht : sInf S < sInf S - curvature f z a / 2 := by linarith
  obtain ⟨r,⟨b,rfl,hb⟩,hsmall⟩ := exists_lt_of_csInf_lt hne ht
  have left : sInf S ≤ f (b-z) := csInf_le hl (show f (b-z) ∈ S from
    ⟨b-z,rfl,by rw [← step (b-z), sub_add_cancel, hb]⟩)
  have right : sInf S ≤ f (b+z) :=
    csInf_le hl (show f (b+z) ∈ S from ⟨b+z,rfl,(step b).trans hb⟩)
  rw [← hb] at hsmall
  unfold curvature at hsmall
  linarith only [left,right,hsmall]

end SecondAlong

theorem Conjectures.Goldbach.BsdClosureRadcomGramD2AddNonneg : (by classical exact ∀ {G : Type*} [AddCommGroup G] {f : G → ℝ} {x y : G}, let d2 : (G → ℝ) → G → G → ℝ := fun f x a => f (a + x) + f (a - x) - 2 * f a; (∀ a, 0 ≤ f a) → (∀ a b, d2 f x a = d2 f x b) → (∀ a b, d2 f y a = d2 f y b) → ∀ a : G, 0 ≤ d2 f (x + y) a) := by
  intro G _ f x y _ hf hx hy
  change ∀ a b, SecondAlong.curvature f x a = SecondAlong.curvature f x b at hx
  change ∀ a b, SecondAlong.curvature f y a = SecondAlong.curvature f y b at hy
  apply SecondAlong.nonneg (z := x+y) hf
  intro b
  have h₁ := SecondAlong.shift hx y b
  rw [hy (b+x) b] at h₁
  have h₂ := SecondAlong.shift hy x (b+x)
  rw [hx (b+x+y) (b+x), add_comm y x] at h₂
  rw [← add_assoc]
  exact (sub_left_inj.mp h₂).trans (sub_left_inj.mp h₁)
