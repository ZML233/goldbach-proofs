import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomQmkContinuous : (by classical exact ∀ {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}, Continuous a → Continuous b → Continuous c → Continuous d → Continuous fun x => (⟨a x, b x, c x, d x⟩ : Quaternion ℝ)) := by
  intro X _ a b c d ha hb hc hd
  have hq : (fun x => (⟨a x, b x, c x, d x⟩ : Quaternion ℝ)) =
      fun x => a x • (⟨1, 0, 0, 0⟩ : Quaternion ℝ) +
               b x • (⟨0, 1, 0, 0⟩ : Quaternion ℝ) +
               c x • (⟨0, 0, 1, 0⟩ : Quaternion ℝ) +
               d x • (⟨0, 0, 0, 1⟩ : Quaternion ℝ) := by
    funext x
    ext <;> simp
  rw [hq]
  exact (((ha.smul continuous_const).add (hb.smul continuous_const)).add
    (hc.smul continuous_const)).add (hd.smul continuous_const)
