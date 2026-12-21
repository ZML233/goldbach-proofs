import Mathlib

theorem Conjectures.Goldbach.RoughUnimodalDerivativeSign : (by
  classical
  exact ∀ (U F : ℝ → ℝ), AntitoneOn F (Set.Ici 0) →
    (∀ t : ℝ, HasDerivAt U (F |t|) t) →
    ∀ c d e : ℝ, 0 ≤ c → 0 ≤ d → 0 ≤ e →
    let V : ℝ → ℝ := fun t => U (t+c) - U (t-c)
    V (d+e) - V (d-e) - (V (-d+e) - V (-d-e)) ≤ 0) := by
  classical
  intro U F hF hU c d e hc hd he
  intro V
  have hV : ∀ t : ℝ, HasDerivAt V (F |t+c| - F |t-c|) t := by
    intro t
    have h1 : HasDerivAt (fun x => U (x + c)) (F |t+c|) t := (hU (t+c)).comp_add_const t c
    have h2 : HasDerivAt (fun x => U (x - c)) (F |t-c|) t := (hU (t-c)).comp_sub_const t c
    exact h1.sub h2
  have hdiff : Differentiable ℝ V := fun t => (hV t).differentiableAt
  have hanti : AntitoneOn V (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    rw [(hV t).deriv]
    have h3 : |t-c| ≤ |t+c| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ t + c)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 : F |t+c| ≤ F |t-c| :=
      hF (Set.mem_Ici.mpr (abs_nonneg (t-c))) (Set.mem_Ici.mpr (abs_nonneg (t+c))) h3
    linarith
  have hmono : MonotoneOn V (Set.Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro t ht
    rw [interior_Iic] at ht
    have ht' : t < 0 := ht
    rw [(hV t).deriv]
    have h3 : |t+c| ≤ |t-c| := by
      rw [abs_of_nonpos (by linarith : t - c ≤ 0)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 : F |t-c| ≤ F |t+c| :=
      hF (Set.mem_Ici.mpr (abs_nonneg (t+c))) (Set.mem_Ici.mpr (abs_nonneg (t-c))) h3
    linarith
  rcases le_total e d with h | h
  · have a1 : V (d+e) ≤ V (d-e) :=
      hanti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have a2 : V (-d-e) ≤ V (-d+e) :=
      hmono (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr (by linarith)) (by linarith)
    linarith
  · have a1 : V (d+e) ≤ V (-d+e) :=
      hanti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have a2 : V (-d-e) ≤ V (d-e) :=
      hmono (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr (by linarith)) (by linarith)
    linarith
