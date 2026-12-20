import Conjectures.Erdos.P114.M0333
import Conjectures.Erdos.P114.M0324
import Conjectures.Erdos.P114.M0222
import Conjectures.Erdos.P114.M0167
import Conjectures.Erdos.P114.M0403
import Mathlib.Topology.Semicontinuity.Basic
noncomputable section
open Polynomial MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem upperSemicontinuous_length_coefficients (n : ℕ) (hn : 0 < n) :
    UpperSemicontinuous (fun a : Fin n → ℂ => length (monicFromCoefficients n a)) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro y
  apply isSeqClosed_iff_isClosed.mp
  intro a v ha hv
  have H := limsup_length_le_of_coeff_tendsto
    (fun k => monicFromCoefficients n (a k)) (monicFromCoefficients n v)
    (monicFromCoefficients_monic n v) (by rwa [monicFromCoefficients_natDegree])
    (fun k => monicFromCoefficients_monic n (a k))
    (fun k => by simp only [monicFromCoefficients_natDegree])
    (fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hv)
  have hle : ∀ k, y ≤ length (monicFromCoefficients n (a k)) := ha
  exact (le_limsup_of_frequently_le (Eventually.of_forall hle).frequently).trans H
theorem isClosed_centered_coefficients (n : ℕ) (hn : 0 < n) :
    IsClosed {a : Fin n → ℂ | IsCentered (monicFromCoefficients n a)} := by
  have heq : {a : Fin n → ℂ | IsCentered (monicFromCoefficients n a)} =
      {a | a ⟨n - 1, by omega⟩ = 0} := by
    ext a
    exact monicFromCoefficients_centered n hn a
  rw [heq]
  exact isClosed_eq (continuous_apply _) continuous_const
theorem exists_centered_length_maximizer (n : ℕ) (hn : 0 < n) :
    ∃ a : Fin n → ℂ, IsCentered (monicFromCoefficients n a) ∧
      ∀ b : Fin n → ℂ, IsCentered (monicFromCoefficients n b) →
        length (monicFromCoefficients n b) ≤ length (monicFromCoefficients n a) := by
  let f : (Fin n → ℂ) → ℝ≥0∞ := fun a => length (monicFromCoefficients n a)
  have hf := upperSemicontinuous_length_coefficients n hn
  let δ := (f 0).toReal
  have hdegree : 0 < (monicFromCoefficients n 0).natDegree := by
    rwa [monicFromCoefficients_natDegree]
  have hfinite : f 0 ≠ ⊤ := (length_lt_top _ hdegree).ne
  have hpos : 0 < δ := ENNReal.toReal_pos (length_pos _ hdegree).ne' hfinite
  have hδ : ENNReal.ofReal δ = f 0 := ENNReal.ofReal_toReal hfinite
  let S : Set (Fin n → ℂ) := {a | IsCentered (monicFromCoefficients n a)} ∩ f ⁻¹' Ici (f 0)
  have hSclosed : IsClosed S :=
    (isClosed_centered_coefficients n hn).inter (hf.isClosed_preimage (f 0))
  obtain ⟨B, hB⟩ := length_superlevel_bounded n hn δ hpos
  have hSbound : S ⊆ closedBall 0 B := by
    intro a ha
    simp only [mem_closedBall, dist_zero_right]
    apply hB a ha.1
    rw [hδ]
    exact ha.2
  have hScompact : IsCompact S := (isCompact_closedBall (0 : Fin n → ℂ) B).of_isClosed_subset
    hSclosed hSbound
  have hzero : (0 : Fin n → ℂ) ∈ S := by
    refine ⟨(monicFromCoefficients_centered n hn 0).mpr rfl, ?_⟩
    change f 0 ≤ f 0
    exact le_rfl
  obtain ⟨a, ha, hmax⟩ := (hf.upperSemicontinuousOn S).exists_isMaxOn ⟨0, hzero⟩ hScompact
  refine ⟨a, ha.1, ?_⟩
  intro b hb
  by_cases hge : f 0 ≤ f b
  · exact hmax ⟨hb, hge⟩
  · exact (le_of_lt (lt_of_not_ge hge)).trans ha.2
theorem exists_length_maximizer (n : ℕ) (hn : 0 < n) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p := by
  obtain ⟨a, ha, hmax⟩ := exists_centered_length_maximizer n hn
  refine ⟨monicFromCoefficients n a, monicFromCoefficients_monic n a,
    monicFromCoefficients_natDegree n a, ha, ?_⟩
  intro q hq hdq
  obtain ⟨hcq, hdcq, hccq, hlcq⟩ := centeredPolynomial_spec q hq (by omega)
  have heq := monicFromCoefficients_toFn_of_degree (centeredPolynomial q) n hcq (by omega)
  have H := hmax (Polynomial.toFn n (centeredPolynomial q)) (by simpa only [heq] using hccq)
  simpa only [heq, hlcq] using H
theorem exists_length_maximizer_on_unit_circle (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      (∀ v ∈ criticalValues p, ‖v‖ = 1) ∧
      ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p := by
  obtain ⟨p, hp, hd, hc, hm⟩ := exists_length_maximizer n (by omega)
  exact ⟨p, hp, hd, hc, critical_values_on_unit_circle_of_maximal n hn p hp hd hm, hm⟩
end EHP
