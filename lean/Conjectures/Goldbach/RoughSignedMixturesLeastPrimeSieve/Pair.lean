import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Apx
import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Prog

noncomputable section
open Finset Filter
open scoped Classical
namespace QMix


open SelTr (S)
variable {N p : ℕ} {B C s t : ℝ}

theorem err_lims (g : Good N) :
    0 < Err N ∧ 1 / L N ≤ Err N ∧ A N^3 / L N ≤ Err N ∧ E N ≤ Err N := by
  have ha := g.A1
  have hl := g.logpos
  have hsl : Real.sqrt (L N) ≤ L N := (Real.sqrt_le_iff).mpr ⟨hl.le,by nlinarith [g.one]⟩
  have he : A N^3 / L N ≤ Err N := div_le_div_of_nonneg_left (by positivity)
    (by positivity) hsl
  refine ⟨by unfold Err; positivity, le_trans ?_ he, he,?_⟩
  · exact div_le_div_of_nonneg_right (one_le_pow₀ ha) hl.le
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 2 ≤ (3:ℕ))) (by positivity)

private theorem scale_err (g : Good N) (hp : p ∈ P N) (hB : 1 ≤ B) :
    B * N / (p * L N^10) ≤ Y N * L N / ((p:ℝ)-2) * (B/S 1 * Err N) := by
  have hs := SelTr.sPos 1
  have hu := slow N
  have hsN := SelTr.sPos N
  have hn := g.pos
  have hl := g.logpos
  have hq := ppm hp
  have h : 0 < (p:ℝ) := by linarith
  calc
    _ ≤ B * N / (((p:ℝ)-2) * L N^2) := by
      gcongr <;> first | exact g.one | norm_num
    _ = (S 1 * N / L N^2) * L N / ((p:ℝ)-2) * (B/S 1 * (1 / L N)) := by field_simp
    _ ≤ _ := by
      unfold Y
      have he := (err_lims g).2.1
      gcongr

theorem pairing : ∃ B : ℝ, 1 ≤ B ∧ ∀ (N : ℕ) (C : ℝ), Good N → 1 ≤ C →
    Zok N C → C * A N ^ 3 / L N ≤ 1 →
    ∀ p ∈ P N, ∀ s t : ℝ, adm N p s → adm N p t → Match N p s t (B+C) := by
  obtain ⟨b,hb,hprog⟩ := prog
  refine ⟨max 1 (b/S 1),le_max_left ..,?_⟩
  intro N C g hC hz hc p hp s t hs ht
  have hl := g.logpos
  have hy := ypositive g
  have hq := ppm hp
  have he := (err_lims g).1
  have hprog' := hprog N p s t g hp hs ht (coeff_bound g hz hc hp hs) (coeff_bound g hz hc hp ht)
  unfold Match
  apply (abs_sub_le _ (Jpair N p s t) _).trans
  rw [add_mul,mul_add]
  refine add_le_add (hprog'.trans ((scale_err g hp hb).trans ?_))
    ((jpair_err g hz hp hs ht).trans ?_)
  · gcongr
    exact le_max_right _ _
  · rw [mul_div_assoc C (A N^3)]
    have ha := (err_lims g).2.2.1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)

end QMix
