import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Scalar
import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Transfer
import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Model

noncomputable section
open Finset Filter
open scoped Classical
namespace QMix


theorem row {N p k : ℕ} {s c : Fin k → ℝ} {B C : ℝ} (g : Good N)
    (hC : 1 ≤ C) (hz : Zok N C) (hs : Small N C)
    (hp : p ∈ P N) (hf : Fit N p s c) (hB : 1 ≤ B)
    (hm : ∀ u v : ℝ, adm N p u → adm N p v → Match N p u v B) :
    max (Actual N p s c / Y N - D s c / ((p:ℝ)-2)) 0 ≤
      (18+4*B) * Err N * (1/((p:ℝ)-2)) +
      ((I N p).card:ℝ) * (128*C^2 * cost N / L N) / Y N +
      ((short N p).card:ℝ) * (128 * L N) / Y N := by
  have h1 := transfer g hC (u_estimate g hz) hs.e hs.h hp hf
  obtain ⟨hd,h2⟩ := model_bound g hp hf hB hm
  have hh := hs.h
  have he : 0 ≤ E N := by unfold E; positivity
  have h3 := (mul_le_mul_of_nonneg_left h2
    (show 0 ≤ (1+E N) / H N by positivity)).trans (scalar g hs hp hB _ hd)
  have hy := ypositive g
  have hq := ppm hp
  have hl := g.logpos
  have ha := g.A1
  have hr := (err_lims g).1
  have hu : 0 ≤ cost N := by unfold cost; positivity
  refine max_le ?_ (by positivity)
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  refine h1.trans ((add_le_add_left (add_le_add_left h3 _) _).trans_eq ?_)
  field_simp
  ring

end QMix
