import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part52

/- TempoRay -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe

variable {g i : ℕ} {I J : Block}

lemma ray_fraction {F : Type} [Field F] (v w z b : F) (u : v≠0) (r : w≠0) :
    b⁻¹*z = w⁻¹*v*(z/v)*(b/w)⁻¹ := by
  rw [inv_div]
  simp only [div_eq_mul_inv]
  calc
    _ = b⁻¹*z * ((w⁻¹*w)*(v*v⁻¹)) := by
      rw [inv_mul_cancel₀ r,mul_inv_cancel₀ u,mul_one,mul_one]
    _ = _ := by ring

lemma split_generic {F : Type} [Field F] (v c t : F) (g i : ℕ)
    (f : Spin.Free v) (m : 0 < i) :
    (Paint.bath (v^g) t c v).ray i =
      (Paint.bath (v^g) t c v).boundary i * arm v c i * (arm v c (g+i))⁻¹ := by
  have r : 1-v^g*v^i ≠ 0 := by
    rw [← pow_add]
    exact f _ (by omega)
  simp only [Paint.bath,arm,pow_add]
  rw [mul_comm (v^g) c,mul_assoc]
  exact ray_fraction _ _ _ _ (f i m) r

lemma split_col (g : ℕ) (m : 0< i) :
    (shade g).ray i=dot (rail g i) * arm V angle i * (arm V angle (g+i))⁻¹ := by
  rw [← boundary]
  have p : step g = V^g := map_pow Jet.dot U g
  unfold shade
  rw [p]
  exact split_generic V angle (temp g) g i (dot_free pin_free) m

end Hot

end LeafSplit.Atlas.Gleam
end
