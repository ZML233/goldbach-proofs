import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillProjection
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillThree
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkKoszul
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkFrobeniusRadiiOperators

/- Descend the smaller-radius projection through the original cyclic
   coordinates. Uses DworkKoszul by Google DeepMind formal-papers and
   the companion convention of PrimeGap186Kloosterman2Correlation.Kl3Connection,
   after gfhdhytghd, Apache-2.0. -/
open Dwork Dwork.Birch
noncomputable section
namespace Kl3Mill.Linear
open DworkSpace
variable (p : ℕ) [Fact p.Prime]

abbrev Space := DworkSpace p 3 (dworkB p)
abbrev origRad := dworkRadius p 3 (dworkB p)
abbrev Mat (r : PosReal) := Matrix (Fin 3) (Fin 3) (TateDisk p r)
def old : Mat p (origRad p) := dworkConnMatrix le_rfl dworkB_le_p_mul_dworkC 1
lemma rad_le : (rad p).1 ≤ (origRad p).1 := dworkRadius_mono (rho_le_B p)
def oldSmall : Mat p (rad p) := (old p).map (TateDisk.restrict (rad_le p))
abbrev op (i : Fin 3) : Space p →L[ℂ_[p]] Space p :=
  twistedOp (dworkB_le_p_mul_dworkC.trans_lt DworkSpace.p_mul_dworkC_lt) 1 i

variable {p}
def Gauge (h : X p) : Prop :=
  ∀ (i : Fin 3) (f : Space p), linearOp i (h * restrict (rho_le_B p) f) =
    h * restrict (rho_le_B p) (op p i f)

def transform (h : X p) : Space p →ₗ[ℂ_[p]] V p :=
  (proj p).toLinearMap.comp ((LinearMap.mul ℂ_[p] (X p) h).comp
    (restrict (rho_le_B p)).toLinearMap)

lemma transform_apply (h : X p) (f : Space p) :
    transform h f = proj p (h * restrict (rho_le_B p) f) := rfl

lemma transform_op {h : X p} (hh : Gauge h) (i : Fin 3) (f : Space p) :
    transform h (op p i f) = θ p (transform h f) := by
  rw [transform_apply, ← hh, proj_linear, transform_apply]

lemma transform_series (h : X p) (f : Space p) (a : TateDisk p (origRad p)) (i : Fin 3) :
    transform h (ofTateDisk a * f) i = TateDisk.restrict (rad_le p) a * transform h f i := by
  rw [transform_apply, map_mul (restrict _), restrict_ofTateDisk, mul_left_comm, proj_series, transform_apply]

lemma transform_koszul {h : X p} (hh : Gauge h) (f : Space p) :
    transform h (koszulProj le_rfl dworkB_le_p_mul_dworkC 1 f) = transform h f := by
  obtain ⟨g,hg⟩ := sub_koszulProj_eq_sum_relOp (m := 2) le_rfl dworkB_le_p_mul_dworkC 1 f
  symm
  rw [← sub_eq_zero, ← map_sub, hg, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change transform h (op p i.castSucc (g i) - op p (Fin.last 2) (g i)) = 0
  rw [map_sub, transform_op hh, transform_op hh, sub_self]

def H (h : X p) : Mat p (rad p) := fun i j =>
  transform h (cyclicBasis (m := 2) le_rfl dworkB_le_p_mul_dworkC 1 j) i

lemma H_col {h : X p} (hh : Gauge h) (j : Fin 3) :
    (fun i => H h i j) = (θ p)^[j.val] (proj p h) := by
  change transform h (cyclicBasis (m := 2) le_rfl dworkB_le_p_mul_dworkC 1 j) = _
  rw [cyclicBasis, transform_koszul hh]
  suffices ∀ n : ℕ, transform h ((op p (Fin.last 2))^[n] 1) =
      (θ p)^[n] (proj p h) from this j.val
  intro n
  induction n with
  | zero => simp [transform_apply]
  | succ n ih => rw [Function.iterate_succ_apply', transform_op hh, ih, Function.iterate_succ_apply']

lemma theta_coord (v : V p) (i : Fin 3) :
    θ p v i = TateDisk.D (v i) + ∑ k, three p (rad p) i k * v k := by
  fin_cases i <;> simp [three,Fin.sum_univ_three,nil3,top3]

theorem H_ode {h : X p} (hh : Gauge h) (i j : Fin 3) :
    TateDisk.D (H h i j) + (three p (rad p) * H h) i j = (H h * oldSmall p) i j := by
  let f := cyclicBasis (m := 2) le_rfl (dworkB_le_p_mul_dworkC (p := p)) 1 j
  have ht := transform_koszul hh (op p (Fin.last 2) f)
  unfold op f at ht
  rw [dworkConnMatrix_apply_basis, map_sum] at ht
  have hu := transform_op hh (Fin.last 2) f
  rw [← ht] at hu
  have hv := congrFun hu i
  rw [Finset.sum_apply, theta_coord] at hv
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine hv.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  erw [transform_series]
  exact mul_comm _ _

end Kl3Mill.Linear
end
