import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillBasis

/- Smaller-radius Dwork projection. The extension from basis values uses
   WeightedBanach and the construction of DworkSpace.mkCLM in the verified
   Deligne proof, after Google DeepMind formal-papers, Apache-2.0. -/
open Dwork
noncomputable section
namespace Kl3Mill.Linear
open DworkSpace
variable (p : ℕ) [Fact p.Prime]

private def fromWeight : WeightedC0 p ℕ (fun k => (rad p).pow k) →L[ℂ_[p]] Disk p :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (by intro f; rw [one_mul]; exact le_rfl)

private lemma bd (i : Fin 3) (v : Fin 3 → ℕ) :
    ‖(basis p v i).toWeighted‖ ≤ (W p ^ i.val)⁻¹ * (dworkWeight p 3 (rho p) v).1 := by
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (pow_pos (W_pos p) _)).mpr (basis_bound p v i)

private lemma nn (i : Fin 3) : 0 ≤ (W p ^ i.val)⁻¹ :=
  (inv_pos.mpr (pow_pos (W_pos p) _)).le

private def raw (i : Fin 3) :
    WeightedC0 p (Fin 3 → ℕ) (dworkWeight p 3 (rho p)) →L[ℂ_[p]]
      WeightedC0 p ℕ (fun k => (rad p).pow k) :=
  WeightedC0.mkCLM (fun v => (basis p v i).toWeighted) _ (nn p i) (bd p i)

def proj : X p →L[ℂ_[p]] V p :=
  ContinuousLinearMap.pi fun i => (fromWeight p).comp
    ((raw p i).comp toWeightedCLM.toContinuousLinearMap)

variable {p}
theorem proj_bound (f : X p) : Controlled ‖f‖ (proj p f) := by
  intro i
  refine (le_div_iff₀ (pow_pos (W_pos p) _)).mp ?_
  rw [← inv_mul_eq_div]
  change ‖raw p i f.toWeighted‖ ≤ _ * ‖f.toWeighted‖
  exact ((raw p i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (WeightedC0.norm_mkCLM_le _ _ (nn p i) (bd p i))
      (norm_nonneg _))

@[simp] lemma proj_monomial (v : Fin 3 → ℕ) :
    proj p (monomial v 1) = basis p v := by
  funext i
  change fromWeight p (raw p i (WeightedC0.single v 1)) = _
  rw [raw, WeightedC0.mkCLM_single, one_smul]
  rfl

@[simp] lemma proj_one : proj p 1 = e p 0 := by
  rw [show (1 : X p) = monomial 0 1 from DworkSpace.ext fun v => by
    simp [coeff_monomial], proj_monomial, basis_zero]

def linearOp (j : Fin 3) : X p →L[ℂ_[p]] X p :=
  eulerOp j + (dworkGamma p) • ContinuousLinearMap.mul ℂ_[p] (X p) (var j)

lemma linearOp_apply (j : Fin 3) (f : X p) :
    linearOp j f = eulerOp j f + dworkGamma p • (var j * f) := rfl

lemma proj_linear (j : Fin 3) (f : X p) :
    proj p (linearOp j f) = θ p (proj p f) := by
  suffices (proj p).comp (linearOp j) = (θ p).comp (proj p) from DFunLike.congr_fun this f
  apply clm_eq_of_monomial
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, linearOp_apply,
    eulerOp_monomial, var, monomial_mul_monomial, mul_one, add_comm (Pi.single _ _),
    map_add, map_smul, map_smul, proj_monomial, proj_monomial]
  exact basis_step p v j

lemma proj_param (f : X p) (i : Fin 3) :
    proj p (tElem * f) i = TateDisk.T * proj p f i := by
  suffices ((row p i).comp (proj p)).comp (ContinuousLinearMap.mul ℂ_[p] (X p) tElem) =
      (ContinuousLinearMap.mul ℂ_[p] (Disk p) TateDisk.T).comp ((row p i).comp (proj p)) from
    DFunLike.congr_fun this f
  apply clm_eq_of_monomial
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', row, ContinuousLinearMap.proj_apply]
  rw [tElem, monomial_mul_monomial, mul_one, add_comm, proj_monomial, proj_monomial]
  exact basis_param p v i

private lemma series (a : Disk p) :
    HasSum (fun k : ℕ => a.coeff k • (TateDisk.T : Disk p)^k) a := by
  have h : HasSum (fun k => fromWeight p (WeightedC0.single k (a.coeff k))) a :=
    (WeightedC0.hasSum_single a.toWeighted).map
      (fromWeight p).toLinearMap.toAddMonoidHom (fromWeight p).continuous
  refine h.congr_fun fun k => ?_
  apply TateDisk.ext
  intro j
  symm
  change WeightedC0.single (w := fun k => (rad p).pow k) k (a.coeff k) j = _
  rw [WeightedC0.single_apply, TateDisk.coeff_smul, TateDisk.coeff_T_pow]
  simp

lemma proj_series (a : Disk p) (f : X p) (i : Fin 3) :
    proj p (ofTateDisk a * f) i = a * proj p f i := by
  let ofD : Disk p →L[ℂ_[p]] X p :=
    (ofTateDisk (p := p) (n := 3) (ρ := rho p)).toLinearMap.mkContinuous 1
      (by intro x; rw [one_mul]; exact (norm_ofTateDisk x).le)
  let L := ((row p i).comp (proj p)).comp
    ((ContinuousLinearMap.mul ℂ_[p] (X p) f).comp ofD)
  let R := ContinuousLinearMap.mul ℂ_[p] (Disk p) (proj p f i)
  have hL := (series a).map L.toLinearMap.toAddMonoidHom L.continuous
  have hR := (series a).map R.toLinearMap.toAddMonoidHom R.continuous
  have hpow (k : ℕ) : proj p (tElem ^ k * f) i = TateDisk.T ^ k * proj p f i := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_assoc, proj_param, ih, mul_assoc]
  rw [mul_comm _ f, mul_comm a]
  suffices L a = R a from this
  refine (hL.congr_fun (g := fun k => R (a.coeff k • TateDisk.T ^ k)) ?_).unique hR
  intro k
  symm
  change L (a.coeff k • TateDisk.T ^ k) = R (a.coeff k • TateDisk.T ^ k)
  rw [map_smul, map_smul]
  congr 1
  simp only [L, R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', row, ContinuousLinearMap.proj_apply, ofD, LinearMap.mkContinuous_apply, AlgHom.toLinearMap_apply]
  rw [map_pow, ofTateDisk_T, mul_comm f, mul_comm (proj p f i), hpow]
end Kl3Mill.Linear
end
