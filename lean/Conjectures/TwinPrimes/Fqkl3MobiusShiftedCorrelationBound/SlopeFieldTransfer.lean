import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeQBoost

/- Field transfer for the q-step generalization of the approved
PrimeGap186Kloosterman2Correlation.Radius and OverFrob modules,
adapted from FriedlanderIwaniec1985Tau3Ap58over115 (Apache-2.0). -/
noncomputable section
namespace Kl3Mill
open Dwork
open scoped BigOperators Matrix Polynomial
section
variable {p n d : ℕ} [Fact p.Prime] {r : PosReal}

lemma unit_intertwined_formalQ (hr : 1 < r.1)
    (e : ℕ) (hepos : 1 ≤ e)
    (A : Matrix (Fin n) (Fin n) (TateDisk p r)) (I : Fin d → Fin n)
    (M : Matrix (Fin n) (Fin d) (OverconvergentField p))
    (hu : IsUnit (((A.map (ofTateDiskField (p := p) hr)) * M).submatrix I id).det)
    (he : M.map (frobOverQ p e) = ((A.map (ofTateDiskField (p := p) hr)) * M) *
      (((A.map (ofTateDiskField (p := p) hr)) * M).submatrix I id)⁻¹) :
    ∀ i c, toFormalField p (M i c) ∈ Set.range (tateFracToFormal p (PosReal.pow r (p^e))) := by
  let φ := toFormalField p
  let P := A.map (ofTateDiskField (p := p) hr) * M
  let Q := P.submatrix I id
  let R := A.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
    (TateDisk.toPowerSeries g)) * M.map φ
  have hP : P.map φ = R := by
    have hA : (A.map (ofTateDiskField (p := p) hr)).map φ =
        A.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
          (TateDisk.toPowerSeries g)) := by
      ext i j
      exact toFormalField_ofTateDiskField hr (A i j)
    dsimp only [P, R]
    rw [Matrix.map_mul, hA]
  have hQ : Q.map φ = R.submatrix I id := by rw [← hP]; rfl
  have hm : (Q.map φ) * (Q⁻¹.map φ) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv Q hu]
    ext i j
    simp [Matrix.one_apply]
  refine boost_intertwinedQ e hepos hr A I M ?_ ?_
  · change IsUnit (R.submatrix I id).det
    rw [← hQ]
    have hdet := (AlgHom.map_det φ Q).symm
    change IsUnit (φ.mapMatrix Q).det
    rw [hdet]
    exact hu.map φ
  · change (M.map φ).map (frobFormalQ p e) = R * (R.submatrix I id)⁻¹
    have he' : (M.map φ).map (frobFormalQ p e) = (M.map (frobOverQ p e)).map φ := by
      ext i j
      exact (toFormalField_frobOverQ p e (M i j)).symm
    rw [he', he]
    change (P * Q⁻¹).map φ = R * (R.submatrix I id)⁻¹
    rw [Matrix.map_mul, hP, ← hQ, Matrix.inv_eq_right_inv hm]

def toOver (p : ℕ) [Fact p.Prime] (hr : 1 < r.1) :
    FractionRing (TateDisk p r) →ₐ[ℂ_[p]] OverconvergentField p :=
  liftFractionAlgHom (ofTateDisk hr) (ofTateDisk_injective hr)

private lemma toOver_map (hr : 1 < r.1) (x : TateDisk p r) :
    toOver p hr (algebraMap (TateDisk p r) _ x) = ofTateDiskField (p := p) hr x :=
  liftFractionAlgHom_algebraMap (ofTateDisk hr) (ofTateDisk_injective hr) x

private lemma toOver_D (hr : 1 < r.1) (x : FractionRing (TateDisk p r)) :
    overconvergentFieldDeriv p (toOver p hr x) =
      toOver p hr (fractionRingDeriv (tateDiskDeriv p r) x) :=
  fractionRingDeriv_liftFractionAlgHom (D_R := tateDiskDeriv p r) (D_S := overconvergentDeriv p)
    (ofTateDisk hr) (ofTateDisk_injective hr) (overconvergentDeriv_ofTateDisk hr) x

lemma toOver_formal (hr : 1 < r.1) (x : FractionRing (TateDisk p r)) :
    toFormalField p (toOver p hr x) = tateFracToFormal p r x := by
  obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk p r) x
  simp only [map_div₀, toOver_map, toFormalField_ofTateDiskField, tateFracToFormal_algebraMap]

private lemma eq_top_of_mapped_vectors {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (W : Submodule L (Fin n → L))
    (hall : ∀ v : Fin n → K, φ ∘ v ∈ W) : W = ⊤ := by
  refine top_unique fun v _ => ?_
  have hsum : (∑ i, v i • (φ ∘ Pi.single i (1 : K))) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hsum]
  exact W.sum_mem fun i _ => W.smul_mem _ (hall _)

set_option maxHeartbeats 500000 in
lemma top_of_disk_column
    (hr : 1 < r.1) (G : Matrix (Fin n) (Fin n) (TateDisk p r))
    (hno : let K := FractionRing (TateDisk p r)
      ∀ W : Submodule K (Fin n → K), W ≠ ⊥ → W ≠ ⊤ →
      (∀ v ∈ W, (fun i => fractionRingDeriv (tateDiskDeriv p r) (v i) +
        (G.map (algebraMap (TateDisk p r) K) *ᵥ v) i) ∈ W) → False)
    (W : Submodule (OverconvergentField p) (Fin n → OverconvergentField p))
    (hW : ∀ v ∈ W, (fun i => overconvergentFieldDeriv p (v i) +
      (G.map (ofTateDiskField (p := p) hr) *ᵥ v) i) ∈ W)
    (x : Fin n → FractionRing (TateDisk p r)) (hx : x ≠ 0)
    (hcol : toOver p hr ∘ x ∈ W) : W = ⊤ := by
  let K := FractionRing (TateDisk p r)
  let φ := toOver p hr
  let f : (Fin n → K) →ₛₗ[φ.toRingHom] (Fin n → OverconvergentField p) := {
    toFun := fun v => φ ∘ v
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun _ _ => by ext; simp }
  let V := W.comap f
  have hne : V ≠ ⊥ := by
    have h : x ∈ V := hcol
    intro heq
    rw [heq, Submodule.mem_bot] at h
    exact hx h
  have htop : V = ⊤ := by
    by_contra h
    refine hno V hne h ?_
    intro v hv
    change φ ∘ (fun i => fractionRingDeriv (tateDiskDeriv p r) (v i) +
      (G.map (algebraMap (TateDisk p r) K) *ᵥ v) i) ∈ W
    have hmem := hW (φ ∘ v) hv
    convert hmem using 1
    ext i
    simp only [φ, K, Function.comp_apply, toOver_D, Matrix.mulVec, dotProduct,
      Matrix.map_apply, map_add, map_sum, map_mul, toOver_map]
  refine eq_top_of_mapped_vectors φ.toRingHom W ?_
  have hall : ∀ v, v ∈ V := by rw [htop]; intro; trivial
  exact hall

end

lemma over_frob_odeQ {p n : ℕ} [Fact p.Prime] {r : PosReal}
    (e : ℕ) (hr : 1 < r.1)
    (G : Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r (p^e))))
    (A : Matrix (Fin n) (Fin n) (TateDisk p r))
    (hFrob : ∀ i j, TateDisk.D (A i j) +
      ((p^e : ℕ) : ℂ_[p]) • ∑ k, TateDisk.frob (p^e) (Nat.pow_pos (Fact.out : p.Prime).pos) (G i k) * A k j =
      ∑ k, A i k * TateDisk.restrict (PosReal.le_pow hr.le ((Nat.pow_pos (Fact.out : p.Prime).pos : 1 ≤ p^e)))
        (G k j)) :
    let M := A.map (ofTateDiskField (p := p) hr)
    let B := G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hr (Nat.pow_pos (Fact.out : p.Prime).pos)))
    M.map (overconvergentFieldDeriv p) + ((p^e : ℕ) : ℂ_[p]) • (B.map (frobOverQ p e) * M) = M * B := by
  dsimp only
  ext i j
  have hh := congrArg (ofTateDiskField (p := p) hr) (hFrob i j)
  have hres := ofTateDiskField_restrict (p := p) hr
    (PosReal.one_lt_pow hr (Nat.pow_pos (Fact.out : p.Prime).pos))
    (PosReal.le_pow hr.le ((Nat.pow_pos (Fact.out : p.Prime).pos : 1 ≤ p^e)))
  simp only [map_add, map_smul, map_sum, map_mul, hres] at hh
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply,
    overconvergentFieldDeriv_ofTateDiskField, frobOverQ_ofTateDiskField p e hr]
  exact hh

end Kl3Mill
