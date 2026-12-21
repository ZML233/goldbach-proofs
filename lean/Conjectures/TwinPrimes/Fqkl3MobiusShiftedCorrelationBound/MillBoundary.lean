import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillProject

/- Adapted from PrimeGap186Kloosterman2Correlation, PairBoundary and PairConnection.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

def prev (m : ℕ → Matrix I9 I9 (TateDisk p (millC p r))) (k : ℕ) :=
  if p ≤ p*k then m (p*k-p) else 0

def tailCoeff (m : ℕ → Matrix I9 I9 (TateDisk p (millC p r))) (k : ℕ) :=
  if 0 < p*k then m (p*k-1) else 0

variable (r s : ℕ) (seed : MillSeed p)

def boundary (a b : ℂ_[p]) (k : ℕ) :=
  let x := millVar (millB p r) r a
  let y := millVar (millB p r) s b
  let x' := millVar (millB p r) r (a^p)
  let y' := millVar (millB p r) s (b^p)
  let X := prev (pairCoeff r s seed a b) k
  p • (P r s (a^p) (b^p) k * ((cπ p r • (F r s x' y').map (fp p r)) * X -
    (cπ p r • (R9 x' y').map (fp p r)) * X * (Q r s x y).map (rp p r)))

theorem boundary_zero (a b : ℂ_[p]) : boundary r s seed a b 0 = 0 := by
  simp [boundary, prev, (Fact.out : p.Prime).pos.ne']

theorem boundary_succ (a b : ℂ_[p]) (k : ℕ) :
    let Q := Q r s (millVar (millB p r) r a) (millVar (millB p r) s b)
    let Q' := Kl3Mill.Nine.Q r s (millVar (millB p r) r (a^p)) (millVar (millB p r) s (b^p))
    let M := pairCoeff r s seed a b (p*k)
    boundary r s seed a b (k+1) = p •
      (P r s (a^p) (b^p) k * JDisk.K N9 k * (M * Q.map (rp p r) - Q'.map (fp p r) * M)) := by
  have hprev : prev (pairCoeff r s seed a b) (k+1) = pairCoeff r s seed a b (p*k) := by
    simp only [prev, mul_add, mul_one, Nat.le_add_left, ite_true, Nat.add_sub_cancel]
  dsimp only [boundary]
  rw [hprev, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    ← smul_sub, Matrix.mul_smul, ← Matrix.smul_mul, P_succ]
  have hJ (x y : TateDisk p (millB p r)) :
      (J9 x y).map (fp p r) * (R9 x y).map (fp p r) = 1 := by
    rw [← Matrix.map_mul, J9_mul_R9, Matrix.map_one _ (map_zero (fp p r)) (map_one (fp p r))]
  have hQ (x y : TateDisk p (millB p r)) :
      (J9 x y).map (fp p r) * (F r s x y).map (fp p r) = (Q r s x y).map (fp p r) := by
    rw [← Matrix.map_mul, Q]
  rw [neg_mul, mul_assoc, mul_sub, ← mul_assoc, hQ, ← mul_assoc _ _ ((Q r s _ _).map (rp p r)),
    ← mul_assoc _ _ (pairCoeff _ _ _ _ _ _), hJ, one_mul, ← mul_neg, neg_sub]

theorem prev_j {a b : ℂ_[p]} (k : ℕ) :
    let R := R9 (millVar (millB p r) r a) (millVar (millB p r) s b)
    let R' := R9 (millVar (millB p r) r (a^p)) (millVar (millB p r) s (b^p))
    let M := pairCoeff r s seed a b
    p • (JDisk.K N9 k * M (p*k) + (cπ p r • R'.map (fp p r)) * prev M k) =
      M (p*k) * N9 + tailCoeff M k * (cπ p r • R.map (rp p r)) := by
  have h := eq_j r s seed a b (p*k)
  dsimp only
  rw [prev, tailCoeff, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [JDisk.K, add_mul, ← nsmul_eq_mul, smul_add]
  simp only [Nat.cast_smul_eq_nsmul, smul_add, ← add_assoc, mul_smul] at h
  exact h

theorem prev_s {a b : ℂ_[p]} (k : ℕ) :
    let x := millVar (millB p r) r a
    let y := millVar (millB p r) s b
    let x' := millVar (millB p r) r (a^p)
    let y' := millVar (millB p r) s (b^p)
    let M := pairCoeff r s seed a b
    (M (p*k)).map TateDisk.D + p • (L r s * M (p*k) +
      (cπ p r • (F r s x' y').map (fp p r)) * prev M k) =
    M (p*k) * L r s + tailCoeff M k *
      ((cπ p r • (R9 x y).map (rp p r)) * (Q r s x y).map (rp p r)) := by
  dsimp only
  rw [prev, tailCoeff, mul_ite, ite_mul, mul_zero, zero_mul,
    Matrix.smul_mul _ ((R9 _ _).map (rp p r)), ← Matrix.map_mul, Q, ← mul_assoc (R9 _ _), R9_mul_J9, one_mul]
  have h := eq_s r s seed a b (p*k)
  simp only [Nat.cast_smul_eq_nsmul] at h
  exact h

theorem term_difference {a b : ℂ_[p]} (k : ℕ) :
    let G := gNine r s (millVar (millB p r) r a) (millVar (millB p r) s b)
    let G' := gNine r s (millVar (millB p r) r (a^p)) (millVar (millB p r) s (b^p))
    let U := A9Term r s seed a b k
    U.map TateDisk.D + p • (G'.map (fp p r) * U) - U * G.map (rp p r) =
      boundary r s seed a b (k+1) - boundary r s seed a b k := by
  let x := millVar (millB p r) r a
  let y := millVar (millB p r) s b
  let x' := millVar (millB p r) r (a^p)
  let y' := millVar (millB p r) s (b^p)
  let M := pairCoeff r s seed a b
  have hu := D_P r s (a^p) (b^p) k
  simp only [Nat.cast_smul_eq_nsmul] at hu
  have hG : (gNine r s x y).map (rp p r) = L r s - N9 * (Q r s x y).map (rp p r) := by
    change (L r s - N9 * Q r s x y).map _ = _
    rw [Matrix.map_sub _ (map_sub (rp p r)), L_map, Matrix.map_mul, JDisk.N9_map]
  change ((P r s (a^p) (b^p) k * M (p*k)).map TateDisk.D +
    p • ((gNine r s x' y').map (fp p r) * (P r s (a^p) (b^p) k * M (p*k))) -
    (P r s (a^p) (b^p) k * M (p*k)) * (gNine r s x y).map (rp p r)) = _
  rw [JDisk.D_mat_mul, hG, boundary_succ]
  exact project_identity p (P r s (a^p) (b^p) k) ((P r s (a^p) (b^p) k).map TateDisk.D) ((gNine r s x' y').map (fp p r))
    (L r s) (JDisk.K N9 k) ((Q r s x' y').map (fp p r)) (M (p*k)) ((M (p*k)).map TateDisk.D)
    (cπ p r • (R9 x' y').map (fp p r)) (cπ p r • (F r s x' y').map (fp p r)) (tailCoeff M k)
    (cπ p r • (R9 x y).map (rp p r)) N9 ((Q r s x y).map (rp p r)) (prev M k)
    hu (prev_s r s seed (a := a) (b := b) k) (prev_j r s seed (a := a) (b := b) k)

theorem norm_boundary_succ (a b : ℂ_[p]) (k : ℕ) :
    let Q := Q r s (millVar (millB p r) r a) (millVar (millB p r) s b)
    let Q' := Kl3Mill.Nine.Q r s (millVar (millB p r) r (a^p)) (millVar (millB p r) s (b^p))
    ‖boundary r s seed a b (k+1)‖ ≤
      (‖P r s (a^p) (b^p) k‖ * ‖pairCoeff r s seed a b (p*k)‖) *
        ((p : ℝ) * (‖Q.map (rp p r)‖ + ‖Q'.map (fp p r)‖)) := by
  let Q := Q r s (millVar (millB p r) r a) (millVar (millB p r) s b)
  let Q' := Kl3Mill.Nine.Q r s (millVar (millB p r) r (a^p)) (millVar (millB p r) s (b^p))
  let M := pairCoeff r s seed a b (p*k)
  have hl : ‖P r s (a^p) (b^p) k * JDisk.K N9 k‖ ≤ ‖P r s (a^p) (b^p) k‖ :=
    (JDisk.norm_mat_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (JDisk.norm_K (JDisk.norm_N9_le _) _))
  have hr : ‖M * Q.map (rp p r) - Q'.map (fp p r) * M‖ ≤
      ‖M‖ * ‖Q.map (rp p r)‖ + ‖Q'.map (fp p r)‖ * ‖M‖ :=
    (norm_sub_le _ _).trans (add_le_add (JDisk.norm_mat_mul_le _ _) (JDisk.norm_mat_mul_le _ _))
  rw [boundary_succ]
  refine norm_nsmul_le.trans (mul_le_mul_of_nonneg_left
    ((JDisk.norm_mat_mul_le _ _).trans (mul_le_mul hl hr (norm_nonneg _) (norm_nonneg _)))
    (Nat.cast_nonneg p)) |>.trans ?_
  dsimp only [M, Q, Q']
  exact le_of_eq (by ring)

theorem boundary_tends (hr : 1 ≤ r) (hs : s ≤ r) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Tendsto (boundary r s seed a b) atTop (𝓝 0) := by
  let Q := Q r s (millVar (millB p r) r a) (millVar (millB p r) s b)
  let Q' := Kl3Mill.Nine.Q r s (millVar (millB p r) r (a^p)) (millVar (millB p r) s (b^p))
  have h := (term_tends r s hr hs (norm_power ha p) (norm_power hb p) (pairCoeff_bound r s seed hr hs ha hb)).mul_const
    ((p : ℝ) * (‖Q.map (rp p r)‖ + ‖Q'.map (fp p r)‖))
  rw [zero_mul] at h
  rw [← tendsto_add_atTop_iff_nat 1]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_boundary_succ r s seed a b) h

variable (hr : 1 ≤ r) (hs : s ≤ r)
include hr hs
theorem A9_matrix_ode {a b : ℂ_[p]}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    let G := pathNine p r s (millB p r) a b
    let G' := pathNine p r s (millB p r) (a^p) (b^p)
    (A9 r s seed a b).map TateDisk.D + p • (G'.map (fp p r) * A9 r s seed a b) =
      A9 r s seed a b * G.map (rp p r) := by
  let G := pathNine p r s (millB p r) a b
  let G' := pathNine p r s (millB p r) (a^p) (b^p)
  have h := hasSum_A9Term r s seed hr hs ha hb
  have hD : HasSum (fun k => (A9Term r s seed a b k).map TateDisk.D)
      ((A9 r s seed a b).map TateDisk.D) := by
    refine hasSum_entry.mpr fun i j => ?_
    exact (hasSum_entry.mp h i j).map TateDisk.D
      (continuous_contract _ TateDisk.norm_D_le)
  have hsum := (hD.add ((h.mul_left (G'.map (fp p r))).const_smul p)).sub
    (h.mul_right (G.map (rp p r)))
  have ht := hsum.tendsto_sum_nat
  have htel (n : ℕ) :
      ∑ k ∈ Finset.range n, ((A9Term r s seed a b k).map TateDisk.D +
        p • (G'.map (fp p r) * A9Term r s seed a b k) -
        A9Term r s seed a b k * G.map (rp p r)) = boundary r s seed a b n := by
    refine (Finset.sum_congr rfl fun k _ => term_difference r s seed (a := a) (b := b) k).trans ?_
    rw [Finset.sum_range_sub, boundary_zero, sub_zero]
  simp only [htel] at ht
  exact sub_eq_zero.mp (tendsto_nhds_unique ht (boundary_tends r s seed hr hs ha hb))

theorem A9_ode {a b : ℂ_[p]}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (i j : I9) :
    let G := pathNine p r s (millB p r) a b
    let G' := pathNine p r s (millB p r) (a^p) (b^p)
    TateDisk.D (A9 r s seed a b i j) +
        (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G' i k) * A9 r s seed a b k j =
      ∑ k, A9 r s seed a b i k *
        TateDisk.restrict (PosReal.le_pow (millC_gt p r).le (Fact.out : p.Prime).one_le) (G k j) := by
  have h := congrArg (fun M : Matrix I9 I9 (TateDisk p (millC p r)) => M i j)
    (A9_matrix_ode r s seed hr hs ha hb)
  dsimp only
  rw [Nat.cast_smul_eq_nsmul]
  exact h

end Kl3Mill.Nine
end
