import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillRow
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillODE

/- Adapted from PrimeGap186Kloosterman2Correlation, PairProject, PairFrob and PairTrace.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] (r s : ℕ)

def P (a b : ℂ_[p]) (k : ℕ) : Matrix I9 I9 (TateDisk p (millC p r)) :=
  (row9 r s a b k).map (fp p r)

theorem norm_P (hr : 1 ≤ r) (hs : s ≤ r) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (k : ℕ) :
    ‖P r s a b k‖ ≤ (millE p).1 ^ k := by
  refine le_trans ?_ (norm_row9 r s hr hs ha hb k)
  refine (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => ?_
  change ‖TateDisk.frob p (Fact.out : p.Prime).pos (row9 r s a b k i j)‖ ≤ _
  exact (TateDisk.norm_frob (r := millC p r) p (Fact.out : p.Prime).pos
    (row9 r s a b k i j)).le.trans (Matrix.norm_apply_le_norm _)

theorem term_tends (hr : 1 ≤ r) (hs : s ≤ r) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {m : ℕ → Matrix I9 I9 (TateDisk p (millC p r))}
    (hd : Tendsto (fun n => ‖m n‖ * (millD p).1 ^ n) atTop (𝓝 0)) :
    Tendsto (fun k => ‖P r s a b k‖ * ‖m (p*k)‖) atTop (𝓝 0) := by
  have h : Tendsto (fun k => p*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) tendsto_id
  refine squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ (hd.comp h)
  intro k
  dsimp only [Function.comp_apply]
  rw [pow_mul, mul_comm ‖P r s a b k‖]
  exact mul_le_mul_of_nonneg_left (norm_P r s hr hs ha hb k) (norm_nonneg _)

theorem summable_term (hr : 1 ≤ r) (hs : s ≤ r) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {m : ℕ → Matrix I9 I9 (TateDisk p (millC p r))}
    (hd : Tendsto (fun n => ‖m n‖ * (millD p).1 ^ n) atTop (𝓝 0)) (i j : I9) :
    Summable fun k => (P r s a b k * m (p*k)) i j := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ =>
    (Matrix.norm_apply_le_norm _).trans (JDisk.norm_mat_mul_le _ _)) (term_tends r s hr hs ha hb hd)

theorem hasSum_entry {R : Type*} [NormedCommRing R] {ι : Type*} [Fintype ι]
    {f : ℕ → Matrix ι ι R} {M : Matrix ι ι R} :
    HasSum f M ↔ ∀ i j, HasSum (fun n => f n i j) (M i j) := by
  change HasSum (fun n => (f n : ι → ι → R)) (M : ι → ι → R) ↔ _
  constructor
  · intro h i j
    exact Pi.hasSum.mp (Pi.hasSum.mp h i) j
  · intro h
    exact Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => h i j

theorem hasSum_term (hr : 1 ≤ r) (hs : s ≤ r) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {m : ℕ → Matrix I9 I9 (TateDisk p (millC p r))}
    (hd : Tendsto (fun n => ‖m n‖ * (millD p).1 ^ n) atTop (𝓝 0)) :
    HasSum (fun k => P r s a b k * m (p*k))
      (Matrix.of fun i j => ∑' k, (P r s a b k * m (p*k)) i j) :=
  hasSum_entry.2 fun i j => (summable_term r s hr hs ha hb hd i j).hasSum

theorem D_fp (f : TateDisk p (millB p r)) :
    TateDisk.D (fp p r f) = (p : ℂ_[p]) • fp p r (TateDisk.D f) := by
  apply TateDisk.ext
  intro n
  change (TateDisk.D (TateDisk.frob p (Fact.out : p.Prime).pos f)).coeff n =
    ((p : ℂ_[p]) • TateDisk.frob p (Fact.out : p.Prime).pos (TateDisk.D f)).coeff n
  unfold millB at f
  simp only [TateDisk.coeff_D, TateDisk.coeff_smul, TateDisk.coeff_frob]
  split_ifs with h
  · rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' h]
  · simp

theorem D_P (a b : ℂ_[p]) (k : ℕ) :
    let x := millVar (millB p r) r a
    let y := millVar (millB p r) s b
    (P r s a b k).map TateDisk.D + (p : TateDisk p (millC p r)) •
      ((gNine r s x y).map (fp p r) * P r s a b k) =
      (p : TateDisk p (millC p r)) • (P r s a b k * (L r s - JDisk.K N9 k * (Q r s x y).map (fp p r))) := by
  have hD : (P r s a b k).map TateDisk.D =
      (p : TateDisk p (millC p r)) • (((row9 r s a b k).map TateDisk.D).map (fp p r)) := by
    apply Matrix.ext
    intro i j
    simp only [P, Matrix.map_apply, Matrix.smul_apply, D_fp, Nat.cast_smul_eq_nsmul]
  have h := congrArg (fun X : Matrix I9 I9 (TateDisk p (millB p r)) => X.map (fp p r)) (D_row9 r s a b k)
  simp only [Matrix.map_add _ (map_add (fp p r)), Matrix.map_mul, Matrix.map_sub _ (map_sub (fp p r)),
    L_map, JDisk.K_map, JDisk.N9_map] at h
  dsimp only
  rw [hD, ← smul_add]
  exact congrArg (fun Z => (p : TateDisk p (millC p r)) • Z) h

theorem P_succ (a b : ℂ_[p]) (k : ℕ) :
    cπ p r • P r s a b (k+1) =
      -(P r s a b k * JDisk.K N9 k * (J9 (millVar (millB p r) r a) (millVar (millB p r) s b)).map (fp p r)) := by
  have hf : ∀ u : ℂ_[p], ∀ z : TateDisk p (millB p r), fp p r (u • z) = u • fp p r z :=
    fun u z => map_smul (TateDisk.frob p (Fact.out : p.Prime).pos) u z
  rw [P, row9_succ, Matrix.map_neg _ (map_neg (fp p r)),
    Matrix.map_smul _ _ (hf _), Matrix.map_mul, Matrix.map_mul,
    JDisk.K_map, JDisk.N9_map, smul_neg]
  congr 1
  have smul_eq (M : Matrix I9 I9 (TateDisk p (millC p r))) : cπ p r • M = dworkGamma p • M := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply, cπ, smul_eq_mul, Algebra.smul_def (dworkGamma p)]
  rw [smul_eq, smul_inv_smul₀ (JDisk.gamma_ne p)]
  rfl

theorem continuous_contract {R S : Type*} [NormedAddCommGroup R]
    [NormedAddCommGroup S] {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S]
    (f : F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) : Continuous (f : R → S) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at hy
  exact (hf _).trans_lt hy

variable (seed : MillSeed p)

def A9Term (a b : ℂ_[p]) (k : ℕ) :=
  P r s (a^p) (b^p) k * pairCoeff r s seed a b (p*k)

def A9 (a b : ℂ_[p]) : Matrix I9 I9 (TateDisk p (millC p r)) :=
  Matrix.of fun i j => ∑' k, A9Term r s seed a b k i j

variable (hr : 1 ≤ r) (hs : s ≤ r)
include hr hs
theorem pairCoeff_bound {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Tendsto (fun n => ‖pairCoeff r s seed a b n‖ * (millD p).1 ^ n) atTop (𝓝 0) :=
  bound r s seed.theta seed.K hr hs ha hb

theorem summable_A9Term {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (i j : I9) :
    Summable fun k => A9Term r s seed a b k i j :=
  summable_term r s hr hs (norm_power ha p) (norm_power hb p)
    (pairCoeff_bound r s seed hr hs ha hb) i j

theorem hasSum_A9Term {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    HasSum (A9Term r s seed a b) (A9 r s seed a b) :=
  hasSum_term r s hr hs (norm_power ha p) (norm_power hb p)
    (pairCoeff_bound r s seed hr hs ha hb)

end Kl3Mill.Nine
end
