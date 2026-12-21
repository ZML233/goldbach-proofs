import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillIterTrace
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairSeries

/- Adapted from PrimeGap186Kloosterman2Correlation, PairData and PairTeichAux.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
open Dwork.Birch.Pair
open Filter Topology PowerSeries
open scoped Kronecker Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] (r s : ℕ)

variable (θ : TateDisk p (millD p)) (K : Matrix (Fin 3) (Fin 3) (TateDisk p (millK p)))
  (a b : ℂ_[p])

/-- The formal product in the integration variable. -/

def series : Matrix I9 I9 (PowerSeries (TateDisk p (millC p r))) :=
  scaled (r := millC p r) 1 θ • (K.map (scaled (r := millC p r) (a • TateDisk.T ^ r)) ⊗ₖ K.map (scaled (r := millC p r) (b • TateDisk.T ^ s)))

def m (n : ℕ) : Matrix I9 I9 (TateDisk p (millC p r)) := (series r s θ K a b).map (coeff n)

def initial := K.map TateDisk.evalZero ⊗ₖ K.map TateDisk.evalZero

theorem series_apply (i j : I9) :
    series r s θ K a b i j =
      scaled (r := millC p r) 1 θ * (scaled (r := millC p r) (a • TateDisk.T ^ r) (K i.1 j.1) *
        scaled (r := millC p r) (b • TateDisk.T ^ s) (K i.2 j.2)) := rfl

theorem m_zero (hθ : θ.coeff 0 = 1) :
    m r s θ K a b 0 = (initial K).map (algebraMap ℂ_[p] (TateDisk p (millC p r))) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [m, Matrix.map_apply, series_apply, coeff_zero_eq_constantCoeff, map_mul,
    initial, Matrix.kronecker_apply, TateDisk.evalZero_apply]
  simp only [← coeff_zero_eq_constantCoeff, coeff_scaled, pow_zero, Algebra.smul_def,
    hθ, map_one, one_mul, mul_one]

private theorem map_scaled_const {r R : PosReal} (f : TateDisk p r)
    {z : TateDisk p R} (hz : z.coeff 0 = 0) :
    PowerSeries.map (TateDisk.evalZero (p := p) (r := R)).toRingHom (scaled z f) =
      C (f.coeff 0) := by
  ext n
  rw [coeff_map, coeff_scaled, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_smul,
    map_pow, TateDisk.evalZero_apply, hz, coeff_C]
  cases n <;> simp

theorem m_evalZero (hr : 1 ≤ r) (hs : 1 ≤ s) (n : ℕ) :
    (m r s θ K a b n).map TateDisk.evalZero = θ.coeff n • initial K := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  change TateDisk.evalZero (coeff n (series r s θ K a b (i,j) (k,l))) =
    θ.coeff n * (TateDisk.evalZero (K i k) * TateDisk.evalZero (K j l))
  let V := (TateDisk.evalZero (p := p) (r := millC p r)).toRingHom
  change V _ = _
  rw [← coeff_map, series_apply, map_mul (PowerSeries.map V), map_mul (PowerSeries.map V)]
  have hx : (a • (TateDisk.T : TateDisk p (millC p r)) ^ r).coeff 0 = 0 := by
    rw [← TateDisk.evalZero_apply, map_smul, map_pow]
    simp [zero_pow (Nat.ne_of_gt hr)]
  have hy : (b • (TateDisk.T : TateDisk p (millC p r)) ^ s).coeff 0 = 0 := by
    rw [← TateDisk.evalZero_apply, map_smul, map_pow]
    simp [zero_pow (Nat.ne_of_gt hs)]
  rw [map_scaled_const _ hx, map_scaled_const _ hy, ← map_mul (C (R := ℂ_[p])), coeff_mul_C,
    coeff_map, coeff_scaled, one_pow]
  simp [V, Algebra.smul_def]

theorem scaled_theta (θ : TateDisk p (millD p)) :
    Decays (millD p) (scaled (1 : TateDisk p (millC p r)) θ) :=
  scaled_decays _ _ _ (by rw [norm_one, one_mul])

theorem scaled_var {a : ℂ_[p]} (hr : 1 ≤ r) (hs : s ≤ r) (ha : ‖a‖ = 1)
    (f : TateDisk p (millK p)) :
    Decays (millD p) (scaled (a • (TateDisk.T : TateDisk p (millC p r)) ^ s) f) := by
  refine scaled_decays _ _ _ ?_
  rw [norm_smul, ha, one_mul]
  refine (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (millD p).2.le).trans ?_
  rw [TateDisk.norm_T]
  exact mill_scaled p hr hs

variable (hr : 1 ≤ r) (hs : s ≤ r)
include hr hs
theorem series_decays {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (i j : I9) :
    Decays (millD p) (series r s θ K a b i j) := by
  rw [series_apply]
  exact (scaled_theta r θ).mul ((scaled_var r r hr le_rfl ha _).mul (scaled_var r s hr hs hb _))

theorem bound {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Tendsto (fun n => ‖m r s θ K a b n‖ * (millD p).1 ^ n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun n =>
    hc.trans_le (mul_nonneg (norm_nonneg _) (pow_pos (millD p).2 n).le), fun ε hε => ?_⟩
  have h : ∀ᶠ n : ℕ in atTop, ∀ i j, ‖m r s θ K a b n i j‖ * (millD p).1 ^ n < ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (series_decays r s θ K hr hs ha hb i j).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [h] with n hn
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have hR := pow_pos (millD p).2 n
  exact (le_div_iff₀ hR).mp ((Matrix.norm_le_iff (div_nonneg (half_pos hε).le hR.le)).2
    fun i j => (le_div_iff₀ hR).mpr (hn i j).le)

omit hr hs in
def evalCoeff (a b z : ℂ_[p]) (hz : ‖z‖ ≤ 1) : Moving.Coeff p :=
  fun n => (m r s θ K a b n).map (TateDisk.eval z (hz.trans (millC_gt p r).le))

theorem decay {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) : Moving.Decay (evalCoeff r s θ K a b z hz) := by
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (millD p).2.le _))
    (fun n => mul_le_mul_of_nonneg_right ?_ (pow_nonneg (millD p).2.le _)) (bound r s θ K hr hs ha hb)
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_
  exact (TateDisk.norm_eval_le z (hz.trans (millC_gt p r).le) _).trans (Matrix.norm_apply_le_norm _)

end Kl3Mill.Nine
end
