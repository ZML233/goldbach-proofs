import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.WeightedBanach
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/- Radius framework adapted from PrimeGap186Kloosterman2Correlation.Radii,
   based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0.
   All the constants here apply down to p = 3. -/
noncomputable section
open Dwork
namespace Kl3Mill
variable (p : ℕ) [Fact p.Prime]

def lam (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)
def rho (p : ℕ) : ℝ := lam p + 3/20
def tau (p : ℕ) : ℝ := 5 * lam p / 4
def bigX (p : ℕ) : ℝ := 21 * lam p / 10
def delta (p r : ℕ) : ℝ := 21 * lam p / (10 * (max 1 (r:ℝ)))
def disk (x : ℝ) : PosReal :=
  ⟨(p:ℝ) ^ (x / (p:ℝ)), Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _⟩

def millK := disk p (bigX p + tau p)
def millD := disk p (tau p)
def millC (r : ℕ) := disk p (delta p r)
def millE := PosReal.pow (millD p) p
def millB (r : ℕ) := PosReal.pow (millC p r) p

lemma p_gt : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
lemma lam_pos : 0 < lam p := one_div_pos.mpr (sub_pos.mpr (p_gt p))
lemma rho_pos : 0 < rho p := add_pos (lam_pos p) (by norm_num)
lemma tau_pos : 0 < tau p := by have := lam_pos p; unfold tau; positivity
lemma bigX_pos : 0 < bigX p := by have := lam_pos p; unfold bigX; positivity
lemma delta_pos (r : ℕ) : 0 < delta p r := by have := lam_pos p; unfold delta; positivity
lemma disk_gt {x : ℝ} (h : 0 < x) : 1 < (disk p x).1 :=
  Real.one_lt_rpow (p_gt p) (div_pos h (zero_lt_one.trans (p_gt p)))
lemma millK_gt : 1 < (millK p).1 := disk_gt p (add_pos (bigX_pos p) (tau_pos p))
lemma millD_gt : 1 < (millD p).1 := disk_gt p (tau_pos p)
lemma millC_gt (r : ℕ) : 1 < (millC p r).1 := disk_gt p (delta_pos p r)
lemma millB_gt (r : ℕ) : 1 < (millB p r).1 :=
  one_lt_pow₀ (millC_gt p r) (Fact.out : p.Prime).ne_zero
lemma millE_gt : 1 < (millE p).1 :=
  one_lt_pow₀ (millD_gt p) (Fact.out : p.Prime).ne_zero

lemma disk_pow (x : ℝ) : (PosReal.pow (disk p x) p).1 = (p:ℝ) ^ x := by
  have hp := zero_lt_one.trans (p_gt p)
  change ((p:ℝ) ^ (x / (p:ℝ))) ^ p = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, div_mul_cancel₀ _ hp.ne']
lemma millB_val (r : ℕ) : (millB p r).1 = (p:ℝ) ^ (delta p r) := disk_pow p _
lemma millE_val : (millE p).1 = (p:ℝ) ^ (tau p) := disk_pow p _
lemma millK_val : (millK p).1 = (p:ℝ) ^ ((bigX p + tau p)/(p:ℝ)) := rfl
lemma millD_val : (millD p).1 = (p:ℝ) ^ (tau p/(p:ℝ)) := rfl
lemma millC_val (r : ℕ) : (millC p r).1 = (p:ℝ) ^ (delta p r/(p:ℝ)) := rfl
lemma delta_eq {r : ℕ} (hr : 1 ≤ r) : delta p r = 21*lam p/(10*(r:ℝ)) := by
  rw [delta, max_eq_right (by exact_mod_cast hr : (1:ℝ) ≤ r)]
lemma delta_mul {r : ℕ} (hr : 1 ≤ r) : delta p r * r = bigX p := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [delta_eq p hr, bigX]
  field_simp

lemma mill_scaled {r s : ℕ} (hr : 1 ≤ r) (hs : s ≤ r) :
    (millC p r).1 ^ s * (millD p).1 ≤ (millK p).1 := by
  have hp := zero_lt_one.trans (p_gt p)
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (millC_gt p r).le hs)
    (millD p).2.le) ?_
  rw [millC_val,millD_val,millK_val,← Real.rpow_natCast,← Real.rpow_mul hp.le,
    ← Real.rpow_add hp,div_mul_eq_mul_div,delta_mul p hr,add_div]
end Kl3Mill
end
