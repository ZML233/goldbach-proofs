import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillPotential
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Gauge

/- Restriction of the rank-three Dwork system, after gfhdhytghd and Google
   DeepMind formal-papers, Apache-2.0. We construct the linear-potential
   projection directly on a smaller disk by falling factorials. -/
open Dwork
noncomputable section
namespace Kl3Mill.Linear
open TateDisk
variable (p : ℕ) [Fact p.Prime]

abbrev rad := dworkRadius p 3 (rho p)
abbrev Disk := TateDisk p (rad p)
abbrev V := Fin 3 → Disk p
abbrev EndV := V p →L[ℂ_[p]] V p
abbrev X := DworkSpace p 3 (rho p)
def W := (p:ℝ) ^ ((3:ℝ)/20)

lemma W_gt : 1 < W p := Real.one_lt_rpow (p_gt p) (by norm_num)
lemma W_pos : 0 < W p := zero_lt_one.trans (W_gt p)
lemma gamma_W : ‖dworkGamma p‖ ^ 3 * (rad p).1 = W p ^ 3 := by
  have h := zero_lt_one.trans (p_gt p)
  rw [gamma_eq,rad,dworkRadius_val,W,← Real.rpow_natCast,← Real.rpow_mul h.le,
    ← Real.rpow_add h,← Real.rpow_natCast,← Real.rpow_mul h.le]
  unfold rho
  congr 1
  ring

def row (i : Fin 3) : V p →L[ℂ_[p]] Disk p := ContinuousLinearMap.proj i
def θ : EndV p :=
  ContinuousLinearMap.pi ![
    D.comp (row p 0) + (dworkGamma p ^ 3) • ((ContinuousLinearMap.mul ℂ_[p] (Disk p) T).comp (row p 2)),
    D.comp (row p 1) + row p 0,
    D.comp (row p 2) + row p 1]

def tMul : EndV p := ContinuousLinearMap.pi fun i =>
  (dworkGamma p ^ 3) • ((ContinuousLinearMap.mul ℂ_[p] (Disk p) T).comp (row p i))

def e (j : Fin 3) : V p := fun i => if i = j then 1 else 0

variable {p}
@[simp] lemma θ₀ (f : V p) : θ p f 0 = D (f 0) + dworkGamma p ^ 3 • (T * f 2) := rfl
@[simp] lemma θ₁ (f : V p) : θ p f 1 = D (f 1) + f 0 := rfl
@[simp] lemma θ₂ (f : V p) : θ p f 2 = D (f 2) + f 1 := rfl
@[simp] lemma tMul_apply (f : V p) (i : Fin 3) :
    tMul p f i = dworkGamma p ^ 3 • (T * f i) := rfl

lemma θ_tMul : θ p * tMul p = tMul p * (θ p + 1) := by
  apply ContinuousLinearMap.ext
  intro f
  funext i
  fin_cases i <;> simp [D_mul, mul_add, mul_smul_comm,
    smul_add] <;> abel

lemma θ_e0 : θ p (e p 0) = e p 1 := by
  funext i
  fin_cases i <;> simp [e]
lemma θ_e1 : θ p (e p 1) = e p 2 := by
  funext i
  fin_cases i <;> simp [e]
lemma θ_cube : (θ p ^ 3) (e p 0) = tMul p (e p 0) := by
  rw [pow_succ',sq,mul_apply_eq_comp,mul_apply_eq_comp,θ_e0,θ_e1]
  funext i
  fin_cases i <;> simp [e]

def Controlled (c : ℝ) (f : V p) : Prop := ∀ i, ‖f i‖ * W p ^ i.val ≤ c
lemma e0_bound : Controlled 1 (e p 0) := by
  intro i
  fin_cases i <;> simp [e]

end Kl3Mill.Linear
end
