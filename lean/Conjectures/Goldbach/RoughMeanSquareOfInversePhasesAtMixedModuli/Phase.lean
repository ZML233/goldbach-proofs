import Conjectures.Goldbach.RoughMeanSquareOfInversePhasesAtMixedModuli.Coeff
open Finset BettinChandee
noncomputable section
open scoped ComplexConjugate
namespace Mixed

def wave (q N : ℕ) (u : Pt) (d : ℕ) :=
  let r := u.1*q
  let z := ((u.2.1*d : ℕ) : ZMod r)
  if Nat.Coprime (u.2.1*d) r then
    Complex.exp (2*(Real.pi : ℂ)*Complex.I*((N*u.2.2*z⁻¹.val : ℕ) : ℂ)/(r : ℂ))
  else 0
def frac (q N : ℕ) (u v : Pt) (d : ℕ) : ℝ :=
  ((term q N u v : ℝ) * invVal d (pairq q u v)) / (pairq q u v : ℝ)
def osc (q : ℕ) (a : ℤ) (d : ℕ) : ℂ :=
  if d.Coprime q then eC (((a * (invVal d q : ℤ) : ℤ) : ℝ) / (q:ℝ)) else 0

lemma changeNum {r a b : ℕ} (hr : 1 ≤ r) (h : a ≡ b [MOD r]) :
    eC ((a:ℝ)/r) = eC ((b:ℝ)/r) := by
  obtain ⟨k,hk⟩ := h.symm.dvd
  have eq : (a:ℝ) - b = (r:ℝ)*k := by exact_mod_cast hk
  apply eC_eq_of_int_sub (k:=k)
  rw [← sub_div,eq,mul_div_cancel_left₀ _ (by positivity)]

variable {q N d : ℕ} {u v : Pt}
lemma singleWave (hq : 1 ≤ q) (N : ℕ) (a : 1 ≤ u.1) (b : 1 ≤ v.1)
    (hu : proper q u) (hd : d.Coprime (pairq q u v)) :
    wave q N u d = eC (frac q N u v d) := by
  have hr : 1 ≤ fld q u := Nat.mul_le_mul a hq
  have hQ : 1 ≤ pairq q u v := Nat.mul_le_mul (Nat.mul_le_mul a b) hq
  have dv : fld q u ∣ pairq q u v := by rw [rightMod];exact dvd_mul_right _ _
  have co := hd.of_dvd_right dv
  have unit : Nat.Coprime (u.2.1*d) (fld q u) := Nat.coprime_mul_iff_left.mpr ⟨hu,co⟩
  have D : invVal d (fld q u) ≡ invVal d (pairq q u v) [MOD fld q u] :=
    Nat.ModEq.cancel_left_of_coprime co.symm ((invVal_mul_modEq hr co).trans
      ((invVal_mul_modEq hQ hd).of_dvd dv).symm)
  have H := ((invVal_mul_mod hr hu co).trans (D.mul_left (invVal u.2.1 (fld q u)))).mul_left (N*u.2.2)
  calc
    _ = eC (((N*u.2.2*invVal (u.2.1*d) (fld q u):ℕ):ℝ)/fld q u) := by
      simp only [wave,
        eC,Complex.ofReal_div,Complex.ofReal_natCast,invVal,fld,mul_div_assoc]
      exact ite_eq_left unit
    _ = _ := by
      rw [changeNum hr H]
      apply congrArg eC
      unfold frac term
      rw [rightMod]
      push_cast
      unfold fld
      have ha : (0:ℝ)<u.1 := by positivity
      have hb : (0:ℝ)<v.1 := by positivity
      have hq' : (0:ℝ)<q := by positivity
      push_cast
      field_simp

lemma waveZero (q N : ℕ) (u : Pt) (d : ℕ)
    (h : ¬ proper q u ∨ ¬ d.Coprime (fld q u)) : wave q N u d = 0 := by
  simp only [wave]
  apply ite_eq_right
  rw [Nat.coprime_mul_iff_left]
  exact fun c => h.elim (fun f => f c.1) (fun f => f c.2)

lemma pairWave (hq : 1 ≤ q) (N d : ℕ) (a : 1 ≤ u.1) (b : 1 ≤ v.1)
    (hu : proper q u) (hv : proper q v) :
    wave q N u d * conj (wave q N v d) = osc (pairq q u v) (coeff q N u v) d := by
  unfold osc
  split_ifs with hd
  · have H : d.Coprime (pairq q v u) := by rw [swapQ];exact hd
    rw [singleWave hq N a b hu hd,singleWave hq N b a hv H,star_eC,← eC_sub]
    apply congrArg eC
    unfold frac coeff
    rw [swapQ q v u]
    push_cast;ring
  · by_cases A : d.Coprime (fld q u)
    · have B : ¬ d.Coprime (fld q v) := by
        intro B
        rw [rightMod] at hd
        exact hd (A.mul_right (B.of_dvd_right (dvd_mul_right _ _)))
      rw [waveZero q N v d (Or.inr B),map_zero,mul_zero]
    · rw [waveZero q N u d (Or.inr A),zero_mul]
end Mixed
