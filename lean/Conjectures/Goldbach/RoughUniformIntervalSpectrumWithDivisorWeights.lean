import Mathlib
/- Use a cyclic finite difference. A symmetric reciprocal envelope pays
for the two ends. In either half, group the harmonic sum by gcd. -/
namespace IntervalPeak
open Finset
variable {m n : ℕ} [NeZero m]

lemma harm (m : ℕ) [NeZero m] :
    ∑ n ∈ Ico 1 m, ((m.gcd n:ℕ):ℝ) * (n:ℝ)⁻¹ ≤
       (m.divisors.card:ℝ)*(1+Real.log m) := by
  have hm := NeZero.pos m
  let f (n : ℕ) := (m.gcd n:ℝ) * (n:ℝ)⁻¹
  have part (n) (_ : n ∈ Ico 1 m) : m.gcd n ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hm.ne'⟩
  change ∑ n ∈ Ico 1 m, f n ≤ _
  rw [← sum_fiberwise_of_maps_to part, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  let S := (Ico 1 m).filter fun n => m.gcd n = d
  have e {n} (hn : n ∈ S) : d * (n/d) = n := by
    rw [← (mem_filter.mp hn).2,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  have sub : S.image (· / d) ⊆ Icc 1 m := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have z := mem_Ico.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (fun h => by
      have := e hn;rw [h,mul_zero] at this;omega), (Nat.div_le_self n d).trans z.2.le⟩
  have inj : Set.InjOn (fun n => n/d) S := fun u hu v hv eq =>
    (e hu).symm.trans ((congrArg (d*·) eq).trans (e hv))
  calc
    _ = ∑ j ∈ S.image (· / d), (j:ℝ)⁻¹ := by
      rw [sum_image inj]
      refine sum_congr rfl fun n hn => ?_
      have pd := Nat.pos_of_mem_divisors hd
      have pn := (mem_Ico.mp (mem_filter.mp hn).1).1
      unfold f
      rw [(mem_filter.mp hn).2,Nat.cast_div (by rw [← (mem_filter.mp hn).2]; exact Nat.gcd_dvd_right ..)
        (by positivity),inv_div,div_eq_mul_inv]
    _ ≤ ∑ j ∈ Icc 1 m, (j:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ ≤ _ := by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log m

noncomputable def mass (m n : ℕ) := ((n:ℝ)⁻¹ + ((m-n:ℕ):ℝ)⁻¹) / 4

lemma cost : (∑ n ∈ Ico 1 m, ((m.gcd n:ℕ):ℝ) * mass m n) ≤
       (m.divisors.card:ℝ)*(1+Real.log m)/2 := by
  have map (n) (h : n ∈ Ico 1 m) : m-n ∈ Ico 1 m := by simp_all only [mem_Ico];omega
  have inv (n) (h : n ∈ Ico 1 m) : m-(m-n) = n := by simp only [mem_Ico] at *;omega
  have eq : (∑ n ∈ Ico 1 m, (m.gcd n:ℝ) * ((m-n:ℕ):ℝ)⁻¹) =
      ∑ n ∈ Ico 1 m, (m.gcd n:ℝ) * (n:ℝ)⁻¹ := by
    refine sum_bij' (fun n _ => m-n) (fun n _ => m-n) map map inv inv fun i hi => ?_
    rw [Nat.gcd_self_sub_right (mem_Ico.mp hi).2.le]
  simp only [mass, ← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,eq]
  linarith [harm m]

end IntervalPeak

namespace IntervalPeak
open Finset
variable {m n : ℕ} [NeZero m]

noncomputable section
def e (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
 lemma en (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ea (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]




lemma gbound (u : ℝ) (hu : |u| ≤ 1/2) : 4 * |u| ≤ ‖e u - 1‖ := by
  unfold e
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  have hp := Real.pi_pos
  have hv := Real.mul_le_sin (mul_nonneg hp.le (abs_nonneg u))
    (show Real.pi * |u| ≤ Real.pi / 2 by nlinarith)
  rw [show 2 / Real.pi * (Real.pi * |u|) = 2 * |u| by field_simp] at hv
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h] at hv ⊢
    linarith [le_abs_self (Real.sin (Real.pi * u))]
  · rw [abs_of_nonpos h, mul_neg Real.pi, Real.sin_neg] at hv
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (Real.sin (Real.pi * u))]

def ψ (m n : ℕ) [NeZero m] (x : ZMod m) :=
  ZMod.stdAddChar ((n:ZMod m)*x)

lemma natE (n j : ℕ) :
    ψ m n j = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (j:ℂ) / (m:ℂ)) := by
  have h := ZMod.stdAddChar_coe (N:=m) ((n:ℤ)*j)
  push_cast at h
  unfold ψ
  rw [h,mul_assoc _ (n:ℂ)]

lemma valE (n) (j : ZMod m) : ψ m n j =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (j.val:ℂ) / (m:ℂ)) := by
  rw [← natE, ZMod.natCast_zmod_val]

lemma unit (n) (j : ZMod m) : ‖ψ m n j‖ = 1 := by
  rw [valE]
  convert en ((n:ℝ)*j.val/m) using 2
  unfold e
  push_cast
  congr 1
  ring

lemma scale {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (z : ℂ)
    (h : z = e (u/(u+v))) :
    1 ≤ (u+v) * ((u⁻¹+v⁻¹)/4) * ‖z-1‖ := by
  have hs : 0 < u + v := by positivity
  have h1 : 0 ≤ u/(u+v) := by positivity
  rcases le_total u v with a|a
  · have C := gbound (u/(u+v)) (by rw [abs_of_nonneg h1,div_le_iff₀ hs];linarith)
    rw [abs_of_nonneg h1,← h] at C
    calc
      (1:ℝ) = (u+v)*(u⁻¹/4)*(4*(u/(u+v))) := by field_simp
      _ ≤ _ := by gcongr; linarith [inv_pos.mpr hv]
  · have eq : e (u/(u+v)) = e (-(v/(u+v))) := by
      rw [show u/(u+v) = -(v/(u+v)) + 1 by field_simp;ring,ea]
      have p : e 1 = 1 := by simpa [e] using Complex.exp_two_pi_mul_I
      rw [p,mul_one]
    have C := gbound (-(v/(u+v))) (by rw [abs_neg,abs_of_pos (by positivity),div_le_iff₀ hs];linarith)
    rw [abs_neg,abs_of_pos (by positivity),← eq,← h] at C
    calc
      (1:ℝ) = (u+v)*(v⁻¹/4)*(4*(v/(u+v))) := by field_simp
      _ ≤ _ := by gcongr; linarith [inv_pos.mpr hu]

end
end IntervalPeak

open IntervalPeak Finset in
theorem Conjectures.Goldbach.RoughUniformIntervalSpectrumWithDivisorWeights : (by
  classical
  exact
    ∀ (m : ℕ) [NeZero m],
    let e := fun n j : ℕ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (j:ℂ) / (m:ℂ))
    ∃ U : ℕ → ℝ, (∀ n, 0 ≤ U n) ∧
      (∀ n ∈ Finset.Ico 1 m, ∀ w : ZMod m → ℂ,
       ‖∑ j : ZMod m, w j * e n j.val‖ ≤
          (m:ℝ) * U n * ∑ j : ZMod m, ‖w (j+1) - w j‖) ∧
      (∑ n ∈ Finset.Ico 1 m, ((m.gcd n : ℕ) : ℝ) * U n) ≤
        (m.divisors.card : ℝ) * (1 + Real.log m) / 2) := by
  intro m _ E
  refine ⟨mass m,fun n => by unfold mass; positivity,?_,cost⟩
  intro n hn w
  have npos : 0 < (n:ℝ) := by exact_mod_cast (mem_Ico.mp hn).1
  have dpos : 0 < ((m-n:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (mem_Ico.mp hn).2
  have sm : (n:ℝ)+((m-n:ℕ):ℝ) = m := by rw [Nat.cast_sub (mem_Ico.mp hn).2.le];ring
  have hs : 1 ≤ (m:ℝ)*mass m n * ‖ψ m n 1-1‖ := by
    have k := scale npos dpos (ψ m n 1) (by
      rw [sm,show ψ m n 1 = ψ m n ((1:ℕ):ZMod m) by simp,natE]
      unfold e
      push_cast
      congr 1
      ring)
    rwa [sm] at k
  let S := ∑ j : ZMod m, w j * ψ m n j
  have shift : ∑ j : ZMod m, w (j+1) * ψ m n (j+1) = S :=
    Equiv.sum_comp (Equiv.addRight (1:ZMod m)) (fun j => w j * ψ m n j)
  have z : S * (ψ m n 1 - 1) =
      ∑ j : ZMod m, (w j - w (j+1)) * ψ m n (j+1) := by
    simp only [sub_mul,sum_sub_distrib,shift,mul_sub,mul_one]
    congr 1
    unfold S
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    unfold ψ
    rw [mul_add,AddChar.map_add_eq_mul,mul_assoc]
  have s : ‖S‖ * ‖ψ m n 1 - 1‖ ≤ ∑ j : ZMod m, ‖w (j+1) - w j‖ := by
    rw [← norm_mul,z]
    refine (norm_sum_le ..).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [norm_mul,unit,mul_one,norm_sub_rev]
  have e0 (j : ZMod m) : E n j.val = ψ m n j := (valE n j).symm
  simp_rw [e0]
  calc
    ‖S‖ ≤ ‖S‖ * ((m:ℝ)*mass m n * ‖ψ m n 1-1‖) := le_mul_of_one_le_right (norm_nonneg _) hs
    _ = (m:ℝ)*mass m n * (‖S‖ * ‖ψ m n 1-1‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s (by unfold mass;positivity)
