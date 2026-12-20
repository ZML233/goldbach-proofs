import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
noncomputable section
open Set
namespace EHP
theorem intermediate_diameter_upper_small (n : ℕ) (hn : 28≤n) :
    (739/800:ℝ)^n < 1/9 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans_lt ih
theorem intermediate_diameter_lower_root (n : ℕ) (hn : 28≤n) :
    13/20 < (1/(128*(n:ℝ)^2))^(n:ℝ)⁻¹ := by
  have hm (m : ℕ) (h : 28≤m) : 128*(m:ℝ)^2*(13/20:ℝ)^m < 1 := by
    induction m, h using Nat.le_induction with
    | base => norm_num
    | succ m h ih =>
      have hmR : (28:ℝ)≤m := by exact_mod_cast h
      have hs : ((m:ℝ)+1)^2*(13/20) ≤ (m:ℝ)^2 := by nlinarith [sq_nonneg ((m:ℝ)-28)]
      calc
        128*((m+1:ℕ):ℝ)^2*(13/20:ℝ)^(m+1) =
          128*(((m:ℝ)+1)^2*(13/20))*(13/20:ℝ)^m := by rw [Nat.cast_succ,pow_succ]; ring
        _ ≤ 128*(m:ℝ)^2*(13/20:ℝ)^m := by gcongr
        _ < 1 := ih
  have hpos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hh : (13/20:ℝ)^n < 1/(128*(n:ℝ)^2) := by
    apply (lt_div_iff₀ (by positivity : 0<128*(n:ℝ)^2)).mpr
    linarith only [hm n hn]
  have hh' := Real.rpow_lt_rpow (by positivity : 0≤(13/20:ℝ)^n) hh (inv_pos.mpr hpos)
  rwa [Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ)≤13/20) (by omega)] at hh'
theorem intermediate_diameter_upper_energy (n : ℕ) (hn : 28≤n) :
    Real.sqrt ((n:ℝ)/3)*(739/800:ℝ)^n < 1/3 := by
  have hm (m : ℕ) (h : 28≤m) : (m:ℝ)*((739/800:ℝ)^2)^m < 1/3 := by
    induction m, h using Nat.le_induction with
    | base => norm_num
    | succ m h ih =>
      have hmR : (28:ℝ)≤m := by exact_mod_cast h
      have hs : ((m:ℝ)+1)*(739/800:ℝ)^2 ≤ m := by linarith
      calc
        ((m+1:ℕ):ℝ)*((739/800:ℝ)^2)^(m+1) =
          (((m:ℝ)+1)*(739/800:ℝ)^2)*((739/800:ℝ)^2)^m := by rw [Nat.cast_succ,pow_succ]; ring
        _ ≤ (m:ℝ)*((739/800:ℝ)^2)^m := by gcongr
        _ < _ := ih
  have he : (((739/800:ℝ)^n)^2)=((739/800:ℝ)^2)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  apply (sq_lt_sq₀ (by positivity) (by norm_num : (0:ℝ)≤1/3)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity : 0≤(n:ℝ)/3),he]
  linarith only [hm n hn]
theorem intermediate_diameter_scalar_gap (n : ℕ) (hn : 28≤n) (t : ℝ)
    (ht₀ : 1/(128*(n:ℝ)^2) ≤ t) (ht₁ : t ≤ (739/800:ℝ)^n) :
    739/1000 < (4/5:ℝ)*t^(n:ℝ)⁻¹ +
      (4/3:ℝ)*((7/15-Real.sqrt ((n:ℝ)/3)*t)/2-1/16) := by
  let x : ℝ := (n:ℝ)⁻¹
  let H : ℝ := Real.sqrt ((n:ℝ)/3)
  let g : ℝ → ℝ := fun y => (4/5)*y^x+(4/3)*((7/15-H*y)/2-1/16)
  have hnR : (28:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := by linarith
  have hx : x≤1 := by dsimp [x]; apply (inv_le_one₀ hn₀).mpr; linarith
  have hconc : ConcaveOn ℝ (Ici 0) g := by
    refine ⟨convex_Ici _,?_⟩
    intro y hy z hz a b ha hb hab
    have hJ := (Real.concaveOn_rpow (inv_nonneg.mpr hn₀.le) hx).2 hy hz ha hb hab
    simp only [smul_eq_mul] at hJ ⊢
    dsimp only [g]
    linarith only [hJ, congrArg (fun v : ℝ => (4/3)*(7/30-1/16)*v) hab]
  have hH : H≤n := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hn₀.le).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg hn₀.le (show 0≤(n:ℝ)-1 by linarith)]
  have hleft : H*(1/(128*(n:ℝ)^2)) ≤ 1/120 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<120)]
    nlinarith [mul_nonneg hn₀.le (show 0≤(n:ℝ)-1 by linarith)]
  have gl : 739/1000 < g (1/(128*(n:ℝ)^2)) := by
    dsimp only [g]
    have hr := intermediate_diameter_lower_root n hn
    change 13/20 < (1/(128*(n:ℝ)^2))^x at hr
    linarith only [hr,hleft]
  have gr : 739/1000 < g ((739/800:ℝ)^n) := by
    dsimp only [g,x]
    rw [Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ)≤739/800) (by omega)]
    have hh := intermediate_diameter_upper_energy n hn
    change H*(739/800:ℝ)^n < 1/3 at hh
    linarith only [hh]
  exact (lt_min gl gr).trans_le (hconc.min_le_of_mem_Icc (by positivity : 0≤1/(128*(n:ℝ)^2))
    (by positivity : 0≤(739/800:ℝ)^n) ⟨ht₀,ht₁⟩)
end EHP
