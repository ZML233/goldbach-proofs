import Conjectures.Erdos.P114.M0649
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
open Real
namespace EHP
theorem sampling_alpha_bound (k : ℕ) (hk : 32≤k) :
    (k:ℝ)^2*(1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi)≤
      Real.pi/(12*(1999/2000:ℝ)) := by
  let K : ℝ := k
  let v : ℝ := Real.pi/(2*K)
  let A : ℝ := K*Real.sin v
  have hK : (32:ℝ)≤K := by dsimp only [K]; exact_mod_cast hk
  have hKp : 0<K := by linarith
  have hv : 0<v := by dsimp only [v]; positivity
  have hKv : K*v=Real.pi/2 := by dsimp only [v]; field_simp
  have hp : Real.pi^2<(99/10:ℝ) := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  have hv2 : v^2≤(3/1000:ℝ) := by
    have hs : K^2*v^2=Real.pi^2/4 := by
      calc
        K^2*v^2=(K*v)^2 := by ring
        _ = _ := by rw [hKv]; ring
    have hK2 : (1024:ℝ)≤K^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hK2) (sq_nonneg v)]
  have hs := Real.sin_ge_sub_cube hv.le
  have hAs : A≥K*(v-v^3/6) := mul_le_mul_of_nonneg_left hs hKp.le
  have hAv : K*v^3=(Real.pi/2)*v^2 := by nlinarith [hKv]
  have hA : A≥(Real.pi/2)*(1999/2000:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hv2 Real.pi_pos.le
    nlinarith
  have hAp : 0<A := lt_of_lt_of_le (by positivity) hA
  have hsquare : K^2*v^2=Real.pi^2/4 := by
    calc
      K^2*v^2=(K*v)^2 := by ring
      _ = _ := by rw [hKv]; ring
  have hnum : K^2*(Real.pi-2*A)≤Real.pi^3/24 := by
    have h₁ : Real.pi-2*A≤Real.pi*v^2/6 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg K)
    have h₃ := congrArg (fun t : ℝ => Real.pi*t/6) hsquare
    nlinarith
  have hden : Real.pi^3/24≤(Real.pi/(12*(1999/2000:ℝ)))*(A*Real.pi) := by
    have hh := mul_le_mul_of_nonneg_left hA (by positivity : 0≤Real.pi^2/(12*(1999/2000:ℝ)))
    norm_num at hh ⊢
    nlinarith
  have he : K^2*(1/A-2/Real.pi)=K^2*(Real.pi-2*A)/(A*Real.pi) := by
    field_simp
  change K^2*(1/A-2/Real.pi)≤_
  rw [he]
  exact (div_le_iff₀ (mul_pos hAp Real.pi_pos)).mpr (hnum.trans hden)
theorem sampling_beta_bound (k : ℕ) (hk : 32≤k) :
    (k:ℝ)^2*(2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
      ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))≤Real.pi/4 := by
  let K : ℝ := k
  let v : ℝ := Real.pi/(2*K)
  have hK : (32:ℝ)≤K := by dsimp only [K]; exact_mod_cast hk
  have hKp : 0<K := by linarith
  have hv : 0<v := by dsimp only [v]; positivity
  have hKv : K*v=Real.pi/2 := by dsimp only [v]; field_simp
  have hv1 : v<1 := by
    apply (div_lt_iff₀ (by positivity : 0<2*K)).mpr
    linarith [Real.pi_lt_four]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := v)
  have hcos0 : 0≤Real.cos v := by nlinarith
  have hs := Real.sin_le hv.le
  have hA : K*Real.sin v≤Real.pi/2 := by nlinarith
  have hAp : 0<K*Real.sin v := sampledSine_denominator_pos k (by omega)
  have hh : Real.cos v/(Real.pi/2)≤Real.cos v/(K*Real.sin v) :=
    div_le_div_of_nonneg_left hcos0 hAp hA
  have hh' : 2/Real.pi-Real.cos v/(K*Real.sin v)≤v^2/Real.pi := by
    have h₁ : 2/Real.pi-Real.cos v/(Real.pi/2)≤v^2/Real.pi := by
      apply (le_of_mul_le_mul_right (a := Real.pi) ?_ Real.pi_pos)
      field_simp
      nlinarith
    linarith
  have hm := mul_le_mul_of_nonneg_left hh' (sq_nonneg K)
  have he : K^2*(v^2/Real.pi)=Real.pi/4 := by
    dsimp only [v]
    field_simp
    ring
  rw [he] at hm
  exact hm
theorem sampledErrorBound_large_degree (n k : ℕ) (hn : 256≤n)
    (hk : 0<k) (hkn : k+2≤n) (hksq : 4*n≤k^2) :
    sampledErrorBound (n-k) k<(423/1000:ℝ) := by
  have hk32 : 32≤k := by nlinarith
  let A := 1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi
  let B := 2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
    ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))
  let m : ℝ := (n-k:ℕ)
  have hA : 0≤A := sampledSine_upper_error_nonneg k hk
  have hB : 0≤B := sampledSine_lower_error_nonneg k hk
  have ha : (k:ℝ)^2*A≤Real.pi/(12*(1999/2000:ℝ)) := sampling_alpha_bound k hk32
  have hb : (k:ℝ)^2*B≤Real.pi/4 := sampling_beta_bound k hk32
  have hm : 0≤m := by dsimp only [m]; positivity
  have hmle : m≤(n:ℝ) := by dsimp only [m]; exact_mod_cast (Nat.sub_le n k)
  have hkR : 4*(n:ℝ)≤(k:ℝ)^2 := by exact_mod_cast hksq
  have hma : m*A≤Real.pi/(48*(1999/2000:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right (show 4*m≤(k:ℝ)^2 by linarith) hA
    norm_num at ha ⊢
    nlinarith
  have hmb : m*B≤Real.pi/16 := by
    have hh := mul_le_mul_of_nonneg_right (show 4*m≤(k:ℝ)^2 by linarith) hB
    nlinarith
  have hnR : (256:ℝ)≤n := by exact_mod_cast hn
  have hd : (511:ℝ)≤2*(n:ℝ)-1 := by linarith
  have hdp : 0<2*(n:ℝ)-1 := by linarith
  have hpow : (95/117:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htail : 4*B/(2*(n:ℝ)-1)*(95/117:ℝ)^n≤4*B/511 := by
    calc
      _ ≤ 4*B/(2*(n:ℝ)-1) := mul_le_of_le_one_right (by positivity) hpow
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
  have hsum : m*(A+4*B/(2*(n:ℝ)-1)*(95/117:ℝ)^n)≤
      Real.pi/(48*(1999/2000:ℝ))+Real.pi/(4*511) := by
    have hh := mul_le_mul_of_nonneg_left htail hm
    norm_num at hma ⊢
    nlinarith
  have he : sampledErrorBound (n-k) k=
      2*Real.pi*(m*(A+4*B/(2*(n:ℝ)-1)*(95/117:ℝ)^n)) := by
    dsimp only [sampledErrorBound,A,B,m]
    rw [Nat.sub_add_cancel (show k≤n by omega)]
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤2*Real.pi)).trans_lt
  have hp : Real.pi^2<(99/10:ℝ) := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  norm_num
  nlinarith
end EHP
