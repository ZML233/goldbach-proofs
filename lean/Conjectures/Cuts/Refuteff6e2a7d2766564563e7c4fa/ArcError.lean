import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcMain

/-!
Explicit numerical estimates for the periodic comparison.
Write T = 2^K, D = T^2 and X = D^2. A good rational approximation
gives d*|β| * D ≤ 1. This bounds the phase loss after multiplication
by the denominator, before taking the square root in the principal term.
-/

namespace GN06.Arc
open GN06.Segments
noncomputable section

variable {K M d J H r q : ℕ} {C β : ℝ}

theorem error_geometry (hK : 1 ≤ K) (hM : M ≤ 2^(K/16)) (hu : d ≤ 2^(2*K))
    (hl : scale K < 2*r) :
    3 ≤ r ∧ M*d < r ∧ M*d ≤ scale K := by
  have hq : 2*(M*d) ≤ scale K := by
    apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hM hu)).trans
    rw [← pow_add,← pow_succ',scale]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 4 ≤ scale K :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 4*K)
  omega

private theorem scale_sq (K : ℕ) :
    (scale K:ℝ) = ((2:ℝ)^(2*K))^2 := by
  rw [scale,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,show 2*K*2=4*K by omega]

private theorem scale_one (K : ℕ) : (1:ℝ) ≤ scale K := by
  rw [scale,Nat.cast_pow,Nat.cast_ofNat]
  exact one_le_pow₀ (by norm_num)

private theorem abs_div_le (hm : 0 < M) (β : ℝ) : |β/(M:ℝ)| ≤ |β| := by
  rw [abs_div,abs_of_pos (Nat.cast_pos.mpr hm : (0:ℝ) < M)]
  exact div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr hm)

theorem error_phase (hK : 1 ≤ K) (hm : 0 < M) (hd : 0 < d)
    (hb : (d:ℝ)*|β| * (2:ℝ)^(2*K) ≤ 1) :
    |β/(M:ℝ)| ≤ 1/2 := by
  have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have he : (2:ℝ) ≤ 2^(2*K) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ 2*K by omega)
  apply (abs_div_le hm β).trans
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact (mul_le_mul (le_mul_of_one_le_left (abs_nonneg _) hd') he (by norm_num)
    (by positivity)).trans hb

private theorem mass_aux {L : ℝ} (hu : d ≤ 2^(2*K))
    (hb : (d:ℝ)*|β| * (2:ℝ)^(2*K) ≤ 1) (hL : L ≤ 3*(scale K:ℝ)) :
    (d:ℝ)*(1+L*|β|) ≤ 4*(2:ℝ)^(2*K) := by
  have hd : (d:ℝ) ≤ 2^(2*K) := by exact_mod_cast hu
  calc
    _ = d + L*((d:ℝ)*|β|) := by ring
    _ ≤ 2^(2*K) + (3*(scale K:ℝ))*((d:ℝ)*|β|) := add_le_add hd (mul_le_mul_of_nonneg_right hL (by positivity))
    _ = 2^(2*K) + 3*(2:ℝ)^(2*K)*((d:ℝ)*|β| * 2^(2*K)) := by rw [scale_sq]; ring
    _ ≤ 2^(2*K) + 3*(2:ℝ)^(2*K)*1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

theorem error_weight (hu : d ≤ 2^(2*K)) (hb : (d:ℝ)*|β| * (2:ℝ)^(2*K) ≤ 1)
    (hJ : J ≤ 2*scale K) :
    (d:ℝ)*(1+(J:ℝ)*|β|) ≤ 4*(2:ℝ)^(2*K) := by
  have hJ' : (J:ℝ) ≤ 2*(scale K:ℝ) := by exact_mod_cast hJ
  exact mass_aux hu hb (by linarith [scale_one K])

theorem error_product {L : ℝ} (hm : 0 < M) (hu : d ≤ 2^(2*K))
    (hb : (d:ℝ)*|β| * (2:ℝ)^(2*K) ≤ 1) (hl : 0 ≤ L) (hh : L ≤ 3*(scale K:ℝ)) :
    (↑(M*d):ℝ)*(1+L*|β/M|) ≤ 4*(M:ℝ)*2^(2*K) := by
  rw [Nat.cast_mul,mul_assoc]
  have h := add_le_add_right (mul_le_mul_of_nonneg_left (abs_div_le hm β) hl) 1
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)).trans (mass_aux hu hb hh))
    (Nat.cast_nonneg M)).trans_eq
  ring

theorem error_log (hK : 20 ≤ K) (hq : 0 < q) (hu : q ≤ scale K) :
    0 ≤ Real.log (4*(q:ℝ)*scale K) ∧
    Real.log (4*(q:ℝ)*scale K) ≤ (K:ℝ)^2 := by
  have hk : (20:ℝ) ≤ K := by exact_mod_cast hK
  have hq' : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hl : (1:ℝ) ≤ 4*q*scale K :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hq')
      (scale_one K)
  have hh : 4*(q:ℝ)*scale K ≤ 2^(2+8*K) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hu : (q:ℝ) ≤ scale K) (by norm_num : (0:ℝ) ≤ 4))
      (Nat.cast_nonneg _)).trans_eq
    rw [scale,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,←pow_add,
      show 2+8*K=2+(4*K+4*K) by omega,pow_add (2:ℝ) 2 (4*K+4*K)]
    norm_num
  refine ⟨Real.log_nonneg hl, (Real.log_le_log (by linarith) hh).trans ?_⟩
  rw [Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  have hv : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg K : (0:ℝ) ≤ K)])

theorem error_sqrt (hm : 0 < M) (hu : d ≤ 2^(2*K))
    (hb : (d:ℝ)*|β| * (2:ℝ)^(2*K) ≤ 1) :
    Real.sqrt (↑(M*d):ℝ) * Real.sqrt (1 + 2*(scale K:ℝ)*|β/M|) ≤
      2*(M:ℝ)*2^K := by
  have he := error_product hm hu hb (L := 2*(scale K:ℝ)) (by positivity)
    (by linarith [scale_one K])
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,he.trans ?_⟩
  have hM : (1:ℝ) ≤ M := Nat.one_le_cast.mpr hm
  calc
    _ ≤ 4*(M:ℝ)*2^(2*K)*M := le_mul_of_one_le_right (by positivity) hM
    _ = _ := by rw [show 2*K=K*2 by omega,pow_mul]; ring

theorem error_principal (hK : 20 ≤ K) (hm : 0 < M) (hd : 0 < d)
    (hu : d ≤ 2^(2*K)) (hq : M*d ≤ scale K)
    (hb : (d:ℝ)*|β| * (2:ℝ)^(2*K) ≤ 1) (hc : 1 ≤ C) (hC : C ≤ (K:ℝ)) :
    principal C (M*d) (scale K) (β/M) ≤
      2*(K:ℝ)^5 * ((M:ℝ)*2^(3*K)) := by
  obtain ⟨hL,hL'⟩ := error_log hK (Nat.mul_pos hm hd) hq
  have he := error_sqrt hm hu hb
  have hx : Real.sqrt (scale K:ℝ) = 2^(2*K) := by
    rw [scale_sq,Real.sqrt_sq (by positivity)]
  have hc' : 0 ≤ C := zero_le_one.trans hc
  unfold principal
  rw [hx,mul_right_comm C, mul_assoc (C * (2:ℝ)^(2*K))]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hL' 2)
    (by positivity : 0 ≤ C*2^(2*K)*
      (Real.sqrt (↑(M*d):ℝ)*Real.sqrt (1+2*(scale K:ℝ)*|β/M|)))).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity : (0:ℝ) ≤ 2^(2*K)))
      he (by positivity) (by positivity)) (sq_nonneg ((K:ℝ)^2))).trans_eq
  rw [show 3*K=2*K+K by omega,pow_add]
  ring

theorem error_rounding (hK : 169 ≤ K) (hm : 0 < M) (hu : d ≤ 2^(2*K))
    (hb : (d:ℝ)*|β| * (2:ℝ)^(2*K) ≤ 1) (hh : H ≤ 2*scale K) :
    rounding (M*d) H (β/M) ≤ (M:ℝ)*2^(3*K) := by
  have hh' : (H:ℝ) ≤ 2*(scale K:ℝ) := by exact_mod_cast hh
  have he := error_product hm hu hb (L := (H:ℝ)+1) (by positivity)
    (by linarith [scale_one K])
  have hp : 64*(2:ℝ)^161*4 ≤ 2^K := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hK)
    norm_num
  unfold rounding
  rw [mul_assoc (64*(2:ℝ)^161)]
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 64*2^161)).trans
  calc
    _ = 64*(2:ℝ)^161*4 * (M*2^(2*K)) := by ring
    _ ≤ 2^K * (M*2^(2*K)) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [show 3*K=K+2*K by omega,pow_add]; ring

private theorem finish_scale (hK : 3 ≤ K) (M : ℕ) :
    2*(K:ℝ)^5 * ((M:ℝ)*2^(3*K)) + (M:ℝ)*2^(3*K) ≤
      (K:ℝ)^6 * (M:ℝ) * (2:ℝ)^(3*K) := by
  have h3 : (3:ℝ) ≤ K := by exact_mod_cast hK
  have he : 2*(K:ℝ)^5 + 1 ≤ (K:ℝ)^6 := by
    rw [pow_succ (K:ℝ) 5]
    have h1 := one_le_pow₀ (by linarith : (1:ℝ) ≤ K) (n := 5)
    linarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ K^5)]
  rw [mul_assoc ((K:ℝ)^6),← add_one_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)

/-- The geometry, phase restriction, sieve weight and combined
main-arc error at the scale used in the Fourier comparison. -/
theorem error_main (hK : 1000 ≤ K) (hm : 0 < M) (hM : M ≤ 2^(K/16))
    (hd : 0 < d) (hu : d ≤ 2^(2*K)) (hb : (d:ℝ)*|β| * (2:ℝ)^(2*K) ≤ 1)
    (hl : scale K < 2*r) (hh : H ≤ 2*scale K) (hJ : J ≤ 2*scale K)
    (hc : 1 ≤ C) (hC : C ≤ (K:ℝ)) :
    3 ≤ r ∧ M*d < r ∧ |β/(M:ℝ)| ≤ 1/2 ∧
      (d:ℝ)*(1+(J:ℝ)*|β|) ≤ 4*(2:ℝ)^(2*K) ∧
      principal C (M*d) (scale K) (β/M) + rounding (M*d) H (β/M) ≤
        (K:ℝ)^6 * (M:ℝ) * (2:ℝ)^(3*K) := by
  obtain ⟨hr,hq,hx⟩ := error_geometry (by omega) hM hu hl
  refine ⟨hr,hq,error_phase (by omega) hm hd hb,error_weight hu hb hJ,?_⟩
  exact (add_le_add (error_principal (by omega) hm hd hu hx hb hc hC)
    (error_rounding (by omega) hm hu hb hh)).trans (finish_scale (by omega) M)

end
end GN06.Arc
