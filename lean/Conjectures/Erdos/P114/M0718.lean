import Conjectures.Erdos.P114.M0101
import Conjectures.Erdos.P114.M0244
import Conjectures.Erdos.P114.M0686
import Conjectures.Erdos.P114.M0716
import Conjectures.Erdos.P114.M0514
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Erdos.P114.M0710
section
noncomputable section
open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators
namespace EHP
private def shiftedSquare (c : ℂ) : ℂ[X] := X^2 - C c
private theorem shiftedSquare_monic (c : ℂ) : (shiftedSquare c).Monic :=
  monic_X_pow_sub_C c (by decide)
private theorem shiftedSquare_degree (c : ℂ) : (shiftedSquare c).natDegree = 2 :=
  natDegree_X_pow_sub_C c
private theorem shiftedSquare_eval (c z : ℂ) : (shiftedSquare c).eval z = z^2-c := by
  simp [shiftedSquare]
private theorem shiftedSquare_critical (c z : ℂ) (h : (shiftedSquare c).derivative.eval z = 0) :
    z=0 := by
  simpa [shiftedSquare,derivative_pow] using h
private def chebyshevFourMonic : ℂ[X] :=
  (shiftedSquare (1/8)).comp (shiftedSquare (1/2))
private def chebyshevEightMonic : ℂ[X] :=
  (shiftedSquare (1/128)).comp chebyshevFourMonic
private theorem chebyshevEight_monic_degree :
    chebyshevEightMonic.Monic ∧ chebyshevEightMonic.natDegree=8 := by
  have hd : chebyshevFourMonic.natDegree=4 := by
    norm_num [chebyshevFourMonic,natDegree_comp,shiftedSquare_degree]
  have hm : chebyshevFourMonic.Monic :=
    (shiftedSquare_monic _).comp (shiftedSquare_monic _) (by rw [shiftedSquare_degree]; decide)
  exact ⟨(shiftedSquare_monic _).comp hm (by omega),
    by norm_num [chebyshevEightMonic,natDegree_comp,shiftedSquare_degree,hd]⟩
private theorem chebyshevEight_critical_bound (z : ℂ)
    (h : chebyshevEightMonic.derivative.eval z=0) : ‖chebyshevEightMonic.eval z‖≤1/128 := by
  rw [chebyshevEightMonic,derivative_comp,eval_mul,eval_comp] at h
  have hz : z=0 ∨ (shiftedSquare (1/2)).eval z=0 ∨ chebyshevFourMonic.eval z=0 := by
    rcases mul_eq_zero.mp h with h | h
    · rw [chebyshevFourMonic,derivative_comp,eval_mul,eval_comp] at h
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (shiftedSquare_critical _ _ h)
      · exact Or.inr (Or.inl (shiftedSquare_critical _ _ h))
    · exact Or.inr (Or.inr (shiftedSquare_critical _ _ h))
  rcases hz with rfl | h₂ | h₄
  · norm_num [chebyshevEightMonic,chebyshevFourMonic,eval_comp,shiftedSquare_eval,norm_div]
  · rw [chebyshevEightMonic,eval_comp,chebyshevFourMonic,eval_comp,h₂]
    norm_num [shiftedSquare_eval,norm_div]
  · rw [chebyshevEightMonic,eval_comp,h₄]
    norm_num [shiftedSquare_eval,norm_div]
private def doubleAngle (z : ℂ) : ℂ := 2*z^2-1
private theorem doubleAngle_error (z : ℂ) (r e : ℝ)
    (hr : |r|≤1) (he : 0≤e) (hz : ‖z-(r:ℂ)‖≤e) :
    |2*r^2-1|≤1 ∧
      ‖doubleAngle z-((2*r^2-1:ℝ):ℂ)‖≤2*e*(2+e) := by
  have hr₂ := mul_self_le_mul_self (abs_nonneg r) hr
  rw [←sq, sq_abs] at hr₂
  have hzn : ‖z‖≤e+1 := calc
    ‖z‖ ≤ ‖z-(r:ℂ)‖ + ‖(r:ℂ)‖ := by rw [add_comm]; exact norm_le_insert' z (r:ℂ)
    _ ≤ e+1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using add_le_add hz hr
  have hplus : ‖z+(r:ℂ)‖≤2+e := calc
    ‖z+(r:ℂ)‖ ≤ ‖z‖+‖(r:ℂ)‖ := norm_add_le _ _
    _ ≤ 2+e := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  refine ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg r],by nlinarith⟩,?_⟩
  have hid : doubleAngle z-((2*r^2-1:ℝ):ℂ) = 2*(z-(r:ℂ))*(z+(r:ℂ)) := by
    push_cast
    unfold doubleAngle
    ring
  rw [hid,norm_mul,norm_mul,Complex.norm_ofNat]
  gcongr
private theorem mobius_imaginary_real_distance (τ r : ℝ) (ht : 0≤τ) (hr : |r|≤1) :
    ‖mobius ((τ:ℂ)*I) (r:ℂ)-(r:ℂ)‖≤τ := by
  let z := mobius ((τ:ℂ)*I) (r:ℂ)
  have hid : z-(r:ℂ)=(τ:ℂ)*I*(r:ℂ)*z := by
    have hden : z*(1-(τ:ℂ)*I*(r:ℂ))=(r:ℂ) :=
      div_mul_cancel₀ _ (imaginary_mobius_real_no_pole τ r)
    linear_combination hden
  change ‖z-(r:ℂ)‖≤τ
  have hz : ‖z‖≤1 := (norm_mobius_imaginary_real_le τ r).trans hr
  rw [hid,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  calc
    τ * |r| * ‖z‖ ≤ τ*1*1 := by gcongr
    _ = τ := by ring
private theorem chebyshevEight_moved_bound (τ r : ℝ) (ht : 0≤τ) (ht₁ : τ≤1/100)
    (hr : |r|≤1) : ‖chebyshevEightMonic.eval (mobius ((τ:ℂ)*I) (r:ℂ))‖≤1/64 := by
  let z := mobius ((τ:ℂ)*I) (r:ℂ)
  have he₀ : ‖z-(r:ℂ)‖≤1/100 := (mobius_imaginary_real_distance τ r ht hr).trans ht₁
  obtain ⟨hr₂,he₂⟩ := doubleAngle_error z r (1/100) hr (by norm_num) he₀
  obtain ⟨hr₄,he₄⟩ := doubleAngle_error (doubleAngle z) _ (1/24) hr₂ (by norm_num)
    (he₂.trans (by norm_num))
  obtain ⟨hr₈,he₈⟩ := doubleAngle_error (doubleAngle (doubleAngle z)) _ (1/5) hr₄ (by norm_num)
    (he₄.trans (by norm_num))
  let y : ℂ := doubleAngle (doubleAngle (doubleAngle z))
  have hy : ‖y‖≤2 := by
    have ht := norm_le_insert' y (((2*(2*(2*r^2-1)^2-1)^2-1:ℝ)):ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at ht
    dsimp only [y] at ht ⊢
    linarith only [ht,hr₈,he₈]
  change ‖chebyshevEightMonic.eval z‖≤1/64
  have hid : chebyshevEightMonic.eval z = y/128 := by
    simp only [chebyshevEightMonic,chebyshevFourMonic,eval_comp,shiftedSquare_eval,y,doubleAngle]
    ring
  rw [hid,norm_div,Complex.norm_ofNat]
  linarith
theorem moved_interval_exterior_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (τ : ℝ) (ht : 0≤τ) (ht₁ : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧
      p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) (hN : N+1<p.natDegree) :
    let a := (3/5:ℝ)^((p.natDegree:ℝ)⁻¹)
    ∑ j∈range N, (j+1:ℝ)*(‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖/a^(j+2))^2 ≤ 1 := by
  let Q := chebyshevEightMonic
  obtain ⟨hQ,hdQ⟩ := chebyshevEight_monic_degree
  let a := (3/5:ℝ)^((p.natDegree:ℝ)⁻¹)
  have han : a^p.natDegree=3/5 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  apply exterior_area_of_target_composition p Q hp hQ hn (by dsimp [Q]; omega) hc a
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
    _ g hg0 hga hg N hN
  intro ζ hζ
  rw [Nat.mul_comm Q.natDegree p.natDegree,pow_mul,han,show Q.natDegree=8 from hdQ]
  change ((Q.comp p).derivative.eval ζ)=0 at hζ
  rw [derivative_comp,eval_mul,eval_comp] at hζ
  rw [eval_comp]
  rcases mul_eq_zero.mp hζ with hζ | hζ
  · obtain ⟨r,hr,hrv⟩ := hcv ζ hζ
    rw [hrv]
    exact (chebyshevEight_moved_bound τ r ht ht₁ hr).trans (by norm_num)
  · exact (chebyshevEight_critical_bound _ hζ).trans (by norm_num)
end EHP
end
end
section
noncomputable section
open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators
namespace EHP
open Certificates.ExteriorTrace
private theorem scaled_remainder_bound (n N : ℕ) (K a : ℝ) (ha : 0<a)
    (R : (ℕ → ℂ) → ℂ) (G : ℕ → ℂ)
    (hh : R G=(a:ℂ)^n*R (fun j => G j/(a:ℂ)^j))
    (hb : ∀ U : ℕ → ℂ, ∑ j∈range N, (j+1:ℝ)*‖U (j+2)‖^2≤1 → ‖R U‖≤K)
    (he : ∑ j∈range N, (j+1:ℝ)*(‖G (j+2)‖/a^(j+2))^2≤1) :
    ‖R G‖≤K*a^n := by
  have he' := hb (fun j => G j/(a:ℂ)^j) (by
    simpa only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using he)
  rw [hh,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_comm K]
  exact mul_le_mul_of_nonneg_left he' (pow_nonneg ha.le _)
private theorem first_moment_im_le (n : ℕ) (hn : 2≤n) (R : (ℕ → ℂ) → ℂ)
    (htrace : LaurentFirstMoment n R) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hc : IsCentered p) (τ T : ℝ) (hi : ∀ ζ, IsCriticalPoint p ζ → (p.eval ζ).im≤τ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hR : ‖R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))‖≤T) :
    (iteratedDeriv n H 0/(n.factorial:ℂ)).im≤(1/(2*n):ℝ)*((n:ℝ)-1)*τ+T := by
  obtain ⟨ζ,hζ,hc₀⟩ := htrace p hp hd hc g H hg0 hga hg hH0 hHa hH
  have hs : ∑ i, (p.eval (ζ i)).im ≤ ∑ _i : Fin (n-1), τ := sum_le_sum fun i _ => hi _ (hζ i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 1≤n),
    Nat.cast_one] at hs
  have he := (Complex.im_le_norm _).trans hR
  rw [hc₀,add_im,smul_im,Complex.im_sum]
  change 1/(2*n:ℝ)*(∑ i, (p.eval (ζ i)).im) + _ ≤ _
  rw [mul_assoc (1/(2*n:ℝ))]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) he
theorem moved_interval_first_moment_im_le (n : ℕ) (K : ℝ)
    (hnK : (n=5 ∧ K=9/50) ∨ (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (τ : ℝ) (ht : 0≤τ) (ht₁ : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧
      p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    max 0 (iteratedDeriv n H 0/(n.factorial:ℂ)).im ≤
      (1/(2*n):ℝ)*((n:ℝ)-1)*τ+K*(3/5) := by
  have hn : 2≤n := by rcases hnK with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have hK : 0≤K := by rcases hnK with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  apply max_le (by have hn' : (2:ℝ)≤n := by exact_mod_cast hn
                   have : 0≤(n:ℝ)-1 := by linarith
                   positivity)
  have hi (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : (p.eval ζ).im≤τ := by
    obtain ⟨r,hr,he⟩ := hcv ζ hζ
    rw [he]
    exact mobius_imaginary_real_im_le τ r ht hr
  let a := (3/5:ℝ)^((p.natDegree:ℝ)⁻¹)
  have ha : 0<a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₀ : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have han : a^n=3/5 := by rw [←hd]; exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  let G := fun j => PowerSeries.coeff j (analyticTaylorSeries g)
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hg' : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds h0) (fun t ht => hg t ht)
  have harea := moved_interval_exterior_area p hp (by omega) hc τ ht ht₁ hcv g hg0 (hga 0 h0) hg'
  rcases hnK with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply first_moment_im_le 5 (by decide) _ quintic_laurent_first_moment p hp hd hc τ _ hi
      g H hg0 hga hg hH0 hHa hH
    rw [←han]
    apply scaled_remainder_bound 5 2 (9/50) a ha _ G _ _ (harea 2 (by omega))
    · dsimp only [laurentRemainder5]
      field_simp
    · intro U hU
      apply (quintic_laurent_remainder_bound U hU).trans
      have hs : (7/5:ℝ) ≤ Real.sqrt 2 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg 2]
      apply (div_le_iff₀ (by positivity : 0<4*Real.sqrt 2)).mpr
      linarith only [hs]
  · apply first_moment_im_le 6 (by decide) _ sextic_laurent_first_moment p hp hd hc τ _ hi
      g H hg0 hga hg hH0 hHa hH
    rw [←han]
    apply scaled_remainder_bound 6 3 _ a ha _ G _ sextic_laurent_remainder_bound (harea 3 (by omega))
    dsimp only [laurentRemainder6]
    field_simp
  · apply first_moment_im_le 7 (by decide) _ septic_laurent_first_moment p hp hd hc τ _ hi
      g H hg0 hga hg hH0 hHa hH
    rw [←han]
    apply scaled_remainder_bound 7 4 _ a ha _ G _ septic_laurent_remainder_bound (harea 4 (by omega))
    dsimp only [laurentRemainder7]
    field_simp
theorem moved_interval_nth_coefficient_im_le (n : ℕ) (K : ℝ)
    (hnK : (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (τ : ℝ) (ht : 0≤τ) (ht₁ : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧
      p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    max 0 (iteratedDeriv n H 0/(n.factorial:ℂ)).im ≤
      (1/(2*n):ℝ)*((n:ℝ)-1)*τ+K*(3/5) :=
  moved_interval_first_moment_im_le n K (Or.inr hnK) p hp hd hc τ ht ht₁ hcv
    g H hg0 hga hg hH0 hHa hH
end EHP
end
end
section
noncomputable section
open scoped BigOperators
namespace EHP
private def schurRatio (n : ℕ) : ℚ := if n=5 then 81/100 else if n=6 then 5/6 else 6/7
private def schurEntry (n j k : ℕ) : ℚ :=
  if j % n=k % n ∧ n+1<j+k then
    let v := ((j:ℚ)+k-1)/n
    let b := |(j:ℚ)-k|/n
    (1+1/v+(1+(8/5)*b)/min (v-1) 1)*(schurRatio n)^(j+k)
  else 0
private theorem radius_weight (n : ℕ) (hn : n=5 ∨ n=6 ∨ n=7) (s : ℝ) (hs : 299/100≤s) (j k : ℕ) :
    s^(-((j:ℝ)+(k:ℝ))*(n:ℝ)⁻¹) ≤ ((schurRatio n:ℚ):ℝ)^(j+k) := by
  have hs0 : 0<s := by linarith
  have hN : (n:ℝ)≠0 := by rcases hn with rfl | rfl | rfl <;> norm_num
  have hid : (s^(-(n:ℝ)⁻¹))^n=1/s := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hs0.le]
    rw [show -(n:ℝ)⁻¹*(n:ℝ) = -1 by field_simp,Real.rpow_neg_one,one_div]
  have hu : s^(-(n:ℝ)⁻¹) ≤ ((schurRatio n:ℚ):ℝ) := by
    rcases hn with rfl | rfl | rfl
    · apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num [schurRatio])
      rw [hid]
      apply (div_le_iff₀ hs0).mpr
      norm_num [schurRatio]
      linarith
    · apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num [schurRatio])
      rw [hid]
      apply (div_le_iff₀ hs0).mpr
      norm_num [schurRatio]
      linarith
    · apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by norm_num [schurRatio])
      rw [hid]
      apply (div_le_iff₀ hs0).mpr
      norm_num [schurRatio]
      linarith
  have he : s^(-((j:ℝ)+(k:ℝ))*(n:ℝ)⁻¹) = (s^(-(n:ℝ)⁻¹))^(j+k) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hs0.le]
    congr 1
    push_cast
    ring
  rw [he]
  exact pow_le_pow_left₀ (by positivity) hu _
private theorem schurEntry_majorizes (n : ℕ) (hn : n=5 ∨ n=6 ∨ n=7) (s : ℝ) (hs : 299/100≤s)
    (j k : ℕ) : highPairKernel n (n:ℝ)⁻¹ s j k ≤ (schurEntry n j k:ℝ) := by
  have hN : 0<(n:ℝ) := by rcases hn with rfl | rfl | rfl <;> norm_num
  have he : 1<((j:ℝ)+(k:ℝ)-1)*(n:ℝ)⁻¹ ↔ n+1<j+k := by
    rw [←div_eq_mul_inv,lt_div_iff₀ hN,one_mul]
    constructor
    · intro h
      exact_mod_cast (show (n:ℝ)+1<(j:ℝ)+k by linarith)
    · intro h
      have h' : (n:ℝ)+1<(j:ℝ)+k := by exact_mod_cast h
      linarith
  unfold highPairKernel schurEntry
  simp only [ZMod.natCast_eq_natCast_iff',he]
  by_cases h : j % n=k % n ∧ n+1<j+k
  · rw [ite_eq_left h,ite_eq_left h]
    push_cast
    have hv := he.mpr h.2
    have hden : 0< min (((j:ℝ)+(k:ℝ)-1)*(n:ℝ)⁻¹-1) 1 :=
      lt_min (by linarith) zero_lt_one
    have hb : 0 ≤ |(j:ℝ)-k| * (n:ℝ)⁻¹ := by positivity
    simp only [div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr hN),curvedRayKernelBound]
    apply mul_le_mul _ (radius_weight n hn s hs j k) (Real.rpow_nonneg (by linarith : 0≤s) _) _
    · apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hden.le)
      apply add_le_add le_rfl
      have hπ : Real.pi/2≤8/5 := by linarith only [Real.pi_lt_d4]
      linarith only [mul_le_mul_of_nonneg_right hπ hb]
    · positivity
  · simp [h]
private theorem geometric_tail_sum (j N : ℕ) :
    HasSum (fun k : ℕ => (9+2*((j:ℝ)+(k+N:ℕ)))*(6/7:ℝ)^(j+(k+N)))
      ((147+14*(j+N:ℕ))*(6/7:ℝ)^(j+N)) := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤6/7) (by norm_num : (6/7:ℝ)<1)
  have hk := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(6/7:ℝ)‖<1)
  have h := ((hg.mul_left (9+2*((j+N:ℕ):ℝ))).add (hk.mul_left 2)).mul_left ((6/7:ℝ)^(j+N))
  convert! h using 1
  · ext k
    rw [show j+(k+N)=j+N+k by omega,pow_add]
    push_cast
    ring
  · norm_num
    ring
private theorem geometric_tail_antitone :
    Antitone (fun m : ℕ => (147+14*(m:ℝ))*(6/7:ℝ)^m) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [pow_succ]
  push_cast
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have hr : 0≤(6/7:ℝ)^m := by positivity
  nlinarith only [hr,mul_nonneg hm hr]
private theorem schurEntry_coarse (n : ℕ) (hn : n=5 ∨ n=6 ∨ n=7) (j k : ℕ) :
    (schurEntry n j k:ℝ)≤(9+2*((j:ℝ)+k))*(6/7:ℝ)^(j+k) := by
  have hN : (5:ℝ)≤n ∧ (n:ℝ)≤7 := by rcases hn with rfl | rfl | rfl <;> norm_num
  have hN₀ : 0<(n:ℝ) := by linarith [hN.1]
  have hr : 0≤((schurRatio n:ℚ):ℝ) ∧ ((schurRatio n:ℚ):ℝ)≤6/7 := by
    rcases hn with rfl | rfl | rfl <;> norm_num [schurRatio]
  unfold schurEntry
  split_ifs with h
  · push_cast
    have hm : (n:ℝ)+2≤(j:ℝ)+k := by exact_mod_cast (show n+2≤j+k by omega)
    let v : ℝ := ((j:ℝ)+k-1)/n
    let b : ℝ := |(j:ℝ)-k|/n
    have hv : 1<v := (lt_div_iff₀ hN₀).mpr (by linarith)
    have hb : 0≤b := by dsimp [b]; positivity
    have hmin : 1/(n:ℝ) ≤ min (v-1) 1 := by
      apply le_min
      · dsimp [v]
        rw [le_sub_iff_add_le]
        have hh : 1/(n:ℝ)+1=(1+n)/n := by field_simp
        rw [hh,div_le_div_iff_of_pos_right hN₀]
        linarith
      · exact (div_le_one hN₀).mpr (by linarith [hN.1])
    have hm0 := (lt_of_lt_of_le (by positivity : (0:ℝ)<1/n) hmin)
    have hrat := div_le_div_of_nonneg_left (show 0≤1+(8/5)*b by positivity)
      (by positivity : (0:ℝ)<1/n) hmin
    have habs : |(j:ℝ)-k|≤(j:ℝ)+k := by
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]
    have hid : (1+(8/5)*b)/(1/(n:ℝ)) = (n:ℝ)+(8/5)*|(j:ℝ)-k| := by
      dsimp only [b]
      field_simp
    rw [hid] at hrat
    have hinv : 1/v≤1 := (div_le_one (by linarith)).mpr hv.le
    change (1+1/v+(1+(8/5)*b)/min (v-1) 1)*_ ≤ _
    apply mul_le_mul _ (pow_le_pow_left₀ hr.1 hr.2 _) (pow_nonneg hr.1 _)
      (by positivity)
    linarith only [hrat,habs,hinv,hN.2,abs_nonneg ((j:ℝ)-k)]
  · push_cast
    positivity
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem schur_prefix_five : ∀ j : Fin 40,
    (∑ k∈Finset.range 72, schurEntry 5 (j.val+2) (k+2)) ≤ (36/25:ℚ) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem schur_prefix_six : ∀ j : Fin 40,
    (∑ k∈Finset.range 72, schurEntry 6 (j.val+2) (k+2)) ≤ (12/5:ℚ) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem schur_prefix_seven : ∀ j : Fin 40,
    (∑ k∈Finset.range 72, schurEntry 7 (j.val+2) (k+2)) ≤ (51/25:ℚ) := by decide +kernel
theorem five_to_seven_high_pair_rows (n : ℕ) (hn : n=5 ∨ n=6 ∨ n=7) (s : ℝ) (hs : 299/100≤s) :
    (∀ j, Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))) ∧
    (∀ j, (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))≤
      (if n=5 then (3/2:ℝ) else if n=6 then 5/2 else 21/10)) := by
  have h0 : 0≤s := by linarith
  have ho (j k : ℕ) := schurEntry_majorizes n hn s hs j k
  have hco (j k : ℕ) := (ho j k).trans (schurEntry_coarse n hn j k)
  have hsum (j : ℕ) : Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) :=
    Summable.of_nonneg_of_le (fun k => highPairKernel_nonneg n _ s h0 _ _)
      (fun k => hco (j+2) (k+2)) (geometric_tail_sum (j+2) 2).summable
  refine ⟨hsum,fun j => ?_⟩
  by_cases hj : j<40
  · have hpr : (∑ k∈Finset.range 72, (schurEntry n (j+2) (k+2):ℝ)) ≤
        (if n=5 then (36/25:ℝ) else if n=6 then 12/5 else 51/25) := by
      rcases hn with rfl | rfl | rfl
      · simpa using (show ((∑ k∈Finset.range 72, schurEntry 5 (j+2) (k+2):ℚ):ℝ) ≤
            ((36/25:ℚ):ℝ) by exact_mod_cast schur_prefix_five ⟨j,hj⟩)
      · simpa using (show ((∑ k∈Finset.range 72, schurEntry 6 (j+2) (k+2):ℚ):ℝ) ≤
            ((12/5:ℚ):ℝ) by exact_mod_cast schur_prefix_six ⟨j,hj⟩)
      · simpa using (show ((∑ k∈Finset.range 72, schurEntry 7 (j+2) (k+2):ℚ):ℝ) ≤
            ((51/25:ℚ):ℝ) by exact_mod_cast schur_prefix_seven ⟨j,hj⟩)
    have hfirst := (Finset.sum_le_sum (s:=Finset.range 72) (fun k _ => ho (j+2) (k+2))).trans hpr
    have hm := geometric_tail_sum (j+2) 74
    have hterm := (summable_nat_add_iff 72).mpr (hsum j)
    have htail : (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+72+2)) ≤ (1/50:ℝ) := by
      apply (hterm.tsum_le_tsum (fun k => ?_) hm.summable).trans
      · rw [hm.tsum_eq]
        apply (geometric_tail_antitone (show 76≤j+2+74 by omega)).trans
        norm_num
      · simpa only [show ∀ k : ℕ, k+72+2=k+74 from fun _ => by omega] using hco (j+2) (k+74)
    have he := (hsum j).sum_add_tsum_nat_add 72
    rcases hn with rfl | rfl | rfl <;> norm_num at hfirst ⊢ <;> linarith only [he,hfirst,htail]
  · have hm := geometric_tail_sum (j+2) 2
    apply ((hsum j).tsum_le_tsum (fun k => hco (j+2) (k+2)) hm.summable).trans
    rw [hm.tsum_eq]
    apply (geometric_tail_antitone (show 44≤j+2+2 by omega)).trans
    rcases hn with rfl | rfl | rfl <;> norm_num
theorem six_seven_high_pair_rows (n : ℕ) (hn : n=6 ∨ n=7) (s : ℝ) (hs : 299/100≤s) :
    (∀ j, Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))) ∧
    (∀ j, (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))≤
      (if n=6 then (5/2:ℝ) else 21/10)) := by
  have h := five_to_seven_high_pair_rows n (Or.inr hn) s hs
  have hn₅ : n ≠ 5 := by omega
  simpa only [ite_eq_right hn₅] using h
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set
open scoped Topology BigOperators
namespace EHP
private theorem cutoff_three_square_majorant :
    Summable (fun q : ℕ => ((8+2*(q:ℝ))*(100/299:ℝ)^(q+2))^2) ∧
      (∑' q : ℕ, ((8+2*(q:ℝ))*(100/299:ℝ)^(q+2))^2) ≤ (1:ℝ) := by
  let r : ℝ := 100/299
  have hr : ‖r^2‖ < 1 := by norm_num [r]
  have h0 := hasSum_geometric_of_lt_one (sq_nonneg r) (by norm_num [r] : r^2<1)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have hh := (((h0.mul_left (64:ℝ)).add (h1.mul_left 32)).add (h2.mul_left 4)).mul_left (r^4)
  have he (q : ℕ) :
      ((8+2*(q:ℝ))*r^(q+2))^2 =
        r^4*(64*(r^2)^q+32*((q:ℝ)*(r^2)^q)+4*((q:ℝ)^2*(r^2)^q)) := by
    have hp : (r^2)^q = (r^q)^2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 q]
    rw [hp, mul_pow, pow_add]
    ring
  have hs : HasSum (fun q : ℕ => ((8+2*(q:ℝ))*r^(q+2))^2)
      (r^4*(64*(1-r^2)⁻¹+32*(r^2/(1-r^2)^2)+4*(r^2*(1+r^2)/(1-r^2)^3))) := by
    simpa only [he] using hh
  refine ⟨hs.summable, ?_⟩
  change (∑' q : ℕ, ((8+2*(q:ℝ))*r^(q+2))^2) ≤ _
  rw [hs.tsum_eq]
  norm_num [r]
private theorem cutoff_three_linear_square (x s : ℝ) (hx : x≤1/4) (hs : 299/100≤s) :
    Summable (fun q => (curvedLinearWeight x s q)^2) ∧
    (∑' q, (curvedLinearWeight x s q)^2) ≤ 1 := by
  have hs₀ : 0<s := by linarith
  have hr : s⁻¹≤(100/299:ℝ) := by
    rw [←one_div]
    apply (div_le_iff₀ hs₀).mpr
    linarith
  have hw (q : ℕ) : (curvedLinearWeight x s q)^2 ≤ ((8+2*(q:ℝ))*(100/299:ℝ)^(q+2))^2 := by
    apply pow_le_pow_left₀ (curvedLinearWeight_nonneg x s (by linarith) hs₀.le q)
    have hker := (curvedRayKernelBound_antitone ((q:ℝ)+2) ((q:ℝ)+2-1/4)
      ((q:ℝ)+2-x) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by linarith)).trans
      (quartic_linear_kernel_bound q)
    have hpow : s^(-((q:ℝ)+2))≤(100/299:ℝ)^(q+2) := by
      rw [show -((q:ℝ)+2) = -((q+2:ℕ):ℝ) by push_cast; ring,
        Real.rpow_neg hs₀.le,Real.rpow_natCast,←inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hs₀.le) hr _
    exact mul_le_mul hker hpow (Real.rpow_nonneg hs₀.le _) (by positivity)
  obtain ⟨hsum,hub⟩ := cutoff_three_square_majorant
  have hi := Summable.of_nonneg_of_le (fun q => sq_nonneg (curvedLinearWeight x s q)) hw hsum
  exact ⟨hi,(hi.tsum_le_tsum hw hsum).trans hub⟩
theorem moved_cutoff_three_radius (τ : ℝ) (ht : 0<τ) (ht₁ : τ≤1/100) :
    299/100≤curvedRayStart τ 3 ∧ curvedRayStart τ 3≤3 := by
  have hs := pow_le_pow_left₀ ht.le ht₁ 2
  have hden : Real.sqrt (1+(τ*3)^2)≤300/299 := by
    nlinarith only [hs,Real.sq_sqrt (show 0≤1+(τ*3)^2 by positivity),Real.sqrt_nonneg (1+(τ*3)^2)]
  exact ⟨(le_div_iff₀ (by positivity : 0<Real.sqrt (1+(τ*3)^2))).mpr (by linarith only [hden]),
    (curvedRayStart_bounds τ 3 ht (by norm_num) (by linarith)).2.1⟩
theorem moved_small_degree_curved_tail (n : ℕ) (K H₀ : ℝ)
    (hnK : (n=5 ∧ K=9/50) ∨ (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (hH : 0≤H₀) (hE : mobiusUniversalBound n/(2*Real.pi)-1≤H₀^2) :
    curvedTailRelativeChange p τ 3 ≤
      2*((1/(2*n):ℝ)*((n:ℝ)-1)*τ+K*(3/5))*realBetaIntegral ((n:ℝ)⁻¹/2) (1/2)*τ^(1-(n:ℝ)⁻¹) +
      2*τ*(curvedRayStart τ 3)^(1+(n:ℝ)⁻¹)*((if n=5 then (3/2:ℝ) else if n=6 then 5/2 else 21/10)*H₀^2+2*H₀) := by
  have h567 : n=5 ∨ n=6 ∨ n=7 :=
    hnK.imp And.left (fun h => h.imp And.left And.left)
  have hn : 2≤p.natDegree := by omega
  let _ : NeZero p.natDegree := ⟨by omega⟩
  have hu (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖≤1 := by
    obtain ⟨r,hr,he⟩ := hcv ζ hζ
    rw [he]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  obtain ⟨g,hg0,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega) hu
  have hg (t : ℂ) (ht : t∈ball (0:ℂ) 1) := (hgp t ht).1
  obtain ⟨H,c0,c1,cA,cG⟩ := exists_exterior_jacobian_square_root p (by omega) g hg0 hga hg
  have cH (t : ℂ) (ht : t∈ball (0:ℂ) 1) := (cG t ht).1
  have hs := (moved_cutoff_three_radius τ hτ ht).1
  have hrow := five_to_seven_high_pair_rows n h567 (curvedRayStart τ 3) hs
  have hx : (n:ℝ)⁻¹≤1/4 := by rcases h567 with rfl | rfl | rfl <;> norm_num
  have hlinear := cutoff_three_linear_square _ _ hx hs
  let T := if n=5 then (3/2:ℝ) else if n=6 then 5/2 else 21/10
  have hT : 0≤T := by rcases h567 with rfl | rfl | rfl <;> norm_num [T]
  have hmain := exterior_curved_tail_bound p hp hn hu g H hg0 hga hg c0 c1 cA cH τ 3 T H₀ 1 hτ
    (by norm_num) (by linarith only [hs]) (by linarith only [ht]) hT hH (by norm_num)
    (by rwa [hd]) (by simpa only [hd] using hrow.1) (by simpa only [hd,T] using hrow.2)
    (by simpa only [hd] using hlinear.1) (by simpa only [hd,one_pow] using hlinear.2)
  rw [hd] at hmain
  have hi := moved_interval_first_moment_im_le n K hnK p hp hd hc τ hτ.le ht hcv
    g H hg0 hga hg c0 cA cH
  have hx₀ : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hb := (realBetaIntegral_pos ((n:ℝ)⁻¹/2) (1/2) (by positivity) (by norm_num)).le
  simp only [T,mul_one] at hmain
  exact hmain.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤2)) hb)
    (Real.rpow_nonneg hτ.le _)) le_rfl)
theorem moved_six_seven_curved_tail (n : ℕ) (K H₀ : ℝ)
    (hnK : (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (hH : 0≤H₀) (hE : mobiusUniversalBound n/(2*Real.pi)-1≤H₀^2) :
    curvedTailRelativeChange p τ 3 ≤
      2*((1/(2*n):ℝ)*((n:ℝ)-1)*τ+K*(3/5))*realBetaIntegral ((n:ℝ)⁻¹/2) (1/2)*τ^(1-(n:ℝ)⁻¹) +
      2*τ*(curvedRayStart τ 3)^(1+(n:ℝ)⁻¹)*((if n=6 then (5/2:ℝ) else 21/10)*H₀^2+2*H₀) := by
  have h := moved_small_degree_curved_tail n K H₀ (Or.inr hnK) p hp hd hc τ hτ ht hcv hH hE
  have h5 : n ≠ 5 := by rcases hnK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  simpa only [ite_eq_right h5] using h
end EHP
end
end
