import Conjectures.Erdos.P114.M0445
import Conjectures.Erdos.P114.M0104
import Mathlib.Data.Nat.Choose.Cast
import Conjectures.Erdos.P114.M2753
import Conjectures.Erdos.P114.M0462
section
noncomputable section
open Polynomial Complex Finset
namespace EHP
theorem centered_slice_derivative_top (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree=m+1) (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := normalizedSliceDerivative p u h
    let E := u^(m+1)
    let G := rotatedFirstDerivative p u
    q.coeff m=E.im ∧ q.coeff (m-1)=(m:ℝ)*h*E.re ∧
      q.coeff (m-2)=(G.coeff (m-2)).im-((m:ℝ)*((m:ℝ)-1)/2)*h^2*E.im := by
  dsimp only
  let G := rotatedFirstDerivative p u
  have hm0 : 1≤m := by omega
  have hcₘ : p.coeff m=0 := by simpa only [IsCentered,hd,Nat.add_one_sub_one] using hc
  have hmₙ : p.coeff (m+1)=1 := hd ▸ hp.coeff_natDegree
  have htop : G.coeff m=u^(m+1) := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff,hd,hmₙ,div_self (by exact_mod_cast Nat.succ_ne_zero m)]
    simp
  have hzero : G.coeff (m-1)=0 := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff, Nat.sub_add_cancel hm0, hcₘ]
    ring
  have top := normalizedSliceDerivative_coeff_sum p u h m 0 (by omega)
  have sub := normalizedSliceDerivative_coeff_sum p u h (m-1) 1 (by omega)
  have third := normalizedSliceDerivative_coeff_sum p u h (m-2) 2 (by omega)
  change (normalizedSliceDerivative p u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at top sub third
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_self,Nat.cast_one,
    one_mul,pow_zero,mul_one,htop] at top
  have e₁ : 1+(m-1)=m := by omega
  have e₂ : 1+(m-2)=m-1 := by omega
  have e₃ : 2+(m-2)=m := by omega
  have ch₁ : m.choose (m-1)=m := by rw [Nat.choose_symm hm0]; simp
  have ch₂ : (m.choose (m-2):ℂ)=(m:ℂ)*((m:ℂ)-1)/2 := by
    rw [Nat.choose_symm hm,Nat.cast_choose_two]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.choose_self,
    Nat.cast_one,one_mul,mul_one,e₁,e₂,e₃,ch₁,ch₂,htop,hzero,mul_zero,zero_mul, add_zero,zero_add] at sub third
  refine ⟨top, ?_, ?_⟩
  · rw [sub]
    simp [Complex.mul_im,Complex.mul_re]
    ring
  · rw [third]
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow]
    simp [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im,Complex.div_ofNat_re]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, G]
    ring
theorem centered_slice_derivative_moment (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree=m+1) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ) :
    let q := normalizedSliceDerivative p u h
    let a := (u^(m+1)).im
    (q.coeff (m-1))^2-2*q.coeff (m-2)*a =
      (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*((rotatedFirstDerivative p u).coeff (m-2)).im := by
  obtain ⟨_,hb,hd'⟩ := centered_slice_derivative_top p hp m hm hd hc u h
  dsimp only at hb hd' ⊢
  have he := Complex.sq_norm_sub_sq_im (u^(m+1))
  rw [norm_pow,hu,one_pow,one_pow] at he
  rw [hb,hd',mul_pow,mul_pow,← he]
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Finset
namespace EHP
def firstDerivativeMomentTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (caps : ℕ → K) (H X S : K) : Prop :=
  let B := derivativeSliceCaps m caps
  let D := S/((m+1:ℕ):K)-sliceHeightTail m 0 B H
  let W := B 1+sliceHeightTail m 1 B H
  let Z := 2*(B 2+sliceHeightTail m 2 B H)
  let U := (m:K)*H^2*((m:K)-X^2)/X+2*B (m-2)
  0<X ∧ 0<D ∧ ((W^2/D+Z)^m < (m:K)^m*X^2*D^(m-2) ∨
    U^m < (m:K)^m*X^(m-2)*D^2 ∨ (U/X)*(W^2+D*Z)<(m:K)^2*D^2)
private theorem moment_envelope {m a b h H X M : ℝ} (hm : 1≤m) (ha : |a|≤1)
    (hh : |h|≤H) (hX : 0<X) (hXa : X≤ |a|) (hb : |b|≤M) :
    m*h^2*(m-a^2)-2*a*b ≤ |a| * (m*H^2*(m-X^2)/X+2*M) := by
  have hm₀ : 0≤m := zero_le_one.trans hm
  have ha₂ : a^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hx₂ : X^2≤a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hX.le hXa 2
  have hh₂ : h^2≤H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hquadratic := mul_le_mul (mul_le_mul_of_nonneg_left hh₂ hm₀) (sub_le_sub_left hx₂ m)
    (sub_nonneg.mpr (ha₂.trans hm)) (mul_nonneg hm₀ (sq_nonneg H))
  have hlin : -(a*b) ≤ |a| * M :=
    (neg_le_abs _).trans ((abs_mul a b).le.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
  let G := m*H^2*(m-X^2)
  have hG : 0≤G := mul_nonneg (mul_nonneg hm₀ (sq_nonneg _)) (sub_nonneg.mpr ((hx₂.trans ha₂).trans hm))
  have hs := mul_le_mul_of_nonneg_right hXa (div_nonneg hG hX.le)
  have hcancel : X*(G/X)=G := by field_simp
  rw [hcancel] at hs
  dsimp only [G] at hs
  linarith only [hquadratic,hlin,hs]
theorem nonsplit_of_firstDerivativeMomentTest (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 3≤m)
    (hd : p.natDegree=m+1) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (h H X S : ℝ) (hh : |h|≤H) (caps : ℕ → ℝ)
    (hcap : ∀ j, 2≤j → j≤m+1 → ‖p.coeff j‖≤caps j)
    (hX : X≤ |(u^(m+1)).im|) (hS : S≤ |(p.coeff 1*u).im|)
    (test : firstDerivativeMomentTest m caps H X S) : ¬(normalizedSliceDerivative p u h).Splits := by
  let B := derivativeSliceCaps m caps
  let D := S/((m+1:ℕ):ℝ)-sliceHeightTail m 0 B H
  let W := B 1+sliceHeightTail m 1 B H
  let Z := 2*(B 2+sliceHeightTail m 2 B H)
  let U := (m:ℝ)*H^2*((m:ℝ)-X^2)/X+2*B (m-2)
  let q := normalizedSliceDerivative p u h
  let a := (u^(m+1)).im
  let b := ((rotatedFirstDerivative p u).coeff (m-2)).im
  obtain ⟨hx,hd₀,checks⟩ := test
  change 0<D at hd₀
  change (W^2/D+Z)^m < (m:ℝ)^m*X^2*D^(m-2) ∨
    U^m < (m:ℝ)^m*X^(m-2)*D^2 ∨ (U/X)*(W^2+D*Z)<(m:ℝ)^2*D^2 at checks
  obtain ⟨hdeg,hl,hD,hW,hZ,hG⟩ :=
    derivative_slice_coefficient_bounds p hp m (by omega) hd u hu h H X S hh caps hcap hX hS hx
  change q.natDegree=m at hdeg
  change X≤ |q.leadingCoeff| at hl
  have hlead : q.leadingCoeff=a := by
    rw [leadingCoeff,hdeg]
    exact (centered_slice_derivative_top p hp m (by omega) hd hc u h).1
  have hapos : 0 < |a| := hx.trans_le hX
  have ha : a≠0 := abs_pos.mp hapos
  have ha₁ : |a|≤1 := (abs_im_le_norm _).trans (by rw [norm_pow,hu,one_pow])
  have hbm : |b|≤B (m-2) := (abs_im_le_norm _).trans (hG _ (by omega) (by omega))
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
  have hraw := centered_slice_derivative_moment p hp m (by omega) hd hc u hu h
  have htop : q.coeff (m-1)^2-2*q.coeff (m-2)*a ≤ |a| * U :=
    hraw.le.trans (moment_envelope hm₁ ha₁ hh hx hX hbm)
  let V := (q.coeff (m-1)/a)^2-2*q.coeff (m-2)/a
  have he : |a|^2*V=q.coeff (m-1)^2-2*q.coeff (m-2)*a := by
    rw [sq_abs]
    dsimp only [V]
    field_simp [ha]
  have hV : |a| * V ≤ U := by
    apply (mul_le_mul_iff_of_pos_left hapos).mp
    calc
      |a| * (|a| * V)=|a|^2*V := by ring
      _ ≤ _ := he.le.trans htop
  have hU : 0≤U := by
    have hXX : X^2≤1 := by simpa using pow_le_pow_left₀ hx.le (hX.trans ha₁) 2
    have hdif : 0≤(m:ℝ)-X^2 := sub_nonneg.mpr (hXX.trans hm₁)
    have hM : 0≤B (m-2) := (abs_nonneg _).trans hbm
    dsimp only [U]
    positivity
  rcases checks with hr|hf|hmix
  · apply not_splits_of_reciprocal_product_test q (by omega) hx.le hl hd₀ hD hW hZ
    simpa only [hdeg] using hr
  · apply not_splits_of_forward_product_test q (by omega) hx hl hd₀ hD
    · simpa only [hdeg,hlead] using hV
    · simpa only [hdeg] using hf
  · have hV' : V≤U/X :=
      ((le_div_iff₀ hapos).mpr (by linarith only [hV])).trans (div_le_div_of_nonneg_left hU hx hX)
    apply not_splits_of_reciprocal_moment_test q (by omega) D W Z (U/X)
      hd₀ hD hW hZ (div_nonneg hU hx.le)
    · simpa only [hdeg,hlead] using hV'
    · simpa only [hdeg] using hmix
theorem firstDerivativeMomentTest_cast (m : ℕ) (caps : ℕ → ℚ) (H X S : ℚ)
    (ht : firstDerivativeMomentTest m caps H X S) :
    firstDerivativeMomentTest m (fun j => (caps j:ℝ)) (H:ℝ) (X:ℝ) (S:ℝ) := by
  have hc : (fun j => ((derivativeSliceCaps m caps j : ℚ) : ℝ)) =
      derivativeSliceCaps m (fun j => (caps j:ℝ)) := by
    funext j
    simp [derivativeSliceCaps]
  have hf (B : ℕ → ℚ) (j : ℕ) :
      ((sliceHeightTail m j B H:ℚ):ℝ) = sliceHeightTail m j (fun k => (B k:ℝ)) (H:ℝ) := by
    simp [sliceHeightTail,Rat.cast_sum]
  unfold firstDerivativeMomentTest at ht ⊢
  dsimp only at ht ⊢
  rw [←hc]
  simp only [←hf]
  obtain ⟨hx,hd,hr|hfwd|hmix⟩ := ht
  · refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, Or.inl ?_⟩
    have h := (Rat.cast_lt (K:=ℝ)).mpr hr
    push_cast at h ⊢
    exact h
  · refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, Or.inr (Or.inl ?_)⟩
    have h := (Rat.cast_lt (K:=ℝ)).mpr hfwd
    push_cast at h ⊢
    exact h
  · refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, Or.inr (Or.inr ?_)⟩
    have h := (Rat.cast_lt (K:=ℝ)).mpr hmix
    push_cast at h ⊢
    exact h
end EHP
end
end
