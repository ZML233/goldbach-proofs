import Conjectures.Erdos.P114.M0677
import Conjectures.Erdos.P114.M0016
noncomputable section
open Finset Complex Polynomial Metric
namespace EHP.Certificates.CollinearMomentRow
private theorem entry_nonneg (w : CollinearMomentRow) (a : Array ℕ) (j : ℕ) :
    0≤w.entry a j := by unfold entry; positivity
private theorem cap_nonneg (w : CollinearMomentRow) (ht : 0≤w.threshold)
    (n : ℕ) (large : Bool) (j : ℕ) : 0≤w.cap n large j := by
  unfold cap
  split_ifs
  · positivity
  · exact ht
  all_goals exact w.entry_nonneg _ _
private theorem derivative_nonneg (w : CollinearMomentRow) (ht : 0≤w.threshold)
    (n : ℕ) (large : Bool) (j : ℕ) : 0≤(w.derivativeCap n large j : ℝ) := by
  apply Rat.cast_nonneg.mpr
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (w.cap_nonneg ht n large _)
private theorem real_newton (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ)
    (h : w.newtonMajorizes n large N) (k : ℕ) (hk : 0<k) (hkN : k≤N) :
    (k:ℝ)*(w.derivativeCap n large k:ℝ)+
    (∑ j∈range (k-1), (w.derivativeCap n large (j+1):ℝ)*(w.moment large (k-(j+1)):ℝ))
      ≤ (w.moment large k:ℝ) := by
  have hh := h ⟨k-1,by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at hh
  exact_mod_cast hh
private theorem polynomial_bounds (w : CollinearMomentRow) (F : ℂ[X]) (n : ℕ) (hn : 0<n)
    (hd : F.natDegree=n) (large : Bool)
    (hc : ∀ j, 1≤j → j<n → ‖F.coeff j‖≤(w.cap n large j:ℝ)) :
    (∀ j, 0<j → j≤n-1 →
      ‖(monicIteratedDerivative F 1).coeff (n-1-j)‖≤(w.derivativeCap n large j:ℝ)) ∧
    (∀ j∈Ico 1 n, ‖reducedCriticalCoeff F n j‖≤(w.amplitude n large j:ℝ)) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  constructor
  · intro j hj hj'
    rw [first_monic_derivative_coeff_norm F n _ hd,
      show n-1-j+1=n-j by omega]
    unfold derivativeCap
    push_cast
    exact mul_le_mul_of_nonneg_left (hc _ (by omega) (by omega))
      (div_nonneg (Nat.cast_nonneg _) hnr.le)
  · intro j hj
    obtain ⟨hj0,hj1⟩ := mem_Ico.mp hj
    rw [reducedCriticalCoeff_norm F n j hn hj1.le]
    unfold amplitude
    push_cast
    exact mul_le_mul_of_nonneg_left (hc j hj0 hj1)
      (sub_nonneg.mpr ((div_le_one hnr).mpr (by exact_mod_cast hj1.le)))
def smallVarianceBound (w : CollinearMomentRow) (n : ℕ) : ℚ :=
  (∑ j∈Ico 1 n, ∑ k∈Ico 1 n,
    w.amplitude n false j * w.amplitude n false k * w.moment false (j+k)) +
  (∑ j∈Ico 1 n, w.amplitude n false j * w.moment false j)^2 / ((n:ℚ)-1)
theorem threshold_lt_linear (w : CollinearMomentRow) (n : ℕ) (hn : 2≤n)
    (ht : 0≤w.threshold) (hsmall : w.newtonMajorizes n false (2*n))
    (hvar : w.smallVarianceBound n < 2)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n)
    (hdiam : diam (criticalValues F)=2) (v₀ u : ℂ) (hu : u≠0)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀+u*(t:ℂ)))
    (hcoef : ∀ j, 2≤j → j<n → ‖F.coeff j‖≤(w.entry w.coefficients j:ℝ)) :
    (w.threshold:ℝ) < ‖F.coeff 1‖ := by
  by_contra! h₁
  have hcaps (j) (hj₀ : 1≤j) (hj : j<n) : ‖F.coeff j‖≤(w.cap n false j:ℝ) := by
    by_cases he : j=1
    · simpa [he,cap] using h₁
    · simpa [cap,he] using hcoef j (by omega) hj
  obtain ⟨hD,hA⟩ := w.polynomial_bounds F n (by omega) hd false hcaps
  have hv := collinear_critical_variance_test F n hn hF hd hdiam v₀ u hu hcol
    (fun j => (w.derivativeCap n false j:ℝ)) (fun j => (w.moment false j:ℝ))
    (fun j => (w.amplitude n false j:ℝ)) (w.derivative_nonneg ht n false)
    hD (w.real_newton n false (2*n) hsmall) hA
  unfold smallVarianceBound at hvar
  have hlt := (Rat.cast_lt (K:=ℝ)).mpr hvar
  push_cast at hlt
  exact (not_lt_of_ge hv) hlt
theorem excludes (w : CollinearMomentRow) (n : ℕ) (h : w.valid n)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (hdiam : diam (criticalValues F)=2) (v₀ u : ℂ) (hu : u≠0)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀+u*(t:ℂ)))
    (hcoef : ∀ j, 2≤j → j<n → ‖F.coeff j‖≤(w.entry w.coefficients j:ℝ)) : False := by
  obtain ⟨hn,_,ht,hs,hscale,hr,hB,hscaled,hsmall,hlarge,hdom,henergy,hvar,hgram⟩ := h
  by_cases h₁ : ‖F.coeff 1‖≤(w.threshold:ℝ)
  · exact (w.threshold_lt_linear n (by omega) ht.le hsmall hvar F hF hd hdiam v₀ u hu hcol hcoef).not_ge h₁
  · have hs' : 0<(w.scale:ℝ) := Rat.cast_pos.mpr hs
    have hscale' : (n:ℝ)*(w.scale:ℝ)^(n-1)≤(w.threshold:ℝ) := by exact_mod_cast hscale
    obtain ⟨G,hG,hGd,hGc,hG₁,⟨v₁,u₁,hline⟩,hcoeffG⟩ :=
      normalize_large_linear_coefficient F n (by omega) hF hd hc v₀ u hcol w.scale
        hs' (hscale'.trans (le_of_not_ge h₁))
    have hnorm : ‖G.coeff 1‖=(n:ℝ) := by rw [hG₁,Complex.norm_natCast]
    have hcaps (j) (hj₀ : 1≤j) (hj : j<n) : ‖G.coeff j‖≤(w.cap n true j:ℝ) := by
      by_cases he : j=1
      · subst j
        simpa [cap] using hnorm.le
      · have hj₂ : 2≤j := by omega
        have hsc := hscaled ⟨j-2,by omega⟩
        dsimp only at hsc
        rw [Nat.sub_add_cancel hj₂] at hsc
        have hsc' : (w.cap n false j:ℝ)/(w.scale:ℝ)^(n-j)≤(w.cap n true j:ℝ) := by
          exact_mod_cast hsc
        apply (hcoeffG j hj.le).trans
        apply le_trans _ hsc'
        exact div_le_div_of_nonneg_right (by simpa [cap,he] using hcoef j hj₂ hj)
          (pow_nonneg hs'.le _)
    obtain ⟨hD,hA⟩ := w.polynomial_bounds G n (by omega) hGd true hcaps
    have hg := normalized_critical_gram_test G n hn hG hGd hGc hnorm v₁ u₁ hline
      (fun j => (w.derivativeCap n true j:ℝ)) (fun j => (w.moment true j:ℝ))
      (fun j => (w.amplitude n true j:ℝ)) w.radius w.energy (Rat.cast_pos.mpr hr)
      (Rat.cast_nonneg.mpr hB) (w.derivative_nonneg ht.le n true) hD
      (by exact_mod_cast hdom) (by exact_mod_cast henergy) (w.real_newton n true n hlarge)
      (fun j hj => hA j (mem_Ico.mpr ⟨by have := (mem_Ico.mp hj).1; omega,(mem_Ico.mp hj).2⟩))
    have hlt := (Rat.cast_lt (K:=ℝ)).mpr hgram
    push_cast at hlt
    exact (not_lt_of_ge hg) hlt
end EHP.Certificates.CollinearMomentRow
