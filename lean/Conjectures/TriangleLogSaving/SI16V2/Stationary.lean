import Conjectures.TriangleLogSaving.SI16V2.Alignment
import Conjectures.TriangleLogSaving.SI16V2.Morse
import Conjectures.TriangleLogSaving.SI16V2.NonStationary
import Conjectures.TriangleLogSaving.SI16V2.Magnitude

/- The leading mass in the reflected first coefficient is at most U/√L
times the mass of the test window, locally for L ≤ s ≤ U. The loss
charges the squared distance to the stationary phase on every sample. -/

namespace Sixteen
open Real Finset SixteenSP
open scoped ComplexConjugate
noncomputable section

variable {D : ℕ → ℝ} {w B : ℝ → ℝ} {X u H d L U : ℝ} {K : ℕ} {a : ℕ → ℂ}

def inSpan (u H : ℝ) (B : ℝ → ℝ) (k : ℕ) : Prop :=
  Y B u ≤ k ∧ (k:ℝ) ≤ Y B (u+H)
instance (u H : ℝ) (B : ℝ → ℝ) (k : ℕ) : Decidable (inSpan u H B k) := by
  unfold inSpan
  infer_instance

lemma stat_error {C N : ℝ} (hc : 0 < C) (hn : 0 < N) (hd : 0 < d)
    (hx : 1 ≤ X) (hl : d*X ≤ H) (hu : H ≤ 16*X) :
    C*(X/H^2 + 1/X) ≤ (C*(1/d^2+1)+16*N)/X ∧
    N*H*X^(-((2:ℝ)+1)) ≤ (C*(1/d^2+1)+16*N)/X := by
  have hp : 0 < X := by linarith
  constructor
  · have he : X/(d*X)^2 + 1/X = (1/d^2+1)/X := by field_simp
    have hh : X/H^2 + 1/X ≤ (1/d^2+1)/X := by
      rw [← he]
      exact add_le_add_left (div_le_div_of_nonneg_left hp.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hl 2)) _
    apply (mul_le_mul_of_nonneg_left hh hc.le).trans
    rw [← mul_div_assoc]
    gcongr
    linarith
  · rw [Real.rpow_neg hp.le,show (2:ℝ)+1 = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,← div_eq_mul_inv]
    refine le_trans (b := 16*N/X) ?_ (by gcongr; exact le_add_of_nonneg_left (by positivity))
    have h : H ≤ 16*X^2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ N*X by positivity)]

lemma Window.point_bound (hw : Window w) (hD : ∀ i, 0 < D i) (hd : 0 < d) :
    ∃ C X₀ : ℝ, 0 < C ∧ 10 ≤ X₀ ∧
      ∀ ⦃X u H B⦄, X₀ ≤ X → d*X ≤ H → Slice D X u H B →
      ∀ ⦃L⦄, 1/2 ≤ L → (∀ y ∈ J u H, L ≤ speed B y) →
      ∀ ⦃a⦄, UnitCM a → ∀ k : ℕ, 1 ≤ k →
      proj (W w u H) B a k +
        (if inSpan u H B k then wt w u H B k * loss u H B a k else 0) ≤
        (if inSpan u H B k then 2*π*wt w u H B k/√L else 0) + C/X := by
  obtain ⟨C,hc,hstat⟩ := stationary_phase_inW w D hw.smooth hw.out hD
  obtain ⟨N,hn,hns⟩ := nonstationary_integral_bound 2 (by norm_num) w D hw.smooth hw.out hD
    (1/4) (by norm_num) (by norm_num)
  obtain ⟨X₀,h₀,hlarge⟩ := large hd hc
  refine ⟨C*(1/d^2+1)+16*N,X₀,by positivity,h₀,?_⟩
  intro X u H B hx hl h L hL hs a ha k hk
  have hx' : 2 ≤ X := by linarith
  have h₁ : X/2 ≤ Y B u := by linarith [h.lo]
  obtain ⟨_,hh,hsmall,_⟩ := hlarge X H hx hl
  obtain ⟨he,he'⟩ := stat_error hc hn hd (by linarith : 1 ≤ X) hl h.length.2
  by_cases hq : inSpan u H B k
  · rw [ite_eq_left hq,ite_eq_left hq]
    apply h.align hw ha hk hq hL hs
    obtain ⟨hy,hy'⟩ := h.inverse (show (k:ℝ) ∈ spanY u H B from hq)
    have hst := hstat X u H B k _ hx' h.hp hsmall h.smooth h.bounds h.jets h₁ h.hi hy hy' hq.1 hq.2
    refine hst.trans ?_
    have hk' : X ≤ (k:ℝ) := h.lo.trans hq.1
    rw [mul_right_comm C]
    exact mul_le_mul he (sqrt_le_sqrt hk') (sqrt_nonneg _) (by have := h.xp; positivity)
  · rw [ite_eq_right hq,ite_eq_right hq,zero_add,add_zero]
    have h' : (k:ℝ) < Y B u ∨ Y B (u+H) < k := by
      unfold inSpan at hq
      exact or_iff_not_imp_left.mpr fun hn' => lt_of_not_ge fun hm => hq ⟨le_of_not_gt hn',hm⟩
    exact (outside _ _ ha hk).trans ((hns X u H B k hx' hh h.smooth h.bounds h.jets
      h₁ h.hi hk h').trans he')

lemma Window.sum_bound (hw : Window w) (hD : ∀ i, 0 < D i) (hd : 0 < d) :
    ∃ C X₀ : ℝ, 0 < C ∧ 10 ≤ X₀ ∧
      ∀ ⦃X u H B⦄ ⦃K : ℕ⦄, X₀ ≤ X → (K:ℝ) = 4*X → d*X ≤ H → Slice D X u H B →
      ∀ ⦃L U⦄, 1/2 ≤ L → (∀ y ∈ J u H, L ≤ speed B y ∧ speed B y ≤ U) →
      ∀ ⦃a⦄, UnitCM a →
      (∑ k ∈ Icc 1 K, proj (W w u H) B a k) + totalLoss w u H B K a ≤
        U/√L*(H*mass w) + C := by
  obtain ⟨C,X₀,hc,h₀,hpt⟩ := hw.point_bound hD hd
  obtain ⟨M,hM,hL⟩ := hw.lip
  refine ⟨2*(512*M/d)+4*C,X₀,by positivity,h₀,?_⟩
  intro X u H B K hx hk hl h L U hlow hs a ha
  have hp : 0 < L := by linarith
  have hu := hlow.trans ((hs u h.left).1.trans (hs u h.left).2)
  have hb := sum_le_sum (s := Icc 1 K)
    (fun k h' => hpt hx hl h hlow (fun _ hy => (hs _ hy).1) ha k (mem_Icc.mp h').1)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,
      Nat.card_Icc,Nat.add_sub_cancel] at hb
  apply hb.trans
  change (∑ k ∈ band u H B K, 2*π*wt w u H B k/√L) + K*(C/X) ≤ _
  rw [← Finset.sum_div,hk,show 4*X*(C/X) = 4*C by have := h.xp; field_simp]
  have hq := hw.quadrature h hk hd hl hu (fun y hy => (hs y hy).2) hM hL
  have hsqrt : 1/2 ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
  have he : (512*M/d)/√L ≤ 2*(512*M/d) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 512*M/d by positivity)]
  have ht := div_le_div_of_nonneg_right hq (sqrt_nonneg L)
  rw [add_div,← div_mul_eq_mul_div] at ht
  linarith only [ht,he]

/-- For an arbitrarily small tolerance, the same first-frequency inequality
holds on all test windows of length at least dX. -/
lemma Window.test (hw : Window w) (hD : ∀ i, 0 < D i) (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) :
    ∃ X₀ : ℝ, 10 ≤ X₀ ∧
      ∀ ⦃X u H B⦄ ⦃K : ℕ⦄, X₀ ≤ X → (K:ℝ) = 4*X → d*X ≤ H → Slice D X u H B →
      ∀ ⦃L U⦄, 1/2 ≤ L → (∀ y ∈ J u H, L ≤ speed B y ∧ speed B y ≤ U) →
      ∀ ⦃a⦄, UnitCM a →
      energy (W w u H) (defect B K a) ≤ r^2*(H*mass w) →
      (H*mass w) + totalLoss w u H B K a ≤ (U/√L+2*r)*(H*mass w) := by
  obtain ⟨C,X₀,_,h₀,hb⟩ := hw.sum_bound hD hd
  have hm := hw.mp
  refine ⟨max X₀ ((C+16*cost w/d)/(r*d*mass w)), h₀.trans (le_max_left _ _),?_⟩
  intro X u H B K hx hk hl h L U hlow hs a ha he
  obtain ⟨hx,hx'⟩ := max_le_iff.mp hx
  have hh := hb hx hk hl h hlow hs ha
  have hp := hw.project ha (h.smooth 0).continuous u h.hp hk h.xp hd hl hr he
  rw [div_le_iff₀ (by positivity)] at hx'
  linarith only [hp,hh,hx',mul_le_mul_of_nonneg_right hl (mul_pos hr hm).le]

end
end Sixteen
