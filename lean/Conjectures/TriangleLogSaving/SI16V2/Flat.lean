import Conjectures.TriangleLogSaving.SI16V2.Local

namespace Sixteen
open MeasureTheory Real
noncomputable section

def Mean (w B : ℝ → ℝ) (u H η : ℝ) :=
  (∫ y in J u H, W w u H y * √(speed B y)) ≤ (1+η)*(∫ y in J u H, W w u H y)

variable {D : ℕ → ℝ} {w B : ℝ → ℝ} {X u H d r t m q v η : ℝ} {K : ℕ} {a : ℕ → ℂ}

lemma Window.surplus (hw : Window w) (h : Slice D X u H B) (hmean : Mean w B u H η)
    (ht : 0 < t) (ht' : t ≤ 1/10) (hl : ∀ y ∈ J u H, 1-t ≤ speed B y)
    (hr : 0 < r) (hr' : r ≤ 1/10) (hq : 0 < q)
    (hg : ∀ z ∈ J v (q*H), m ≤ W w u H z ∧ 1+r/2 ≤ speed B z) :
    q*(m*(r/8)) ≤ (η+t)*mass w := by
  let f := fun y => W w u H y * √(speed B y)
  let g := fun y => f y - (1-t)*W w u H y
  have hH := h.hp
  have hf : Integrable f := ((hw.cont _ _).mul h.scont.sqrt).integrable_of_hasCompactSupport
    (hw.compact _ hH).mul_right
  have hi : Integrable g := hf.sub ((hw.int _ hH).const_mul _)
  have hn (y) : 0 ≤ g y := by
    by_cases hy : y ∈ J u H
    · have hs : 1-t ≤ √(speed B y) :=
        le_sqrt_of_sq_le (by nlinarith [hl y hy])
      unfold g f
      linarith only [mul_le_mul_of_nonneg_left hs (hw.nn u H y)]
    · simp [g,f,hw.zero hH hy]
  have hh (y) (hy : y ∈ J v (q*H)) : m*(r/8) ≤ g y := by
    obtain ⟨hm',hs⟩ := hg y hy
    have hs' : 1+r/8 ≤ √(speed B y) := le_sqrt_of_sq_le (by nlinarith)
    have he : r/8 ≤ √(speed B y)-(1-t) := by linarith
    apply (mul_le_mul hm' he (by positivity) (hw.nn u H y)).trans_eq
    unfold g f
    ring
  have hsum := (setIntegral_mono_on
    (integrableOn_const (by simp [J] : volume (J v (q*H)) ≠ ⊤)) hi.integrableOn
    measurableSet_Icc hh).trans (setIntegral_le_integral hi (Filter.Eventually.of_forall hn))
  rw [setIntegral_const, J, Real.volume_real_Icc, add_sub_cancel_left,
    max_eq_left (mul_pos hq hH).le,smul_eq_mul] at hsum
  unfold Mean at hmean
  rw [hw.restrict u hH,hw.mass_restrict u hH] at hmean
  have heq : (∫ y, g y) = (∫ y, f y) - (1-t)*(H*mass w) := by
    unfold g
    rw [integral_sub hf ((hw.int _ hH).const_mul _),integral_const_mul]
    rw [← scaled w u hH]
    rfl
  change (∫ y, f y) ≤ (1+η)*(H*mass w) at hmean
  apply le_of_mul_le_mul_left _ hH
  linarith only [hsum,hmean,heq]

/-- The lower bound and the mean condition bound the entire speed profile. -/
lemma Window.flat (hw : Window w) (hD : ∀ i, 0 < D i) (hd : 0 < d)
    (hr : 0 < r) (hr' : r ≤ 1/10) :
    ∃ b X₀ : ℝ, 0 < b ∧ 10 ≤ X₀ ∧
      ∀ ⦃X u H B⦄ ⦃K : ℕ⦄, X₀ ≤ X → (K:ℝ) = 4*X → d*X ≤ H → Slice D X u H B →
      ∀ ⦃η⦄, η ≤ b → Mean w B u H η →
      ∀ ⦃a⦄, UnitCM a → energy (W w u H) (defect B K a) ≤ b*X →
      ∀ y ∈ J u H, |speed B y-1| ≤ r := by
  obtain ⟨q,m,hq,hm,hloc⟩ := hw.localize hD (half_pos hr)
  have hw' := hw.mp
  let t := min r (q*m*r/(32*mass w))
  have ht : 0 < t := by unfold t; positivity
  have htr : t ≤ r := min_le_left _ _
  have hd' : t*(32*mass w) ≤ q*m*r :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨b,X₀,hb,h₀,hlo⟩ := hw.lower hD hd ht (htr.trans hr')
  refine ⟨min b t,X₀,by positivity,h₀,?_⟩
  intro X u H B K hx hk hlen h η hη hmean a ha he
  have hl := hlo hx hk hlen h ha
    (he.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h.xp.le))
  intro y hy
  rw [abs_le]
  refine ⟨by linarith [hl _ hy],?_⟩
  by_contra! hhigh
  obtain ⟨v,_,_,hg⟩ := hloc h y hy
  have hi (z) (hz : z ∈ J v (q*H)) : m ≤ W w u H z ∧ 1+r/2 ≤ speed B z :=
    ⟨(hg z hz).1,by linarith [(abs_le.mp (hg z hz).2).1]⟩
  have hbound := hw.surplus h hmean ht (htr.trans hr') hl hr hr' hq hi
  have he' := hη.trans (min_le_right _ _)
  linarith only [hbound,hd',mul_le_mul_of_nonneg_right he' hw'.le,mul_pos (mul_pos hq hm) hr]

lemma Window.saturate (hw : Window w) (hD : ∀ i, 0 < D i) (hd : 0 < d)
    (hr : 0 < r) :
    ∃ b X₀ : ℝ, 0 < b ∧ 10 ≤ X₀ ∧
      ∀ ⦃X u H B⦄ ⦃K : ℕ⦄, X₀ ≤ X → (K:ℝ) = 4*X → d*X ≤ H → Slice D X u H B →
      ∀ ⦃η⦄, η ≤ b → Mean w B u H η →
      ∀ ⦃a⦄, UnitCM a → energy (W w u H) (defect B K a) ≤ b*X →
      (∀ y ∈ J u H, |speed B y-1| ≤ r) ∧ totalLoss w u H B K a ≤ r*X := by
  have hm := hw.mp
  let t := min (1/10) (min r (r/(96*mass w)))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/10 := min_le_left _ _
  have htr : t ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have ht'' : t*(96*mass w) ≤ r := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b,X₁,hb,h₁,hf⟩ := hw.flat hD hd ht ht'
  obtain ⟨X₂,_,htest⟩ := hw.test hD hd ht
  refine ⟨min b (t^2*d*mass w),max X₁ X₂,by positivity,h₁.trans (le_max_left _ _),?_⟩
  intro X u H B K hx hk hlen h η hη hmean a ha he
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  have hs := hf hx₁ hk hlen h (hη.trans (min_le_left _ _)) hmean ha
    (he.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h.xp.le))
  refine ⟨fun y hy => (hs y hy).trans htr,?_⟩
  have hsv (y) (hy : y ∈ J u H) : 1-t ≤ speed B y ∧ speed B y ≤ 1+t := by
    have h' := abs_le.mp (hs y hy)
    constructor <;> linarith
  have hx' := h.xp
  have hh : energy (W w u H) (defect B K a) ≤ t^2*(H*mass w) := by
    apply (he.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx'.le)).trans
    linarith only [mul_le_mul_of_nonneg_right hlen (show 0 ≤ t^2*mass w by positivity)]
  have hl : 1/2 ≤ 1-t := by linarith
  have hbound := htest hx₂ hk hlen h hl hsv ha hh
  have huv := mul_le_mul_of_nonneg_right (small_ratio hl ht) (mul_pos h.hp hm).le
  linarith only [hbound,huv,mul_le_mul_of_nonneg_right ht'' hx'.le,
    mul_le_mul_of_nonneg_right h.length.2 (mul_pos ht hm).le]

end
end Sixteen
