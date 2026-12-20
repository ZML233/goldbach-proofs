import Conjectures.TriangleLogSaving.SI16V2.Stationary

/- A point of the scan, including an endpoint, has a nearby test interval of
fixed relative length. On it the original window is bounded below, and
the speed differs little from its value at the given point. -/

namespace Sixteen
open MeasureTheory Real
noncomputable section
variable {D : ℕ → ℝ} {w B : ℝ → ℝ} {X u H d r t m q v L : ℝ} {K : ℕ} {a : ℕ → ℂ}

lemma place {y : ℝ} (hH : 0 < H) (hy : y ∈ J u H) (hq : 0 < q) (hq' : q ≤ 1/4) :
    ∃ v : ℝ, u ≤ v ∧ v+q*H ≤ u+H ∧
      ∀ z ∈ J v (q*H), q ≤ (z-u)/H ∧ (z-u)/H ≤ 1-q ∧ |z-y| ≤ 2*q*H := by
  have h₁ : 0 < q*H := mul_pos hq hH
  have h₂ : 4*(q*H) ≤ H := by linarith [mul_le_mul_of_nonneg_right hq' hH.le]
  let v := max (u+q*H) (min y (u+H-2*(q*H)))
  have hv₁ : u+q*H ≤ v := le_max_left _ _
  have hv₂ : v ≤ u+H-2*(q*H) := max_le (by linarith) (min_le_right _ _)
  have hv₃ : y-2*(q*H) ≤ v :=
    (le_min (by linarith) (by linarith [hy.2])).trans (le_max_right _ _)
  have hv₄ : v ≤ y+q*H :=
    max_le (by linarith [hy.1]) ((min_le_left _ _).trans (by linarith))
  refine ⟨v,by linarith,by linarith,?_⟩
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := hz
  rw [le_div_iff₀ hH,div_le_iff₀ hH,abs_le]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

lemma Window.localize (hw : Window w) (hD : ∀ i, 0 < D i) (ht : 0 < t) :
    ∃ q m : ℝ, 0 < q ∧ 0 < m ∧
      ∀ ⦃X u H B⦄, Slice D X u H B → ∀ y ∈ J u H,
      ∃ v : ℝ, u ≤ v ∧ v+q*H ≤ u+H ∧
        ∀ z ∈ J v (q*H), m ≤ W w u H z ∧ |speed B z-speed B y| ≤ t := by
  have hc := modulus_pos hD
  let q := min (1/4) (t/(32*modulus D))
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1/4 := min_le_left _ _
  obtain ⟨m,hm,hwm⟩ := hw.inner hq (by linarith)
  refine ⟨q,m,hq,hm,?_⟩
  intro X u H B h y hy
  obtain ⟨v,hv,hv',hg⟩ := place h.hp hy hq hq'
  refine ⟨v,hv,hv',fun z hz => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hg z hz
  refine ⟨hwm _ h₁ h₂,?_⟩
  have hx := h.xp
  have h₄ : |z-y| ≤ 32*q*X := by
    linarith only [h₃,mul_le_mul_of_nonneg_left h.length.2 hq.le]
  have h₅ : q*(32*modulus D) ≤ t :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  apply (h.speed_lip hy (Set.Icc_subset_Icc hv hv' hz)).trans
  apply (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ modulus D/X)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_right h₅ hx.le]

lemma Window.compare (hw : Window w) (hH : 0 < H) (hL : 0 < L) (hm : 0 < m)
    (h : ∀ z ∈ J v L, m ≤ W w u H z) {f : ℝ → ℂ} (hf : Continuous f) :
    m*energy (W w v L) f ≤ energy (W w u H) f := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_mono ((int_energy (hw.cont v L) (hw.compact v hL) hf).const_mul _)
    (int_energy (hw.cont u H) (hw.compact u hH) hf)
  intro z
  have hz : m*W w v L z ≤ W w u H z := by
    by_cases hh : z ∈ J v L
    · exact (mul_le_of_le_one_right hm.le (hw.bd _).2).trans (h z hh)
    · rw [hw.zero hL hh,mul_zero]
      exact hw.nn _ _ _
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)

lemma small_ratio {s t : ℝ} (hl : 1/2 ≤ s-t) (ht : 0 < t) :
    (s+t)/√(s-t) ≤ (1+s)/2 + 4*t := by
  have hp : 0 < s-t := by linarith
  have hs : 1/2 ≤ √(s-t) := le_sqrt_of_sq_le (by linarith)
  have h₁ : √(s-t) ≤ (1+s)/2 := by
    nlinarith only [sq_sqrt hp.le,sq_nonneg (√(s-t)-1),ht]
  have h₂ : (s+t)/√(s-t) ≤ √(s-t)+4*t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs ht.le,sq_sqrt hp.le]
  linarith

/-- Small reflection error rules out local speeds below one. -/
lemma Window.lower (hw : Window w) (hD : ∀ i, 0 < D i) (hd : 0 < d)
    (hr : 0 < r) (hr' : r ≤ 1/10) :
    ∃ b X₀ : ℝ, 0 < b ∧ 10 ≤ X₀ ∧
      ∀ ⦃X u H B⦄ ⦃K : ℕ⦄, X₀ ≤ X → (K:ℝ) = 4*X → d*X ≤ H → Slice D X u H B →
      ∀ ⦃a⦄, UnitCM a → energy (W w u H) (defect B K a) ≤ b*X →
      ∀ y ∈ J u H, 1-r ≤ speed B y := by
  let t := r/100
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨q,m,hq,hm,hloc⟩ := hw.localize hD ht
  obtain ⟨X₀,h₀,hb⟩ := hw.test hD (mul_pos hq hd) ht
  have hwm := hw.mp
  refine ⟨m*t^2*q*d*mass w,X₀,by positivity,h₀,?_⟩
  intro X u H B K hx hk hlen h a ha he y hy
  have hH := h.hp
  have hL := mul_pos hq hH
  obtain ⟨v,hv,hv',hg⟩ := hloc h y hy
  have hh := h.sub hL hv hv'
  have hcomp := hw.compare hH hL hm (fun z hz => (hg z hz).1)
    (contDefect (h.smooth 0).continuous K a)
  have he' : energy (W w v (q*H)) (defect B K a) ≤ t^2 * (q*H*mass w) := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hcomp,he,mul_le_mul_of_nonneg_left hlen
      (show 0 ≤ m*t^2*q*mass w by positivity)]
  let s := speed B y
  have hs : 1/2 ≤ s-t := by unfold s t; linarith [(h.bounds _ hy).1]
  have hbound (z) (hz : z ∈ J v (q*H)) : s-t ≤ speed B z ∧ speed B z ≤ s+t := by
    have h' : |speed B z-s| ≤ t := (hg z hz).2
    rw [abs_le] at h'
    constructor <;> linarith
  have hlen' : q*d*X ≤ q*H := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlen hq.le
  have htest := hb hx hk hlen' hh hs hbound ha he'
  have hmass : 0 < q*H*mass w := by positivity
  have hcoeff : 1 ≤ (s+t)/√(s-t)+2*t := by
    apply le_of_mul_le_mul_right _ hmass
    linarith only [htest,totalLoss_nn hw v (q*H) B K a]
  change 1-r ≤ s
  linarith only [hcoeff,small_ratio hs ht,hr,show t = r/100 from rfl]

end
end Sixteen
