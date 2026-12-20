import Conjectures.TriangleLogSaving.SI16V2.Flat

namespace Sixteen
open Real MeasureTheory
noncomputable section

structure Sweep (D : ℕ → ℝ) (X δ u H : ℝ) (B : ℝ → ℝ) : Prop extends Slice D X u H B where
  dp : 0 < δ
  small : δ < 1/2
  start : Y B u = X
  finish : Y B (u+H) = (1+δ)*X

def Small (w B : ℝ → ℝ) (X δ u H η : ℝ) (K : ℕ) (a : ℕ → ℂ) (c : ℝ) :=
  let V := energy (W w u H) (F K a)
  let err := energy (W w u H) (defect B K a)/(2*V)
  let μ := η + X/H^2 + 1/X + √(err*log K)
  (1/δ+log X)*μ^(1/3:ℝ) ≤ c

variable {D : ℕ → ℝ} {w B : ℝ → ℝ} {X δ u H η c r : ℝ} {K : ℕ} {a : ℕ → ℂ}

lemma Sweep.long (h : Sweep D X δ u H B) : δ*X ≤ H := by
  have hh := h.toSlice.length.1
  rw [h.start,h.finish] at hh
  linarith

lemma small_scalar {μ L : ℝ} (hm : 0 ≤ μ) (hl : 1 ≤ L) (hc : c ≤ 1)
    (h : L*μ^(1/3:ℝ) ≤ c) : μ ≤ c := by
  have h₁ : μ^(1/3:ℝ) ≤ c :=
    (le_mul_of_one_le_left (rpow_nonneg hm _) hl).trans h
  have h₂ : μ ≤ 1 := by
    apply (rpow_le_rpow_iff hm zero_le_one (by norm_num : (0:ℝ) < 1/3)).mp
    rw [one_rpow]
    exact h₁.trans hc
  exact (self_le_rpow_of_le_one hm h₂ (by norm_num)).trans h₁

lemma relative_scalar {A V R l : ℝ} (hp : 0 < V) (hR : 0 ≤ R) (hl : 1 ≤ l)
    (hA : 0 < A) (hv : V ≤ A*(1+l)) (hc : c ≤ 1)
    (he : √(R/(2*V)*l) ≤ c) : R ≤ 4*c*A := by
  have hl' : 0 < l := by linarith
  have hn : 0 ≤ R/(2*V)*l := by positivity
  have hc' : 0 ≤ c := (sqrt_nonneg _).trans he
  have hb : R/(2*V)*l ≤ c := by
    rw [← sq_sqrt hn]
    exact (pow_le_pow_left₀ (sqrt_nonneg _) he 2).trans (by nlinarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hb
  have hv' : V ≤ 2*A*l := by nlinarith
  apply le_of_mul_le_mul_right _ hl'
  linarith only [hb,mul_le_mul_of_nonneg_left hv' hc']

lemma Window.detect (hw : Window w) (hD : ∀ i, 0 < D i) (hd : 0 < δ) (hr : 0 < r) :
    ∃ c X₀ : ℝ, 0 < c ∧ 10 ≤ X₀ ∧
      ∀ ⦃X u H B⦄ ⦃K : ℕ⦄, X₀ ≤ X → (K:ℝ) = 4*X → Sweep D X δ u H B →
      ∀ ⦃η⦄, 0 ≤ η → Mean w B u H η →
      ∀ ⦃a⦄, UnitCM a → 0 < energy (W w u H) (F K a) →
      Small w B X δ u H η K a c →
      (∀ y ∈ J u H, |speed B y-1| ≤ r) ∧ totalLoss w u H B K a ≤ r*X := by
  obtain ⟨b,X₀,hb,h₀,hsat⟩ := hw.saturate hD hd hr
  have hp := hw.cap_pos hd
  let c := min 1 (min b (b/(4*cap w δ)))
  have hc : c ≤ 1 := min_le_left _ _
  have hcb : c ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hcc : c*(4*cap w δ) ≤ b := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c,X₀,by unfold c; positivity,h₀,?_⟩
  intro X u H B K hx hk h η hη hm a ha hv hsmall
  have hx' := h.xp
  have hk' : 0 < (K:ℝ) := by linarith
  have hl : 1 ≤ log K := (le_log_iff_exp_le hk').mpr (by linarith [exp_one_lt_three])
  have hl' : 1 ≤ 1/δ+log X := by
    have hlx := log_nonneg (by linarith : 1 ≤ X)
    have hi : 1 ≤ 1/δ := (one_le_div hd).mpr (by linarith [h.small])
    linarith
  let V := energy (W w u H) (F K a)
  let R := energy (W w u H) (defect B K a)
  let m := η + X/H^2 + 1/X
  have hm' : η ≤ m := by
    unfold m
    have : 0 ≤ X/H^2 := by positivity
    have : 0 ≤ 1/X := by positivity
    linarith
  have hn : 0 ≤ m := hη.trans hm'
  have hsize : m + √(R/(2*V)*log K) ≤ c := small_scalar (by positivity) hl' hc hsmall
  have hη' : η ≤ b := by linarith [sqrt_nonneg (R/(2*V)*log K)]
  refine hsat hx hk h.long h.toSlice hη' hm ha ?_
  have hv' : V ≤ cap w δ * X * (1+log K) :=
    hw.energy_bd ha u h.hp hk hx' hd h.long (by linarith [h.toSlice.length.2])
  have hR : 0 ≤ R := nn_energy hw u H _
  have hs : √(R/(2*V)*log K) ≤ c := by linarith
  have hh := relative_scalar (show 0 < V from hv) hR hl (mul_pos hp hx') hv' hc hs
  change R ≤ b*X
  linarith only [hh,mul_le_mul_of_nonneg_right hcc hx'.le]

end
end Sixteen
