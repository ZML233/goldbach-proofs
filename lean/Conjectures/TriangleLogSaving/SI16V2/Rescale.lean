import Conjectures.TriangleLogSaving.SI16V2.Transfer

/- All losses in the rescaling argument can depend on the width, since
the required accuracy and the starting scale are chosen after δ. -/

namespace Sixteen
open Finset Real
noncomputable section

variable {X δ ε r m h : ℝ} {P Q K : ℕ} {D : ℕ → ℝ} {w : ℝ → ℝ}

lemma choose_scale (hd : 0 < δ) (hd' : δ < 1/2) (hq : 2 ≤ Q) (hf : 100 ≤ δ*Q)
    (he : 0 < ε) (P₀ : ℕ) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ P : ℕ, P₀ ≤ P ∧ Scale X δ Q P ∧
      4*X ≤ (P:ℝ)^2 ∧ 16*((Q:ℝ)+1) ≤ ε*P := by
  let N := P₀ + 8*Q + ⌈16*((Q:ℝ)+1)/ε⌉₊ + 1
  have hq' : 0 < (Q:ℝ) := by positivity
  have hn : 1 ≤ N := by unfold N; omega
  refine ⟨(N:ℝ)*Q,?_⟩
  intro X hx
  have hp : 0 < X := lt_of_lt_of_le (by positivity) hx
  let P := ⌊X/Q⌋₊
  have hnp : N ≤ P := Nat.le_floor ((le_div_iff₀ hq').mpr hx)
  have hp' : 1 ≤ P := hn.trans hnp
  have hp₀ : P₀ ≤ P := by unfold N at hnp; omega
  have hp₁ : 8*Q ≤ P := by unfold N at hnp; omega
  have hp₂ : ⌈16*((Q:ℝ)+1)/ε⌉₊ ≤ P := by unfold N at hnp; omega
  have hl : (Q:ℝ)*P ≤ X := by
    rw [mul_comm]
    exact (le_div_iff₀ hq').mp (Nat.floor_le (by positivity))
  have hu : X ≤ 2*(Q:ℝ)*P := by
    have hl' : X/Q < (P:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hq'] at hl'
    have : 1 ≤ (P:ℝ) := by exact_mod_cast hp'
    nlinarith
  refine ⟨P,hp₀,⟨hp,hd,hd',hp',hq,hf,hl,hu⟩,?_,?_⟩
  · have : 8*(Q:ℝ) ≤ P := by exact_mod_cast hp₁
    linarith only [hu,mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) P)]
  · have hh : 16*((Q:ℝ)+1)/ε ≤ P := (Nat.le_ceil _).trans (by exact_mod_cast hp₂)
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp hh

lemma Scale.acc (sc : Scale X δ Q P) (hm : 0 < m) (hr : 0 < r)
    (hh : h*(64*((Q:ℝ)+1)) ≤ ε)
    (hp : 16*((Q:ℝ)+1) ≤ ε*P) (hs : r*(4*(Q:ℝ)^2) ≤ ε*m) :
    Q*(r*X/m) + ((Q:ℝ)+1)*(4*(P:ℝ)*h+1)*4 ≤ ε*P := by
  have h₁ : Q*(r*X/m) ≤ ε*P/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right hs sc.p.le,
      mul_le_mul_of_nonneg_left sc.hi (show 0 ≤ (Q:ℝ)*r by positivity)]
  linarith only [h₁,mul_le_mul_of_nonneg_right hh sc.p.le,hp]

lemma Window.rescale (hw : Window w) (hD : ∀ i, 0 < D i)
    (hd : 0 < δ) (hd' : δ < 1/2) (he : 0 < ε) (P₀ : ℕ) :
    ∃ c X₀ : ℝ, 0 < c ∧ 10 ≤ X₀ ∧
      ∀ ⦃X u H B⦄ ⦃K : ℕ⦄, X₀ ≤ X → (K:ℝ) = 4*X → Sweep D X δ u H B →
      ∀ ⦃η⦄, 0 ≤ η → Mean w B u H η →
      ∀ ⦃a⦄, UnitCM a → 0 < energy (W w u H) (F K a) →
      Small w B X δ u H η K a c →
      ∃ (P : ℕ) (φ : ℝ → ℝ), P₀ ≤ P ∧ (P:ℝ) ≤ X ∧ (K:ℝ) ≤ (P:ℝ)^2 ∧
        Tame φ P ∧ (∑ n ∈ box P, noise P (twist a (baseTwist X u)) φ n) ≤ ε*P := by
  let Q := ⌈100/δ⌉₊ + 2
  have hq : 2 ≤ Q := by unfold Q; omega
  have hq' : 0 < (Q:ℝ) := by positivity
  have hf : 100 ≤ δ*Q := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold Q; omega))
  obtain ⟨X₁,h₁⟩ := choose_scale hd hd' hq hf he P₀
  let h := min (1/4) (ε/(64*((Q:ℝ)+1)))
  have hh : 0 < h := by unfold h; positivity
  have hh' : h < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε : h*(64*((Q:ℝ)+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨p,q,M,hcut⟩ := make_cut hh hh'
  have hm₀ := zero_lt_one.trans_le hcut.size
  obtain ⟨m,hm,hwm⟩ := hw.inner (show 0 < δ/64 by positivity) (by linarith)
  let r := min (1/(256*M*(Q:ℝ)^4)) (ε*m/(4*(Q:ℝ)^2))
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : 256*M*(Q:ℝ)^4*r ≤ 1 := by
    rw [mul_comm _ r,← le_div_iff₀ (by positivity)]
    exact min_le_left _ _
  have hr₂ : r*(4*(Q:ℝ)^2) ≤ ε*m :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨c,X₂,hc,h₂,hdet⟩ := hw.detect hD hd hr
  refine ⟨c,max X₂ (max X₁ (1/r)),hc,h₂.trans (le_max_left _ _),?_⟩
  intro X u H B K hx hk hsw η hη hmean a ha hv hsmall
  obtain ⟨hx₂,hx⟩ := max_le_iff.mp hx
  obtain ⟨hx₁,hxr⟩ := max_le_iff.mp hx
  obtain ⟨P,hp,sc,hkp,hsize⟩ := h₁ X hx₁
  obtain ⟨hs,hloss⟩ := hdet hx₂ hk hsw hη hmean ha hv hsmall
  have hlarge : 1 ≤ r*X := by rw [mul_comm]; exact (div_le_iff₀ hr).mp hxr
  refine ⟨P,blend p X δ u H B a Q P,hp,sc.le,hk.le.trans hkp,?_,?_⟩
  · exact hsw.blend_tame sc hcut hr hlarge hr₁ hs a
  · exact (hsw.noise_bound sc hk hw ha hcut hm hwm hloss).trans
      (sc.acc hm hr hε hsize hr₂)

end
end Sixteen
