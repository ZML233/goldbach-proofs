import Conjectures.TriangleLogSaving.SI16V2.Energy

/- The first coefficient is 1. A reflected polynomial must account for
this whole coefficient on each test interval carrying small defect. -/
namespace Sixteen
open Finset MeasureTheory Real
open scoped ComplexConjugate
noncomputable section

def oscillation (v B : ℝ → ℝ) (n : ℕ) :=
  T v (fun y => E (B y + y*log n))

def proj (v B : ℝ → ℝ) (a : ℕ → ℂ) (n : ℕ) :=
  (conj (a n)*oscillation v B n / (√n:ℂ)).re

variable {w B : ℝ → ℝ} {H X d r : ℝ} {K : ℕ} {a : ℕ → ℂ}

lemma mean_control {v : ℝ → ℝ} {f : ℝ → ℂ} (hc : Continuous v) (hs : HasCompactSupport v)
    (hn : ∀ y, 0 ≤ v y) (hf : Continuous f) (hr : 0 < r)
    (he : energy v f ≤ r^2 * mass v) : (T v f).re ≤ r * mass v := by
  have hi := ti hc hs hf
  have hl := int_energy hc hs hf
  have hv : Integrable v := hc.integrable_of_hasCompactSupport hs
  have hh : 2*r*(T v f).re ≤ energy v f + r^2*mass v := by
    unfold T energy mass
    rw [ir hi,← integral_const_mul,← integral_const_mul,← integral_add hl (hv.const_mul _)]
    apply integral_mono (hi.re.const_mul _) (hl.add (hv.const_mul _))
    intro x
    change 2*r*((v x : ℂ)*f x).re ≤ v x * ‖f x‖^2 + r^2*v x
    rw [Complex.re_ofReal_mul]
    have h₁ : 0 ≤ ‖f x‖^2+r^2-2*r*(f x).re := by
      nlinarith only [sq_nonneg (‖f x‖-r),mul_le_mul_of_nonneg_left
        (Complex.re_le_norm (f x)) hr.le]
    linarith only [mul_nonneg (hn x) h₁]
  apply le_of_mul_le_mul_left _ hr
  linarith

lemma Window.project (hw : Window w) (ha : UnitCM a) (hb : Continuous B) (u : ℝ)
    (hH : 0 < H) (hk : (K:ℝ) = 4*X) (hx : 0 < X) (hd : 0 < d)
    (hl : d*X ≤ H) (hr : 0 < r)
    (he : energy (W w u H) (defect B K a) ≤ r^2 * (H * mass w)) :
    (1-r) * (H * mass w) ≤ (∑ n ∈ Icc 1 K, proj (W w u H) B a n) + 16*cost w/d := by
  have hc := hw.cont u H
  have hs := hw.compact u hH
  have hk' : 1 ≤ K := by
    have : 0 < (K:ℝ) := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (by exact_mod_cast this))
  have hproj := mean_control hc hs (hw.nn u H) (contDefect hb K a) hr
    (by rw [scaled w u hH]; exact he)
  rw [scaled w u hH] at hproj
  let l := ∑ n ∈ (Icc 1 K).erase 1, a n * entry w u H 1 n / (√n:ℂ)
  have hlow : -l.re ≤ 16*cost w/d :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm l).trans (hw.first_off ha u hH hk hx hd hl))
  let z := ∑ n ∈ Icc 1 K, conj (a n)*oscillation (W w u H) B n/(√n:ℂ)
  have heq : T (W w u H) (defect B K a) = l + ((H * mass w:ℝ):ℂ) - z := by
    have hp := splitP hc hs (Icc 1 K) a B hb 1 le_rfl (fun _ h => (mem_Icc.mp h).1)
    dsimp only at hp
    have hone (y) : b 1 y = 1 := by simp [b,E]
    simp only [hone,mul_one,one_mul] at hp
    let q := fun n => a n * entry w u H 1 n / (√n:ℂ)
    have h1 : q 1 = ((H * mass w:ℝ):ℂ) := by
      unfold q
      rw [entry_diag _ _ hH,ha.one]
      simp
    rw [← h1]
    change T (W w u H) (defect B K a) = (∑ n ∈ (Icc 1 K).erase 1, q n) + q 1 - z
    rw [sum_erase_add _ _ (mem_Icc.mpr ⟨le_rfl,hk'⟩)]
    unfold q entry
    simp only [hone,one_mul]
    exact hp
  rw [heq,Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hproj
  change (1-r) * (H * mass w) ≤ (∑ n ∈ Icc 1 K,
    (conj (a n)*oscillation (W w u H) B n/(√n:ℂ)).re) + 16*cost w/d
  rw [← Complex.re_sum]
  change (1-r)*(H*mass w) ≤ z.re+16*cost w/d
  linarith only [hproj,hlow]

end
end Sixteen
