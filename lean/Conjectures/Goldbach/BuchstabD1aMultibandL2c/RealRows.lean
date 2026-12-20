import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Curve
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Chord

section

/- The density comparison holds at real gaps, including those below
   twice the sifting exponent. Rounding is needed only for the final
   chord endpoints. -/
noncomputable section
namespace L2cCurve
open Filter WangSieve.Certificate L2cAlt
variable {A g : ℝ} {tp tm : ℝ → ℝ} {u : Bool}

def cutR (g : ℝ) := min (7/100:ℝ) (g/2)
def paramR (g : ℝ) := max (2:ℝ) (g/(7/100))
def ValidR (g : ℝ) (u : Bool) : Prop :=
  0 < g ∧ g ≤ 56/100 ∧ (u = false → 14/100 ≤ g)
def realFee (g A : ℝ) (tm tp : ℝ → ℝ) (u : Bool) :=
  4/(A*(7/100)) * (if u then 1 + upperTail A tp (g/(7/100)) else 1 - tm (g/(7/100)))

theorem log_mid {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2*(b-a)/(a+b) ≤ Real.log (b/a) := by
  have hb := ha.trans_le hab
  have ht := Real.le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hab) ha.le)
  rw [show 1 + (b-a)/a = b/a by field_simp; ring] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [show (b-a)/a+2 = (a+b)/a by field_simp; ring]
  field_simp

theorem ValidR.bounds (hv : ValidR g u) :
    0 < cutR g ∧ cutR g ≤ 7/100 ∧ 2 ≤ paramR g ∧ paramR g ≤ 8 := by
  have hp := hv.1
  refine ⟨lt_min (by norm_num) (by positivity),min_le_left _ _,le_max_left _ _,?_⟩
  exact max_le (by norm_num) (by linarith [hv.2.1])

theorem fullR (hg : 14/100 ≤ g) :
    cutR g = 7/100 ∧ paramR g = g/(7/100) :=
  ⟨min_eq_left (by linarith),max_eq_right (by linarith)⟩

theorem cut_paramR (g : ℝ) : cutR g * paramR g = g := by
  rcases le_total (14/100) g with hg|hg
  · rw [(fullR hg).1,(fullR hg).2]
    ring
  rw [cutR,paramR,min_eq_right (by linarith),max_eq_left (by linarith)]
  ring

theorem realFee_eq (hA : 0 < A)
    (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A)
    (hv : ValidR g u) :
    (4 / (A * cutR g)) * (if u then 1+tp (paramR g) else 1-tm (paramR g)) =
      realFee g A tm tp u := by
  have hg := hv.1
  cases u
  · obtain ⟨hc,hs⟩ := fullR (hv.2.2 rfl)
    simp only [realFee,hc,hs,Bool.false_eq_true,ite_false]
  change 4/(A*cutR g) * (1+tp (paramR g)) =
    4/(A*(7/100)) * (1 + upperTail A tp (g/(7/100)))
  obtain ⟨hc,_,hs,_⟩ := hv.bounds
  have hs' : 0 < paramR g := by linarith
  by_cases h : g/(7/100) ≤ 3
  · have hs3 : paramR g ≤ 3 := max_le (by norm_num) h
    have htp : 1 + tp (paramR g) = A / paramR g :=
      (eq_div_iff hs'.ne').mpr ((mul_comm ..).trans (hp _ (by linarith) hs3))
    calc
      _ = 4/(cutR g * paramR g) := by rw [htp]; field_simp
      _ = _ := by
        rw [cut_paramR,upperTail,ite_eq_left h]
        field_simp
        ring
  obtain ⟨hcut,hsr⟩ := fullR (by linarith : 14/100 ≤ g)
  rw [upperTail,ite_eq_right h,hcut,hsr]

theorem realFee_nonneg (h : DelayData A tm tp) (hA : 0 < A)
    (hv : ValidR g u) : 0 ≤ realFee g A tm tp u := by
  have hg := hv.1
  apply mul_nonneg (by positivity)
  cases u
  · change 0 ≤ 1 - tm (g/(7/100))
    have h2 := h.minus_first 2 le_rfl (by norm_num)
    norm_num at h2
    have hm := h.minus_antitone (x:=2) (y:=g/(7/100)) le_rfl
      (by linarith [hv.2.2 rfl])
    linarith
  change 0 ≤ 1 + upperTail A tp (g/(7/100))
  rw [upperTail]
  split
  · rw [add_sub_cancel]
    positivity
  exact add_nonneg zero_le_one (h.plus_nonneg _ (by linarith))

theorem Engine.rowR (E : Engine) {δ e : ℝ} (hd : 0 < δ) (he : 0 < e)
    (hl : ∀ z, E.limit z = 4 / (A * z))
    (hf : ∀ u s, E.factor u s = if u then 1+tp s else 1-tm s)
    (hA : 0 < A) (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A)
    (hv : ValidR g u) :
    ∀ᶠ N : ℕ in atTop, ∀ η θ : ℝ, g + δ ≤ θ →
      Along u (E.limit (cutR g) * E.main ⌊(N:ℝ)^θ⌋₊ (E.band η (cutR g) N) u)
        (changed u (realFee g A tm tp u) e * E.density (E.band η (cutR g) N)) := by
  obtain ⟨hc,_,hs,hs'⟩ := hv.bounds
  apply E.generic hd he hc hs hs' (cut_paramR g)
  rw [hl,hf,realFee_eq hA hp hv]
  unfold Along
  split <;> exact le_rfl

end L2cCurve
end

end
