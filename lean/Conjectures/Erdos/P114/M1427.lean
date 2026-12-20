import Conjectures.Erdos.P114.M0116
import Conjectures.Erdos.P114.M1419
noncomputable section
open Set
namespace EHP.Certificates.QuinticQuarter
open QuinticPaired (Band)
def height (k : ℕ) : ℝ := k / 512
private def branch (pos first : Bool) (r₀ r₁ y₀ y₁ x₀ x₁ l u : ℝ) : ℝ :=
  let A := 2*u*r₁*y₁
  let B := 4*u^4
  (r₀*y₀)^2 - y₁/432 - (if first then A+B/2 else A/2+B)/4 - u^2/12 +
    (if pos then 4*r₀*x₀*l^3 else -(4*r₁*x₁*u^3)) - 4*u^6
private theorem score_cast (r y x : IntSpan) (pos first : Bool) (w : Band) :
    ((score r y x pos first w : ℤ) : ℝ) =
    432*65536^6*branch pos first ((r.lo:ℝ)/65536) ((r.hi:ℝ)/65536)
      ((y.lo:ℝ)/65536) ((y.hi:ℝ)/65536) ((x.lo:ℝ)/65536) ((x.hi:ℝ)/65536)
      (height w.lo) (height w.hi) := by
  cases pos <;> cases first <;> simp [score,branch,height] <;> ring
private theorem branch_pos (r y x : IntSpan) (pos first : Bool) (w : Band)
    (hc : 0 < score r y x pos first w) :
    0 < branch pos first ((r.lo:ℝ)/65536) ((r.hi:ℝ)/65536)
      ((y.lo:ℝ)/65536) ((y.hi:ℝ)/65536) ((x.lo:ℝ)/65536) ((x.hi:ℝ)/65536)
      (height w.lo) (height w.hi) := by
  have h : 0 < ((score r y x pos first w : ℤ) : ℝ) := by exact_mod_cast hc
  rw [score_cast] at h
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<432*65536^6)).mp h
private theorem branch_mono (pos first : Bool) (r₀ r r₁ y₀ y y₁ x₀ x x₁ l h u : ℝ)
    (hr : r ∈ Icc r₀ r₁) (hy : y ∈ Icc y₀ y₁) (hx : x ∈ Icc x₀ x₁) (hh : h ∈ Icc l u)
    (hr₀ : 0 ≤ r₀) (hy₀ : 0 ≤ y₀) (hx₀ : 0 ≤ x₀) (hl : 0 ≤ l) :
    branch pos first r₀ r₁ y₀ y₁ x₀ x₁ l u ≤ branch pos first r r y y x x h h := by
  have hr' := hr₀.trans hr.1
  have hy' := hy₀.trans hy.1
  have hx' := hx₀.trans hx.1
  have hh' := hl.trans hh.1
  have hr₁ := hr'.trans hr.2
  have hy₁ := hy'.trans hy.2
  have hx₁ := hx'.trans hx.2
  have hu := hh'.trans hh.2
  have hbase : (r₀*y₀)^2 ≤ (r*y)^2 := by gcongr <;> first | exact hr.1 | exact hy.1
  have hA : 2*h*r*y ≤ 2*u*r₁*y₁ := by gcongr <;> first | exact hh.2 | exact hr.2 | exact hy.2
  have hB : h^4 ≤ u^4 := pow_le_pow_left₀ hh' hh.2 _
  have h₂ : h^2 ≤ u^2 := pow_le_pow_left₀ hh' hh.2 _
  have h₆ : h^6 ≤ u^6 := pow_le_pow_left₀ hh' hh.2 _
  have hpos : 4*r₀*x₀*l^3 ≤ 4*r*x*h^3 := by gcongr <;> first | exact hr.1 | exact hx.1 | exact hh.1
  have hneg : 4*r*x*h^3 ≤ 4*r₁*x₁*u^3 := by gcongr <;> first | exact hr.2 | exact hx.2 | exact hh.2
  cases pos <;> cases first <;> simp only [branch,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [hbase,hy.2,hA,hB,h₂,h₆,hpos,hneg]
private theorem normalized_mem {s : IntSpan} {v : ℝ} (hs : s.Contains (65536*v)) :
    v ∈ Icc ((s.lo:ℝ)/65536) ((s.hi:ℝ)/65536) := by
  constructor <;> linarith only [hs.1,hs.2]
theorem band_positive (sr sy sx : IntSpan) (pos : Bool) (w : Band)
    (h₁ : 0 < score sr sy sx pos true w) (h₂ : 0 < score sr sy sx pos false w)
    (r y x h : ℝ) (hr : sr.Contains (65536*r)) (hy : sy.Contains (65536*y))
    (hx : sx.Contains (65536*x)) (hh : h ∈ Icc (height w.lo) (height w.hi))
    (hr₀ : 0 ≤ sr.lo) (hy₀ : 0 ≤ sy.lo) (hx₀ : 0 ≤ sx.lo) :
    0 < quinticQuarterTest r y (if pos then x else -x) h := by
  have H (first : Bool) (hc : 0 < score sr sy sx pos first w) :
      0 < branch pos first r r y y x x h h :=
    (branch_pos sr sy sx pos first w hc).trans_le
      (branch_mono pos first _ _ _ _ _ _ _ _ _ _ _ _ (normalized_mem hr) (normalized_mem hy)
        (normalized_mem hx) hh (by positivity) (by positivity) (by positivity) (by unfold height; positivity))
  let A := 2*h*r*y
  let B := 4*h^4
  change 0 < (r*y)^2-y/432-max (A+B/2) (A/2+B)/4-h^2/12+
    4*r*(if pos then x else -x)*h^3-4*h^6
  rcases le_total (A+B/2) (A/2+B) with hab|hab
  · rw [max_eq_right hab]
    have hc := H false h₂
    cases pos <;> simp only [branch,A,B,Bool.false_eq_true,ite_false,ite_true] at hc ⊢ <;> linarith only [hc]
  · rw [max_eq_left hab]
    have hc := H true h₁
    cases pos <;> simp only [branch,A,B,Bool.false_eq_true,ite_false,ite_true] at hc ⊢ <;> linarith only [hc]
end EHP.Certificates.QuinticQuarter
