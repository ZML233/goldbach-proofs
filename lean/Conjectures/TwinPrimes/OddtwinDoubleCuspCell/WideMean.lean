import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.WideLift

/-! Uniform cancellation in rectangles covered by the two strict Gram margins.
Here [a,b) is the lower interval and [l,e) the higher one. -/
open scoped Classical Polynomial
open Polynomial Finset Filter
open FruitG1.Dispersion FruitG1.Average FruitG1.Collapse
open Conjectures.Goldbach.DswProp26Analytic
noncomputable section
namespace FruitG1.Wide

variable {F : Type} [Field F] {n z Y H c : ℕ} {W T h : F[X]} {u v η r a b l e : ℝ}

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8500 in
theorem window_of_cell (s : Cell n z Y H c W T h u v η r)
    (hd : 1 ≤ η*n) (he : η ≤ 1/10000000)
    (hg : u+40000*η ≤ v) (ht : v ≤ 19/40)
    (hl : 1-u-v+10001*η ≤ r) (hw : 3+10000*η ≤ 2*u+5*v)
    (hc : 5*u*n+7*(z:ℝ)+10000*(η*n) ≤ (n:ℝ)+7*v*n) :
    Wide.Window n z Y H (T.natDegree+c:ℕ) c W.natDegree (η*n) (u*n) (v*n) := by
  have hp := Nat.cast_nonneg n (α := ℝ)
  have hl' := s.two
  rw [Nat.cast_add] at hl'
  refine ⟨hd,?_,?_,?_,?_,by exact_mod_cast s.order,?_,?_,?_,?_,
    Nat.cast_nonneg _,s.width,?_,Or.inl ?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right he hp]
  · linarith only [mul_le_mul_of_nonneg_right hg hp]
  · linarith only [mul_le_mul_of_nonneg_right ht hp]
  · linarith only [hl']
  · linarith only [s.one]
  · rw [Nat.cast_add]; linarith only [s.height]
  · linarith only [s.frequency]
  · linarith only [s.frequency,s.width,mul_le_mul_of_nonneg_right hl hp,s.low]
  · linarith only [hl', (show (z:ℝ) ≤ Y by exact_mod_cast s.order),mul_le_mul_of_nonneg_right hw hp]
  · linarith only [hl', (show (z:ℝ) ≤ Y by exact_mod_cast s.order),mul_le_mul_of_nonneg_right hw hp]
  · linarith only [hd,mul_le_mul_of_nonneg_right hw hp,mul_le_mul_of_nonneg_right ht hp]
  · linarith only [hd,hl',(show (z:ℝ) ≤ Y by exact_mod_cast s.order),
      mul_le_mul_of_nonneg_right hw hp,mul_le_mul_of_nonneg_right hg hp]
  · linarith only [hc]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8500 in
theorem cross_of_top (s : Cell n z Y H c W T h u v η r)
    (hx : 5+10*u+20000*η ≤ 21*v) :
    5*u*n+7*(z:ℝ)+10000*(η*n) ≤ (n:ℝ)+7*v*n := by
  have hp := Nat.cast_nonneg n (α := ℝ)
  have hl := s.two
  rw [Nat.cast_add] at hl
  have hz : (z:ℝ) ≤ Y := by exact_mod_cast s.order
  linarith only [hz,hl,mul_le_mul_of_nonneg_right hx hp]

variable [Fintype F] {ψ : AddChar F ℂ}

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8500 in
theorem amplitude_of_cross (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hg : b < l) (ht : e ≤ 19/40) (hr : 1-a-l < r)
    (hw : 3 < 2*a+5*l) (hx : 5+10*b < 21*l) :
    AmplitudeBound ψ r a b l e := by
  let η := min (min (1/10000000) ((l-b)/40000))
    (min ((r-(1-a-l))/10002) (min ((2*a+5*l-3)/10002) ((21*l-(5+10*b))/20000)))
  have hη : 0 < η := by
    unfold η
    simp only [lt_min_iff]
    exact ⟨⟨by norm_num,by linarith⟩,by linarith,by linarith,by linarith⟩
  have hmins : η ≤ min (min (1/10000000) ((l-b)/40000))
      (min ((r-(1-a-l))/10002) (min ((2*a+5*l-3)/10002) ((21*l-(5+10*b))/20000))) := le_rfl
  simp only [le_min_iff] at hmins
  obtain ⟨⟨he,hg'⟩,hr',hw',hx'⟩ := hmins
  refine ⟨η,hη,?_⟩
  filter_upwards [Cusp.estimates ho hψ η hη,eventually_budget F hη] with n hh hd
  intro u v hu hu' hv z Y H c W T h s
  obtain ⟨B,bud⟩ := hd
  obtain ⟨hv,hv'⟩ := hv
  exact Wide.amplitude_small hψ s (window_of_cell s bud.unit he
    (by linarith only [hu',hv,hg']) (hv'.le.trans ht)
    (by linarith only [hu,hv,hr']) (by linarith only [hu,hv,hw'])
    (cross_of_top s (by linarith only [hu',hv,hx']))) bud hh.1 hh.2

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8500 in
theorem mean_of_cross (ho : Odd (Fintype.card F))
    (hg : b < l) (hle : l < e) (ht : e ≤ 19/40) (hr : 1-a-l < r)
    (hrp : 0 < r) (hw : 3 < 2*a+5*l) (hx : 5+10*b < 21*l) :
    MeanReady F r a b l e := by
  obtain ⟨ψ,hψ⟩ := exists_nontrivial_addChar (F := F) (ringChar F)
  exact mean_ready hψ (by linarith) ht (wave_ready hrp (by linarith) hr
    (amplitude_of_cross ho hψ hg ht hr hw hx))

end FruitG1.Wide
end
