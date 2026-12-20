import Conjectures.Erdos.P114.M2761
import Conjectures.Erdos.P114.M2757
import Conjectures.Erdos.P114.M0679
noncomputable section
open Polynomial Finset
open EHP.Certificates
namespace EHP
theorem affine_deficit_of_moment_strip_grid (m : ℕ) (hm : 3 ≤ m) (box : ℕ → ℚ)
    (hz : box m = 0) (hone : box (m+1) = 1)
    (P N den total : ℕ) (hP : 0 < P) (hN : N = (m+1)*P) (hden : 0 < den)
    (height : ℕ → ℕ → ℕ)
    (heights : ∀ x : Fin P, ∀ y : Fin N, 0 < height x.val y.val →
      firstDerivativeMomentTest m box ((height x.val y.val:ℚ)/den)
        (stripSineLower P x.val) (box 1*stripSineLower N y.val))
    (area : ∀ k : Fin N, total ≤ ∑ i ∈ range N,
      height (stripAngleMargin P i 1) (stripAngleMargin N (i+k.val) 2))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=m+1) (hc : IsCentered p)
    (hl : (box 1:ℝ) ≤ ‖p.coeff 1‖)
    (hcap : ∀ j, 2 ≤ j → j < m → ‖p.coeff j‖ ≤ (box j:ℝ))
    (w u : ℂ) (hu : ‖u‖=1) :
    2*(Real.pi/(N:ℝ))*((total:ℝ)/den) ≤ affineLineDeficit p w u := by
  obtain ⟨q,hq,hdq,hcq,hnorm,_,_,hline⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  have hqd := hdq.trans hd
  have hl' : (box 1:ℝ) ≤ ‖q.coeff 1‖ := by rwa [hnorm 1 (by decide)]
  have hfull (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ m+1) : ‖q.coeff j‖ ≤ (box j:ℝ) := by
    by_cases hlt : j < m
    · exact (hnorm j (by omega)).le.trans (hcap j hj hlt)
    have hcenter : q.coeff m = 0 := by simpa only [IsCentered,hqd,Nat.add_one_sub_one] using hcq
    have hmon : q.coeff (m+1) = 1 := hqd ▸ hq.coeff_natDegree
    rcases (show j=m ∨ j=m+1 by omega) with h|h
    · simp [h,hcenter,hz]
    · simp [h,hmon,hone]
  rw [←hline]
  apply line_lower_of_coefficient_strip_grid q hq m (by omega) hqd hcq P N den total
    hP hN hden (box 1) hl' height _ area
  intro x y hx hy hb z hnormz h hh hX hS
  have test := firstDerivativeMomentTest_cast m box _ _ _ (heights ⟨x,hx⟩ ⟨y,hy⟩ hb)
  push_cast at test
  exact nonsplit_of_firstDerivativeMomentTest q hq m hm hqd hcq z hnormz h _ _ _ hh _
    hfull hX hS test
end EHP
