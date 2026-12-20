import Conjectures.BenGreen.U4Dilation.Scale

namespace GreenDilation
noncomputable section
open Conjectures.BenGreen.U4Mixture.AffineFit

lemma transfer_value {δ q k x : ℝ} (hx : 0 < x) (hl : 0 < Real.log x) (hd : 0 < δ) :
    let A := q * Real.log x
    let c := (2:ℝ)^(-A)
    x^(-(k * (A^2 + A * (Real.log (1/c) / Real.log x)))) * δ^(k * A^2) =
      Real.exp (-(k*q^2 * ((Real.log x)^3 + Real.log (2/δ) * (Real.log x)^2))) := by
  intro A c
  have hc : Real.log (1/c) = A * Real.log 2 := by
    unfold c
    rw [one_div,Real.log_inv,Real.log_rpow (by norm_num),neg_mul,neg_neg]
  rw [hc,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hd,← Real.exp_add,
    Real.log_div (by norm_num) hd.ne']
  congr 1
  unfold A
  field_simp
  ring

/-- A uniform backup estimate for the range in which the characteristic
is too small for the lift of the cocycle to bounded integers. -/
theorem transfer_estimate : ∃ B : ℝ, 0 < B ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (n : ℕ) (f : V p n → ℂ),
    (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ^16 ≤ rawFourth f →
    Correlates f (Real.exp (-(B * ((Real.log p)^3 + Real.log (2/δ) * (Real.log p)^2)))) := by
  obtain ⟨q,hq,hQ⟩ := exists_hQuad_log
  obtain ⟨k,hk,hT⟩ := Conjectures.BenGreen.U4Transfer
  have hq0 : 0 < q := by linarith
  refine ⟨k*q^2,by positivity,?_⟩
  intro p _ hp n f hf δ hd hd' hu
  have hlog := one_le_log_of_five_le hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have ha : 1 ≤ q * Real.log p := one_le_mul_of_one_le_of_one_le hq hlog
  have hc : (2:ℝ)^(-(q * Real.log p)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hh := hT p hp _ _ ha (by positivity) hc (hQ p hp) n f hf δ hd hd' hu
  rw [← transfer_value (q := q) (k := k) hp0 (by linarith) hd]
  exact hh

lemma exp_absorb {B D l L : ℝ} (hb : 0 < B) (hd : 1 ≤ D) (hl : 1/2 ≤ l)
    (hL : 0 ≤ L) (hc : L ≤ Real.exp (D*l)) :
    B * (L^3 + l*L^2) ≤ Real.exp ((4*B + 3*D)*l) := by
  have hl0 : 0 ≤ l := by linarith
  have h1 : l ≤ Real.exp (D*l) :=
    (le_mul_of_one_le_left hl0 hd).trans (by linarith [Real.add_one_le_exp (D*l)])
  have h2 : 2*B ≤ Real.exp (4*B*l) := by
    linarith only [Real.add_one_le_exp (4*B*l),mul_le_mul_of_nonneg_left hl hb.le]
  calc
    _ ≤ B * (Real.exp (D*l)^3 + Real.exp (D*l)*Real.exp (D*l)^2) := by
      gcongr
    _ = 2 * B * Real.exp (D*l)^3 := by ring
    _ ≤ Real.exp (4*B*l) * Real.exp (D*l)^3 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      ring_nf

end
end GreenDilation
