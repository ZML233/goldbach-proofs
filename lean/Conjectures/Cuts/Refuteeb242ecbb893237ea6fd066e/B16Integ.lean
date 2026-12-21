import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Diag
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Proj
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Power

noncomputable section
namespace V16
open V17 Finset Filter MeasureTheory
open scoped Classical

private lemma band_cost {K : ℕ} {ε : ℝ} (p : ParamBounds K ε) :
    cost K ≤ 10 * (K:ℝ) * h K := by
  have hk := p.geo_K_ge
  have hk' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hh : 0 ≤ h K := by linarith [p.h_ge]
  have hlen := (div_le_iff₀ hk').mp p.geo_lam.2
  rw [cost, div_le_iff₀ Real.pi_pos]
  calc
    len K * h K ≤ 6 * (K:ℝ) * h K := mul_le_mul_of_nonneg_right hlen hh
    _ ≤ 10 * (K:ℝ) * h K * Real.pi := by
      nlinarith only [mul_nonneg hk'.le hh,
        mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (mul_nonneg hk'.le hh)]

private lemma band_good {G : ℂ → ℂ} {C ε : ℝ} {K : ℕ}
    (hc : Compare G C) (p : ParamBounds K ε) {l : ℕ × ℕ} (hl : l ∈ pairs K ε) :
    baseL K ≤ L K ε l.1 l.2 ∧ Good G C K (L K ε l.1 l.2) := by
  have hu := (p.geo_pair hl).1
  have hk := p.geo_K_ge
  simp only [pairs, mem_product, mem_range] at hl
  have hub := (p.u_bounds _ _ hl.1 hl.2).2.2
  refine ⟨by unfold baseL L; linarith, hc K (by omega) _ ?_ ?_⟩
  · rw [L, add_sub_cancel_left]
    exact hu
  · rw [L, add_sub_cancel_left]
    exact hub

private lemma band_shift_energy (G : ℂ → ℂ) (K : ℕ) (ε l : ℝ) (x y : X K) :
    energy G K l (draw K ε (Am16Twist.shift (Am16Twist.fresh K ε) (x,y))) =
      val G K l (Am16Twist.drawNoise ε y) x +
      ∑ j ∈ range K, diag K j l (f G K (Am16Twist.drawNoise ε y) x) := by
  have heq : f G K (Am16Twist.drawNoise ε y) x =
      F G K (draw K ε (Am16Twist.shift (Am16Twist.fresh K ε) (x,y))) :=
    (Am16Twist.F16_twist G x (Am16Twist.drawNoise ε y)).symm.trans
      (Am16Twist.F16_draw G ε (x,y))
  rw [val, heq, off_eq, sub_add_cancel]

private lemma band_slice {G : ℂ → ℂ} {C ε : ℝ} {K : ℕ}
    (hC : 0 < C) (hc : Compare G C) (p : ParamBounds K ε)
    (hq : 0 < Q K) (hn : Count G K) (hf : ∀ x, (roots G K x (baseL K)).Finite)
    (y : X K) {T : X K → ℝ} (ht : Integrable T (μ K))
    (hp : ∀ x, T x ≤ ∑ l ∈ pairs K ε,
      energy G K (L K ε l.1 l.2) (draw K ε (Am16Twist.shift (Am16Twist.fresh K ε) (x,y)))) :
    (∫ x, T x ∂μ K) ≤
      (∑ l ∈ pairs K ε, (∫ x, val G K (L K ε l.1 l.2) 0 x ∂μ K)) +
        (M K ε:ℝ)^2 * ((10^14 + 10*C) * K * h K) := by
  let g := Am16Twist.drawNoise ε y
  let V := fun l : ℕ × ℕ => val G K (L K ε l.1 l.2) g
  let D := fun (l : ℕ × ℕ) (x : X K) =>
    ∑ j ∈ range K, diag K j (L K ε l.1 l.2) (f G K g x)
  have hk := p.geo_K_ge
  have hh : 1 ≤ h K := by linarith [p.h_ge]
  have hD (l) (hl : l ∈ pairs K ε) : Major (μ K) (D l) (10^14*K*h K) :=
    diag_major (by omega) hh hq (band_good hc p hl).1 hn hf g
  obtain ⟨U,hu,hint,hbound⟩ := major_sum (pairs K ε) D hD
  have hi (l) (hl : l ∈ pairs K ε) : Integrable (V l) (μ K) :=
    (band_good hc p hl).2.2.1 g
  have hj := integrable_finsetSum (pairs K ε) hi
  have hle : (∫ x, T x ∂μ K) ≤ ∫ x, (∑ l ∈ pairs K ε, V l x) + U x ∂μ K := by
    apply integral_mono_ae ht (hj.add hu)
    filter_upwards [hbound] with x hx
    refine (hp x).trans ?_
    simp only [band_shift_energy, sum_add_distrib]
    exact add_le_add le_rfl hx
  rw [integral_add hj hu, integral_finsetSum _ hi] at hle
  have hval (l) (hl : l ∈ pairs K ε) :
      (∫ x, V l x ∂μ K) ≤ (∫ x, val G K (L K ε l.1 l.2) 0 x ∂μ K) +
        C * (10 * (K:ℝ) * h K) := by
    have hcomp := (band_good hc p hl).2.2.2 g
    exact (sub_le_iff_le_add'.mp (hcomp.trans (mul_le_mul_of_nonneg_left (band_cost p) hC.le)))
  have hs := sum_le_sum hval
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hs
  refine hle.trans ((add_le_add hs hint).trans ?_)
  rw [show (pairs K ε).card = (M K ε)^2 by simp [pairs, sq], Nat.cast_pow]
  exact le_of_eq (by ring)

private lemma band_fubini {K : ℕ} {S : Ω K → ℝ} (hi : Integrable S (law K))
    (s : Finset ℕ) {B : ℝ}
    (hb : ∀ y : X K, Integrable (fun x => S (Am16Twist.shift s (x,y))) (μ K) →
      (∫ x, S (Am16Twist.shift s (x,y)) ∂μ K) ≤ B) :
    (∫ w, S w ∂law K) ≤ B := by
  let T : Ω K → ℝ := fun w => S (Am16Twist.shift s w)
  have ht : Integrable T ((μ K).prod (μ K)) :=
    (Am16Twist.shift_mp K s).integrable_comp_of_integrable hi
  have hle : (∫ y, ∫ x, T (x,y) ∂μ K ∂μ K) ≤ ∫ _y, B ∂μ K := by
    apply integral_mono_ae ht.integral_prod_right (integrable_const B)
    filter_upwards [ht.prod_left_ae] with y hy
    exact hb y hy
  rw [← integral_prod_symm T ht, integral_const, probReal_univ, one_smul] at hle
  rw [← Am16Twist.integral_shift s hi.aestronglyMeasurable]
  exact hle

private lemma band_absorb {m k r a b : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (he : 10^31*a*m ≤ r)
    (hb : m * (k*r^2 / 10^30) ≤ b + m^2 * (a*k*r)) :
    k*r^2 / 10^31 ≤ b / m := by
  rw [le_div_iff₀ hm]
  have hx := mul_le_mul_of_nonneg_right he (show 0 ≤ m*k*r by positivity)
  linarith only [hb, hx, show 0 ≤ m*k*r^2 by positivity]
theorem band_lower {G : ℂ → ℂ} {C ε : ℝ} (hG : LG G) (hC : 0 < C)
    (hc : Compare G C) (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, Count G K →
      (K:ℝ)*(h K)^2 / 10^31 ≤
        (∑ l ∈ pairs K ε, (∫ x, val G K (L K ε l.1 l.2) 0 x ∂μ K)) / (M K ε:ℝ) := by
  filter_upwards [eventually_params he he', eventually_cap_Q,
    projection_lower hG he he',
    eventually_mul_M_le_h (C := 10^31 * (10^14 + 10*C)) (by positivity) he he']
    with K p hq hp herr
  intro hn
  have hk := p.geo_K_ge
  have hf : ∀ x, (roots G K x (baseL K)).Finite := by
    apply (hc K (by omega) (baseL K) ?_ ?_).1
    · rw [baseL, add_sub_cancel_left]
    · rw [baseL, add_sub_cancel_left]
      linarith [p.h_ge, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  obtain ⟨S,hi,hmass,hpoint⟩ := hp hf
  have hq' : 0 < Q K := lt_of_lt_of_le (by norm_num) hq.2.2.2.2
  have hm : 0 < (M K ε:ℝ) := by exact_mod_cast p.M_pos
  refine band_absorb hm (Nat.cast_nonneg K) (by linarith [p.h_ge] : 0 ≤ h K) herr ?_
  refine (mul_le_mul_of_nonneg_left hmass hm.le).trans ?_
  rw [← integral_const_mul]
  apply band_fubini (hi.const_mul (M K ε:ℝ)) (Am16Twist.fresh K ε)
  intro y hy
  exact band_slice hC hc p hq' hn hf y hy
    (fun x => hpoint (Am16Twist.shift (Am16Twist.fresh K ε) (x,y)))

end V16
end
