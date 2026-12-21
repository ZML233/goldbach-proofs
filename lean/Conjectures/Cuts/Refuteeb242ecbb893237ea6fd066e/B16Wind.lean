import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Bessel
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Lower

noncomputable section
open V17 Finset MeasureTheory Filter
open scoped Classical
namespace V16

private def bwCoord (K j : ℕ) (z : ℂ) : ℝ :=
  10 * delta K * (z.re - center K j)

private def bwCoeff (G : ℂ → ℂ) (K j : ℕ) (x : X K) (z : ℂ) : ℂ :=
  ((ordZ G K x z : ℝ) * bump K j z : ℝ) * e (2 * h K * z.re)

private def bwAmp (G : ℂ → ℂ) (K j : ℕ) (x : X K) (l : ℕ) (z : ℂ) : ℂ :=
  bwCoeff G K j x z * (damp ((2 * h K + l * delta K) * z.im) : ℂ)

private lemma bwUnit (v : ℝ) : ‖e v‖ = 1 := Complex.norm_exp_I_mul_ofReal v

private lemma bwCoeff_le (G : ℂ → ℂ) (K j : ℕ) (x : X K) (z : ℂ) :
    ‖bwCoeff G K j x z‖ ≤ (ordZ G K x z : ℝ) := by
  rw [bwCoeff, norm_mul, bwUnit, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (bump_mem K j z).1)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (bump_mem K j z).2

private lemma bwAmp_zero (G : ℂ → ℂ) (K j : ℕ) (x : X K) (z : ℂ) :
    ‖bwAmp G K j x 0 z‖ ≤ 200 * (ordZ G K x z : ℝ) := by
  rw [bwAmp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 200]
  exact mul_le_mul (bwCoeff_le G K j x z)
    ((damp_abs_le _).trans (by norm_num)) (abs_nonneg _) (Nat.cast_nonneg _)

private lemma bwAmp_diff {G : ℂ → ℂ} {K m l : ℕ} {x : X K} {s : Finset ℂ} {z : ℂ}
    (j : ℕ) (hh : 10 ≤ h K) (hd₁ : 9/100 ≤ delta K) (hd₂ : delta K ≤ 1/10)
    (hq : 0 < Q K) (hqh : (Q K : ℝ) ≤ h K) (hs : covers G K x s)
    (hl : l ∈ range m) (hz : z ∈ s) :
    ‖bwAmp G K j x l z - bwAmp G K j x 0 z‖ ≤
      (m : ℝ) / Q K * (200 * (ordZ G K x z : ℝ)) := by
  have hp : 0 < (Q K : ℝ) := by positivity
  have hi := covers_im (by linarith : 1 ≤ h K) hs hz
  rw [abs_mul, abs_of_pos (by linarith : 0 < h K)] at hi
  have him : |z.im| ≤ 1 / (Q K : ℝ) := by
    rw [le_div_iff₀ hp, mul_comm]
    exact (mul_le_mul_of_nonneg_right hqh (abs_nonneg _)).trans hi
  have hl' : (l : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hl).le
  have hd : 0 ≤ delta K := by linarith
  have hlu : (l : ℝ) * delta K ≤ (m : ℝ) :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith : delta K ≤ 1)).trans hl'
  have herr : |(2 * h K + l * delta K) * z.im - 2 * h K * z.im| ≤ (m : ℝ) / Q K := by
    rw [add_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l:ℝ)*delta K)]
    exact (mul_le_mul hlu him (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
  simp only [bwAmp, Nat.cast_zero, zero_mul, add_zero, ← mul_sub, norm_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (ordZ G K x z : ℝ) * (50 * ((m : ℝ) / Q K)) :=
      mul_le_mul (bwCoeff_le G K j x z)
        ((damp_lip _ _).trans (mul_le_mul_of_nonneg_left herr (by norm_num)))
        (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (m : ℝ) / Q K * (50 * (ordZ G K x z : ℝ)) := by ring
    _ ≤ _ := by gcongr; norm_num

private lemma bwAtom (G : ℂ → ℂ) (K j : ℕ) (x : X K) (l : ℕ) (z : ℂ) :
    atom G K j x (2*h K + l*delta K) z =
      e (l*delta K*center K j) * (e ((l:ℝ)/10 * bwCoord K j z) * bwAmp G K j x l z) := by
  have he (u v : ℝ) : e (u+v) = e u * e v := by
    simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hf : (2*h K + l*delta K) * z.re =
      (l*delta K*center K j + (l:ℝ)/10 * bwCoord K j z) + 2*h K*z.re := by
    unfold bwCoord
    ring
  rw [atom, exp_decompose, hf, he, he, bwAmp, bwCoeff, damp]
  push_cast
  ring

private lemma bwWindow {G : ℂ → ℂ} {K j l : ℕ} {x : X K} {s : Finset ℂ}
    (hk : 1000 ≤ K) (hh : 10 ≤ h K) (hs : covers G K x s)
    (hl : 10 ≤ (l:ℝ)*delta K) :
    ‖Am17.window G K (2*h K + l*delta K) j x‖ =
      ‖∑ z ∈ s with |z.re - center K j| ≤ lam K,
        e ((l:ℝ)/10 * bwCoord K j z) * bwAmp G K j x l z‖ := by
  have hp : 0 < lam K := by linarith [(geo_lam_bounds (by omega : 0 < K)).1]
  rw [window_eq (by linarith : 1 ≤ h K) hs (by unfold baseL; linarith)]
  have ht : (∑ z ∈ s, atom G K j x (2*h K + l*delta K) z) =
      e (l*delta K*center K j) * ∑ z ∈ s with |z.re - center K j| ≤ lam K,
        e ((l:ℝ)/10 * bwCoord K j z) * bwAmp G K j x l z := by
    rw [mul_sum]
    symm
    refine (sum_congr rfl (fun z _ => (bwAtom G K j x l z).symm)).trans ?_
    refine sum_subset (filter_subset _ _) ?_
    intro z hz hnot
    have hfar : ¬ |z.re - center K j| ≤ lam K := fun h => hnot (mem_filter.mpr ⟨hz, h⟩)
    have hb : bump K j z = 0 := by
      unfold bump
      dsimp only
      rw [ite_eq_right]
      rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
      linarith
    simp [atom, hb]
  rw [ht, norm_mul, bwUnit, one_mul]

private lemma bwCell {K j : ℕ} {z : ℂ} {r : ℤ}
    (hd₁ : 9/100 ≤ delta K) (hq : 0 < Q K)
    (hr : Am16.Bessel.cell (Q K) 0 (bwCoord K j z) = r) :
    |z.re - (center K j + 2*Real.pi*r/(delta K*Q K))| ≤ 100*d K := by
  have hp : 0 < (Q K : ℝ) := by positivity
  have hd : 0 < delta K := by linarith
  obtain ⟨h₁, h₂⟩ := (Am16.Bessel.cell_interval hq _ _ r).mp hr
  rw [zero_add, div_le_iff₀ hp, bwCoord] at h₁
  rw [zero_add, lt_div_iff₀ hp, bwCoord] at h₂
  have hn : 0 ≤ z.re - (center K j + 2*Real.pi*r/(delta K*Q K)) := by
    rw [sub_nonneg, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith only [h₁]
  rw [abs_of_nonneg hn, d, ← div_eq_mul_inv]
  field_simp
  linarith only [h₂, hd₁, Real.pi_lt_four]

private lemma bwMass {G : ℂ → ℂ} {K j : ℕ} {x : X K} {s : Finset ℂ}
    (hd₁ : 9/100 ≤ delta K) (hq : 0 < Q K) (r : ℤ) :
    (Am16.Bessel.cellMass (Q K) 0 (s.filter (fun z => |z.re - center K j| ≤ lam K))
      (bwCoord K j) (fun z => 200 * (ordZ G K x z : ℝ)) r)^2 ≤
    200^2 * (∑ z ∈ s with |z.re - (center K j + 2*Real.pi*r/(delta K*Q K))| ≤ 100*d K,
      (ordZ G K x z:ℝ))^2 := by
  rw [← mul_pow, Am16.Bessel.cellMass]
  apply pow_le_pow_left₀ (sum_nonneg fun z _ => by positivity)
  rw [mul_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => by positivity)
  intro z hz
  obtain ⟨hz', hr⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz').1, bwCell hd₁ hq hr⟩

set_option maxHeartbeats 800000 in
theorem baseline_window_energy {G : ℂ → ℂ} {K j m : ℕ} {x : X K} {s : Finset ℂ}
    (hk : 1000 ≤ K) (_hj : j < K) (hh : 10 ≤ h K)
    (hd₁ : 9/100 ≤ delta K) (hd₂ : delta K ≤ 1/10)
    (hm : 0 < m) (hq : 9*m < Q K) (hscale : m^3 ≤ Q K^2)
    (hqh : (Q K : ℝ) ≤ h K) (hs : covers G K x s) :
    ∑ l ∈ (range m).filter (fun l : ℕ => 10 ≤ (l:ℝ)*delta K),
      ‖Am17.window G K (2*h K + l*delta K) j x‖^2 ≤
    10^10 * (Q K : ℝ) * ∑ r ∈ grid (Q K),
      (∑ z ∈ s with |z.re - (center K j + 2*Real.pi*r/(delta K*Q K))| ≤ 100*d K,
        (ordZ G K x z:ℝ))^2 := by
  have hq0 : 0 < Q K := by omega
  let S := s.filter (fun z => |z.re - center K j| ≤ lam K)
  let b := fun z => 200 * (ordZ G K x z : ℝ)
  let A := bwAmp G K j x
  let T := fun l : ℕ => ‖∑ z ∈ S, e ((l:ℝ)/10 * bwCoord K j z) * A l z‖^2
  let N := fun r : ℤ =>
    (∑ z ∈ s with |z.re - (center K j + 2*Real.pi*r/(delta K*Q K))| ≤ 100*d K,
        (ordZ G K x z:ℝ))^2
  have hcoord : ∀ z ∈ S, |bwCoord K j z - 0| ≤ 6 := by
    intro z hz
    have hd : 0 < delta K := by linarith
    rw [sub_zero, bwCoord, abs_mul, abs_of_pos (by positivity : 0 < 10 * delta K)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : 10 * delta K ≤ 1)).trans
      ((mem_filter.mp hz).2.trans (geo_lam_bounds (by omega : 0 < K)).2)
  calc
    _ = ∑ l ∈ (range m).filter (fun l : ℕ => 10 ≤ (l:ℝ)*delta K), T l := by
      refine sum_congr rfl fun l hl => ?_
      exact congrArg (fun u : ℝ => u^2) (bwWindow (j := j) hk hh hs (mem_filter.mp hl).2)
    _ ≤ ∑ l ∈ range m, T l :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ 164 * (Q K : ℝ) * ∑ r ∈ grid (Q K),
        (Am16.Bessel.cellMass (Q K) 0 S (bwCoord K j) b r)^2 := by
      exact Am16.Bessel.window_energy hm.ne' hq hscale 0 S (bwCoord K j) b A (A 0)
        hcoord (fun z _ => bwAmp_zero G K j x z)
        (fun _ hl _ hz => bwAmp_diff j hh hd₁ hd₂ hq0 hqh hs hl (mem_filter.mp hz).1)
    _ ≤ 164 * (Q K : ℝ) * ∑ r ∈ grid (Q K), 200^2 * N r := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (by positivity)
      exact bwMass (G := G) (j := j) (s := s) (x := x) hd₁ hq0 r
    _ = (164 * 200^2) * (Q K : ℝ) * ∑ r ∈ grid (Q K), N r := by
      rw [← mul_sum]
      ring
    _ ≤ 10^10 * (Q K : ℝ) * ∑ r ∈ grid (Q K), N r := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _)

end V16
end
