import Conjectures.TriangleLogSaving.SI16V2.Rescale
import Conjectures.TriangleLogSaving.SI16V2.WaveRecovery

/- The interval is now the fixed box in IX6. A single recovered mode has
enough correlation to apply the fixed-parameter mean value theorem. -/

namespace Sixteen
open Real Finset
open scoped ComplexConjugate
noncomputable section

def Big (P : ℕ) (a : ℕ → ℂ) :=
  (1/2:ℝ)*(box P).card ≤ ‖∑ k ∈ box P, a k‖

lemma box_len (P : ℕ) : (1/4:ℝ)*P ≤ (box P).card := by
  have hh : P ≤ 4*(box P).card := by
    unfold box
    rw [Nat.card_Icc]
    omega
  have hr : (P:ℝ) ≤ 4*(box P).card := by exact_mod_cast hh
  linarith

lemma coherent {P : ℕ} {a : ℕ → ℂ} (hp : 1 ≤ P) (ha : UnitCM a)
    (b : ℝ) (he : (∑ k ∈ box P, ‖a k - E b‖^2) ≤ (box P).card) : Big P a := by
  have h := Complex.re_le_norm (conj (∑ k ∈ box P, a k) * E b)
  rw [norm_mul,RCLike.norm_conj,en,mul_one,map_sum,sum_mul,Complex.re_sum] at h
  have hid (k) (hk : k ∈ box P) := defect_id (a k) (E b) (ha.unit _ (box_data hp hk).1) (en _)
  rw [sum_congr rfl hid,sum_sub_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] at he
  unfold Big
  linarith only [he,h]

lemma remove_phase {P k : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ k) (a : ℕ → ℂ) (b σ : ℝ) :
    ‖twist a σ k - E (b-σ*log P)‖ = ‖a k-E (b+σ*coord P k)‖ := by
  have h : E (b+σ*coord P k)*E (-σ*log k) = E (b-σ*log P) := by
    rw [← ea,coord,log_div (by positivity) (by positivity)]
    congr 1
    ring
  rw [twist,← h,← sub_mul,norm_mul,en,mul_one]

lemma recover_mean {P : ℕ} {a : ℕ → ℂ} {φ : ℝ → ℝ} (hp : 1 ≤ P) (ha : UnitCM a)
    (b σ : ℝ)
    (hn : (∑ k ∈ box P, noise P a φ k) ≤ (1/32:ℝ)*P)
    (hf : (∑ k ∈ box P, ‖E (φ (coord P k))-E (b+σ*coord P k)‖^2) ≤ (1/32:ℝ)*P) :
    Big P (twist a σ) := by
  apply coherent hp (ha.tw σ) (b-σ*log P)
  have he (k) (hk : k ∈ box P) : ‖twist a σ k - E (b-σ*log P)‖^2 ≤
      2*noise P a φ k + 2*‖E (φ (coord P k))-E (b+σ*coord P k)‖^2 := by
    rw [remove_phase hp (box_data hp hk).1,noise]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _
      (E (φ (coord P k))) _) 2).trans
    nlinarith only [sq_nonneg (‖a k - E (φ (coord P k))‖ -
      ‖E (φ (coord P k)) - E (b+σ*coord P k)‖)]
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [hn,hf,box_len P,Nat.cast_nonneg (α := ℝ) P]

lemma recovery :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ 16 ≤ N ∧
    ∀ P ≥ N, ∀ (φ : ℝ → ℝ) (a : ℕ → ℂ), Tame φ P → UnitCM a →
      (∑ k ∈ box P, noise P a φ k) ≤ ε*P →
      ∃ σ : ℝ, |σ| ≤ 5*P ∧ Big P (twist a σ) := by
  obtain ⟨η,hη,N,hN,hrec⟩ := SixteenWave.Wave.phase_recovery (1/32) (by norm_num)
  refine ⟨min η (1/32),N,by positivity,hN,?_⟩
  intro P hp φ a ht ha h
  have h₁ := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg P))
  have h₂ := h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg P))
  have hs : SixteenWave.Wave.Smooth φ P := by
    refine ⟨ht.1,fun x _ y _ => (ht.2.2 x y).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) P]) (abs_nonneg _)
  have he : (∑ k ∈ SixteenWave.Primes.box P, SixteenWave.Wave.noise φ a P k) ≤ η*P := by
    refine le_trans (le_of_eq ?_) h₁
    apply sum_congr rfl
    intro k hk
    rw [SixteenWave.Wave.noise,ite_eq_left hk]
    rfl
  obtain ⟨σ,b,hσ,hfit⟩ := hrec P hp φ hs a ⟨ha.unit,ha.mul⟩ he
  refine ⟨σ,?_,recover_mean (by omega) ha b σ h₂ hfit⟩
  linarith only [abs_sub_abs_le_abs_sub σ (deriv φ 0),hσ,ht.2.1]

end
end Sixteen
