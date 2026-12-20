import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Ranges

open ProductiveT70
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

def phis (W X m : ℕ) (r s : Bool) (a : ℕ) :=
  ∑ p ∈ pairs W X r s,
    Phi (cutZ (paramX m X)) (cutU (paramX m X)) (cutU (paramX m X))
      (nq (signed r s) a (p.1*p.2))

def upperLast (X : ℕ) := ⌊1.1 * lastBase X⌋₊

variable {W m X b : ℕ} {r s : Bool} {a : Fin m → ℕ}

lemma phis_row (W X m a : ℕ) (r s : Bool) :
    phis W X m r s a =
      ∑ b ∈ firstSet W X r,
        phiRow W (a*b) ⌊lastBase X⌋₊ (upperLast X) s (signed r s)
          (cutZ (paramX m X)) (cutU (paramX m X)) := by
  rw [phis,pairs,sum_product]
  apply sum_congr rfl
  intro b _
  unfold phiRow
  apply sum_congr rfl
  intro q _
  simp only [nq,Nat.cast_mul,mul_assoc]

lemma mk_frame (hW : 2 ≤ W) (h2 : 2 ∣ W) (h3 : 3 ∣ W) (H : Regime m X)
    (ha : a ∈ boxW W m (Real.log X)) (hb : b ∈ firstSet W X r) :
    Frame W (mult a*b) ⌊lastBase X⌋₊ (upperLast X) r
      (paramX m X) (2*lastBase X) (cutU (paramX m X)) := by
  have hl : 0 ≤ lastBase X := by linarith [H.large]
  obtain ⟨hp,hbmod,hb',_⟩ := firstSet_mem hb
  have hb₂ := prime_cop hp (H.hsmall.trans_lt hb')
  refine ⟨hW,?_,(mult_odd hW h2 ha).mul_left hb₂,?_,?_,?_,H.par,H.u_range.1,H.u_range.2,?_⟩
  · rw [Nat.mul_mod,mult_res hW ha,one_mul,Nat.mod_mod,hbmod]
  · exact Nat.le_floor (by simpa using H.large)
  · exact Nat.floor_mono (by linarith : lastBase X ≤ 1.1*lastBase X)
  · exact (Nat.floor_le (show 0 ≤ 1.1 * lastBase X by positivity)).trans (by linarith)
  · intro q h₁ h₂
    have hq := (Nat.floor_lt hl).mp h₁
    have hq' := (Nat.cast_le.mpr h₂).trans (Nat.floor_le (show 0 ≤ 1.1*lastBase X by positivity))
    obtain ⟨hu,hv⟩ := scaled_product H hb hq hq'
    have h := boxW_sub hW h3 ha
    obtain ⟨_,ht,hw⟩ := output_bounds H (mult_pos H.hm H.hL h) (mult_le H.hm H.hL h) hu hv
    rw [Nat.cast_mul,mul_assoc]
    exact ⟨hw,ht⟩

lemma first_card (H : Regime m X) (W : ℕ) (r : Bool) :
    ((firstSet W X r).card:ℝ) ≤ 2 * firstBase X := by
  have h : (firstSet W X r).card ≤ ⌊1.1*firstBase X⌋₊ := by
    unfold firstSet band ps
    refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
    rw [Nat.card_Ioc]
    omega
  have hp := H.hsmall
  exact (Nat.cast_le.mpr h).trans ((Nat.floor_le (by linarith)).trans (by linarith))

def typeIBudget (D : ℝ) (X : ℕ) :=
  4 * D * (X:ℝ) / Real.log X ^ 10

lemma local_to_phis (loc : LocalEstimate)
    (hW : 2 ≤ W) (h2 : 2 ∣ W) (h3 : 3 ∣ W) (hm : 1 ≤ m) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a ∈ boxW W m (Real.log X), ∀ r : Bool,
        |phis W X m r r (mult a) - phis W X m r (!r) (mult a)| ≤ typeIBudget D X := by
  obtain ⟨D,hD,H⟩ := loc W hW
  refine ⟨D,hD,?_⟩
  filter_upwards [(par_tends m).eventually H,regime_eventually hm,par_log m]
    with X hloc h hl
  intro a ha r
  have ha' := boxW_sub hW h3 ha
  have hma := mult_pos hm h.hL ha'
  have hcut := (mult_le hm h.hL ha').trans h.hcut
  have hL : 0 < Real.log X := by linarith [h.hL]
  have hY : 0 < 2 * lastBase X := by linarith [h.large]
  rw [phis_row,phis_row,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _b ∈ firstSet W X r, D * (2*lastBase X) / Real.log X ^ 10)
  · apply sum_le_sum
    intro b hb
    have hf := mk_frame hW h2 h3 h ha hb
    obtain ⟨hp,_,hb',_⟩ := firstSet_mem hb
    have H₀ := hloc _ h.hpow _ _ _ _ r hf hma hcut hp (h.hmob.trans_lt hb')
    have hr : signed r r = -2 := by simp [signed]
    have hs : signed r (!r) = 2 := by cases r <;> simp [signed]
    rw [hr,hs]
    exact H₀.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hL.le hl.1 _))
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (first_card h W r) (by positivity :
      0 ≤ D * (2 * lastBase X) / Real.log X ^ 10)).trans ?_
    unfold typeIBudget
    exact le_of_eq (by rw [← h.prod]; ring)

end OppositeT75
