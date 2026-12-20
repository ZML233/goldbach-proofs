import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcSieveStop
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcRoundCRT

/-!
Comparison of a sifted weighted sum with its predicted density times
the original sum. At the leaves, the congruence modulo the selected
prime product can be averaged against a periodic sequence.
-/

namespace GN06.Arc.Sieve

open Finset
open GN06.Centers (modulus)
noncomputable section

variable {R S : Finset ℕ} {j M d : ℕ} {B : ℝ} {A : ℕ → ℂ}

def twist (A : ℕ → ℂ) (β : ℝ) (n : ℕ) := A n * phase (n*β)

theorem twist_norm (ha : ∀ n, ‖A n‖ ≤ B) (β : ℝ) (n : ℕ) : ‖twist A β n‖ ≤ B := by
  rw [twist, norm_mul, phase_norm, mul_one]
  exact ha n

theorem Band.leaf (hs : Band S j) (hd : 0 < d) (hD : (modulus S).Coprime d)
    (hm : (modulus S).Coprime M) (ha : Function.Periodic A d)
    (hb : ∀ n, ‖A n‖ ≤ B) (hB : 0 ≤ B) (r J : ℕ) (β : ℝ) :
    ‖dev J (fun n => r+M*n) (twist A β) ∅ S‖ ≤ 16*B*d*(1+(J:ℝ)*|β|) := by
  have he : sift J (fun n => r+M*n) (twist A β) ∅ S =
      ∑ n ∈ range J, if modulus S ∣ r+M*n then A n * phase (n*β) else 0 := by
    unfold sift
    apply sum_congr rfl
    intro n _
    simp [hs.test, twist]
  rw [dev,he,show clean ∅ = 1 by simp [clean],Complex.ofReal_one,one_mul,den,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,one_div,mul_comm
      (modulus S : ℂ)⁻¹,← div_eq_mul_inv]
  exact round_thin_sharp hd hs.pos hD hm ha hb hB r J β

theorem Band.all_branches (hr : Band R j) (hj : 5 ≤ j) (hd : 0 < d)
    (hD : ∀ p ∈ R, ¬p ∣ d) (hm : ∀ p ∈ R, ¬p ∣ M) (ha : Function.Periodic A d)
    (hb : ∀ n, ‖A n‖ ≤ B) (hB : 0 ≤ B) (r J : ℕ) (β : ℝ) (b : ℕ) :
    ‖dev J (fun n => r+M*n) (twist A β) R ∅‖ ≤
      (height j : ℝ) * (16*B*d*(1+(J:ℝ)*|β|)) +
      2*(J:ℝ)*B * (((2:ℝ)^160)^(2^b : ℕ) / (2:ℝ)^(b*j)) := by
  let E := 16*B*d*(1+(J:ℝ)*|β|)
  let V := 2*(J:ℝ)*B
  have hE : 0 ≤ E := by unfold E; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hBE : B ≤ E := by
    have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rw [show E = B * (16*d*(1+(J:ℝ)*|β|)) by unfold E; ring]
    exact le_mul_of_one_le_right hB (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd') (le_add_of_nonneg_right (by positivity)))
  refine le_trans ?_ (hr.budget hj b hE hV)
  apply truncate (charge_nonneg hE hV)
  · intro S hs hsj
    have h := hr.subset hs
    have hc : E ≤ charge j E V S := by
      rw [charge, ite_eq_left hsj]
      apply le_add_of_nonneg_right
      split
      · exact mul_nonneg hV (den_nonneg S)
      · exact le_rfl
    exact (h.leaf hd (h.coprime (fun p ht => hD p (hs ht)))
      (h.coprime (fun p ht => hm p (hs ht))) ha hb hB r J β).trans hc
  · intro S hs hsj Q hq
    rw [charge, ite_eq_left hsj.le, ite_eq_left hsj]
    have h := hr.subset hs
    exact (h.stop (hr.subset hq) (h.coprime (fun p ht => hm p (hs ht)))
      (twist_norm hb β) hB r J).trans (add_le_add_left hBE _)

private theorem reorder (H B d J v c t : ℝ) :
    H * (16*B*d*v) + 2*J*B*(c/t) = B * (J*(2*c/t) + H*16*d*v) := by ring

private theorem room (hj : 5 ≤ j) : (height j : ℝ) * 16 ≤ (2:ℝ)^(4096*j*j) := by
  rw [height, Nat.cast_pow, Nat.cast_ofNat, show (16:ℝ) = 2^4 by norm_num, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

theorem Band.discrepancy (hr : Band R j) (hj : 5 ≤ j) (hd : 0 < d)
    (hD : ∀ p ∈ R, ¬p ∣ d) (hm : ∀ p ∈ R, ¬p ∣ M) (ha : Function.Periodic A d)
    (hb : ∀ n, ‖A n‖ ≤ B) (hB : 0 ≤ B) (r J : ℕ) (β : ℝ) (b : ℕ) :
    ‖dev J (fun n => r+M*n) (twist A β) R ∅‖ ≤
      B * ((J:ℝ) * (2 * ((2:ℝ)^160)^(2^b : ℕ) / (2:ℝ)^(b*j)) +
        (2:ℝ)^(4096*j*j)*d*(1+(J:ℝ)*|β|)) := by
  apply (hr.all_branches hj hd hD hm ha hb hB r J β b).trans
  rw [reorder]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (room hj) (Nat.cast_nonneg _))
      (by positivity)) _) hB

end
end GN06.Arc.Sieve
