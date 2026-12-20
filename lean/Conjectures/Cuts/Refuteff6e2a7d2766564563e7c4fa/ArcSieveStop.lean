import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcSieveBudget
import Mathlib.Data.Nat.Cast.Order.Field

/-!
A branch stopped at depth j has at most J / h + 1 contributing
indices, where h is the product of its j primes. Neither cancellation
nor coprimality with a phase denominator is used here.
-/

namespace GN06.Arc.Sieve

open Finset GN06.Segments
open GN06.Centers (modulus)
noncomputable section

variable {R S Q : Finset ℕ} {j M r J h : ℕ} {B : ℝ} {A : ℕ → ℂ}

theorem Band.coprime (hr : Band R j) (hm : ∀ p ∈ R, ¬p ∣ M) :
    (modulus R).Coprime M :=
  Nat.Coprime.prod_left fun p ht => (hr p ht).1.coprime_iff_not_dvd.mpr (hm p ht)

theorem Band.test (hr : Band R j) (v : ℕ) :
    (∀ p ∈ R, p ∣ v) ↔ modulus R ∣ v := by
  simpa only [Nat.modEq_zero_iff_dvd] using
    (GroupSieve.mod_product_iff (u := v) (v := 0) (fun p ht => (hr p ht).1)).symm

private theorem residue_count (hm : h.Coprime M) (r J : ℕ) :
    (((range J).filter (fun n => h ∣ r+M*n)).card : ℝ) ≤ (J:ℝ) / h + 1 := by
  have hn : ((range J).filter (fun n => h ∣ r+M*n)).card ≤ (range (J/h+1)).card := by
    apply card_le_card_of_injOn (fun n => n/h)
    · intro n ht
      have hl := (mem_range.mp (mem_filter.mp ht).1).le
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl))
    · intro i hi k hk he
      have ht := (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hk).2).symm
      have hr := Nat.ModEq.cancel_left_of_coprime hm (ht.add_left_cancel' r)
      exact (Nat.mod_add_div i h).symm.trans
        ((congrArg₂ Nat.add hr (congrArg (fun t => h*t) he)).trans (Nat.mod_add_div k h))
  rw [card_range] at hn
  refine (Nat.cast_le.mpr hn).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le 1

private theorem sum_bound {I : Finset ℕ} (ha : ∀ n, ‖A n‖ ≤ B) :
    ‖∑ n ∈ I, A n‖ ≤ (I.card:ℝ)*B := by
  apply (norm_sum_le ..).trans
  exact (sum_le_sum (fun n _ => ha n)).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem Band.sift_bound (hs : Band S j) (hm : (modulus S).Coprime M)
    (ha : ∀ n, ‖A n‖ ≤ B) (hB : 0 ≤ B) (r J : ℕ) (Q : Finset ℕ) :
    ‖sift J (fun n => r+M*n) A Q S‖ ≤ ((J:ℝ)*den S + 1)*B := by
  unfold sift
  rw [← sum_filter]
  apply (sum_bound ha).trans
  refine mul_le_mul_of_nonneg_right ?_ hB
  rw [den, ← mul_div_assoc, mul_one]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (residue_count hm r J)
  intro n hn
  obtain ⟨ht,_,hs'⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨ht, (hs.test _).mp hs'⟩

theorem Band.stop (hs : Band S j) (hq : Band Q j) (hm : (modulus S).Coprime M)
    (ha : ∀ n, ‖A n‖ ≤ B) (hB : 0 ≤ B) (r J : ℕ) :
    ‖dev J (fun n => r+M*n) A Q S‖ ≤ B + 2*(J:ℝ)*B*den S := by
  have hn := den_nonneg S
  have ht : ‖∑ n ∈ range J, A n‖ ≤ (J:ℝ)*B := by
    simpa only [card_range] using sum_bound (I := range J) ha
  have hmain :
      ‖(clean Q : ℂ) * (den S : ℂ) * ∑ n ∈ range J, A n‖ ≤ den S * (J*B) := by
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hq.clean_pos,abs_of_nonneg hn]
    exact mul_le_mul (mul_le_of_le_one_left hn hq.clean_le) ht (norm_nonneg _) hn
  unfold dev
  refine (norm_sub_le ..).trans ((add_le_add (hs.sift_bound hm ha hB r J Q) hmain).trans_eq ?_)
  ring

end
end GN06.Arc.Sieve
