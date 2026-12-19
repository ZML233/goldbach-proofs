import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace QuarterFifth.Mass12
open Finset
open scoped Classical
noncomputable section

def lost (N q : ℕ) (c : ℕ → ℝ) :=
  ∑ n ∈ Icc 1 N with ¬n.Coprime q, c n

theorem loss12 (N q B : ℕ) (hq : 0 < q) (hb : 0 < B)
    (c : ℕ → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (hc : ∀ n ∈ Icc 1 N, c n ≤ K)
    (hr : ∀ n ∈ Icc 1 N, c n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → B ≤ p) :
    lost N q c ≤ (q.primeFactors.card : ℝ) * ((N/B : ℕ) * K) := by
  let f := fun p n : ℕ => if B ≤ p ∧ p ∣ n then K else 0
  have hf (p n : ℕ) : 0 ≤ f p n := by unfold f; split <;> simp [hk]
  unfold lost
  rw [sum_filter]
  refine le_trans (b := ∑ n ∈ Icc 1 N, ∑ p ∈ q.primeFactors, f p n) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    split
    next h =>
      by_cases hz : c n = 0
      · rw [hz]
        exact sum_nonneg fun p _ => hf p n
      obtain ⟨p,hp,hpn,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hm := Nat.mem_primeFactors.mpr ⟨hp,hpq,hq.ne'⟩
      refine le_trans ?_ (single_le_sum (f := fun p => f p n) (fun p _ => hf p n) hm)
      simpa [f, hr n hn hz p hp hpn, hpn] using hc n hn
    next => exact sum_nonneg fun p _ => hf p n
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => ((N/B : ℕ) : ℝ)*K) ?_) (by simp)
  intro p hp
  let T := (Icc 1 N).filter fun n => B ≤ p ∧ p ∣ n
  have hs : T ⊆ (Icc 1 (N/B)).image (fun i => p*i) := by
    intro n hn
    obtain ⟨hn,hbp,⟨i,rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    refine mem_image.mpr ⟨i,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hb).mpr ?_⟩,rfl⟩
    · by_contra! hi
      simp [show i = 0 by omega] at h1
    · rw [mul_comm]
      exact (Nat.mul_le_mul_right i hbp).trans h2
  have ht : T.card ≤ N/B := by
    simpa using (card_le_card hs).trans card_image_le
  unfold f
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hk

def total (N : ℕ) (c : ℕ → ℝ) := ∑ n ∈ Icc 1 N, c n
def reduced (N q : ℕ) (c : ℕ → ℝ) := ∑ n ∈ Icc 1 N with n.Coprime q, c n

theorem transfer12 (N B : ℕ) (hb : 0 < B) (T : Finset ℕ)
    (c A w : ℕ → ℝ) (K L E : ℝ) (hk : 0 ≤ K)
    (hc : ∀ n ∈ Icc 1 N, c n ≤ K)
    (hn : ∀ n ∈ Icc 1 N, 0 ≤ c n)
    (hr : ∀ n ∈ Icc 1 N, c n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → B ≤ p)
    (hq : ∀ q ∈ T, 0 < q) (hw : ∀ q ∈ T, 0 ≤ w q)
    (hl : ∑ q ∈ T, w q * q.primeFactors.card ≤ L)
    (he : ∑ q ∈ T, |A q - w q * reduced N q c| ≤ E) :
    ∑ q ∈ T, |A q - w q * total N c| ≤ E + L * ((N/B : ℕ) * K) := by
  refine le_trans ?_ (add_le_add he (mul_le_mul_of_nonneg_right hl (by positivity)))
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q h => ?_
  have ht : reduced N q c + lost N q c = total N c :=
    sum_filter_add_sum_filter_not (Icc 1 N) (fun n : ℕ => n.Coprime q) c
  have hp : 0 ≤ lost N q c :=
    sum_nonneg fun n h' => hn n (mem_filter.mp h').1
  rw [← ht, mul_add, ← sub_sub, mul_assoc]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg (mul_nonneg (hw q h) hp)]
  exact mul_le_mul_of_nonneg_left (loss12 N q B (hq q h) hb c K hk hc hr) (hw q h)

#print axioms loss12
#print axioms transfer12
end
end QuarterFifth.Mass12
