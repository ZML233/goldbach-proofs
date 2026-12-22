import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovRaw
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovCollision

-- Adapted from allezgavin, RoughAsymmetricMaximalSiftedCovariance.Scale (Codex, GPT-6.3-Astra and GPT-6.2-Sol).
noncomputable section
open Finset
open scoped Classical
namespace QCov

variable {N U V R d : ℕ} {η : ℝ}

def err₁ (N : ℕ) (η : ℝ) := δ η / η^2 + A N^3 * (E N η + 1 / z N η)
def err₂ (N : ℕ) (η : ℝ) := δ η / η^4 + A N^10 * (E N η + 1 / Real.sqrt (z N η))
def gain (N : ℕ) := L N ^ 2 / (S N * N)
def rem₁ (N : ℕ) (η C : ℝ) := (N.divisors.card:ℝ) * (X N η + C * A N * X N η)
def rem₂ (N : ℕ) (η C : ℝ) := (N.divisors.card:ℝ) *
  (X N η ^ 2 + 2 * X N η * (C * A N * X N η))

theorem mr (h : B N η) {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ M N η d ∧ M N η d ≤ L N / d := by
  have hl := lp h
  have hn := nr h
  have hm : ((((Ico 1 N).filter (fun n => ok N η n ∧ d ∣ n)).card):ℝ) ≤ (N:ℝ)/d := by
    have hs : (Ico 1 N).filter (fun n => ok N η n ∧ d ∣ n) ⊆ (Icc 1 N).filter (d ∣ ·) :=
      fun _ a => mem_filter.mpr ⟨Ico_subset_Icc_self (mem_filter.mp a).1,(mem_filter.mp a).2.2⟩
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    simpa using ReflectedTail.mult_bound (N := N) hd (fun _ => 1) (fun _ => zero_le_one)
      ((N:ℝ)/d) (by simpa [Nat.card_Icc] using (Nat.cast_div_le (α := ℝ) (m := N) (n := d)))
  unfold M
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L N/N)).trans ?_⟩
  exact le_of_eq (by field_simp)

theorem coarse (h : B N η) (hr : R ≤ N) :
    (∑ d ∈ D N η R, F N η d) ≤ A N ^ 2 ∧
    (∑ d ∈ D N η R, M N η d) ≤ A N ^ 2 := by
  have hl := lp h
  have hh : (∑ d ∈ D N η R, L N / d) ≤ A N^2 := by
    simp only [div_eq_mul_inv, ← mul_sum]
    rw [sq]
    exact mul_le_mul (by unfold A; linarith) (recD h hr)
      (sum_nonneg fun _ _ => by positivity) (ap h).le
  exact ⟨(sum_le_sum (fun d _ => (frange h d).2)).trans hh,
    (sum_le_sum (fun _ a => (mr h (dmem a).1).2)).trans hh⟩

theorem prodLevel (h : B N η) (ha : adm N η U V) : (U:ℝ)*V * X N η^4 ≤ N := by
  refine (mul_le_mul_of_nonneg_right ha.2.2 (by positivity : 0 ≤ X N η^4)).trans ?_
  unfold X
  rw [← Real.rpow_mul_natCast (nr h).le, ← Real.rpow_add (nr h)]
  push_cast
  rw [show (1:ℝ) - 4*Real.sqrt η + Real.sqrt η*4 = 1 by ring, Real.rpow_one]

theorem ranges (h : B N η) (ha : adm N η U V) : U ≤ N ∧ V ≤ N ∧
    ((max U V:ℕ):ℝ) ≤ (U:ℝ)*V := by
  have hu : (1:ℝ) ≤ U := by exact_mod_cast ha.1
  have hv : (1:ℝ) ≤ V := by exact_mod_cast ha.2.1
  have hp := prodLevel h ha
  have hx : 1 ≤ X N η^4 := one_le_pow₀ (x1 h)
  have hb := (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ U* (V:ℝ)) hx).trans hp
  have lu := le_mul_of_one_le_right (Nat.cast_nonneg U) hv
  have lv := le_mul_of_one_le_left (Nat.cast_nonneg V) hu
  exact ⟨by exact_mod_cast lu.trans hb,by exact_mod_cast lv.trans hb,
    by rw [Nat.cast_max]; exact max_le lu lv⟩

theorem level (h : B N η) (ha : adm N η U V) :
    (U:ℝ)*V * ((N.divisors.card:ℝ) * X N η^2) ≤ E N η * N := by
  have hn := nr h
  have hx : 0 < X N η := zero_lt_one.trans_le (x1 h)
  have he : E N η = (N.divisors.card:ℝ) / X N η^2 := by
    unfold E X
    rw [← Real.rpow_mul_natCast hn.le]
    push_cast
    rw [mul_comm (Real.sqrt η)]
  rw [he, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < X N η^2)]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (prodLevel h ha) (Nat.cast_nonneg N.divisors.card))

theorem scale_one (h : B N η) (ha : adm N η U V) (hr : R ≤ max U V) {C : ℝ} (hc : 1 ≤ C) :
    ((D N η R).card:ℝ) * (L N / N * rem₁ N η C) ≤
      (1+C) * A N^3 * E N η := by
  have hn := nr h
  have hx : 0 < X N η := zero_lt_one.trans_le (x1 h)
  have hl := lp h
  have ht := ap h
  have hc0 := zero_lt_one.trans_le hc
  have hd := (dcard N R η).trans ((Nat.cast_le.mpr hr).trans (ranges h ha).2.2)
  have hy : X N η + C * A N * X N η ≤ (1+C) * A N * X N η^2 := by
    rw [← one_mul (X N η), one_mul]
    have htt := mul_le_mul_of_nonneg_right (a1 h) hx.le
    have hh := mul_le_mul_of_nonneg_left (show X N η ≤ X N η ^ 2 by nlinarith [x1 h])
      (show 0 ≤ (1+C)*A N by positivity)
    linarith only [htt,hh]
  have hb : L N * A N ≤ A N^3 :=
    (mul_le_mul_of_nonneg_right (by unfold A; linarith : L N ≤ A N) ht.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ (a1 h) (by decide))
  unfold rem₁
  calc
    _ ≤ (U:ℝ)*V * (L N / N * ((N.divisors.card:ℝ) * ((1+C) * A N * X N η^2))) := by
      gcongr
    _ = (1+C) * (L N * A N) * ((U:ℝ)*V * ((N.divisors.card:ℝ)*X N η^2)) / N := by ring
    _ ≤ (1+C) * A N^3 * (E N η*N) / N := by
      have hv := level h ha
      gcongr
    _ = _ := by field_simp

end QCov
