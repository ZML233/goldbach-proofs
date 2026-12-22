import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovBasic

-- Adapted from allezgavin, RoughAsymmetricMaximalSiftedCovariance.Raw (Codex, GPT-6.3-Astra and GPT-6.2-Sol).
noncomputable section
open Finset
open scoped Classical
namespace QCov

variable {N d q U V : ℕ} {η C : ℝ}

def J (N : ℕ) (η : ℝ) (d : ℕ) :=
  ∑ n ∈ TS.I N 0 N, if d ∣ n then TS.H (m N η) n else 0

def K (N : ℕ) (η : ℝ) (l r d q : ℕ) := TS.K N (m N η) l r d q
def density (N : ℕ) (η : ℝ) (l r d q : ℕ) :=
  if d.Coprime q then TS.L N l r * TS.V (m N η) / ((d:ℝ)*q) else 0

private def truncRow (N : ℕ) (η : ℝ) (d : ℕ) (b : ℕ → ℝ) :=
  ∑ n ∈ TS.I N 0 N, if d ∣ n then TS.row (m N η).divisors b n else 0

private theorem onecount (h : B N η) (hd : d ∈ D N η U) (b : ℕ → ℝ) :
    |truncRow N η d b - (N:ℝ) * φ N / d * mean (m N η) b| ≤
      (N.divisors.card:ℝ) * TS.size (m N η) b := by
  obtain ⟨hd0,_,hdo,_⟩ := dmem hd
  let M := m N η
  have heq : truncRow N η d b =
      ∑ i ∈ M.divisors, b i * TS.K0 N 0 N (d*i) 1 := by
    unfold truncRow TS.K0
    simp only [mul_sum]
    rw [sum_comm (s := M.divisors)]
    apply sum_congr rfl
    intro n hn
    simp only [one_dvd, and_true]
    by_cases ht : d ∣ n
    · rw [show (if d ∣ n then TS.row (m N η).divisors b n else 0) = _ from ite_eq_left ht]
      apply sum_congr rfl
      intro i hi
      have hc := (cop_m hd0 hdo).of_dvd_right (Nat.dvd_of_mem_divisors hi)
      have hu : d*i ∣ n ↔ i ∣ n := ⟨fun t => (dvd_mul_left i d).trans t,
        fun t => hc.mul_dvd_of_dvd_of_dvd ht t⟩
      simp [hu]
    · simp only [ht, ↓reduceIte]
      symm
      refine sum_eq_zero fun i _ => ?_
      have hh : ¬ d*i ∣ n := fun a => ht ((dvd_mul_right d i).trans a)
      simp [hh]
  rw [heq, mean, TS.size, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hi0 := Nat.pos_of_mem_divisors hi
  have hiN := (mc N η).of_dvd_left (Nat.dvd_of_mem_divisors hi)
  have hc := TS.count N 0 N (d*i) 1 (np h) (Nat.zero_le _) le_rfl
    (Nat.mul_pos hd0 hi0) (by decide) (hdo.1.mul_left hiN) (by simp)
  have hc' : |TS.K0 N 0 N (d*i) 1 - (N:ℝ)*φ N / ((d:ℝ)*i)| ≤ N.divisors.card := by
    simpa [TS.K0,TS.I,φ,mul_div_assoc] using hc
  rw [show b i * TS.K0 N 0 N (d*i) 1 - (N:ℝ) * φ N / d * (b i / i) =
    (TS.K0 N 0 N (d*i) 1 - (N:ℝ)*φ N / ((d:ℝ)*i)) * b i by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hc' (abs_nonneg _)

theorem one_main (h : B N η) (hd : d ∈ D N η U)
    {b e : ℕ → ℝ} (hb : masks N η C b e) :
    |J N η d - (N:ℝ)*T N η / d| ≤ C * δ η * ((N:ℝ)*T N η/d) +
      (N.divisors.card:ℝ) * (X N η + C * A N * X N η) := by
  obtain ⟨hp,_,_,_,hlo,hup,herr,hb,he⟩ := hb
  have hx (n : ℕ) := TS.point (mp N η) b e hp n
  have hu : J N η d ≤ truncRow N η d b := by
    refine sum_le_sum ?_
    intro n _
    split
    · exact (hx n).2.1
    · exact le_rfl
  have hl : truncRow N η d b - J N η d ≤ truncRow N η d e := by
    unfold truncRow J
    rw [← sum_sub_distrib]
    refine sum_le_sum ?_
    intro n _
    split
    · exact (hx n).2.2
    · simp
  have ha := abs_le.mp (onecount h hd b)
  have ha' := abs_le.mp (onecount h hd e)
  have hp0 : 0 ≤ (N:ℝ)*φ N / d := by unfold φ; positivity
  have hm := mul_le_mul_of_nonneg_left hlo hp0
  have hn := mul_le_mul_of_nonneg_left hup hp0
  have hm' := mul_le_mul_of_nonneg_left herr hp0
  have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N.divisors.card (α := ℝ))
  have he' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N.divisors.card (α := ℝ))
  have hu' : 0 ≤ (N.divisors.card:ℝ) * TS.size (m N η) e :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  unfold T
  rw [show (N:ℝ) * (φ N * v N η) / d = (N:ℝ) * φ N / d * v N η by ring]
  exact abs_le.mpr ⟨by linarith only [ha.1,ha'.2,hl,hm,hm',hb',he'],
    by linarith only [ha.2,hu,hn,hb',he',hu']⟩

theorem pair_main (h : B N η) (hd : d ∈ D N η U) (hq : q ∈ D N η V)
    {l r : ℕ} (hl : l ≤ r) (hr : r ≤ N) {b e : ℕ → ℝ}
    (hc : 1 ≤ C) (hb : masks N η C b e) :
    |K N η l r d q - density N η l r d q| ≤
      2 * (C * δ η) * (1 + C * δ η) * density N η l r d q +
      (N.divisors.card:ℝ) * (X N η ^ 2 + 2 * X N η * (C * A N * X N η)) := by
  obtain ⟨hp,hlo,hup,he,_,_,_,hsb,hse⟩ := hb
  have hc0 := zero_lt_one.trans_le hc
  have hv := TS.fixed Conjectures.Goldbach.RoughSignedDivisorConflictLoss
    N (m N η) l r d q (np h) (mp N η) (mo N η) (ms N η) (mc N η)
    hl hr (dmem hd).1 (dmem hq).1 (dmem hd).2.2.2 (dmem hq).2.2.2 b e (C * δ η)
    (mul_nonneg hc0.le (dp η).le) hp hlo hup he
  refine hv.trans (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · unfold density
    split <;> ring
  · have hb0 : 0 ≤ TS.size (m N η) b := sum_nonneg fun _ _ => abs_nonneg _
    have he0 : 0 ≤ TS.size (m N η) e := sum_nonneg fun _ _ => abs_nonneg _
    exact add_le_add (pow_le_pow_left₀ hb0 hsb _) (mul_le_mul
      (mul_le_mul_of_nonneg_left hsb (by norm_num)) hse he0
        (mul_nonneg (by norm_num) (zero_le_one.trans (x1 h))))

end QCov
