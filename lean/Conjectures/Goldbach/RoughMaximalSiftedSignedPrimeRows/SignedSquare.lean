import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Shared
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovSquares

open Finset
open scoped Classical
noncomputable section
namespace QSgn
open QCov

-- Use the single-divisor estimate of allezgavin's covariance proof,
-- based on carl-joseph-lee's ReflectedTail. Reflect only nonzero signed terms.
namespace SignedTail

variable {N d l r n : ℕ} {η ξ : ℝ} {w : ℕ → ℕ → ℝ}

private def sift (N : ℕ) (η : ℝ) (d : ℕ) :=
  (TS.I N 0 N).filter fun j => d ∣ j ∧ j.Coprime (m N η)

private def exactSet (N : ℕ) (η : ℝ) (d : ℕ) :=
  (Ico 1 N).filter fun j => ok N η j ∧ d ∣ j

private lemma missing (h : B N η) (d : ℕ) :
    L N / N * ((sift N η d \ exactSet N η d).card:ℝ) =
      |M N η d - L N / N * J N η d| := by
  have he : J N η d = ((sift N η d).card:ℝ) := by
    simp only [J,TS.H,← ite_and,sum_boole,sift]
  have hs : exactSet N η d ⊆ sift N η d := by
    intro j hj
    obtain ⟨hi,ho,hd⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,h2⟩,ho.1⟩,
      hd,cop_m h1 ho⟩
  have hp := div_nonneg (lp h).le (nr h).le
  rw [he,abs_sub_comm]
  change _ = |L N / N * ((sift N η d).card:ℝ) - L N / N * ((exactSet N η d).card:ℝ)|
  rw [← mul_sub,abs_mul,abs_of_nonneg hp,
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hs))),
    card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

private lemma point_err (h : B N η) (hw : rows N ξ w) (d : ℕ) (hn : n ∈ Ico 1 N) :
    |(if ok N η (N-n) ∧ d ∣ N-n then Z N ξ w n else 0) -
      (if d ∣ N-n then TS.H (m N η) (N-n) * Z N ξ w n else 0)| ≤
      if N-n ∈ sift N η d \ exactSet N η d then 8 * L N else 0 := by
  have hp := lp h
  have hz : 0 ≤ (if N-n ∈ sift N η d \ exactSet N η d then 8 * L N else 0) := by
    split <;> positivity
  by_cases he : Z N ξ w n = 0
  · simpa only [he,mul_zero,ite_self,sub_zero,abs_zero] using hz
  obtain ⟨ha,hb⟩ := mem_Ico.mp hn
  have hc := (Nat.coprime_self_sub_left hb.le).mpr (z_support hw hn he)
  by_cases hd : d ∣ N-n
  · by_cases ho : ok N η (N-n)
    · have hm := cop_m (by omega : 0 < N-n) ho
      have ht : TS.H (m N η) (N-n) = 1 := ite_eq_left hm
      simpa [hd,ho,ht] using hz
    by_cases hm : (N-n).Coprime (m N η)
    · have hs : N-n ∈ sift N η d \ exactSet N η d := by
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),hc⟩,hd,hm⟩,?_⟩
        exact fun ht => ho (mem_filter.mp ht).2.1
      have ht : TS.H (m N η) (N-n) = 1 := ite_eq_left hm
      simpa [ho,hd,ht,hs,L] using z_bound hw hn
    simpa [ho,hd,TS.H,hm] using hz
  simpa [hd] using hz

private lemma single (h : B N η) (hw : rows N ξ w) (hl : 1 ≤ l) (hr : r ≤ N) (d : ℕ) :
    L N / N * |tgt N η l r d ξ w - smooth N η l r d ξ w| ≤
      8 * L N * |M N η d - L N / N * J N η d| := by
  let S := sift N η d \ exactSet N η d
  have hn (n) (hn : n ∈ Ico l r) : n ∈ Ico 1 N := Ico_subset_Ico hl hr hn
  have hc : ((Ico l r).filter (fun n => N-n ∈ S)).card ≤ S.card := by
    refine card_le_card_of_injOn (fun n => N-n) (fun _ hx => (mem_filter.mp hx).2) ?_
    intro i hi j hj he
    have h1 := (mem_Ico.mp (mem_filter.mp hi).1).2
    have h2 := (mem_Ico.mp (mem_filter.mp hj).1).2
    dsimp at he
    omega
  rw [← missing h d,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (lp h).le (nr h).le)
  unfold tgt smooth
  rw [sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n hi =>
    point_err h hw d (hn n hi)).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (mul_nonneg (by norm_num) (lp h).le)

end SignedTail
open QCov
theorem sq_sign : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N U : ℕ) (η ξ : ℝ) (w : ℕ → ℕ → ℝ)
    (l r : ℕ → ℕ), B N η → rows N ξ w → bounds N U η l r →
    L N / N * (∑ d ∈ D N η U, |tgt N η (l d) (r d) d ξ w -
      smooth N η (l d) (r d) d ξ w|) ≤ C * A N ^ 4 / z N η := by
  obtain ⟨C,hC,herr⟩ := square_errors
  refine ⟨8*C,by linarith,?_⟩
  intro N U η ξ w l r h hw hb
  rw [mul_sum]
  refine (sum_le_sum fun d hd => SignedTail.single h hw
    (hb d hd).1 (hb d hd).2.2 d).trans ?_
  rw [← mul_sum]
  have hl := lp h
  have ha := ap h
  have hz := zp h
  have hc : 0 ≤ C := by linarith
  refine (mul_le_mul_of_nonneg_left ((herr N η h).1 U) (by positivity : 0 ≤ 8 * L N)).trans ?_
  calc
    _ ≤ 8 * A N * (C * A N^3 / z N η) :=
      mul_le_mul_of_nonneg_right (by unfold A; linarith) (by positivity)
    _ = _ := by ring

end QSgn
