import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Labels
import Conjectures.TwinPrimes.OddtwinLowFourRemoval.Line
open OddCarrier OddGoldbach Polynomial Finset Filter DswLeastPrime DswCartierPellet
open RemainderLift (tr tr_as)
open scoped Classical
noncomputable section
namespace LowFour
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
lemma box_mark {y n : ℕ} {h G : Poly} (hn : 0 < n) (hG : G ∈ monics n)
    (hsq : Squarefree G) (hrough : OddGoldbach.rough y G) (hcop : IsCoprime G h)
    (i : ℕ) :
    (-1:ℝ)^(degType G).card * tr (box n i) (degType G) = Z_real (lo n i) (hi n) n G := by
  have hr : hi n < 1/2 := by linarith [hi_le n hn]
  have hs (m : Multiset ℕ) (hm : box n i m ≠ 0) :
      (m.sum:ℝ)/n ∈ Set.Icc (lo n i) (hi n) := by
    by_contra hx
    exact hm (if_neg hx)
  rw [liftMark hn hr hG hsq hrough hcop (box n i) hs,
    Z_real_eq_sum_marks hn hr hG hsq hrough hcop]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro D hd
  obtain ⟨hdm,hdd⟩ := OddGoldbach.Critical.Slice.marks_monic (mem_filter.mp hd).1
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hj
  have he : ((degType D).sum:ℝ)/n ∈ Set.Icc (lo n i) (hi n) := by
    rw [degType_sum hdm,hdd]
    exact ⟨(le_div_iff₀ (by positivity)).mpr hl,(div_le_iff₀ (by positivity)).mpr hu⟩
  rw [box,if_pos he,one_mul]

lemma line_eq {y n : ℕ} {h G : Poly} (hn : 0 < n) (hG : G ∈ monics n)
    (hsq : Squarefree G) (hrough : OddGoldbach.rough y G) (hcop : IsCoprime G h) (c : ℝ) :
    (-1:ℝ)^(degType G).card * tr (RemainderLift.band c n) (degType G) =
      (∑ i ∈ range n, Z_real (lo n (i+1)) (hi n) n G) / n - c * Z_real (lo n 0) (hi n) n G := by
  have hb := box_mark hn hG hsq hrough hcop
  simp_rw [← hb]
  let m := degType G
  let U := (univ : Finset ↥(TPLowSq.marks m))
  have ht (f : Multiset ℕ → ℝ) : tr f (degType G) =
      ∑ T ∈ U.powerset, (-1:ℝ)^T.card * f (T.val.map (TPLowSq.len m)) := by
    rw [← tr_as]
    exact congrArg (tr f) (TPLowSq.stored m).symm
  simp only [ht,mul_sum]
  rw [sum_comm (s := range n),Finset.sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  rw [line_sum n hn,← mul_sum,← mul_sum]
  ring

end LowFour
end
