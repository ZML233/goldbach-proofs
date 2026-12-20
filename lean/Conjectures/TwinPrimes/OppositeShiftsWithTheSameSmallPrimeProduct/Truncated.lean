import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.PairPoint

open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

structure SieveFrame (W d lo hi : ℕ) (r : Bool) (x Y U z : ℝ) (R : ℕ) : Prop
    extends Frame W d lo hi r x Y U where
  hz : 2 ≤ z
  hux : U ≤ x
  hcop : ∀ i ∈ I12 U, κS z i ≠ 0 → d.Coprime (hS i)
  hmod : (W:ℝ) * U^2 * z^(R+1) ≤ Y^(2/5:ℝ)

def phiRow (W d lo hi : ℕ) (s : Bool) (N : ℤ) (z U : ℝ) :=
  ∑ q ∈ qBand W s lo hi, Phi z U U (nq N d q)

def truncRow (W d lo hi : ℕ) (s : Bool) (N : ℤ) (z U : ℝ) (R : ℕ) :=
  ∑ i ∈ I12 U, κS z i * ∑ e ∈ Dle z 2 d R,
    (ArithmeticFunction.moebius e : ℝ) * row W d lo hi (hS i * e) s N i

def errRow (W d lo hi : ℕ) (s : Bool) (N : ℤ) (z U : ℝ) (R : ℕ) :=
  ∑ i ∈ I12 U, |κS z i| * ∑ e ∈ Deq z 2 d R, ∑ q ∈ qBand W s lo hi,
    if hS i * e ∣ nq N d q then |ωS i (nq N d q)| else 0

variable {W d lo hi R : ℕ} {r : Bool} {x Y U z : ℝ} {N : ℤ}

lemma qBand_mem {s : Bool} {q : ℕ} (hq : q ∈ qBand W s lo hi) :
    q.Prime ∧ lo < q ∧ q ≤ hi := by
  obtain ⟨h,hq'⟩ := mem_filter.mp (mem_filter.mp hq).1
  exact ⟨hq',mem_Ioc.mp h⟩

lemma SieveFrame.coprime (F : SieveFrame W d lo hi r x Y U z R)
    {i : Ind} (h : i ∈ I12 U) (hκ : κS z i ≠ 0) {e : ℕ} (he : e ∣ Pia z 2 d)
    (hN : N = -2 ∨ N = 2) :
    d.Coprime (hS i * e) ∧ Int.gcd N ((hS i * e:ℕ):ℤ) = 1 := by
  have hz : 0 ≤ z := by linarith [F.hz]
  have habs : N.natAbs = 2 := by rcases hN with rfl|rfl <;> rfl
  refine ⟨(F.hcop i h hκ).mul_right ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    have hg := (prime_dvd_Pia_iff z hz 2 d p hp).mp (hpe.trans he)
    exact hg.2 (dvd_mul_of_dvd_left hpd _)
  · have hN0 : N ≠ 0 := by omega
    have hNz : ∀ p ∈ N.natAbs.primeFactors, (p:ℝ) ≤ z := by
      rw [habs]
      intro p hp
      have hp' : p ≤ 2 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors hp)
      exact (by exact_mod_cast hp' : (p:ℝ) ≤ 2).trans F.hz
    have he' : e ∣ Pia z N d := by
      have hp : Pia z N d = Pia z 2 d := by unfold Pia; rw [habs]; rfl
      rw [hp]; exact he
    exact coprime_N_he z hz N hN0 d hNz (hS_ne_zero U i h) (κS_rough z U i h hκ) he'

lemma trunc_est (F : SieveFrame W d lo hi r x Y U z R) (s : Bool) (hN : N = -2 ∨ N = 2) :
    |phiRow W d lo hi s N z U - truncRow W d lo hi s N z U R| ≤
      errRow W d lo hi s N z U R := by
  have hN0 : N ≠ 0 := by omega
  have habs : N.natAbs = 2 := by rcases hN with rfl|rfl <;> rfl
  have hcop : d.Coprime N.natAbs := habs.symm ▸ F.hd2
  have hQ : ∀ q ∈ qBand W s lo hi, (1:ℝ) ≠ 0 → q.Prime ∧ N.natAbs < q ∧
      (nq N d q:ℤ) = (d:ℤ)*q + N ∧ nq N d q ≠ 0 := by
    intro q hq _
    obtain ⟨hp,h₁,h₂⟩ := qBand_mem hq
    have hm : 0 < (nq N d q:ℝ) := F.pos.trans_le (F.bounds hN h₁ h₂).1
    refine ⟨hp,habs.symm ▸ (F.hl.trans_lt h₁),F.cast hN q h₁ h₂,?_⟩
    exact_mod_cast hm.ne'
  have h := step2_sum z (by linarith [F.hz]) N hN0 d hcop R (qBand W s lo hi)
    (fun _ => 1) (nq N d) hQ (I12 U) hS (κS z) ωS
    (fun i hi' => ⟨hS_ne_zero U i hi',κS_rough z U i hi'⟩)
  have heq : Pia z N d = Pia z 2 d := by simp only [Pia,habs]; rfl
  simp only [abs_one,one_mul,heq] at h
  convert h using 2
  · congr 1
    · apply sum_congr rfl
      intro q hq
      exact Phi_eq z U _ (hQ q hq one_ne_zero).2.2.2
    · unfold truncRow row Dle
      rw [sum_comm (s := qBand W s lo hi)]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum,sum_comm (s := qBand W s lo hi)]
      simp only [mul_sum]
  · unfold errRow Deq
    rw [sum_comm (s := qBand W s lo hi)]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,sum_comm (s := qBand W s lo hi)]

end OppositeT75
