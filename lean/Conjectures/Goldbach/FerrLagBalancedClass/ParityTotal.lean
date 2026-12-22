import Conjectures.Goldbach.FerrLagBalancedClass.ParityMix
import Conjectures.Goldbach.FerrLagBalancedClass.ParityThree
import Conjectures.Goldbach.FerrLagBalancedClass.ParityRounding

/- Summing the parity budget over arbitrary finite sets, with a
   strictly positive margin over the required threshold. -/
namespace LagBalanced.Cert
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits
open GBLin.AliasPack LagBalanced.Quartic


def GoodSet (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, Odd q ∧ Squarefree q ∧ ¬ 3 ∣ q

def headSet := (range 8192).filter (fun q => useRow q)

theorem mem_head {q : ℕ} : q ∈ headSet ↔ Row q := by
  rw [headSet, mem_filter, mem_range, row_iff]

theorem head_good : GoodSet headSet := by
  intro q hq
  have h := mem_head.mp hq
  exact ⟨h.odd, ((good_iff q).mp h.good).2.2, h.prime3⟩

theorem savingSum (T : Finset ℕ) (hT : GoodSet T) (hh : headSet.erase 1 ⊆ T) :
    (472418762144 : ℝ) ≤ (∑ q ∈ T, (K q - X q)) * (10^12:ℝ) := by
  have he : (472418762144:ℝ) = ∑ q ∈ headSet.erase 1, (saving q : ℝ) := by
    have h1 : 1 ∈ headSet := mem_head.mpr ⟨by decide,by decide +kernel,by decide⟩
    have hz : saving 1 = 0 := by simp [saving]
    have hdel := add_sum_erase headSet (fun q => (saving q : ℝ)) h1
    rw [hz, Nat.cast_zero, zero_add] at hdel
    rw [hdel]
    have h := saving_total
    rw [tally_eq] at h
    unfold headSet
    exact_mod_cast h.symm
  rw [he]
  calc
    _ ≤ ∑ q ∈ headSet.erase 1, (K q - X q) * LagBalanced.Cert.scale := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hn,hh'⟩ := mem_erase.mp hq
      have hg := mem_head.mp hh'
      exact saving_row hg hn (global_bound hg.odd)
    _ ≤ ∑ q ∈ T, (K q - X q) * LagBalanced.Cert.scale := by
      apply sum_le_sum_of_subset_of_nonneg hh
      intro q hq _
      exact mul_nonneg (sub_nonneg.mpr (global_bound (hT q hq).1)) (by positivity)
    _ = _ := by rw [← sum_mul, LagBalanced.Cert.scale, Nat.cast_pow, Nat.cast_ofNat]

theorem K_one : K 1 = 4.05 := by
  have hv : Row 1 := ⟨by decide, by decide +kernel, by decide⟩
  have hb := hv.binary_eq
  have h4 := hv.quartic_eq
  rw [show ord 1 = 1 by decide +kernel, show binary 1 = 1 by decide +kernel,
    Nat.cast_one, mul_one] at hb
  rw [show period 1 = 1 by decide +kernel, show quartic 1 = 1 by decide +kernel,
    Nat.cast_one, mul_one] at h4
  rw [K, hb, h4, Nat.totient_one]
  norm_num

/-- The established unrestricted binary first-moment bound. -/
def InputBound : Prop := ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
  (∑ q ∈ S, prim q 1 / (q.totient : ℝ)^2) ≤ 1.27915

theorem K_bound (hk : InputBound) (T : Finset ℕ) (hT : GoodSet T) :
    (∑ q ∈ T, K q) ≤ 18/5 * 1.27915 := by
  let U := T.image (fun d => 3*d)
  have hD : Disjoint T U := by
    rw [disjoint_left]
    intro d hd h3
    obtain ⟨k, _, rfl⟩ := mem_image.mp h3
    exact (hT _ hd).2.2 (dvd_mul_right _ _)
  have hi : Set.InjOn (fun d : ℕ => 3*d) (T : Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he
  have hU (q : ℕ) (hq : q ∈ T ∪ U) : Odd q ∧ Squarefree q := by
    rcases mem_union.mp hq with ht | hu
    · exact ⟨(hT q ht).1,(hT q ht).2.1⟩
    · obtain ⟨k,hk',rfl⟩ := mem_image.mp hu
      obtain ⟨ho,hs,hn⟩ := hT k hk'
      exact ⟨(by decide : Odd 3).mul ho,
        (Nat.squarefree_mul (coprime_three hn)).mpr ⟨Nat.prime_three.squarefree,hs⟩⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk _ hU) (by norm_num : (0:ℝ) ≤ 18/5))
  rw [sum_union hD, sum_image hi, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun q hq => K_eq (hT q hq).1 (hT q hq).2.2

theorem X_nonneg (q : ℕ) : 0 ≤ X q := by
  unfold X prim4 Fxy Fsix
  positivity

theorem total (hk : InputBound) (S : Finset ℕ) (hS : GoodSet S) (hne : 1 ∉ S) :
    (∑ q ∈ S, X q) ≤ 0.082522 := by
  let T := S ∪ headSet.erase 1
  have hT : GoodSet T := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · exact hS q h
    · exact head_good q (mem_erase.mp h).2
  have h1 : 1 ∉ T := by simp [T, hne]
  have hK := K_bound hk (insert 1 T) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | ht
    · exact ⟨by decide,squarefree_one,by decide⟩
    · exact hT q ht)
  rw [sum_insert h1, K_one] at hK
  have hs := savingSum T hT (subset_union_right)
  rw [sum_sub_distrib] at hs
  apply le_trans (b := ∑ q ∈ T, X q)
  · exact sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun q _ _ => X_nonneg q)
  linarith only [hs,hK]

end LagBalanced.Cert
