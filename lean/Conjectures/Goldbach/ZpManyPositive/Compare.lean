import Conjectures.Goldbach.ZpManyPositive.Block
import Conjectures.Goldbach.ZpManyPositive.Identity
import Conjectures.Goldbach.CentralSecondMoment

namespace ZpMass
open Finset Filter
noncomputable section

lemma compare_raw {X n : ℕ} (hx : 8 ≤ X) (hn : n ∈ Ioc X (2*X)) :
    0 ≤ raw X n ∧ raw X n ≤ GoldbachFiniteSieve.centralMass n ∧
      raw X n / (2*(X : ℝ)) ≤ mainTerm n := by
  classical
  obtain ⟨hxn, hn2⟩ := mem_Ioc.mp hn
  let S := (pool X).filter (fun p => n-p ∈ pool X ∧ p ≠ n-p)
  have data (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ (n-p).Prime ∧ p < n ∧ n ≤ 3*p ∧ 3*p ≤ 2*n ∧ p.Coprime n := by
    obtain ⟨hpX, hqX, hpq⟩ := mem_filter.mp hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hpX
    obtain ⟨hqI, hqp⟩ := mem_filter.mp hqX
    obtain ⟨hpl, hpu⟩ := mem_Ioc.mp hpI
    obtain ⟨hql, hqu⟩ := mem_Ioc.mp hqI
    have hpn := hpu.trans_lt hxn
    have hc := Nat.coprime_add_self_right.mpr ((Nat.coprime_primes hpp hqp).mpr hpq)
    rw [Nat.sub_add_cancel hpn.le] at hc
    exact ⟨hpp, hqp, hpn, by omega, by omega, hc⟩
  let w := fun p : ℕ => if p.Prime then Real.log (p : ℝ) else 0
  have hw (p : ℕ) : 0 ≤ w p := by
    unfold w
    split
    · rename_i hp
      exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hraw : raw X n = ∑ p ∈ S, w p * w (n-p) := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hpp, hqp, -⟩ := data p hp
    simp [w, hpp, hqp]
  have hzero : 0 ≤ raw X n := by
    rw [hraw]
    exact sum_nonneg fun p _ => mul_nonneg (hw p) (hw _)
  refine ⟨hzero, ?_, ?_⟩
  · have hsub : S ⊆ (range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n) := by
      intro p hp
      obtain ⟨-, -, hpn, h₁, h₂, -⟩ := data p hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), h₁, h₂⟩
    rw [hraw]
    exact sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hw p) (hw _)
  · have hsub : S ⊆ pairs n := by
      intro p hp
      obtain ⟨hpp, hqp, hpn, h₁, h₂, hc⟩ := data p hp
      have hpw : p ∈ window n :=
        mem_filter.mpr ⟨mem_range.mpr hpn, by omega, by omega, hc⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpw, Or.inl hpp, hqp⟩, hpp⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine (div_le_div_of_nonneg_left hzero hn0 (by exact_mod_cast hn2)).trans ?_
    unfold mainTerm
    apply div_le_div_of_nonneg_right _ hn0.le
    calc
      raw X n ≤ ∑ _p ∈ S, (Real.log (n : ℝ))^2 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hpp, hqp, hpn, -⟩ := data p hp
        rw [sq]
        exact mul_le_mul
          (Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpn.le))
          (Real.log_le_log (by exact_mod_cast hqp.pos) (by exact_mod_cast Nat.sub_le n p))
          (Real.log_nonneg (by exact_mod_cast hqp.one_le))
          (Real.log_nonneg (by exact_mod_cast hpp.one_le.trans hpn.le))
      _ = (Real.log (n : ℝ))^2 * (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (sq_nonneg _)

end
end ZpMass
