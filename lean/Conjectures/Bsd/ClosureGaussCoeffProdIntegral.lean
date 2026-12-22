import Mathlib

namespace GaussPeaks
open MvPolynomial Finset

variable {σ K Γ : Type*} [Field K] [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ]

lemma peaks (v : Valuation K Γ) (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ S : Finset (σ →₀ ℕ), S.Nonempty ∧ ∀ i ∈ S, 0 < v (p.coeff i) ∧
      (∀ j, v (p.coeff j) ≤ v (p.coeff i)) ∧ (∀ j ∉ S, v (p.coeff j) < v (p.coeff i)) := by
  classical
  obtain ⟨a,ha,hm⟩ := p.support.exists_max_image (fun i => v (p.coeff i)) (support_nonempty.mpr hp)
  have pos := (v.pos_iff).mpr (mem_support_iff.mp ha)
  have bound (j) : v (p.coeff j) ≤ v (p.coeff a) := by
    by_cases h : p.coeff j = 0
    · rw [h,v.map_zero]; exact pos.le
    exact hm j (mem_support_iff.mpr h)
  refine ⟨p.support.filter (fun i => v (p.coeff i) = v (p.coeff a)),⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩,?_⟩
  intro i hi
  rw [(mem_filter.mp hi).2]
  refine ⟨pos,bound,?_⟩
  intro j hj
  apply lt_of_le_of_ne (bound j)
  intro e
  exact hj (mem_filter.mpr ⟨mem_support_iff.mpr ((v.pos_iff).mp (e.symm ▸ pos)),e⟩)

lemma bound (v : Valuation K Γ) (p q : MvPolynomial σ K)
    (h : ∀ k, v ((p*q).coeff k) ≤ 1) (m n) : v (p.coeff m * q.coeff n) ≤ 1 := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨A,hA,a⟩ := peaks v p hp
  obtain ⟨B,hB,b⟩ := peaks v q hq
  obtain ⟨i,hi,j,hj,hu⟩ := UniqueSums.uniqueAdd_of_nonempty hA hB
  obtain ⟨pi,ip,ip'⟩ := a i hi
  obtain ⟨qj,jq,jq'⟩ := b j hj
  have top := h (i+j)
  rw [coeff_mul, v.map_sum_eq_of_lt (j := (i,j)) (HasAntidiagonal.mem_antidiagonal.mpr rfl)] at top
  · rw [v.map_mul] at top ⊢
    exact (mul_le_mul' (ip _) (jq _)).trans top
  · rintro ⟨x,y⟩ he
    obtain ⟨hx,ne⟩ := mem_sdiff.mp he
    rw [v.map_mul,v.map_mul]
    by_cases hxA : x ∈ A
    · have hyB : y ∉ B := by
        intro hy
        have e := hu hxA hy (HasAntidiagonal.mem_antidiagonal.mp hx)
        exact ne (mem_singleton.mpr (Prod.ext e.1 e.2))
      exact (mul_le_mul' (ip x) le_rfl).trans_lt (mul_lt_mul_of_pos_left (jq' y hyB) pi)
    exact (mul_le_mul' le_rfl (jq y)).trans_lt (mul_lt_mul_of_pos_right (ip' x hxA) qj)

end GaussPeaks

theorem Conjectures.Bsd.ClosureGaussCoeffProdIntegral : (by classical exact ∀ {σ : Type*} {K : Type*} [Field K] (R : Subring K) (p q : MvPolynomial σ K), (∀ k : σ →₀ ℕ, (p * q).coeff k ∈ R) → ∀ m n : σ →₀ ℕ, IsIntegral R (p.coeff m * q.coeff n)) := by
  intro σ K _ R p q h m n
  rw [← mem_integralClosure_iff]
  change _ ∈ (integralClosure R K).toSubring
  have he := iInf_valuationSubring_superset (s := (R : Set K))
  rw [Subring.closure_eq] at he
  rw [← he,Subring.mem_iInf]
  intro V
  apply (V.val.valuation_le_one_iff _).mp
  exact GaussPeaks.bound V.val.valuation p q (fun k => (V.val.valuation_le_one_iff _).mpr (V.property (h k))) m n
