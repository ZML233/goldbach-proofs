import Conjectures.Goldbach.DswStepRamanujanRoughCoeff

section
-- SmoothEuler
open Polynomial Finset UniqueFactorizationMonoid
namespace Score5Euler
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
open scoped Classical

def supportSet (S : Finset (Polynomial K)) (k : ℕ) :=
    (Mi.M K k).filter (fun A => ∀ R : Polynomial K, R.Monic → Irreducible R → R ∣ A → R ∈ S)

theorem trueSupport (D : Polynomial K) (hn : D≠0) (k : ℕ) :
   (Mi.M K k).filter (fun A => ∀ R : Polynomial K, Irreducible R → R ∣ A → R ∣ D)
     = supportSet (normalizedFactors D).toFinset k := by
  ext A
  simp only [supportSet,mem_filter,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff hn]
  constructor
  · rintro ⟨hA,h⟩
    exact ⟨hA,fun R hR' hR hRA => ⟨hR,hR',h R hR hRA⟩⟩
  · rintro ⟨hA,h⟩
    refine ⟨hA, ?_⟩
    intro R hR hRA
    have hw := h (normalize R) (monic_normalize hR.ne_zero) (irreducible_normalize_iff.mpr hR)
      (normalize_dvd_iff.mpr hRA)
    exact normalize_dvd_iff.mp hw.2.2



theorem euler_step (S : Finset (Polynomial K)) (P : Polynomial K)
    (hp : P.Monic) (hir : Irreducible P) (hn : P ∉ S) (k : ℕ) :
    (supportSet (insert P S) k).card = (supportSet S k).card +
      if P.natDegree ≤ k then (supportSet (insert P S) (k-P.natDegree)).card else 0 := by
  classical
  let T := supportSet (insert P S) k
  have hgood : (T.filter fun A => ¬P ∣ A) = supportSet S k := by
    ext A
    simp only [T,supportSet,mem_filter,mem_insert]
    constructor
    · rintro ⟨⟨hm,h⟩,hnd⟩
      refine ⟨hm,fun R hr hir' hrA => ?_⟩
      rcases h R hr hir' hrA with rfl|hR
      · exact (hnd hrA).elim
      · exact hR
    · rintro ⟨hm,h⟩
      exact ⟨⟨hm,fun R hr hir' hrA => Or.inr (h R hr hir' hrA)⟩,fun hd => hn (h P hp hir hd)⟩
  have hsplit := T.card_filter_add_card_filter_not (P ∣ ·)
  rw [hgood] at hsplit
  by_cases hk : P.natDegree ≤ k
  · rw [if_pos hk]
    have he : (T.filter (P ∣ ·)).card = (supportSet (insert P S) (k-P.natDegree)).card := by
      refine card_bij' (fun A _ => A/P) (fun B _ => P*B) ?_ ?_ ?_ ?_
      · intro A hA
        obtain ⟨hA,hd⟩ := mem_filter.mp hA
        obtain ⟨hm,h⟩ := mem_filter.mp hA
        obtain ⟨hm,hdeg⟩ := Mi.miff.mp hm
        have he := EuclideanDomain.mul_div_cancel' hp.ne_zero hd
        have hm' := hp.of_mul_monic_left (he ▸ hm)
        have hd' : P.natDegree + (A/P).natDegree = k := by
          rw [← natDegree_mul hp.ne_zero hm'.ne_zero,he,hdeg]
        exact mem_filter.mpr ⟨Mi.miff.mpr ⟨hm',by omega⟩, fun R hR hR' hRA =>
          h R hR hR' (dvd_trans hRA (EuclideanDomain.div_dvd_of_dvd hd))⟩
      · intro B hB
        obtain ⟨hm,h⟩ := mem_filter.mp hB
        obtain ⟨hm,hdeg⟩ := Mi.miff.mp hm
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨Mi.miff.mpr ⟨hp.mul hm,?_⟩,?_⟩,dvd_mul_right _ _⟩
        · rw [natDegree_mul hp.ne_zero hm.ne_zero,hdeg];omega
        · intro R hR hR' hRB
          rcases hR'.prime.dvd_or_dvd hRB with hpR|hbR
          · apply mem_insert.mpr;left
            exact eq_of_monic_of_associated hR hp (hR'.associated_of_dvd hir hpR)
          · exact h R hR hR' hbR
      · intro A hA; exact EuclideanDomain.mul_div_cancel' hp.ne_zero (mem_filter.mp hA).2
      · intro B _; exact mul_div_cancel_left₀ B hp.ne_zero
    change T.card = _
    omega
  · rw [if_neg hk,add_zero]
    have he : (T.filter (P ∣ ·)).card=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hA,hd⟩ := mem_filter.mp ha
      have h := Mi.miff.mp (mem_filter.mp hA).1
      exact hk (h.2 ▸ natDegree_le_of_dvd hd h.1.ne_zero)
    change T.card = _
    omega
end
end Score5Euler
end
