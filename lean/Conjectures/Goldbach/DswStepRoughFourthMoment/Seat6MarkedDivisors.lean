import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore

section
-- Seat6MarkedDivisors
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6MarkedDivisors
open scoped Classical
variable {K : Type} [Field K] [DecidableEq K]
def chosen (S : Finset K[X]) := ∏ P∈S, P
lemma monic_chosen (A : K[X]) (ha : A≠0) (S : Finset K[X]) (hS : S⊆(normalizedFactors A).toFinset) :
    (chosen S).Monic :=
  monic_prod_of_monic S _ fun P hP => ((Polynomial.mem_normalizedFactors_iff ha).mp
    (Multiset.mem_toFinset.mp (hS hP))).2.1
lemma recovered (A : K[X]) (S : Finset K[X]) (hS : S⊆(normalizedFactors A).toFinset) :
    normalizedFactors (chosen S) = S.val := by
  classical
  have hh {P} (hP : P ∈ S.val) : P ∈ normalizedFactors A := Multiset.mem_toFinset.mp (hS hP)
  rw [show chosen S = S.val.prod from (Finset.prod_val S).symm, normalizedFactors_prod_eq S.val
      (fun P hp => irreducible_of_normalized_factor P (hh hp))]
  conv_rhs => rw [← Multiset.map_id S.val]
  exact Multiset.map_congr rfl (fun P hp => normalize_normalized_factor P (hh hp))
lemma chosen_injective (A : K[X]) {S T : Finset K[X]} (hS : S⊆(normalizedFactors A).toFinset)
    (hT : T⊆(normalizedFactors A).toFinset) (h : chosen S=chosen T) : S=T :=
  Finset.val_inj.mp ((recovered _ _ hS).symm.trans ((congrArg normalizedFactors h).trans (recovered _ _ hT)))
theorem chosen_dvd_iff (A t : K[X]) (S : Finset K[X]) (hS : S⊆(normalizedFactors A).toFinset) :
    chosen S ∣ t ↔ ∀ P∈S, P∣t := by
  classical
  constructor
  · intro h P hp;exact (Finset.dvd_prod_of_mem (fun P : K[X] => P) hp).trans h
  · intro hall
    refine Finset.prod_dvd_of_coprime ?_ hall
    intro P hP Q hQ hne
    have hP' := Multiset.mem_toFinset.mp (hS hP)
    have hQ' := Multiset.mem_toFinset.mp (hS hQ)
    apply ((irreducible_of_normalized_factor P hP').isCoprime_or_dvd Q).resolve_right
    exact fun h => hne (normalizedFactors_eq_of_dvd A P hP' Q hQ' h)

variable [Fintype K]
theorem window_reindex {β : Type*} [AddCommMonoid β] (V : K[X]) (hV : V≠0) (H : ℕ) (F : K[X] → β) :
    ∑ s ∈ (Mi.V K (H-V.natDegree)).erase 0, F (V*s) =
      ∑ t ∈ ((Mi.V K H).erase 0).filter (fun t => V∣t), F t := by
  classical
  apply Finset.sum_bij (fun s _=>V*s)
  · intro s hs
    obtain ⟨hne,hlow⟩ := mem_erase.mp hs
    have hd := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp hlow)
    have hn := mul_ne_zero hV hne
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hn,Mi.memV.mpr ((natDegree_lt_iff_degree_lt hn).mp ?_)⟩,
      ⟨s,rfl⟩⟩
    rw [natDegree_mul hV hne];omega
  · intro s _ s' _ h;exact mul_left_cancel₀ hV h
  · intro t ht
    obtain ⟨ht, s, rfl⟩ := mem_filter.mp ht
    obtain ⟨hne,hlow⟩ := mem_erase.mp ht
    have hs : s≠0 := by intro he;apply hne;rw [he,mul_zero]
    have hd := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp hlow)
    rw [natDegree_mul hV hs] at hd
    exact ⟨s,mem_erase.mpr ⟨hs,Mi.memV.mpr ((natDegree_lt_iff_degree_lt hs).mp (by omega))⟩,rfl⟩
  · intros;rfl
theorem window_empty (V : K[X]) (hV : V≠0) (H : ℕ) (hd : H ≤ V.natDegree) :
    ((Mi.V K H).erase 0).filter (fun t => V∣t) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht,s,rfl⟩ := mem_filter.mp ht
  obtain ⟨hne,hlow⟩ := mem_erase.mp ht
  have hs : s≠0 := by intro he;apply hne;rw [he,mul_zero]
  have h := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp hlow)
  rw [natDegree_mul hV hs] at h;omega
end Seat6MarkedDivisors
end
end
