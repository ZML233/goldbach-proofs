import Mathlib.Data.Nat.Choose.Sum
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore

section
-- SharedMobius4
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace DSWSharedMobius
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def marks (A : K[X]) := (normalizedFactors A).toFinset
lemma coprime_iff_empty (A t : K[X]) (ha : A≠0) :
    IsCoprime t A ↔ (marks A).filter (fun P=>P∣t) =∅ := by
  rw [isCoprime_comm,←isRelPrime_iff_isCoprime]
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm,ht⟩ := mem_filter.mp hp
    have hP := Multiset.mem_toFinset.mp hm
    exact (prime_of_normalized_factor p hP).not_isUnit (h (dvd_of_mem_normalizedFactors hP) ht)
  · intro he
    rw [isRelPrime_iff_no_prime_factors ha]
    intro p hpa hpt hp
    obtain ⟨P,hP,assoc⟩ := exists_mem_normalizedFactors_of_dvd ha hp.irreducible hpa
    have hm : P∈(marks A).filter (fun Q=>Q∣t) := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hP,assoc.dvd_iff_dvd_left.mp hpt⟩
    simpa [he] using hm


theorem coeff (A t : K[X]) (ha : A≠0) :
    (if IsCoprime t A then (1:ℂ) else 0) = ∑ S ∈ (marks A).powerset,
       if ∀ P∈S,P∣t then (-1:ℂ)^S.card else 0 := by
  let B := (marks A).filter (fun P=>P∣t)
  have he : ((marks A).powerset).filter (fun S=>∀ P∈S,P∣t) = B.powerset := by
    ext S
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨h1,h2⟩ p hp;exact mem_filter.mpr ⟨h1 hp,h2 p hp⟩
    · intro h; exact ⟨fun p hp=>(mem_filter.mp (h hp)).1,fun p hp=>(mem_filter.mp (h hp)).2⟩
  rw [←sum_filter,he,coprime_iff_empty A t ha]
  rw [show (marks A).filter (fun P=>P∣t)=B from rfl]
  have hsign := Finset.sum_powerset_neg_one_pow_card (x:=B)
  split_ifs with h
  · simp [h]
  · rw [if_neg h] at hsign
    exact_mod_cast hsign.symm


theorem row_mobius (A : K[X]) (ha : A≠0) (H : ℕ) (f : K[X]→ℂ) :
    (∑ t∈(Mi.V K H).erase 0, if IsCoprime t A then f t else 0) =
    ∑ S ∈ (marks A).powerset, (-1:ℂ)^S.card *
       ∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀ P∈S,P∣t), f t := by
  calc _=∑ t∈(Mi.V K H).erase 0, (if IsCoprime t A then (1:ℂ) else 0)*f t := by
         apply sum_congr rfl; intro t _;split_ifs <;> simp
       _=_ := by
         simp_rw [coeff A _ ha,Finset.sum_mul]
         rw [Finset.sum_comm]
         apply sum_congr rfl;intro S _
         rw [Finset.sum_filter,Finset.mul_sum]
         apply sum_congr rfl; intro t _;split_ifs <;>simp
end DSWSharedMobius
end
end
