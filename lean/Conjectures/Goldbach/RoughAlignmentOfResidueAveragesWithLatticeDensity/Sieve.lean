import Conjectures.Goldbach.RoughAlignmentOfResidueAveragesWithLatticeDensity.Abel
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Choose.Sum
open Finset
open scoped Classical
namespace Ral
noncomputable section

def mulD (s : Finset ℕ) := ∏ p ∈ s, p

lemma layer (g m x : ℕ) (hg : 0 < g) (hm : 0 < m) :
    (if x.gcd (g*m) = g then (1:ℝ) else 0) =
    ∑ s ∈ m.primeFactors.powerset, if g * mulD s ∣ x then (-1:ℝ)^s.card else 0 := by
  by_cases h : g ∣ x
  · obtain ⟨y,rfl⟩ := h
    let U := m.primeFactors.filter (fun p => p ∣ y)
    have sub : (m.primeFactors.powerset.filter (fun s => g * mulD s ∣ g*y)) = U.powerset := by
      ext s
      rw [mem_filter,mem_powerset,mem_powerset]
      constructor
      · rintro ⟨l,r⟩ p hp
        have dv := Nat.dvd_of_mul_dvd_mul_left hg r
        exact mem_filter.mpr ⟨l hp, (dvd_prod_of_mem (fun p : ℕ => p) hp).trans dv⟩
      · intro hu
        have l : s ⊆ m.primeFactors := fun p hp => (mem_filter.mp (hu hp)).1
        refine ⟨l,Nat.mul_dvd_mul_left g ?_⟩
        exact prod_primes_dvd y (fun _ hp => (Nat.prime_of_mem_primeFactors (l hp)).prime)
          (fun _ hp => (mem_filter.mp (hu hp)).2)
    have he : U = ∅ ↔ y.gcd m = 1 := by
      rw [← Nat.coprime_iff_gcd_eq_one]
      constructor
      · intro eu
        apply Nat.coprime_of_dvd
        intro p pp hp dv
        have hu : p ∈ U := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,dv,hm.ne'⟩,hp⟩
        simp [eu] at hu
      · intro co
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨l,r⟩ := mem_filter.mp hp
        obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp l
        exact pp.ne_one (Nat.eq_one_of_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd r dv))
    have eq : g * y.gcd m = g ↔ y.gcd m = 1 := by
      constructor
      · intro h
        apply Nat.eq_of_mul_eq_mul_left hg
        simpa using h
      · simp +contextual
    rw [← sum_filter, sub, Nat.gcd_mul_left, if_congr eq rfl rfl]
    have h0 := Finset.sum_powerset_neg_one_pow_card (x:=U)
    rw [if_congr he rfl rfl] at h0
    exact_mod_cast h0.symm
  · have hn : x.gcd (g*m) ≠ g := fun e => h (e ▸ Nat.gcd_dvd_left _ _)
    rw [ite_eq_right hn]
    symm
    apply sum_eq_zero
    intro s _
    exact ite_eq_right (fun e => h ((Nat.dvd_mul_right g _).trans e))

lemma tot (m : ℕ) : (m.totient:ℝ) = (m:ℝ) *
    ∑ s ∈ m.primeFactors.powerset, (-1:ℝ)^s.card / (mulD s:ℝ) := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors m)
  push_cast at h
  rw [h]
  congr 1
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add]
  refine sum_congr rfl fun s hs => ?_
  simp [mulD,prod_neg,prod_inv_distrib,div_eq_mul_inv]

lemma convertSum (g m M X : ℕ) (h : 0 < g) (l : 0 < m) (f : ℕ → ℝ) :
    total (fun x => M ∣ x ∧ x.gcd (g*m) = g) f X =
      ∑ s ∈ m.primeFactors.powerset, (-1:ℝ)^s.card *
        total (fun x => M ∣ x ∧ g * mulD s ∣ x) f X := by
  unfold total
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=m.primeFactors.powerset)]
  apply sum_congr rfl
  intro x _
  by_cases hx : M ∣ x
  · simp only [hx,true_and]
    have e := congrArg (fun z : ℝ => z * f x) (layer g m x h l)
    simpa only [sum_mul,ite_mul,one_mul,zero_mul,mul_ite,mul_zero] using e
  · simp [hx]

end
end Ral
