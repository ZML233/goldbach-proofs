import Conjectures.Erdos.P334.Weights
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common

/- Products of one prime per disjoint band. The prime divisor test is
   prime_dvd_finset_prod from KcTargetThm26BilinearV2.Minor.Red.Common. -/
noncomputable section
open Finset
open scoped Classical

namespace PD334

theorem prod_mass_le_mass {ι : Type*} [Fintype ι]
    (P : ι → Finset ℕ) (A : Finset ℕ)
    (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hA : ∀ f : ι → ℕ, (∀ i, f i ∈ P i) → (∏ i, f i) ∈ A) :
    (∏ i, mass (P i)) ≤ mass A := by
  let F := Fintype.piFinset P
  let v : (ι → ℕ) → ℕ := fun f => ∏ i, f i
  have hv : Set.InjOn v (F : Set (ι → ℕ)) := by
    intro f hf g hg he
    have hf' : ∀ i, f i ∈ P i := Fintype.mem_piFinset.mp hf
    have hg' : ∀ i, g i ∈ P i := Fintype.mem_piFinset.mp hg
    funext i
    have dvd : f i ∣ ∏ j, g j := by
      change f i ∣ v g
      rw [← he]
      exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := KcThm26.MinRed.prime_dvd_finset_prod (hp i _ (hf' i)) dvd
    have eq := (Nat.prime_dvd_prime_iff_eq (hp i _ (hf' i)) (hp j _ (hg' j))).mp hj
    have hij : i = j := by
      by_contra hne
      apply Finset.disjoint_left.mp (hd i j hne) (hf' i)
      rw [eq]
      exact hg' j
    exact hij.symm ▸ eq
  have sub : F.image v ⊆ A := by
    intro d hd'
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hd'
    exact hA f (Fintype.mem_piFinset.mp hf)
  unfold mass
  calc
    _ = ∑ f ∈ F, ∏ i, 1 / (f i : ℝ) :=
      Finset.prod_univ_sum P (fun _ p => 1 / (p : ℝ))
    _ = ∑ d ∈ F.image v, 1 / (d : ℝ) := by
      rw [Finset.sum_image hv]
      refine sum_congr rfl fun f _ => ?_
      simp only [v, one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

end PD334
