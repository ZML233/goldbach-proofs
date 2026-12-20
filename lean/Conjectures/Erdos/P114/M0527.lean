import Conjectures.Erdos.P114.M0510
import Mathlib.Tactic
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace EHP
def indexWeights {m k : ℕ} (f : Fin k → Fin m) (w : Fin k → ℝ) (j : Fin m) :=
  ∑ i, if j=f i then w i else 0
theorem indexWeights_smul_sum {m k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Fin k → Fin m) (w : Fin k → ℝ) (v : Fin m → V) :
    (∑ j, indexWeights f w j • v j) = ∑ i, w i • v (f i) := by
  simp_rw [indexWeights,Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm]
  simp
theorem weightedRootEnergy_indexWeights {m k : ℕ} (ξ : Fin m → ℂ) (f : Fin k → Fin m)
    (w : Fin k → ℝ) : weightedRootEnergy ξ (indexWeights f w)=weightedRootEnergy (ξ ∘ f) w := by
  unfold weightedRootEnergy
  congr 1
  apply lintegral_congr
  intro z
  apply congrArg ENNReal.ofReal
  have hn := indexWeights_smul_sum f w (fun j => ‖1/(z-ξ j)‖)
  simp only [smul_eq_mul] at hn
  simp only [weightedRootDefect,hn,indexWeights_smul_sum,Function.comp_apply]
theorem weightedRootEnergy_mono_weights {m : ℕ} (ξ : Fin m → ℂ) (w v : Fin m → ℝ)
    (hw : ∀ i, 0≤w i) (h : ∀ i, w i≤v i) : weightedRootEnergy ξ w≤weightedRootEnergy ξ v := by
  have hsum := weightedRootEnergy_add ξ w (fun i => v i-w i) hw (fun i => sub_nonneg.mpr (h i))
  simpa only [add_sub_cancel] using (le_add_right (le_refl (weightedRootEnergy ξ w))).trans hsum
theorem weightedRootEnergy_finset_sum {ι : Type*} {m : ℕ} (ξ : Fin m → ℂ)
    (s : Finset ι) (w : ι → Fin m → ℝ) (hw : ∀ j ∈ s, ∀ i, 0≤w j i) :
    (∑ j ∈ s, weightedRootEnergy ξ (w j)) ≤ weightedRootEnergy ξ (fun i => ∑ j ∈ s, w j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simp_rw [Finset.sum_insert hj]
    exact (add_le_add (le_refl (weightedRootEnergy ξ (w j)))
      (ih (fun k hk => hw k (Finset.mem_insert_of_mem hk)))).trans (weightedRootEnergy_add ξ _ _
        (hw j (Finset.mem_insert_self _ _))
        (fun i => Finset.sum_nonneg (fun k hk => hw k (Finset.mem_insert_of_mem hk) i)))
end EHP
