import Conjectures.Goldbach.DswStepRoughFourthMoment.CoreTransfer
import Conjectures.Goldbach.DswStepRoughFourthMoment.DiagonalCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.FrequencySupport4
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakElementary
import Conjectures.Goldbach.DswStepRoughFourthMoment.WindowScaling

section
-- MainAssembly
open Polynomial Finset
namespace DSWMain
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


def K4 (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) : ℝ :=
    (∑ u∈Mi.V K j, ∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
       ‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4) / (Fintype.card K:ℝ)^(4*(a+H)+r+j)
theorem K4_nonneg (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
    0 ≤ K4 ψ f b a H ds r j := by
  unfold K4
  apply div_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity


theorem moving_terminal (F:ℕ→ℕ→ℝ) (hF:∀r j, 0≤F r j)
    (I:ℕ→Finset ℕ) (J B R:ℕ) (hR:R∈I J)
    (grow:∀ k<B, I (J+k)⊆I (J+(k+1)))
    (cost:ℕ→ℝ)
    (hstep:∀ k<B, ∑ r∈I (J+k), (F r (J+k)-F r (J+(k+1))) ≤ cost k) :
    F R J ≤ (∑ r∈I (J+B), F r (J+B)) + ∑ k∈range B, cost k := by
  have h : ∀ m≤B, (∑ r∈I J, F r J) ≤
      (∑ r∈I (J+m), F r (J+m)) + ∑ k∈range m, cost k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hmb : m<B := Nat.lt_of_succ_le hm
      have H := ih hmb.le
      have H' := hstep m hmb
      rw [Finset.sum_sub_distrib] at H'
      have H'' := Finset.sum_le_sum_of_subset_of_nonneg (grow m hmb)
        (fun i _ _ => hF i (J+(m+1)))
      rw [Finset.sum_range_succ]
      linarith
  exact (Finset.single_le_sum (fun r _ => hF r J) hR).trans (h B le_rfl)




theorem K4_from_shells (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ)
    (J B R:ℕ) (I:ℕ→Finset ℕ) (hR:R∈I J) (grow:∀ k<B,I (J+k)⊆I (J+(k+1)))
    (shared coprime e1 e2:ℕ→ℝ) (terminal:ℝ)
    (endcase:∑ r∈I (J+B),K4 ψ f b a H ds r (J+B)≤terminal)
    (expansion:∀k<B, ∑r∈I (J+k),(K4 ψ f b a H ds r (J+k)-K4 ψ f b a H ds r (J+(k+1))) = shared k+coprime k)
    (hshared:∀k<B, shared k≤e1 k) (hcoprime:∀k<B,coprime k≤e2 k) :
    K4 ψ f b a H ds R J ≤ terminal+∑ k∈range B,(e1 k+e2 k) := by
  apply (moving_terminal _ (K4_nonneg ψ f b a H ds) I J B R hR grow
    (fun k => e1 k+e2 k) (fun k hk=> ?_)).trans (add_le_add endcase le_rfl)
  rw [expansion k hk]
  exact add_le_add (hshared k hk) (hcoprime k hk)
end
end DSWMain
end
