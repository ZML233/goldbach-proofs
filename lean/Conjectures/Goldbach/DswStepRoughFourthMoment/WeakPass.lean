import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakFinal
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakMomentLink

section
-- WeakPass
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem weight_abs (f : Polynomial K→ℂ) (b : K→ℂ) (H : ℕ) (ds : Multiset ℕ)
    (hf : ∀ v, ‖f v‖≤1) (hb : ∀ z, ‖b z‖≤1) (x : Rows K) : ‖wt4 (wtA f b H ds) x‖≤1 := by
  classical
  have hm (m : Multiset (Polynomial K)) : ‖(m.map f).prod‖ ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons v m ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul]
      exact mul_le_one₀ (hf v) (norm_nonneg _) ih
  unfold wt4
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro i _; exact norm_nonneg _
  · intro i _
    have ht : ‖wtA f b H ds (x i)‖ ≤ 1 := by
      unfold wtA rowweight
      split
      · simp
      · split
        · rw [norm_mul];exact mul_le_one₀ (hm _) (norm_nonneg _) (hb _)
        · simp
    by_cases hi : i.val<2 <;> simpa [pick4,hi] using ht

theorem exact_split (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (f : Polynomial K→ℂ) (b : K→ℂ) (a H r j : ℕ)
    (ds : Multiset ℕ) :
    let B := Fintype.piFinset (fun _ : Fin 4 => denA K a ds ×ˢ Mi.V K H)
    let W := wt4 (wtA f b H ds)
    let θ : Polynomial K := X^(a-H)
    let V := fun (x : Rows K) => W x*kernel ψ r (prodD x) (num4 x)
    let q : ℝ := Fintype.card K
    (((∑ u ∈ Mi.V K j, ∑ c ∈ Mi.M K r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c),
       ‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4) / q^(4*(a+H)+r+j) : ℝ):ℂ) =
       ((∑ x ∈ B.filter (fun x => num4 x=0), V x) +
        (∑ x ∈ B.filter (fun x => num4 x≠0 ∧ window (prodD x) (θ*num4 x) j), V x)) /
          (Fintype.card K:ℂ)^(4*(a+H)+r) := by
  classical
  let B := Fintype.piFinset (fun _ : Fin 4 => denA K a ds ×ˢ Mi.V K H)
  let W := wt4 (wtA f b H ds)
  let θ : Polynomial K := X^(a-H)
  let V := fun x : Rows K => W x*kernel ψ r (prodD x) (num4 x)
  have hpiece :
      (∑ x ∈ B, if window (prodD x) (θ*num4 x) j then V x else 0) =
      (∑ x ∈ B.filter (fun x => num4 x=0), V x) +
      (∑ x ∈ B.filter (fun x => num4 x≠0 ∧ window (prodD x) (θ*num4 x) j), V x) := by
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl;intro x hx
    by_cases hz : num4 x=0
    · simp [hz,window]
    · by_cases hw : window (prodD x) (θ*num4 x) j <;> simp [hz,hw]
  have h := primitive_expansion ψ ha hn hne f b a H r j ds
  change _ = (Fintype.card K:ℂ)^j*(∑ x ∈ B, if window (prodD x) (θ*num4 x) j then V x else 0) at h
  rw [hpiece] at h
  dsimp only
  push_cast at h ⊢
  rw [h, pow_add (Fintype.card K:ℂ) (4*(a+H)+r) j]
  have hq : (Fintype.card K:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp <;> rfl

end DSWWeak
end
end
