import Conjectures.Goldbach.DswStepRoughFourthMoment.DiagonalCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakRealRow
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakTuple

section
-- FrozenZeroMain
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def zeroPick4 (i : Fin 4) (z : ℂ) := if i.val<2 then z else conj z
def zeroWt4 (wt : Polynomial K×Polynomial K → ℂ) (x : Rows K) := ∏ i, zeroPick4 i (wt (x i))

def zeroSet (K : Type) [Field K] [Fintype K] [DecidableEq K] (a H : ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => (Mi.M K a) ×ˢ (Mi.V K H).erase 0)).filter (fun x => num4 x = 0)

def zeroKern (ψ : K→ℂ) (r : ℕ) (x : Rows K) :=
  ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c (prodD x)),
    ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*num4 x)

theorem actual_zero_parameters (ψ : K→ℂ) (hn : ∀ z, ‖ψ z‖=1)
    (f : K[X]→ℂ) (b : K→ℂ) (hf : ∀ p, ‖f p‖≤1) (hb : ∀ s, ‖b s‖≤1)
    (a H r j : ℕ) (hha : H≤a) (ds : Multiset ℕ) :
    let q : ℝ := Fintype.card K
    ‖∑ x ∈ zeroSet K a H, zeroWt4 (rowweight f b H ds) x * zeroKern ψ r x‖ *
      q^j / q^(4*(a+H)+r+j) ≤ (((2*(a+H)+1)*16^(4*ds.card):ℕ):ℝ)*q^r/q^(2*(a+H)) := by
  classical
  let Z := zeroSet K a H
  let R (v : K[X] × K[X]) : Prop := IsCoprime v.2 v.1 ∧ Squarefree v.1 ∧ Seat6PrimitiveRow.dt v.1 = ds
  let Z' := Z.filter (fun x => ∀ i, R (x i))
  let W := zeroWt4 (rowweight f b H ds)
  have idx (x : Rows K) (h : x ∈ Z') (i : Fin 4) :
      (x i).1 ∈ Mi.M K a ∧ (x i).2 ∈ (Mi.V K H).erase 0 := by
    exact mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp h).1).1 i)
  have good (x) (h : x ∈ Z') (i) := (mem_filter.mp h).2 i
  have nul (x) (h : x ∈ Z') : num4 x = 0 := (mem_filter.mp (mem_filter.mp h).1).2
  have same : (∑ x ∈ Z', W x * zeroKern ψ r x) = ∑ x ∈ Z, W x * zeroKern ψ r x := by
    apply sum_subset (filter_subset _ _)
    intro x hx hnot
    have ng : ¬∀ i, R (x i) := fun hp => hnot (mem_filter.mpr ⟨hx,hp⟩)
    push_neg at ng
    obtain ⟨i,hi⟩ := ng
    have he : rowweight f b H ds (x i)=0 := if_neg hi
    have hzero : W x=0 := by
      apply Finset.prod_eq_zero (mem_univ i)
      by_cases hc : i.val<2 <;> simp [zeroPick4,hc,he]
    rw [hzero,zero_mul]
  have bound (x) (hx : x ∈ Z') : ‖W x‖ ≤ 1 := by
    apply (Finset.norm_prod_le _ _).trans
    apply Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    intro i _
    have ww : ‖rowweight f b H ds (x i)‖≤1 := by
      rw [rowweight,if_pos (good x hx i),norm_mul]
      exact mul_le_one₀ (Seat6Terminal.coef_bound f hf _) (norm_nonneg _) (hb _)
    by_cases hi : i.val<2 <;> simpa only [zeroPick4,hi,ite_true,ite_false,Complex.norm_conj] using ww
  let v (x : Rows K) := ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c (∏ i, (x i).1)),
     ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*(0:K[X]))
  have keq (x) (hx : x∈Z') : zeroKern ψ r x = v x := by
    simp only [zeroKern,prodD,nul x hx,v] <;> congr! <;> first | exact Subsingleton.elim _ _ | rfl
  change ‖∑ x ∈ Z, W x * zeroKern ψ r x‖ * _ / _ ≤ _
  rw [← same]
  have sw : (∑ x ∈ Z', W x*zeroKern ψ r x) = ∑ x ∈ Z', W x*v x :=
    sum_congr rfl (fun x hx => by rw [keq x hx])
  rw [sw]
  exact DswFourthDiagonal.weighted_zero_terminal hha ds ψ hn Z' W bound
    (fun x hx i => (idx x hx i).1) (fun x hx i => (good x hx i).2.1)
    (fun x hx i => (good x hx i).2.2) (fun x hx i => (mem_erase.mp (idx x hx i).2).2)
    (fun x hx i => (good x hx i).1.symm) nul

end DSWWeak
end
end
