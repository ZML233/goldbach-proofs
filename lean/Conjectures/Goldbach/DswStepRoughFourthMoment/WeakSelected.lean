import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedK4Rows
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakMomentLink

section
-- WeakSelected
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem sample_selected (p : Rows K→Prop) (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
  (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (f : Polynomial K→ℂ) (b : K→ℂ)
  (a H : ℕ) (ds : Multiset ℕ) (r j : ℕ) :
  let s := Seat6Partition.rows K a H
  let B := (Fintype.piFinset (fun _ : Fin 4 => s)).filter p
  let W := wt4 (rowweight f b H ds)
  let θ : Polynomial K := X^(a-H)
  DSWSharedReal.sample p ψ f b a H ds r j =
    (∑ x ∈ B, if window (prodD x) (θ*num4 x) j then
      W x * cfreq ψ r (prodD x) (num4 x) else 0).re /
        (Fintype.card K:ℝ)^(4*(a+H)+r) := by
  classical
  let s := Seat6Partition.rows K a H
  let B := (Fintype.piFinset (fun _ : Fin 4 => s)).filter p
  let W := wt4 (rowweight f b H ds)
  let θ : Polynomial K := X^(a-H)
  let V := Mi.V K j
  let M := Mi.M K r
  let U := fun c : Polynomial K => (Mi.V K r).filter (fun w => IsCoprime w c)
  let G := fun (x : Rows K) (u c w : Polynomial K) => if IsCoprime c (prodD x) then
    W x*Mi.E ψ (prodD x) (θ*u*num4 x)*Mi.E ψ c (w*invNum c x) else 0
  let F := fun x : Rows K => if window (prodD x) (θ*num4 x) j then W x*cfreq ψ r (prodD x) (num4 x) else 0
  have hmon (x : Rows K) (hx : x ∈ B) (i : Fin 4) : (x i).1.Monic :=
    (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)).1).1
  have at0 (u c w : Polynomial K) (hc : c∈M) (v : Polynomial K×Polynomial K) :
      DSWSharedReal.atom ψ f b a H r ds u c w v =
      rowweight f b H ds v * rowphase ψ θ u c w v := by
    obtain ⟨hm,hd⟩ := Mi.miff.mp hc
    simp only [DSWSharedReal.atom,Seat6PrimitiveRow.term,rowweight,rowphase,θ,
      inverse_selection v.1 c r hm hd]
    by_cases h : IsCoprime v.2 v.1 <;> by_cases h' : Squarefree v.1 ∧ Seat6PrimitiveRow.dt v.1 = ds <;>
        by_cases h'' : IsCoprime v.1 c <;> simp [h,h',h'',mul_assoc]
  have H0 : (∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, ∑ x ∈ B,
    DSWSharedReal.quadTerm (DSWSharedReal.atom ψ f b a H r ds u c w) x) =
       (Fintype.card K:ℂ)^j * (∑ x ∈ B,F x) := by
    calc
      _ = ∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, ∑ x ∈ B, G x u c w := by
        apply sum_congr rfl; intro u hu
        apply sum_congr rfl; intro c hc
        apply sum_congr rfl; intro w hw
        apply sum_congr rfl; intro x hx
        simp only [DSWSharedReal.quadTerm,at0 u c w hc]
        exact four_phase ψ ha hn (rowweight f b H ds) x (hmon x hx) θ u c w
      _ = ∑ x ∈ B, ∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, G x u c w := by
        simp_rw [sum_comm (s:=U _) (t:=B)]
        simp_rw [sum_comm (s:=M) (t:=B)]
        rw [sum_comm]
      _ = _ := by
        rw [mul_sum]; apply sum_congr rfl; intro x hx
        exact fixed_tuple ψ ha hn hne _ x (hmon x hx) θ r j
  have Hr := congrArg Complex.re H0
  simp only [Complex.re_sum,Complex.mul_re,←Nat.cast_pow,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at Hr
  change (∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, (∑ x ∈ B, DSWSharedReal.quadTerm
    (DSWSharedReal.atom ψ f b a H r ds u c w) x).re) / _ = _
  have he : (∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, (∑ x ∈ B, DSWSharedReal.quadTerm
    (DSWSharedReal.atom ψ f b a H r ds u c w) x).re) =
      (Fintype.card K:ℝ)^j*(∑ x ∈ B,F x).re := by
    simpa [←Nat.cast_pow,Complex.re_sum] using Hr
  rw [he,pow_add (Fintype.card K:ℝ) (4*(a+H)+r) j]
  have hq : (Fintype.card K:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp <;> rfl
end DSWWeak
end
end
