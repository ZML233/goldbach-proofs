import Conjectures.Goldbach.DswStepRoughFourthMoment.ActualMarkedK4
import Conjectures.Goldbach.DswStepRoughFourthMoment.TrueWeightedExtraction
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakSelected

section
-- MixedKernel3
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def marks (g:K[X]→ℂ) (x:Rows K) := ∏ i, ∏ p∈Score5Weighted.supp (x i).1, g p

private theorem mul_rowweight (f g:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ)
   (v:K[X]×K[X]) (hm:v.1.Monic) :
   rowweight (fun p=>f p*g p) b H ds v =
     rowweight f b H ds v*(∏p∈Score5Weighted.supp v.1,g p) := by
  classical
  by_cases h : IsCoprime v.2 v.1 ∧ Squarefree v.1 ∧ Seat6PrimitiveRow.dt v.1=ds
  · simp only [rowweight,if_pos h,Seat6PrimitiveRow.W]
    have hn := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp h.2.1
    rw [Score5Weighted.supp,Finset.prod_eq_multiset_prod,Multiset.toFinset_val,hn.dedup]
    have he (l : Multiset K[X]) :
        (l.map (fun p=>f p*g p)).prod=(l.map f).prod*(l.map g).prod := by
      induction l using Multiset.induction_on with
      | empty => simp
      | cons p l ih => simp only [Multiset.map_cons,Multiset.prod_cons,ih]; ring
    rw [he];ring
  · simp [rowweight,h]

private theorem mixed_at (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (u c w:K[X]) (hc:c∈Mi.M K r) :
    let R := fun F=>Seat6ExactRow.prim ψ F b a H r ds u c w
    let G := fun p=>f p*g p
    let J := fun p=>f p*star (g p)
    R G*R G*star (R J*R J)=
      ∑ x ∈ Fintype.piFinset (fun _ :Fin 4 => Seat6Partition.rows K a H),
      marks g x * ∏ i, pick4 i (rowweight f b H ds (x i)*rowphase ψ (X^(a-H)) u c w (x i)) := by
  classical
  intro R G J
  let s := Seat6Partition.rows K a H
  let z := fun v=>rowweight f b H ds v*rowphase ψ (X^(a-H)) u c w v
  let m := fun v :K[X]×K[X]=>∏ p∈Score5Weighted.supp v.1,g p
  have vmon (v:K[X]×K[X]) (hv:v∈s) := (Mi.miff.mp (mem_product.mp hv).1).1
  have G0 : R G = ∑ v ∈ s,m v*z v := by
    rw [show R G=_ from primitive_row ψ G b a H r ds u c w hc]
    apply sum_congr rfl;intro v hv
    rw [show rowweight G b H ds v=_ from mul_rowweight f g b H ds v (vmon v hv)]
    dsimp [m,z];ring
  have J0 : R J = ∑ v ∈ s,(conj (m v))*z v := by
    rw [show R J=_ from primitive_row ψ J b a H r ds u c w hc]
    apply sum_congr rfl;intro v hv
    rw [show rowweight J b H ds v=_ from mul_rowweight f (fun p=>star (g p)) b H ds v (vmon v hv)]
    simp only [z,m,map_prod,Complex.star_def];ring
  have h (i:Fin 4) : (∑ v∈s,m v * pick4 i (z v))=if i.val<2 then R G else conj (R J) := by
    by_cases hi:i.val<2 <;> simp [pick4,hi,G0,J0,map_sum]
  change _=∑ x∈Fintype.piFinset (fun _ : Fin 4 => s), (∏ i,m (x i)) * ∏ i,pick4 i (z (x i))
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Finset.prod_univ_sum (fun _ : Fin 4=>s) (fun i v=>m v * pick4 i (z v))]
  simp_rw [h]
  rw [Fin.prod_univ_four]
  simp only [show ((0:Fin 4):ℕ)<2 by decide, show ((1:Fin 4):ℕ)<2 by decide,
    show ¬((2:Fin 4):ℕ)<2 by decide,show ¬((3:Fin 4):ℕ)<2 by decide,ite_true,ite_false,
    Complex.star_def,map_mul]
  ring

def markedKernel (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :=
  ∑ x ∈ Fintype.piFinset (fun _ :Fin 4=>Seat6Partition.rows K a H),
     if window (prodD x) (X^(a-H)*num4 x) j then
       wt4 (rowweight f b H ds) x * marks g x * cfreq ψ r (prodD x) (num4 x) else 0

theorem mixed_kernel_eq (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (f g:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
   let R:=Seat6Mixed.valR ψ b a H r ds
   let G:=fun p=>f p*g p
   let J:=fun p=>f p*star (g p)
   (∑ o ∈ Seat6Conclude.sample K r j,R G o*R G o*star (R J o*R J o)) =
     (Fintype.card K:ℂ)^j*markedKernel ψ f g b a H ds r j := by
  classical
  intro R G J
  let B:=Fintype.piFinset (fun _ : Fin 4=>Seat6Partition.rows K a H)
  let W:=wt4 (rowweight f b H ds)
  let θ:K[X]:=X^(a-H)
  let V:=Mi.V K j
  let M:=Mi.M K r
  let U:=fun c:K[X]=>(Mi.V K r).filter (fun w=>IsCoprime w c)
  let F:=fun (x:Rows K) (u c w:K[X])=>if IsCoprime c (prodD x) then
      (W x*marks g x)*Mi.E ψ (prodD x) (θ*u*num4 x)*Mi.E ψ c (w*invNum c x) else 0
  have hm (x:Rows K) (hx:x∈B) (i:Fin 4) : (x i).1.Monic :=
    (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1).1
  have h0 : (∑ o ∈ Seat6Conclude.sample K r j, R G o*R G o*star (R J o*R J o)) =
    ∑ u∈V,∑ c∈M,∑ w∈U c,∑ x∈B,F x u c w := by
    have expand : (∑ o ∈ Seat6Conclude.sample K r j,R G o*R G o*star (R J o*R J o)) =
      ∑ u∈V,∑ c∈M,∑ w∈U c, R G (u,c,w)*R G (u,c,w)*star (R J (u,c,w)*R J (u,c,w)) := by
      simp only [Seat6Conclude.sample,sum_product,sum_filter,V,M,U]
    rw [expand]
    apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro c hc
    apply sum_congr rfl;intro w _
    rw [show R G (u,c,w)*R G (u,c,w)*star (R J (u,c,w)*R J (u,c,w))=_ from mixed_at ψ f g b a H r ds u c w hc]
    apply sum_congr rfl;intro x hx
    rw [four_phase ψ ha hn _ x (hm x hx) _ u c w]
    dsimp [F,W,θ]
    split <;> ring
  rw [h0]
  simp_rw [sum_comm (s:=U _) (t:=B)]
  simp_rw [sum_comm (s:=M) (t:=B)]
  rw [sum_comm (s:=V) (t:=B),markedKernel,mul_sum]
  apply sum_congr rfl;intro x hx
  exact fixed_tuple ψ ha hn hne _ x (hm x hx) θ r j

theorem mixed_kernel_bound {C:ℝ} (hC:0<C) (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
   (hn:∀x,‖ψ x‖=1) (hne:∃x,ψ x≠1) (f g:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ)
   (hf:∀p,‖f p‖≤1) (hg:∀p:K[X],p.natDegree∈ds → ‖g p‖≤C) (M:ℝ)
   (hK:∀F:K[X]→ℂ,(∀p,‖F p‖≤1)→DSWMain.K4 ψ F b a H ds r j≤M) :
    ‖markedKernel ψ f g b a H ds r j‖ / (Fintype.card K:ℝ)^(4*(a+H)+r) ≤ C^(4*ds.card)*M := by
  have h:=Seat6Mixed.actual_signed_markedK4 hC ψ b a H r j ds f g hf hg M hK
  dsimp only at h
  rw [mixed_kernel_eq ψ ha hn hne f g b a H ds r j,norm_mul,norm_pow,Complex.norm_natCast,
    pow_add (Fintype.card K:ℝ) (4*(a+H)+r) j] at h
  have hq:(Fintype.card K:ℝ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rwa [mul_comm ((Fintype.card K:ℝ)^j),mul_div_mul_right _ _ (pow_ne_zero _ hq)] at h
end DSWWeak
end
end
