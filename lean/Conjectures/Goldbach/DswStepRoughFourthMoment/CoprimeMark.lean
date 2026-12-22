import Conjectures.Goldbach.DswStepRoughFourthMoment.MixedKernel3
import Conjectures.Goldbach.DswStepRoughFourthMoment.RealCoprimeInv
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeightedLaw

section
-- CoprimeMark
open Finset Polynomial DSWWeak Score5Markers Score5Shell
namespace Score5Mark
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
abbrev allRows (K:Type) [Field K] [Fintype K] [DecidableEq K] (a H:ℕ) :=
  Fintype.piFinset (fun _:Fin 4=>Seat6Partition.rows K a H)
theorem row_law (a H:ℕ) {C:ℝ} (hC:0<C) (g:K[X]→ℂ) (hg:∀p,‖g p‖≤C) :
    let U:=Score5Pool.pool (K:=K) a
    ∃ (μ:(U→Fin 9)→ℝ) (G:(U→Fin 9)→K[X]→ℂ), (∀y,0≤μ y) ∧ (∑y,μ y)=1 ∧
     (∀ y p, ‖G y p‖≤5*C) ∧ ∀x∈allRows K a H,(∑y,(μ y:ℂ)*marks (G y) x)=
        if DSWSharedReal.pairwise x then marks g x else 0 := by
  intro U
  obtain ⟨μ,M,hpos,hun,hn,he⟩:=Score5Pool.positive_law hC (fun p:U=>g p) (fun p=>hg p)
  let G (y:U→Fin 9) (p:K[X]) : ℂ := if hp:p∈U then M y ⟨p,hp⟩ else 0
  refine ⟨μ,G,hpos,hun,?_,?_⟩
  · intro y p;dsimp [G];split
    · exact hn _ _
    · simpa using (show 0≤5*C by positivity)
  · intro x hx
    let S (i:Fin 4) := Score5Weighted.supp (x i).1
    have hm (i) := (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1
    have hs (i):S i⊆U:=Score5Pool.in_pool (hm i)
    have hd : Score5Markers.distinctRows (Score5Pool.restricted U S) ↔ DSWSharedReal.pairwise x :=
      (Score5Pool.restrict_iff U S hs).trans (Score5Pool.dis_eq (fun i=>(x i).1) (fun i=>(Mi.miff.mp (hm i)).1.ne_zero))
    have H (z:K[X]→ℂ) : Score5Pool.rowProd (Score5Pool.restricted U S) (fun p=>z p.val)=marks z x := by
      unfold Score5Pool.rowProd marks
      apply prod_congr rfl;intro i _
      exact Finset.prod_subtype_of_mem z (hs i)
    have hg0 (y) : (fun p:U=>G y p.val)=M y := by funext p;simp [G,p.property]
    have hM (y):Score5Pool.rowProd (Score5Pool.restricted U S) (M y) = marks (G y) x := by
      rw [←hg0];exact H (G y)
    simpa only [hM,H,hd] using he (Score5Pool.restricted U S)

def Z (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) (x:Rows K):ℂ :=
   if window (prodD x) (X^(a-H)*num4 x) j then
       wt4 (rowweight f b H ds) x*cfreq ψ r (prodD x) (num4 x) else 0
theorem marked_sum (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
    ∑x∈allRows K a H,Z ψ f b a H ds r j x*marks g x=markedKernel ψ f g b a H ds r j := by
  apply sum_congr rfl;intro x _
  dsimp [Z];split_ifs <;> ring

theorem filtered_bound {C:ℝ} (hC:0<C) (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t)
    (hn:∀s,‖ψ s‖=1) (hne:∃s,ψ s≠1) (f g:K[X]→ℂ) (b:K→ℂ)
    (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) (hf:∀p,‖f p‖≤1) (hg:∀p,‖g p‖≤C) (M:ℝ)
    (hK:∀F:K[X]→ℂ,(∀p,‖F p‖≤1) → DSWMain.K4 ψ F b a H ds r j ≤ M):
    ‖∑x∈Score5Actual.rows K a H,Z ψ f b a H ds r j x*marks g x‖ /
    (Fintype.card K:ℝ)^(4*(a+H)+r) ≤ (5*C)^(4*ds.card)*M := by
  let U:=Score5Pool.pool (K:=K) a
  obtain ⟨μ,G,hpos,hm,hg',he⟩:=row_law a H hC g hg
  let F:=Z ψ f b a H ds r j
  let Y (y:U→Fin 9):=markedKernel ψ f (G y) b a H ds r j
  have hh : (∑x∈Score5Actual.rows K a H,F x*marks g x) = ∑y,(μ y:ℂ)*Y y := by
    change (∑x∈(allRows K a H).filter DSWSharedReal.pairwise,F x*marks g x)=_
    rw [sum_filter]
    calc
      _ = ∑x∈allRows K a H,∑y,(μ y:ℂ)*(F x*marks (G y) x) := by
        apply sum_congr rfl;intro x hx
        calc
          _ = F x*(∑y,(μ y:ℂ)*marks (G y) x) := by rw [he x hx];split_ifs <;> simp
          _ = _ := by rw [mul_sum];apply sum_congr rfl;intros;ring
      _ = _ := by rw [sum_comm];apply sum_congr rfl;intro y _;rw [←mul_sum,marked_sum]
  change ‖∑x∈Score5Actual.rows K a H,F x*marks g x‖ / _ ≤ _
  rw [hh]
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H)+r)
  have hq:0<Q:=pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hY (y):‖Y y‖≤(5*C)^(4*ds.card)*M*Q := by
    apply (div_le_iff₀ hq).mp
    exact mixed_kernel_bound (by positivity : 0<5*C) ψ ha hn hne f (G y) b a H ds r j hf (fun p _=>hg' y p) M hK
  apply (div_le_iff₀ hq).mpr
  calc
   _ ≤ ∑ y,‖(μ y:ℂ)*Y y‖ := norm_sum_le _ _
   _ ≤ ∑ y,μ y*((5*C)^(4*ds.card)*M*Q) := by
     apply sum_le_sum;intro y _
     rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos y)]
     exact mul_le_mul_of_nonneg_left (hY y) (hpos y)
   _ = _ := by rw [←sum_mul, hm,one_mul]
end
end Score5Mark
end
