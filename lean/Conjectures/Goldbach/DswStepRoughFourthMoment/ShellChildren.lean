import Conjectures.Goldbach.DswStepRoughFourthMoment.ActualChildren

section
-- ShellChildren
open Finset Polynomial DSWWeak Score5Actual Score5Shell Score5Branch
namespace Score5Branch
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem shell_eq (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1)
    (hne:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H j L B:ℕ) (ds:Multiset ℕ)
    (hH:1≤H) (hHa:H≤a) (hL:1≤L) (hLB:L≤B) (hBL:B+L+j=3*a+H) :
    DSWSharedReal.shell DSWSharedReal.pairwise ψ f b a H ds (Icc L B) j =
     (∑i∈Icc 1 B, ∑l∈Ico (L-i) (L+i),∑h∈range (l+1),
       (child ψ f b a H (l-h) j i h ds-child ψ f b a H (l-h) (j+1) i h ds)).re /
       (Fintype.card K:ℝ)^(4*(a+H)) := by
  rw [original_coprime_inverse ψ ha hn hne f b a H j L B ds hH hHa hL hLB hBL]
  congr 2
  let S:=rows K a H
  let u:=fun (x:Rows K) (i:ℕ)=>Score5DSW.renorm (prodD x) i
  let v:=fun (x:Rows K) (h:ℕ)=>Score5DSW.undo (prodD x) h
  let z:=fun (x:Rows K) (r:ℕ)=>Score5DSW.summed ψ (prodD x) (num4 x) r
  let I:=fun (x:Rows K) (j:ℕ)=>infinityIndicator x a H j
  let W:=wt f b H ds
  let T:=fun x i l h=>W x*(I x j-I x (j+1))*u x i*v x h*z x (l-h)
  calc
   _ = ∑x∈S,∑i∈Icc 1 B,∑l∈Ico (L-i) (L+i),∑h∈range (l+1),T x i l h := by
     apply sum_congr rfl;intro x _
     simp only [mul_sum]
     apply sum_congr rfl;intro i _
     apply sum_congr rfl;intro l _
     apply sum_congr rfl;intro h _
     dsimp [T,u,v,z,W,I];ring
   _ = ∑i∈Icc 1 B,∑l∈Ico (L-i) (L+i),∑h∈range (l+1),∑x∈S,T x i l h := by
     rw [sum_comm];apply sum_congr rfl;intro i _
     rw [sum_comm];apply sum_congr rfl;intro l _
     rw [sum_comm]
   _ = _ := by
     apply sum_congr rfl;intro i _
     apply sum_congr rfl;intro l _
     apply sum_congr rfl;intro h _
     unfold child
     rw [←sum_sub_distrib]
     apply sum_congr rfl;intro x _
     dsimp [T,u,v,z,W,I];ring

theorem finite_bound (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1)
    (hne:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H j L B n:ℕ) (ds:Multiset ℕ)
    (hH:1≤H) (hHa:H≤a) (hL:1≤L) (hLB:L≤B) (hBL:B+L+j=3*a+H) (han:a≤n)
    (scale cost:ℝ) (hs:0≤scale) (hc:0≤cost)
    (bound:∀i∈Icc 1 B,∀l∈Ico (L-i) (L+i),∀h∈range (l+1),∀e≤1,
        scale*(‖child ψ f b a H (l-h) (j+e) i h ds‖/(Fintype.card K:ℝ)^(4*(a+H)))≤cost) :
    scale * DSWSharedReal.shell DSWSharedReal.pairwise ψ f b a H ds (Icc L B) j ≤
          2*(4*(n:ℝ)+1)^3 *cost := by
  let A:=Icc 1 B
  let E:=fun i=>Ico (L-i) (L+i)
  let V:=fun l=>range (l+1)
  let F:=fun i l h j=>child ψ f b a H (l-h) j i h ds
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H))
  have hQ:0<Q:=pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hB : B ≤ 4*n :=by omega
  let c:ℝ:=4*n+1
  have cpos:0≤c:=by dsimp[c];positivity
  have h1:(A.card:ℝ)≤c :=by
    dsimp [A,c];rw [Nat.card_Icc];exact_mod_cast (show B+1-1≤4*n+1 by omega)
  have h2 (i) (hi:i∈A):((E i).card:ℝ)≤c :=by
    have hi':i≤B:=(mem_Icc.mp hi).2
    dsimp [E,c];rw [Nat.card_Ico];exact_mod_cast (show L+i-(L-i)≤4*n+1 by omega)
  have h3 (i) (hi:i∈A) (l) (hl:l∈E i):((V l).card:ℝ)≤c :=by
    have hi':i≤B:=(mem_Icc.mp hi).2
    have hl':l<L+i:=(mem_Ico.mp hl).2
    dsimp [V,c];rw [card_range];exact_mod_cast (show l+1≤4*n+1 by omega)
  have H0 (i) (hi:i∈A) (l) (hl:l∈E i) (h) (hh:h∈V l):
      scale*((F i l h j-F i l h (j+1)).re/Q) ≤ 2*cost := by
    have a0:=bound i hi l hl h hh 0 (by decide)
    have a1:=bound i hi l hl h hh 1 (by decide)
    change scale*(‖F i l h j‖/Q)≤cost at a0
    change scale*(‖F i l h (j+1)‖/Q)≤cost at a1
    have h0:= (Complex.re_le_norm _).trans (norm_sub_le (F i l h j) (F i l h (j+1)))
    have hh0:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h0 hQ.le) hs
    rw [add_div,mul_add] at hh0;linarith
  rw [shell_eq ψ ha hn hne f b a H j L B ds hH hHa hL hLB hBL]
  change scale*((∑i∈A,∑l∈E i,∑h∈V l,(F i l h j-F i l h (j+1))).re/Q)≤_
  simp only [Complex.re_sum,sum_div,mul_sum]
  calc
    _ ≤ ∑i∈A,∑l∈E i,∑h∈V l,(2*cost) := by
      apply sum_le_sum;intro i hi;apply sum_le_sum;intro l hl;apply sum_le_sum;intro h hh
      exact H0 i hi l hl h hh
    _ ≤ ∑i∈A,∑l∈E i,c*(2*cost) := by
      apply sum_le_sum;intro i hi;apply sum_le_sum;intro l hl
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h3 i hi l hl) (by positivity)
    _ ≤ ∑i∈A,c*(c*(2*cost)) := by
      apply sum_le_sum;intro i hi
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h2 i hi) (by positivity)
    _ ≤ c*(c*(c*(2*cost))) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by dsimp [c];ring
end
end Score5Branch
end
