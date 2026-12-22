import Conjectures.Goldbach.DswStepRoughFourthMoment.MainAssembly
import Mathlib.Algebra.BigOperators.Fin

section
-- SharedK4Rows
open Finset Polynomial
open scoped ComplexConjugate Classical
noncomputable section
namespace DSWSharedReal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Quad (K : Type) [Field K] := Fin 4 → (K[X] × K[X])
def pairwise (x : Quad K) : Prop := ∀ i l : Fin 4, i≠l → IsCoprime (x i).1 (x l).1


def atom (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) (v:K[X]×K[X]) :=
  if IsCoprime v.2 v.1 then Seat6PrimitiveRow.term ψ f b a H r ds u c w v.1 v.2 else 0

def quadTerm (T : K[X]×K[X]→ℂ) (x : Quad K) : ℂ :=
  ∏ i, if i.val<2 then T (x i) else conj (T (x i))

def piece (p : Quad K → Prop) (T : K[X]×K[X]→ℂ) (a H : ℕ) : ℝ :=
  (∑ x ∈ (Fintype.piFinset (fun _ : Fin 4 => Seat6Partition.rows K a H)).filter p, quadTerm T x).re

theorem trueRowSplit (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) :
   let T := atom ψ f b a H r ds u c w
   ‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4 = piece (fun x => ¬pairwise x) T a H + piece pairwise T a H := by
  intro T
  let U := Seat6Partition.rows K a H
  let A := Fintype.piFinset (fun _ : Fin 4 => U)
  let S := ∑ v ∈ U, T v
  have he : S=Seat6ExactRow.prim ψ f b a H r ds u c w := by
    simp only [S,U,T,atom,Seat6Partition.rows,Finset.sum_product,Seat6ExactRow.prim]
  have hp : (∑ x ∈ A, quadTerm T x)=((‖S‖^4:ℝ):ℂ) := by
    have hi (i : Fin 4) : (∑ v ∈ U, if i.val<2 then T v else conj (T v))=if i.val<2 then S else conj S := by
      by_cases h:i.val<2 <;> simp [h,S,map_sum]
    unfold quadTerm
    rw [←Finset.prod_univ_sum (fun _ : Fin 4=>U) (fun i v=>if i.val<2 then T v else conj (T v))]
    simp_rw [hi]
    rw [Fin.prod_univ_four]
    simp only [show ((0:Fin 4):ℕ)<2 by decide, show ((1:Fin 4):ℕ)<2 by decide,
      show ¬((2:Fin 4):ℕ)<2 by decide,show ¬((3:Fin 4):ℕ)<2 by decide,ite_true,ite_false]
    push_cast
    calc _=(S*conj S)^2 := by ring
         _=_ := by rw [Complex.mul_conj'];ring
  have hp' : (∑ x ∈ A,quadTerm T x).re=‖S‖^4 := by rw [hp]; rfl
  rw [←he,←hp']
  unfold piece
  rw [← Complex.add_re, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro x _;by_cases h:pairwise x <;>simp [h]

def sample (p : Quad K→Prop) (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) : ℝ :=
   (∑ u ∈ Mi.V K j, ∑ c ∈ Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
     piece p (atom ψ f b a H r ds u c w) a H)/(Fintype.card K:ℝ)^(4*(a+H)+r+j)
theorem K4_split (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
   DSWMain.K4 ψ f b a H ds r j = sample (fun x=>¬pairwise x) ψ f b a H ds r j + sample pairwise ψ f b a H ds r j := by
  unfold DSWMain.K4 sample
  simp only [trueRowSplit,Finset.sum_add_distrib,add_div]

def shell (p:Quad K→Prop) (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (I:Finset ℕ) (j:ℕ) : ℝ :=
  ∑ r∈I,(sample p ψ f b a H ds r j-sample p ψ f b a H ds r (j+1))



theorem shell_split (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (I:Finset ℕ) (j:ℕ) :
  (∑ r∈I,(DSWMain.K4 ψ f b a H ds r j-DSWMain.K4 ψ f b a H ds r (j+1))) =
   shell (fun x=>¬pairwise x) ψ f b a H ds I j+shell pairwise ψ f b a H ds I j := by
  unfold shell
  rw [← sum_add_distrib]
  apply sum_congr rfl;intro r _;rw [K4_split,K4_split];ring
end DSWSharedReal
end
end
