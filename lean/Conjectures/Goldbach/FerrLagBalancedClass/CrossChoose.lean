import Conjectures.Goldbach.FerrLagBalancedClass.CrossEdge
import Conjectures.Goldbach.FerrLagBalancedClass.CrossSelect

noncomputable section
open Finset Five.Contract
open scoped BigOperators
namespace LagBalanced.Cross

variable {X ι A B J : Type} [AddCommGroup X] [Fintype X] [Fintype ι] [Nonempty ι]
  [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def paired (zero l r a b c : Bool) : Prop :=
  (a = (!l) ∧ triple zero r b c) ∨ (a = (!r) ∧ triple zero l b c)

def transpose (z : ι → A → B → J → ℝ) (i : ι) (p : B) (s : A) := z i s p

omit [Nonempty A] [Nonempty B] [Nonempty ι] in
theorem mid_flip (z : ι → A → B → J → ℝ) : mid (transpose z) = mid z := by
  funext j
  unfold mid level transpose
  apply congrArg Real.sqrt
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

set_option maxHeartbeats 1200000 in
theorem select_edge (zero : Bool) (n : X) (v : Bool → ι → X) (Z : Bool → X → ℝ)
    (hZ : ∀ d x, 0 ≤ Z d x) (hm : ∀ d, (𝔼 x, Z d x) = 1)
    (GA : Tri A → Prop) (GB : Tri B → Prop) (S : Finset J)
    (z : Bool → ι → A → B → J → ℝ)
    (hz : ∀ d i s p j, j ∈ S → z d i s p j ≤ 1) (h0 : ∀ d i s p j, j ∈ S → 0 ≤ z d i s p j)
    (g : Bool → X → Tri B → J → ℝ) (g' : Bool → X → Tri A → J → ℝ)
    (hg : ∀ d, Energy (Z d) GB S (fun j => (level (z true) j + level (z false) j)/2) (g d))
    (hg' : ∀ d, Energy (Z d) GA S (fun j => (level (z true) j + level (z false) j)/2) (g' d))
    (hhel : ∀ l r b c, 0.9497 ≤ 𝔼 t, Real.sqrt (d2 (Z l) (v (!l)) t *
      twoRight (Z r) (v b) (v c) (n-t)))
    (hA : 0.99999 ≤ prob GA) (hB : 0.99999 ≤ prob GB) :
    ∃ l r a b c x y i j k s p, paired zero l r a b c ∧
      x+y+v a i+v b j+v c k = n ∧ ok (Z l) GB x p ∧ ok (Z r) GA y s ∧
      (∑ h ∈ S, g l x p h * g' r y s h * parts (z a) (z b) (z c) i j k s p h) ≤ 0.996 := by
  have hx (d : Bool) : small S (mid (z true)) (mid (z false)) (side (Z d) GB (g d)) := by
    apply side_bound (hZ d) (hm d)
    simp_rw [mid_sq]
    exact hg d
  have hy (d : Bool) : small S (mid (z true)) (mid (z false)) (side (Z d) GA (g' d)) := by
    apply side_bound (hZ d) (hm d)
    simp_rw [mid_sq]
    exact hg' d
  obtain ⟨swap,l,r,b,c,ht,hcost⟩ := choose S (fun d => mid (z d))
    (fun d => side (Z d) GB (g d)) (fun d => side (Z d) GA (g' d))
    (fun d => mid_bound _ _ (hz d) (h0 d)) hx hy zero
  cases swap
  · obtain ⟨t,i,j,k,s,p,hx',hy',he⟩ := cross_edge n (v (!l)) (v b) (v c)
      (hZ l) (hZ r) (hm l) (hm r) S (z (!l)) (z b) (z c) (g:=g l) (g':=g' r)
      hcost (hhel l r b c) hA hB
    exact ⟨l,r,!l,b,c,t-v (!l) i,n-t-v b j-v c k,i,j,k,s,p,.inl ⟨rfl,ht⟩,by abel,hx',hy',he⟩
  · have hcost' : cost S (mid (transpose (z (!l)))) (mid (transpose (z b)))
        (mid (transpose (z c))) (side (Z l) GA (g' l)) (side (Z r) GB (g r)) ≤ 0.944 := by
      rw [mid_flip, mid_flip, mid_flip]
      exact hcost
    obtain ⟨t,i,j,k,p,s,hx',hy',he⟩ := cross_edge n (v (!l)) (v b) (v c)
      (hZ l) (hZ r) (hm l) (hm r) S (transpose (z (!l))) (transpose (z b)) (transpose (z c))
      (g:=g' l) (g':=g r) hcost' (hhel l r b c) hB hA
    refine ⟨r,l,!l,b,c,n-t-v b j-v c k,t-v (!l) i,i,j,k,s,p,.inr ⟨rfl,ht⟩,by abel,hy',hx',?_⟩
    refine le_trans (le_of_eq ?_) he
    refine sum_congr rfl fun h _ => ?_
    rw [mul_comm (g r _ _ h)]
    rfl

end LagBalanced.Cross
