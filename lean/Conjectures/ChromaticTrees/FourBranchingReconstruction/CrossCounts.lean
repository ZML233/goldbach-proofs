import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossRead
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Degrees

noncomputable section
namespace Cross
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}
variable {R : Type} [CommRing R]

variable {a b c d e o f j : ℕ}

def trio (a c d : ℕ) : Multiset ℕ := a ::ₘ c ::ₘ d ::ₘ 0

/-- Compare the arm counts, ignoring all lengths. -/
structure Counts (a b c d e o f j : ℕ) : Prop where
  ha : 2 ≤ a
  hb : 1 ≤ b
  hc : 1 ≤ c
  hd : 2 ≤ d
  he : 2 ≤ e
  hf : 2 ≤ f
  hj : 2 ≤ j
  num : a+b+c+d = e+o+f+j
  deg : (a ::ₘ (b+1) ::ₘ (c+1) ::ₘ d ::ₘ (0 : Multiset ℕ)) =
        e ::ₘ (o+2) ::ₘ f ::ₘ j ::ₘ 0
  equal : ∀ μ : ℕ → ℤ, μ 0 = 1 → μ 1 = 0 → pathMom μ a b c d = starMom μ e o f j

theorem counts (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ ν, countS G ν = countS H ν)
    {E O F J : Multiset ℕ} {g k h s t r : ℕ}
    (p : PathForm G L M N P g k h) (q : StarForm H E O F J s t r) :
    Counts L.card M.card N.card P.card E.card O.card F.card J.card := by
  let u : Data := ⟨false,L,M,N,P,g,k,h⟩
  let v : Data := ⟨true,E,O,F,J,s,t,r⟩
  have a : Realizes G u := p
  have b : Realizes H v := q
  have w := FourHub.same_of_csf ht hu a b hs
  have e := w.lengths.1
  obtain ⟨_,_,_,ha,hb,hc,hd,_⟩ := p
  obtain ⟨_,_,_,he,hf,hj,_⟩ := q
  refine ⟨ha,hb,hc,hd,he,hf,hj,?_,?_,fun μ h₀ h₁ => moments ht hu hs a b e μ h₀ h₁⟩
  · simpa only [FourHub.arms,u,v,Multiset.card_add] using congrArg Multiset.card e
  have z := congrArg (Multiset.map (fun k : ℕ => k+1)) w.degrees
  simpa [FourHub.weights,u,v,show L.card-1+1=L.card by omega,
    show P.card-1+1=P.card by omega,show E.card-1+1=E.card by omega,
    show F.card-1+1=F.card by omega,show J.card-1+1=J.card by omega] using z

private def useAt (v : ℕ → ℤ) (k : ℕ) := if k = 1 then 0 else v k
private def probe (v : ℕ → ℤ) (t : ℤ) (k : ℕ) := if k = 0 then 1 else t * useAt v k

private theorem top (v : ℕ → ℤ) {k : ℕ} (h : 2 ≤ k) : useAt v k = v k :=
  ite_eq_right (by omega)

private theorem positive (v : ℕ → ℤ) (t : ℤ) {k : ℕ} (h : 1 ≤ k) :
    probe v t k = t * useAt v k := ite_eq_right (by omega)

private theorem large (v : ℕ → ℤ) (t : ℤ) {k : ℕ} (h : 2 ≤ k) :
    probe v t k = t * v k := by rw [positive v t (by omega),top v h]

namespace Counts
variable (h : Counts a b c d e o f j)
include h

private theorem expand (v : ℕ → ℤ) (t : ℤ) :
    t*v (a+b+c+d) - t*v a*(t*v (b+c+d)) - t*v d*(t*v (a+b+c)) -
      t*v (a+b)*(t*v (c+d)) + t*v a*(t*v d)*(t*v (b+c)) +
      t*v (a+b)*(t*useAt v c)*(t*v d) + t*v a*(t*useAt v b)*(t*v (c+d)) -
      t*v a*(t*useAt v b)*(t*useAt v c)*(t*v d) =
    t*v (e+o+f+j) - t*v e*(t*v (o+f+j)) - t*v f*(t*v (e+o+j)) -
      t*v j*(t*v (e+o+f)) + t*v e*(t*v f)*(t*v (o+j)) +
      t*v e*(t*v j)*(t*v (o+f)) + t*v f*(t*v j)*(t*v (e+o)) -
      t*v e*probe v t o*(t*v f)*(t*v j) := by
  have z := h.equal (probe v t) (by simp [probe]) (by simp [probe,useAt])
  obtain ⟨ha,hb,hc,hd,he,hf,hj,_⟩ := h
  rw [pathMom,starMom,large v t ha,large v t hd,positive v t hb,positive v t hc,
    large v t he,large v t hf,large v t hj,
    large v t (k := a+b+c+d) (by omega),large v t (k := b+c+d) (by omega),
    large v t (k := a+b+c) (by omega),large v t (k := a+b) (by omega),
    large v t (k := c+d) (by omega),large v t (k := b+c) (by omega),
    large v t (k := e+o+f+j) (by omega),large v t (k := o+f+j) (by omega),
    large v t (k := e+o+j) (by omega),large v t (k := e+o+f) (by omega),
    large v t (k := o+j) (by omega),large v t (k := o+f) (by omega),
    large v t (k := e+o) (by omega)] at z
  exact z

private theorem size_cases (ord : b ≤ c) : (b = 1 ∧ 2 ≤ c ∧ o = 0) ∨
    (2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ o) := by
  have r := h.expand (fun _ => 1) 3
  have := h.hb
  have := h.hc
  unfold probe useAt at r
  split_ifs at r <;> norm_num at r <;> omega

private def PP (v : ℕ → ℤ) (a b c d : ℕ) :=
  v a*v (b+c+d) + v d*v (a+b+c) + v (a+b)*v (c+d)
private def PS (v : ℕ → ℤ) (e o f j : ℕ) :=
  v e*v (o+f+j) + v f*v (e+o+j) + v j*v (e+o+f)

set_option maxHeartbeats 500000 in
private theorem evenTerms (v : ℕ → ℤ) :
    PP v a b c d = PS v e o f j ∧
    v a * useAt v b * useAt v c * v d =
      v e * (if o = 0 then 0 else useAt v o) * v f * v j := by
  have ev (t : ℤ) : 2*t^2*(PP v a b c d-PS v e o f j) +
      2*t^4*(v a * useAt v b * useAt v c * v d -
        v e * (if o = 0 then 0 else useAt v o) * v f * v j) = 0 := by
    have x := h.expand v t
    have y := h.expand v (-t)
    unfold PP PS
    unfold probe at x y
    by_cases h₀ : o = 0
    · rw [ite_eq_left h₀] at x y ⊢
      linear_combination -x - y
    rw [ite_eq_right h₀] at x y ⊢
    linear_combination -x - y
  have u := ev 1
  have w := ev 2
  constructor <;> linarith only [u,w]

private def bump (m k : ℕ) : ℤ := if k = m then 2 else 1

private theorem ratio (hb : 2 ≤ b) (hc : 2 ≤ c) (ho : 2 ≤ o) (m : ℕ) :
    bump m b * bump m c * bump m (o+2) =
      bump m (b+1) * bump m (c+1) * bump m o := by
  have s := (h.evenTerms (bump m)).2
  rw [top _ hb,top _ hc,ite_eq_right (show o ≠ 0 by omega),top _ ho] at s
  have t := congrArg (fun L => (Multiset.map (bump m) L).prod) h.deg
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
    Multiset.prod_zero,mul_one] at t
  have nz (v : ℕ) : bump m v ≠ 0 := by unfold bump; split <;> norm_num
  apply mul_left_cancel₀ (mul_ne_zero (nz a) (nz d))
  linear_combination bump m (o+2)*s - bump m o*t

private theorem consecutive (ord : b ≤ c) (hb : 2 ≤ b) (hc : 2 ≤ c) (ho : 2 ≤ o) :
    b=o ∧ c=o+1 := by
  have p : b = o ∨ c = o := by
    have t := h.ratio hb hc ho o
    unfold bump at t
    split_ifs at t <;> norm_num at t <;> omega
  have q : b = o+1 ∨ c = o+1 := by
    have t := h.ratio hb hc ho (o+1)
    unfold bump at t
    split_ifs at t <;> norm_num at t <;> omega
  omega

private theorem split_at {s : ℕ} (t : trio a s d = trio e f j) :
    a+b=s ∨ c+d=s := by
  let v := fun k : ℕ => if k = s then (0:ℤ) else 1
  let w := fun k => v k*v (a+b+c+d-k)
  have eq := congrArg (fun L => (Multiset.map w L).sum) t
  simp only [trio,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,add_zero,w] at eq
  have n := h.num
  have r := (h.evenTerms v).1
  unfold PP PS at r
  rw [show a+b+c+d-a = b+c+d by omega,show a+b+c+d-d = a+b+c by omega,
    show a+b+c+d-e=o+f+j by omega,show a+b+c+d-f=e+o+j by omega,
    show a+b+c+d-j=e+o+f by omega,show v s = 0 by simp [v],zero_mul] at eq
  have z : v (a+b) * v (c+d) = 0 := by linear_combination r - eq
  by_contra! q
  simp [v,q.1,q.2] at z

theorem narrow (ord : b ≤ c) : b=1 ∧ c=a ∧ o=0 ∧ trio a (a+1) d = trio e f j := by
  have deg := h.deg
  rcases h.size_cases ord with ⟨hb,hc,ho⟩|⟨hb,hc,ho⟩
  · rw [Multiset.cons_swap a,Multiset.cons_swap e,hb,ho] at deg
    have eq : trio a (c+1) d = trio e f j := by simpa [trio] using deg
    have x := h.split_at eq
    have := h.hd
    have q : c=a := by omega
    rw [q] at eq
    exact ⟨hb,q,ho,eq⟩
  obtain ⟨x,y⟩ := h.consecutive ord hb hc ho
  rw [Multiset.cons_swap (b+1),Multiset.cons_swap a,Multiset.cons_swap e,
    show c+1=o+2 by omega] at deg
  have eq : trio a (b+1) d = trio e f j := by simpa [trio] using deg
  have z := h.split_at eq
  have := h.ha
  have := h.hd
  omega

end Counts
end Cross
end
