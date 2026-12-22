import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossExtra

noncomputable section
namespace PathMom
open SimpleGraph ForestSignature TwigTree FourBoughs Polynomial Classical Cross

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D M O Z N : Multiset ℕ} {g k h s t r : ℕ}

/-- Keep a term with d marks and one containing all the other marks. -/
def base (d i : ℕ) : ℤ := if i=0 ∨ i=d then 1 else 0
def plus (d p i : ℕ) : ℤ := if i=p then 1 else base d i

def value (μ : ℕ → ℤ) (d b c a i j z g k h : ℕ) :=
  mom μ (connect μ k (connect μ g (pieceVec μ b i) (pieceVec μ d a))
    (connect μ h (pieceVec μ c j) (pieceVec μ d z))).2

/- At order one beyond the number of leaves, the side with precisely
d marks can only be a terminal, or a single arm carrying an extra mark
when d is two. -/
set_option maxHeartbeats 2500000 in
theorem difference (d b c a i j z g k h : ℕ) (hd : 2 ≤ d) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    value (plus d (d+b+c+1)) d b c a i j z g k h -
    value (base d) d b c a i j z g k h =
    -6 - 2*((a:ℤ)+i+j+z+↑(g-1)+↑(k-1)+↑(h-1)) + ((a:ℤ)+z) -
      base d 2*((a:ℤ)+i+j+z) := by
  have hit (u : ℕ) (h : u = d+b+c+1) : plus d (d+b+c+1) u = 1 := ite_eq_left h
  have pass (u : ℕ) (h : u ≠ d+b+c+1) : plus d (d+b+c+1) u = base d u := ite_eq_right h
  have lost (u : ℕ) (h : u = d+b+c+1) : base d u = 0 := ite_eq_right (by omega)
  have at_d (u : ℕ) (e : u=d) : base d u = 1 := ite_eq_left (Or.inr e)
  simp only [value,connect,pieceVec,view_zero,view_step,view_assoc,
    view_pow_tail,view_X_tail,view_add,view_right,view_const,view_nat,view_pow,view_X]
  by_cases e : d=2
  · simp (disch := omega) only [hit,pass,lost,at_d]
    ring
  have e' : base d 2 = 0 := ite_eq_right (by omega)
  simp (disch := omega) only [hit,pass,lost,at_d,e']
  ring

theorem terminal_value (μ : ℕ → ℤ) (a : A.card=D.card) :
    mom μ (germ μ ⟨false,A,B,C,D,g,k,h⟩).2 =
      value μ A.card B.card C.card (A.sum-A.card) (B.sum-B.card) (C.sum-C.card)
        (D.sum-D.card) g k h := by
  simp only [germ,crown,value,pieceVec,Bool.false_eq_true,ite_false,a]

set_option maxHeartbeats 700000 in
theorem sum (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B C D g k h) (b : PathForm H M O Z N s t r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card) :
    A.sum+D.sum=M.sum+N.sum := by
  let p : Data := ⟨false,A,B,C,D,g,k,h⟩
  let q : Data := ⟨false,M,O,Z,N,s,t,r⟩
  have pa : Realizes G p := a
  have qb : Realizes H q := b
  obtain ⟨arms,gaps⟩ := (FourHub.same_of_csf ht hu pa qb hs).lengths
  have na := congrArg Multiset.card arms
  have la := congrArg Multiset.sum arms
  have lg := congrArg Multiset.sum gaps
  simp only [p,q,FourHub.arms,FourHub.gaps,Multiset.card_add,Multiset.sum_add,
    Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton] at na la lg
  have eq (μ : ℕ → ℤ) (h₀ : μ 0 = 1) (h₁ : μ 1 = 0) :=
    (coefficients ht hu hs pa qb arms μ h₀ h₁).2
  obtain ⟨ga,gb,gc,gd⟩ := a.good
  obtain ⟨gm,go,gz,gn⟩ := b.good
  obtain ⟨pg,pk,ph,ha,hb,hc,hd,_⟩ := a
  obtain ⟨ps,pt,pr,hm,ho,hz,hn,_⟩ := b
  have e1 : base A.card 1 = 0 := ite_eq_right (by omega)
  have x := eq (plus A.card (A.card+B.card+C.card+1))
    (by simp [plus,base]) (by rw [plus,ite_eq_right (by omega),e1])
  have y := eq (base A.card) (by simp [base]) e1
  have u := difference A.card B.card C.card (A.sum-A.card) (B.sum-B.card)
    (C.sum-C.card) (D.sum-D.card) g k h ha hb hc
  have v := difference M.card O.card Z.card (M.sum-M.card) (O.sum-O.card)
    (Z.sum-Z.card) (N.sum-N.card) s t r hm ho hz
  rw [show M.card+O.card+Z.card+1=A.card+B.card+C.card+1 by omega,← am] at v
  unfold p q at x y
  rw [terminal_value _ ad,terminal_value _ mn,← am] at x y
  rw [x,y,v] at u
  have sa := FourHub.sum_large ga
  have sb := FourHub.sum_large gb
  have sc := FourHub.sum_large gc
  have sd := FourHub.sum_large gd
  have sm := FourHub.sum_large gm
  have so := FourHub.sum_large go
  have sz := FourHub.sum_large gz
  have sn := FourHub.sum_large gn
  have tt : ((A.sum-A.card:ℕ):ℤ)+↑(B.sum-B.card)+↑(C.sum-C.card)+↑(D.sum-D.card) =
      ((M.sum-A.card:ℕ):ℤ)+↑(O.sum-O.card)+↑(Z.sum-Z.card)+↑(N.sum-N.card) := by omega
  rw [tt] at u
  omega

end PathMom
end
