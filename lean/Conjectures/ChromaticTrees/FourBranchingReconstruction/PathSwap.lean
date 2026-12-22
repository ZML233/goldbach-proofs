import Conjectures.ChromaticTrees.FourBranchingReconstruction.ResidualCuts
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Geometry

noncomputable section
namespace PathSwap
open SimpleGraph ForestSignature TwigTree FourBoughs FourCuts Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D M O Z N : Multiset ℕ}

/-- The two endpoint tables after deleting shared terminal events and
subtracting the terminal arm count times the first table from the second. -/
def row (x b c o j t r δ : ℕ) (u v w z : ℤ) (f : ℤ → ℤ) :=
  atom x b (f u) + atom x (t+δ+c) (f v) + atom x t (f 1) +
  atom x (r+b+c) (f (u+v)) + atom x (j+(r+δ)) (f (z+1)) +
  atom x (t+o+(r+δ)) (f (w+1)) -
  (atom x (b+r) (f (u+1)) + atom x (t+δ+c+r) (f (v+1)) +
   atom x (t+δ) (f 1) + atom x (r+δ+b+c) (f (u+v)) +
   atom x j (f z) + atom x (t+o) (f w))

private theorem shift (z x i : ℕ) : Cross.dot (z+x) (z+i) = Cross.dot x i := by
  simp [Cross.dot,atom]

set_option maxHeartbeats 900000 in
private theorem rewrite_tables (m i j p b c o l t r δ d u v w z x : ℕ)
    (hi : i+(r+δ) = p) (hj : j+r = p)
    (hl : b+c = o+l) (hw : u+v = w+z)
    (hm : m = p+p+t+δ+r+b+c)
    (a : pair1 m (p+x) i (i+(r+δ)) d +
      pair1 m (p+x) j (j+(t+(r+δ))) d +
      pair1 m (p+x) (j+(t+(r+δ))+c) (j+(t+(r+δ))+c+r) (v+d) =
      pair1 m (p+x) i (i+(t+(r+δ))) d +
      pair1 m (p+x) j (j+r) d +
      pair1 m (p+x) (j+r+l) (j+r+l+(r+δ)) (z+d))
    (q : pair2 m (d+u+v+d) (p+x) i (i+(r+δ)) d +
      pair2 m (d+u+v+d) (p+x) j (j+(t+(r+δ))) d +
      pair2 m (d+u+v+d) (p+x) (j+(t+(r+δ))+c) (j+(t+(r+δ))+c+r) (v+d) =
      pair2 m (d+w+z+d) (p+x) i (i+(t+(r+δ))) d +
      pair2 m (d+w+z+d) (p+x) j (j+r) d +
      pair2 m (d+w+z+d) (p+x) (j+r+l) (j+r+l+(r+δ)) (z+d)) :
    row x b c o l t r δ u v w z (fun _ => 1) = 0 ∧ row x b c o l t r δ u v w z id = 0 := by
  have e1 : j+(t+(r+δ)) = p+(t+δ) := by omega
  have e2 : i+(t+(r+δ)) = p+t := by omega
  have e3 : p+(t+δ)+c = p+(t+δ+c) := by omega
  have e4 : p+(t+δ+c)+r = p+(t+δ+c+r) := by omega
  have e5 : p+l+(r+δ) = p+(l+(r+δ)) := by omega
  have m1 : m-(p+(t+δ))=p+(r+b+c) := by omega
  have m2 : m-(p+t)=p+(r+δ+b+c) := by omega
  have m3 : m-(p+(t+δ+c))=p+(b+r) := by omega
  have m4 : m-(p+(t+δ+c+r))=p+b := by omega
  have m5 : m-(p+l)=p+(t+o+(r+δ)) := by omega
  have m6 : m-(p+(l+(r+δ)))=p+(t+o) := by omega
  simp only [pair1,entry1,pair2,entry2,Cross.scale,Nat.cast_add,hi,hj,e1,e2,e3,e4,e5,
    m1,m2,m3,m4,m5,m6,shift] at a q
  have hk : (w:ℤ) = u+v-z := by omega
  constructor
  · simp only [row,Cross.scale]
    linear_combination a
  simp only [row,id_eq,Cross.scale,hk] at q ⊢
  linear_combination q - (d:ℤ)*a

private theorem off (x y : ℕ) (z : ℤ) (h : x ≠ y) : atom x y z = 0 :=
  ite_eq_right h

private theorem on (x y : ℕ) (z : ℤ) (h : x = y) : atom x y z = z :=
  ite_eq_left h

set_option maxHeartbeats 750000 in
private theorem recover (b c o j t r δ u v w z : ℕ)
    (_pt : 0 < t) (pr : 0 < r) (pd : 0 < δ) (pc : 0 < c) (po : 0 < o) (pu : 0 < u)
    (hl : b+c=o+j)
    (h : ∀ x, row x b c o j t r δ u v w z (fun _ => 1) = 0 ∧
      row x b c o j t r δ u v w z id = 0) :
    b=t+δ ∧ u=1 ∧ j=t ∧ z=1 := by
  have options : (j=b ∧ b < t) ∨ (j=t ∧ t < b) := by
    have e := (h (min j (min t b))).1
    simp (disch := omega) only [row,off] at e
    unfold atom at e
    split_ifs at e <;> omega
  rcases options with ⟨jb,bt⟩|⟨jt,tb⟩
  · have eq : t=b+r := by
      have e := (h (min t (b+r))).1
      simp (disch := omega) only [row,off] at e
      unfold atom at e
      split_ifs at e <;> omega
    have s := (h t).2
    simp (disch := omega) only [row,id_eq,off,on] at s
    omega
  have j1 : z=1 := by
    have s := (h t).2
    simp (disch := omega) only [row,id_eq,off,on] at s
    omega
  have b1 : b=t+δ := by
    have s := (h (min b (t+δ))).1
    simp (disch := omega) only [row,off] at s
    unfold atom at s
    split_ifs at s <;> omega
  have e := (h b).2
  simp (disch := omega) only [row,id_eq,off,on] at e
  exact ⟨b1,by omega,jt,j1⟩

theorem extract (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (t r δ : ℕ) (pt : 0 < t) (pr : 0 < r) (pd : 0 < δ)
    (a : PathForm G A B C D (r+δ) r (t+(r+δ)))
    (b : PathForm H M O Z N (t+(r+δ)) (r+δ) r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (l : D.sum=A.sum+δ) :
    B={t+δ} ∧ Z={t} := by
  let p : Data := ⟨false,A,B,C,D,r+δ,r,t+(r+δ)⟩
  let q : Data := ⟨false,M,O,Z,N,t+(r+δ),r+δ,r⟩
  have pa : Realizes G p := a
  have qb : Realizes H q := b
  have har := (FourHub.same_of_csf ht hu pa qb hs).lengths.1
  have m := FourHub.data_size pa
  have x := congrArg Multiset.card har
  have y := congrArg Multiset.sum har
  simp only [p,q,FourHub.arms,Multiset.card_add,Multiset.sum_add] at m x y
  have hl : B.sum+C.sum=O.sum+Z.sum := by omega
  have hw : B.card+C.card=O.card+Z.card := by omega
  have pc := FourHub.sum_large a.good.2.2.1
  have po := FourHub.sum_large b.good.2.1
  obtain ⟨_,_,_,_,hb,hc,_⟩ := a
  obtain ⟨_,_,_,_,ho,_⟩ := b
  let v := 1+A.sum+(r+δ)
  have u := recover B.sum C.sum O.sum Z.sum t r δ B.card C.card O.card Z.card
    pt pr pd (by omega) (by omega) hb hl (fun z => by
      have table := FourCuts.tables ht hu hs pa qb har (v+z)
      simp only [p,q,first,second,across,thirdStart,thirdLeaves,Bool.false_eq_true,ite_false,
        FourHub.arms,Multiset.card_add,← i,← j,← mn,← am,← ad] at table
      exact rewrite_tables (n+1) (1+A.sum) (1+D.sum) v B.sum C.sum O.sum Z.sum
        t r δ A.card B.card C.card O.card Z.card z rfl (by unfold v; omega)
        hl hw (by unfold v; omega) table.1 table.2)
  obtain ⟨b₀,b₁,z₀,z₁⟩ := u
  obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp b₁
  obtain ⟨m,rfl⟩ := Multiset.card_eq_one.mp z₁
  rw [Multiset.sum_singleton] at b₀ z₀
  exact ⟨by rw [b₀],by rw [z₀]⟩

end PathSwap
end
