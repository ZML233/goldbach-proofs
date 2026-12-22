import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarUniform
import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutTables

/- In the equal-weight case both tables can be unfolded without an
   orientation choice. A start and an end at the same position must
   belong to different directions, so the position is below the midpoint. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

def flag (z i : ℕ) : ℤ := if z=i then 1 else 0
def count3 (z i j k : ℕ) : ℤ := flag z i + flag z j + flag z k

def starts (x : Row) (z : ℕ) :=
  count3 z (1+x.a.sum) (1+x.b.sum) (1+x.c.sum)

def ends (x : Row) (g h k z : ℕ) :=
  count3 z (1+x.a.sum+g) (1+x.b.sum+h) (1+x.c.sum+k)

def revStarts (m : ℕ) (x : Row) (z : ℕ) :=
  count3 z (m-(1+x.a.sum)) (m-(1+x.b.sum)) (m-(1+x.c.sum))

def revEnds (m : ℕ) (x : Row) (g h k z : ℕ) :=
  count3 z (m-(1+x.a.sum+g)) (m-(1+x.b.sum+h)) (m-(1+x.c.sum+k))

lemma Has.order_eq (a : Has G g h k x) :
    n+2 = (1+x.a.sum+g)+(1+x.b.sum+h)+(1+x.c.sum+k)+x.o.sum := by
  have e := data_size a.real
  simp only [arms,dat,Multiset.sum_add] at e
  obtain ⟨_,_,_⟩ := a.pos
  omega

lemma count_nonneg (z i j k : ℕ) : 0 ≤ count3 z i j k := by
  unfold count3 flag
  split_ifs <;> omega

lemma count_pos {z u v w : ℕ} (h : 0 < count3 z u v w) :
    z=u ∨ z=v ∨ z=w := by
  unfold count3 flag at h
  split_ifs at h <;> omega

lemma fold_bound {m u v w : ℕ} (z : ℕ) (a : u+v < m) (b : u+w < m) (c : v+w < m) :
    count3 z u v w + count3 z (m-u) (m-v) (m-w) ≤ 3 := by
  by_cases q : 2*z=m
  · have f (t : ℕ) (l : t < m) : flag z (m-t) = flag z t := by
      unfold flag
      split_ifs <;> omega
    unfold count3
    rw [f u (by omega),f v (by omega),f w (by omega)]
    unfold flag
    split_ifs <;> omega
  have f (t : ℕ) (l : t < m) : flag z t + flag z (m-t) ≤ 1 := by
    unfold flag
    split_ifs <;> omega
  unfold count3
  have := f u (by omega)
  have := f v (by omega)
  have := f w (by omega)
  omega

lemma Has.bound (a : Has G g h k x) (z : ℕ) :
    0 ≤ ends x g h k z + revEnds (n+1) x g h k z ∧
    ends x g h k z + revEnds (n+1) x g h k z ≤ 3 := by
  have e := a.order_eq
  obtain ⟨g0,h0,k0⟩ := a.pos
  exact ⟨add_nonneg (count_nonneg _ _ _ _) (count_nonneg _ _ _ _),
    fold_bound z (by omega) (by omega) (by omega)⟩

lemma Has.mid (a : Has G g h k x) {z : ℕ}
    (u : 0 < starts x z) (v : 0 < ends x g h k z) : 2*z<n+1 := by
  have e := a.order_eq
  obtain ⟨g0,h0,k0⟩ := a.pos
  have := count_pos u
  have := count_pos v
  omega

lemma Has.mid_rev (a : Has G g h k x) {z : ℕ}
    (u : 0 < revStarts (n+1) x z) (v : 0 < revEnds (n+1) x g h k z) : n+1<2*z := by
  have e := a.order_eq
  obtain ⟨g0,h0,k0⟩ := a.pos
  have := count_pos u
  have := count_pos v
  omega

lemma cut_form (x : Row) (g h k n z : ℕ) (a : flat d x) (b : x.o.card+2=d) :
    FourCuts.first n (dat g h k x) z = starts x z - ends x g h k z -
      (revStarts (n+1) x z - revEnds (n+1) x g h k z) ∧
    FourCuts.second n (dat g h k x) z =
      (d:ℤ)*starts x z - (d+1:ℤ)*ends x g h k z -
      (3*d-1:ℤ)*revStarts (n+1) x z + (3*d-2:ℤ)*revEnds (n+1) x g h k z := by
  have l : ((arms (dat g h k x)).card:ℤ) = 4*(d:ℤ)-2 := by
    obtain ⟨i,j,t⟩ := a
    simp only [arms,dat,Multiset.card_add]
    omega
  unfold dat at l
  have f (z i : ℕ) (v : ℤ) : FourCuts.atom z i v = flag z i * v := by
    by_cases t : z=i <;> simp [t,flag,FourCuts.atom]
  simp only [FourCuts.first,FourCuts.second,FourCuts.across,FourCuts.pair1,FourCuts.pair2,
    FourCuts.entry1,FourCuts.entry2,FourCuts.thirdStart,FourCuts.thirdLeaves,
    starts,ends,revStarts,revEnds,count3,l,f,dat,ite_true,a.1,a.2.1,a.2.2]
  constructor <;> ring

lemma fold_zero {a b c e D : ℤ} (p : 3 ≤ D)
    (f : a-b-(c-e)=0)
    (r : D*a-(D+1)*b-(3*D-1)*c+(3*D-2)*e=0)
    (l : -3 ≤ b+e) (u : b+e ≤ 3) :
    a=b ∧ c=e ∧ b+e=0 := by
  have q : b+e = -(2*D-1)*(a-b) := by
    linear_combination (3*D-1)*f-r
  have w : a=b := by
    rcases lt_trichotomy a b with t|t|t
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ b-a by omega)
        (show 0 ≤ 2*D-1 by omega)
      nlinarith
    · exact t
    have := mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega)
      (show 0 ≤ 2*D-1 by omega)
    nlinarith
  rw [w,sub_self,mul_zero] at q
  exact ⟨w,by omega,q⟩

theorem Uniform.hist (t : Uniform G H g h k d x y) (z : ℕ) :
    starts x z = starts y z ∧ ends x g h k z = ends y g h k z := by
  have p := t.twins
  obtain ⟨f,r⟩ := FourCuts.tables p.ht p.hu p.hs p.left.real p.right.real p.arms z
  obtain ⟨u,v⟩ := cut_form x g h k n z t.left t.cardX
  obtain ⟨u',v'⟩ := cut_form y g h k n z t.right t.cardY
  rw [u,u'] at f
  rw [v,v'] at r
  have la := p.left.bound z
  have lb := p.right.bound z
  obtain ⟨a,b,c⟩ := fold_zero
    (a:=starts x z - starts y z) (b:=ends x g h k z-ends y g h k z)
    (c:=revStarts (n+1) x z-revStarts (n+1) y z)
    (e:=revEnds (n+1) x g h k z-revEnds (n+1) y g h k z)
    (D:=d) (by exact_mod_cast t.three) (by omega) (by linear_combination r) (by omega) (by omega)
  have va : 0 ≤ starts x z := count_nonneg _ _ _ _
  have vb : 0 ≤ starts y z := count_nonneg _ _ _ _
  have vc : 0 ≤ ends x g h k z := count_nonneg _ _ _ _
  have vd : 0 ≤ ends y g h k z := count_nonneg _ _ _ _
  have ve : 0 ≤ revStarts (n+1) x z := count_nonneg _ _ _ _
  have vf : 0 ≤ revStarts (n+1) y z := count_nonneg _ _ _ _
  have vi : 0 ≤ revEnds (n+1) x g h k z := count_nonneg _ _ _ _
  have vj : 0 ≤ revEnds (n+1) y g h k z := count_nonneg _ _ _ _
  rcases lt_trichotomy (starts x z) (starts y z) with u|u|u
  · have := p.right.mid (z:=z) (by omega) (by omega)
    have := p.left.mid_rev (z:=z) (by omega) (by omega)
    omega
  · exact ⟨u,by omega⟩
  have := p.left.mid (z:=z) (by omega) (by omega)
  have := p.right.mid_rev (z:=z) (by omega) (by omega)
  omega

end StarCompare
