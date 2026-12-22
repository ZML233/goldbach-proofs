import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossCounts
import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossExtra
import Conjectures.ChromaticTrees.FourBranchingReconstruction.LayoutRotate
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Residual
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Terminals

noncomputable section
namespace Cross
open SimpleGraph ForestSignature TwigTree FourBoughs FourHub Polynomial Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D M O Z N : Multiset ℕ} {g k h s t r : ℕ}

private theorem line_up (hu : H.IsTree) (b : StarForm H M O Z N s t r)
    {a c d : ℕ} (e : trio a c d = trio M.card Z.card N.card) :
    ∃ M' Z' N' s' t' r', StarForm H M' O Z' N' s' t' r' ∧
      M'.card = a ∧ Z'.card = c ∧ N'.card = d := by
  have lead {L P Q : Multiset ℕ} {u v w : ℕ}
      (q : StarForm H L O P Q u v w)
      (pa : a = L.card) (eq : trio a c d = trio L.card P.card Q.card) :
      ∃ M' Z' N' s' t' r', StarForm H M' O Z' N' s' t' r' ∧
        M'.card = a ∧ Z'.card = c ∧ N'.card = d := by
    have tail : (c ::ₘ d ::ₘ (0 : Multiset ℕ)) = P.card ::ₘ Q.card ::ₘ 0 := by
      simpa [trio,pa] using eq
    have m : c ∈ (P.card ::ₘ Q.card ::ₘ (0 : Multiset ℕ)) := by
      rw [← tail]
      exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at m
    rcases m with x|x
    · have p : d = Q.card := by simpa [x] using tail
      exact ⟨_,_,_,_,_,_,q,pa.symm,x.symm,p.symm⟩
    rw [Multiset.cons_swap P.card] at tail
    have p : d = P.card := by simpa [x] using tail
    exact ⟨_,_,_,_,_,_,q.swapRight hu,pa.symm,x.symm,p.symm⟩
  have p : a ∈ trio M.card Z.card N.card := by
    rw [← e]
    exact Multiset.mem_cons_self _ _
  simp only [trio,Multiset.mem_cons,Multiset.notMem_zero,or_false] at p
  rcases p with p|p|p
  · exact lead b p e
  · exact lead (b.swapLeft hu) p (by rw [e]; exact Multiset.cons_swap _ _ _)
  exact lead ((b.swapRight hu).swapLeft hu) p (by
    rw [e,trio,trio,Multiset.cons_swap Z.card N.card,Multiset.cons_swap M.card N.card])

private theorem nodouble (pg : 0 < g) (pk : 0 < k) (goodB : good B)
    (v : X * port g * port k * rail h * packet B =
      X^2 * port s * port t * port r * packet O) : False := by
  have v' : X * (port g * port k * rail h * packet B) =
      X * (X * port s * port t * port r * packet O) := by
    linear_combination v
  have u := mul_left_cancel₀ X_ne_zero v'
  have f := congrArg (eval (0:F)) u
  have z : eval 0 (packet B) ≠ 0 :=
    left_ne_zero_of_mul ((packet_at_zero goodB).trans_ne one_ne_zero)
  rw [eval_mul,eval_mul,eval_mul,eval_port,eval_port,rail_zero,
    eval_mul,eval_mul,eval_mul,eval_mul,eval_X,zero_mul,zero_mul,zero_mul,zero_mul] at f
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (delta_ne pg) (delta_ne pk))
    (pow_ne_zero _ u0_ne)) z f

private theorem rail_ne (i : ℕ) : rail i ≠ 0 := by
  intro e
  have h := congrArg (eval (0:F)) e
  rw [rail_zero,Polynomial.eval_zero] at h
  exact pow_ne_zero i u0_ne h

set_option maxHeartbeats 600000 in
private theorem light_case
    (x : Same ⟨false,A,B,C,D,g,k,h⟩ ⟨true,M,O,Z,N,s,t,r⟩)
    (hb : B.card=1) (hc : C.card=A.card)
    (hm : M.card=A.card) (ho : O.card=0) (hz : Z.card=A.card+1) (hn : N.card=D.card)
    (small : A.card ≠ 2 ∨ D.card ≠ 2) : False := by
  obtain ⟨pg,pk,ph,ha,hd,_,ga,gb,_,gd⟩ := x.left
  obtain ⟨ps,_,pr,_,_,_,gm,_,_,gn⟩ := x.right
  change 2 ≤ A.card at ha
  change 2 ≤ D.card at hd
  change 0 < g at pg
  change 0 < k at pk
  change 0 < h at ph
  change 0 < s at ps
  change 0 < r at pr
  change TwigTree.good A at ga
  change TwigTree.good D at gd
  change TwigTree.good M at gm
  change TwigTree.good N at gn
  have q := x.first_layer (n := 1)
    (by simp [Above,freeAll,hb,hc];omega)
    (by simp [Above,freeAll,hm,ho,hz,hn];omega)
  have tail := x.tails q
  have tile := congrArg tracks x.lengths.2
  simp [tracks,gaps] at tile
  have join : rail g * rail k * rail h = rail s * rail t * rail r := by
    simpa only [mul_assoc] using tile
  have ac : A.card-1=1 ↔ A.card=2 := by omega
  have dc : D.card-1=1 ↔ D.card=2 := by omega
  have a1 : A.card ≠ 1 := by omega
  simp only [layer,freeAll,cardTerm,FourHub.present,Bool.false_eq_true,ite_false,ite_true,
    hb,hc,hm,ho,hz,hn,Nat.add_sub_cancel,zero_add,a1,ac,dc,mul_zero,add_zero] at q
  simp only [tailValue,freeAll,FourHub.present,Bool.false_eq_true,ite_false,ite_true,
    hm,hz,hn,Nat.add_sub_cancel,a1,ac,dc,add_zero] at tail
  apply nodouble (g:=g) (k:=k) (h:=h) (s:=s) (t:=t) (r:=r) (O:=O) pg pk gb
  by_cases p : A.card = 2
  · have d : D.card ≠ 2 := small.resolve_left (not_not.mpr p)
    simp only [p,d,ite_true,ite_false,add_zero,mul_zero] at q tail
    obtain ⟨rfl,rfl⟩ := fringe_eq pg ps ga gm tail
    rw [mul_assoc,mul_assoc] at join
    have f := mul_left_cancel₀ (rail_ne g) join
    linear_combination q - port g * packet A * f
  by_cases d : D.card=2
  · simp only [p,d,ite_true,ite_false,zero_add,mul_zero] at q tail
    obtain ⟨rfl,rfl⟩ := fringe_eq ph pr gd gn tail
    have f := mul_right_cancel₀ (rail_ne h) join
    linear_combination q - port h * packet D * f
  simp only [p,d,ite_false,mul_zero,zero_add,add_zero] at q
  exact q

private theorem oriented (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B C D g k h) (b : StarForm H M O Z N s t r)
    (ord : B.card ≤ C.card) : False := by
  obtain ⟨hb,hc,ho,eq⟩ := (counts ht hu hs a b).narrow ord
  obtain ⟨M',Z',N',s',t',r',b',hm,hz,hn⟩ := line_up hu b eq
  by_cases small : A.card ≠ 2 ∨ D.card ≠ 2
  · have p : Realizes G ⟨false,A,B,C,D,g,k,h⟩ := a
    have q : Realizes H ⟨true,M',O,Z',N',s',t',r'⟩ := b'
    exact light_case (same_of_csf ht hu p q hs) hb hc hm ho hz hn small
  push Not at small
  obtain ⟨ha,hd⟩ := small
  rw [ha] at hc hm hz
  rw [hd] at hn
  obtain ⟨u,v,w⟩ := extra_read ht hu hs a b' ha hb hc hd hm ho hz hn
  exact last ht hu hs a b' ha hb hc hd hm ho hz hn u v w

/-- A path of four branch vertices and a three-pronged star of branch
vertices have different subforest inventories. -/
theorem stop (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B C D g k h) (b : StarForm H M O Z N s t r) : False := by
  rcases le_total B.card C.card with p|q
  · exact oriented ht hu hs a b p
  exact oriented ht hu hs (a.flip ht) b q

end Cross
end
