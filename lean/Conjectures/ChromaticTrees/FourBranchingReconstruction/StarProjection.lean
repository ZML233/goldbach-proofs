import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarSymmetric

/- The top and bottom coefficients of a terminal packet differ by a
   monomial factor. Subtracting the contribution at the least order
   therefore isolates the third packet if exactly two orders coincide. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

def group (x : Row) : Multiset Bag := {x.a,x.b,x.c}

lemma group_card (x : Row) : (group x).card = 3 := by simp [group]
lemma group_packets (x : Row) : packetSum (group x) = threePackets x := by
  simp [packetSum,group,threePackets,add_assoc]

lemma group_good (s : Has G g h k x) (L : Bag) (p : L ∈ group x) : TwigTree.good L := by
  simp [group] at p
  rcases p with rfl|rfl|rfl
  · exact s.good.1
  · exact s.good.2.1
  exact s.good.2.2.1

lemma group_size (s : flat d x) (L : Bag) (p : L ∈ group x) : L.card = d := by
  simp [group] at p
  rcases p with rfl|rfl|rfl
  · exact s.1
  · exact s.2.1
  exact s.2.2

theorem Triple.shared (t : Triple G H g d x y) (u : A ∈ group x) (v : A ∈ group y) :
    Nonempty (G ≃g H) := by
  have p := t.pairEq
  have hp : packetSum (group x) = packetSum (group y) := by
    rw [group_packets,group_packets,t.packetEq]
  have w := Multiset.cons_erase u
  have z := Multiset.cons_erase v
  have eq : packetSum ((group x).erase A) = packetSum ((group y).erase A) := by
    unfold packetSum at hp ⊢
    nth_rw 1 [← w,← z] at hp
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons] at hp
    exact add_left_cancel hp
  have f : ((group x).erase A).card ≤ 2 := by
    rw [Multiset.card_erase_of_mem u,group_card]
    decide
  have r := small_family
    (fun L hL => group_good p.left L (Multiset.mem_of_mem_erase hL))
    (fun L hL => group_good p.right L (Multiset.mem_of_mem_erase hL)) eq f
  have e : group x = group y := by rw [← w,← z,r]
  have q := congrArg (Multiset.map leaf) e
  exact t.iso_roots (by simpa [group,polyRoots] using q)

def numer (A : Bag) : Poly := FourHub.hit X (Polynomial.C u0) A

lemma numer_spec (A : Bag) :
    (numer A).natDegree ≤ A.card ∧ (numer A).coeff 0 = 1 ∧
      (numer A).coeff A.card = u0^A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [numer,FourHub.hit,cone]
  | cons i A ih =>
    have e : numer (i ::ₘ A) = numer A + X*(numer A * Polynomial.C (u0^i)) := by
      simp [numer,FourHub.hit,cone,FourHub.leg,FourHub.O]
      ring
    obtain ⟨l,q,z⟩ := ih
    rw [e,Multiset.card_cons,Multiset.sum_cons]
    refine ⟨natDegree_add_le_of_degree_le (by omega) ?_,?_,?_⟩
    · have h := natDegree_mul_C_le (numer A) (u0^i)
      have r := natDegree_mul_le (p:=X) (q:=numer A * Polynomial.C (u0^i))
      rw [natDegree_X] at r
      omega
    · simp [q]
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega),zero_add,
      coeff_X_mul,coeff_mul_C,z,pow_add,mul_comm]

def project (d i : ℕ) (P : Poly) := P.coeff d - u0^i * P.coeff 0

lemma project_eval (h : TwigTree.good A) (e : A.card=d) (i : ℕ) :
    decay u0 A * project d i (packet A) = u0^A.sum-u0^i := by
  have f : numer A = Polynomial.C (decay u0 A) * packet A := hit_packet h
  obtain ⟨_,a,b⟩ := numer_spec A
  rw [f,coeff_C_mul] at a
  rw [f,e,coeff_C_mul] at b
  unfold project
  rw [mul_sub,b,mul_left_comm _ (u0^i),a,mul_one]

lemma project_nil (h : TwigTree.good A) (e : A.card=d) (a : A.sum=l) :
    project d l (packet A) = 0 := by
  apply mul_left_cancel₀ ((decay_at h).ne one_ne_zero)
  rw [project_eval h e,a,sub_self,mul_zero]

lemma project_inj (h : TwigTree.good A) (j : TwigTree.good B) (e : A.card=d) (f : B.card=d)
    (q : A.sum = B.sum) (a : A.sum ≠ l)
    (p : project d l (packet A) = project d l (packet B)) : A = B := by
  have z := project_eval h e l
  have b := project_eval j f l
  rw [p,q,← b] at z
  have n : project d l (packet B) ≠ 0 := by
    intro y
    rw [y,mul_zero,← q] at b
    exact rail_out a.symm b.symm
  exact decay_injective h j (mul_right_cancel₀ n z)

def tally (l : ℕ) (x : Row) : ℕ :=
  (if x.a.sum=l then 1 else 0) + (if x.b.sum=l then 1 else 0) + (if x.c.sum=l then 1 else 0)

lemma two_small (s : Has G g h k x) (f : flat d x) (t : tally l x = 2) :
    ∃ A ∈ group x, A.sum ≠ l ∧ (allBags x).sum = l+l+A.sum ∧
      project d l (threePackets x) = project d l (packet A) := by
  have e : project d l (threePackets x) = project d l (packet x.a) +
      project d l (packet x.b) + project d l (packet x.c) := by
    simp [project,threePackets]
    ring
  rw [e,allBags,Multiset.sum_add,Multiset.sum_add]
  unfold tally at t
  by_cases a : x.a.sum = l
  · rw [a,project_nil s.good.1 f.1 a]
    by_cases b : x.b.sum = l
    · have c : x.c.sum ≠ l := by intro c; simp [a,b,c] at t
      exact ⟨x.c,by simp [group],c,by omega,by rw [project_nil s.good.2.1 f.2.1 b]; ring⟩
    have c : x.c.sum = l := by by_contra u; simp [a,b,u] at t
    exact ⟨x.b,by simp [group],b,by omega,by rw [project_nil s.good.2.2.1 f.2.2 c]; ring⟩
  have b : x.b.sum = l := by by_contra u; split_ifs at t <;> omega
  have c : x.c.sum = l := by by_contra u; split_ifs at t; omega
  exact ⟨x.a,by simp [group],a,by omega,by
    rw [project_nil s.good.2.1 f.2.1 b,project_nil s.good.2.2.1 f.2.2 c]; ring⟩

lemma Triple.iso_two (t : Triple G H g d x y) (a : tally l x = 2) (b : tally l y = 2) :
    Nonempty (G ≃g H) := by
  have p := t.pairEq
  obtain ⟨A,ha,ca,za,qa⟩ := two_small p.left t.left a
  obtain ⟨B,hb,_,zb,qb⟩ := two_small p.right t.right b
  rw [t.unionEq,zb] at za
  rw [t.packetEq,qb] at qa
  have e := project_inj (group_good p.left _ ha) (group_good p.right _ hb)
    (group_size t.left _ ha) (group_size t.right _ hb) (by omega) ca qa.symm
  subst B
  exact t.shared ha hb

end StarCompare
