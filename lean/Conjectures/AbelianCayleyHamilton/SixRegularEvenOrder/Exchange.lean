import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Splice

namespace SixBridge
noncomputable section
open Equiv CaySq HamTorus AddSubgroup
variable {V : Type} [AddCommGroup V] [Fintype V] {a b c d x y : V} {M S : Finset V}

def color (b c : V) (M : Finset V) := adjNet (exchange b c M)

lemma orient {G : SimpleGraph V} (two : HamDecomp.Two G) (conn : G.Connected)
    (n : 3 ≤ Fintype.card V) : ∃ p : Perm V, p.IsCycleOn Set.univ ∧ adjNet G = circle p := by
  obtain ⟨p,hp,eq⟩ := two.orient conn
  refine ⟨p,hp,?_⟩
  funext u v
  rw [circle_bit hp n,adjNet,eq]
  congr 1
  unfold Layers.Adj
  rw [Perm.inv_def,p.eq_symm_apply,eq_comm (a:=v) (b:=p u)]

lemma color_sum (d : Directions b c) (h : Spans b c) (M : Finset V) :
    strand b + strand c = color b c M + color c b M := by
  classical
  have g := good4 d (fourFull h)
  have sub : ({b,c} : Finset V) ⊆ four b c := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp [four]
  have neg : Oriented ({b,c} : Finset V) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with rfl|rfl <;>
      simp [neg_eq_iff_eq_neg,d.a2,d.b2,d.anb,d.flip.anb]
  have cover' (x) (hx : x ∈ four b c) :
      x ∈ ({b,c} : Finset V) ∨ -x ∈ ({b,c} : Finset V) := by
    rcases (mem4 _ _ _).mp hx with rfl|rfl|rfl|rfl <;> simp
  have eq := g.val.directions sub neg cover'
  rw [fabric,Finset.sum_pair d.ab] at eq
  rw [← eq,cay,show (four b c : Set V) = {b,-b,c,-c} by ext; simp [four]]
  funext u v
  have dis := disjoint (S:=M) d u v
  simp only [color,adjNet,Pi.add_apply,cover (S:=M) d,bit]
  split_ifs <;> first | rfl | tauto

lemma color_round (d : Directions b c) (l : Apart b M) (r : Apart c M)
    (n : 3 ≤ Fintype.card V) (h : (exchange b c M).Connected) : Round (color b c M) := by
  obtain ⟨p,hp,e⟩ := orient (two d l r) h n
  rw [color,e]; exact round_of_cycle hp

omit [Fintype V] in
lemma keep_color (D : Directions b c) (x : V) (hx : x ∉ M) (hy : x-c ∉ M) :
    0 < color b c M x (x+b) :=
  bit_pos.mpr ((adj_iff D x _).mpr (.inl ⟨rfl,hx,hy⟩))

omit [Fintype V] in
lemma across_color (D : Directions b c) (x : V) (hx : x ∈ M ∨ x-b ∈ M) :
    0 < color b c M x (x+c) :=
  bit_pos.mpr ((adj_iff D x _).mpr (.inr (.inr (.inl ⟨rfl,hx⟩))))

lemma forward_coherent {p : Perm V} (hp : p.IsCycleOn Set.univ) (size : 3 ≤ Fintype.card V)
    (h : p x = x+d) (k : p (x+a) = x+a+d) : Coherent (circle p) x d a := by
  intro F off lo hi
  have go (u : V) (e : F u = F (x+d)) : F (p u) = F (x+d) := by
      by_cases y : u=x
      · rw [y,h]
      by_cases z : u=x+a
      · rw [z,k,← hi]
      apply Eq.trans _ e
      symm
      apply off u _ ((circle_pos p _ _).mpr (.inl rfl))
      · rw [← h]; exact fun eq => y (circle_unique hp size eq)
      · rw [← k]; exact fun eq => z (circle_unique hp size eq)
  obtain ⟨n,hn⟩ := hp.exists_pow_eq' Set.finite_univ (Set.mem_univ (x+d)) (Set.mem_univ x)
  have all (i : ℕ) : F ((p ^ i) (x+d)) = F (x+d) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',Perm.mul_apply]; exact go _ ih
  exact (congrArg F hn).symm.trans (all n)

end
end SixBridge
